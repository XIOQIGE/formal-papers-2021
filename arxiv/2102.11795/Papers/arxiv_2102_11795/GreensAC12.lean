module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.GreensKernelDerivatives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# $\mathrm{AC}_{1,2}$ Regularity of the Green's Function Wave Function (Step 2 of Theorem 3.4)

This module proves `waveFunction_inAC12` (`main.tex:494, 535-565`), establishing that under
`GreensFunctionAssumptions` (`Assumption 3.1`), the Gaussian-regularized Fresnel wave function
$\Psi(t, x; F)$ belongs to $\mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped Interval

/-! ### Compact Rectangle Integrability & Fubini Swaps (`main.tex:554-565`) -/

/-- Candidate time derivative density of `waveFunction` along the rotated contour. -/
@[expose] noncomputable def waveDensityT {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) (F : ℂ → ℂ) (t x : ℝ) : ℂ :=
  (timeInterval T).indicator
    (fun τ => Complex.exp (Complex.I * (hG.α : ℂ)) *
      ∫ y : ℝ, greenDt T G hG.α (τ, (x, y)) *
        F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) t

/-- First spatial derivative density of `waveFunction` along the rotated contour. -/
@[expose] noncomputable def waveDensityX {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) (F : ℂ → ℂ) (t x : ℝ) : ℂ :=
  (timeInterval T).indicator
    (fun τ => Complex.exp (Complex.I * (hG.α : ℂ)) *
      ∫ y : ℝ, greenDx T G hG.α (τ, (x, y)) *
        F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) t

/-- Second spatial derivative density of `waveFunction` along the rotated contour. -/
@[expose] noncomputable def waveDensityXX {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) (F : ℂ → ℂ) (t x : ℝ) : ℂ :=
  (timeInterval T).indicator
    (fun τ => Complex.exp (Complex.I * (hG.α : ℂ)) *
      ∫ y : ℝ, greenDxx T G hG.α (τ, (x, y)) *
        F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) t

/-- Defining equation for `waveDensityT`. -/
theorem waveDensityT_def {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) (F : ℂ → ℂ) (t x : ℝ) :
    waveDensityT hG F t x =
      (timeInterval T).indicator
        (fun τ => Complex.exp (Complex.I * (hG.α : ℂ)) *
          ∫ y : ℝ, greenDt T G hG.α (τ, (x, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) t :=
  rfl

/-- Defining equation for `waveDensityX`. -/
theorem waveDensityX_def {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) (F : ℂ → ℂ) (t x : ℝ) :
    waveDensityX hG F t x =
      (timeInterval T).indicator
        (fun τ => Complex.exp (Complex.I * (hG.α : ℂ)) *
          ∫ y : ℝ, greenDx T G hG.α (τ, (x, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) t :=
  rfl

/-- Defining equation for `waveDensityXX`. -/
theorem waveDensityXX_def {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) (F : ℂ → ℂ) (t x : ℝ) :
    waveDensityXX hG F t x =
      (timeInterval T).indicator
        (fun τ => Complex.exp (Complex.I * (hG.α : ℂ)) *
          ∫ y : ℝ, greenDxx T G hG.α (τ, (x, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) t :=
  rfl

/-- Continuity of `y ↦ F (y e^{iα})` along the rotated contour. -/
lemma continuous_on_rotatedRay {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω) :
    Continuous (fun y : ℝ => F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
  hf.continuousOn.comp_continuous
    (by fun_prop : Continuous fun y : ℝ =>
      (y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) fun y =>
    hG.hS (ray_mem_doubleSector hG.hα₀ hG.hαπ y)

/-- Positivity of `sin(2α)` and nonnegativity of `sin(α)` for `hG.α ∈ (0, π/2)`. -/
lemma sin_two_alpha_pos_and_sin_nonneg {T : EReal} {V : ℝ → ℝ → ℂ}
    {G : ℝ → ℝ → ℂ → ℂ} (hG : GreensFunctionAssumptions T V G) :
    0 < Real.sin (2 * hG.α) ∧ 0 ≤ Real.sin hG.α :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hG.hα₀]) (by linarith [hG.hαπ]),
    (Real.sin_pos_of_pos_of_lt_pi hG.hα₀ (by linarith [hG.hαπ, Real.pi_pos])).le⟩

/-- Uniform upper and positive lower bounds for `a`, `A₀`, `B₀`, `B₁` on a compact rectangle
`[t₁, t₂] × [x₁, x₂] ⊆ timeInterval T ×ˢ univ`. -/
lemma compact_box_bounds {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G)
    {t₁ t₂ x₁ x₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (hx₁₂ : x₁ ≤ x₂)
    (ht_sub : Icc t₁ t₂ ⊆ timeInterval T) :
    ∃ a_min a_max M_A₀ M_B₀ M_B₁ : ℝ,
      0 < a_min ∧ a_min ≤ a_max ∧ 0 ≤ M_A₀ ∧ 0 ≤ M_B₀ ∧ 0 ≤ M_B₁ ∧
      ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc x₁ x₂,
        a_min ≤ hG.a t ∧ hG.a t ≤ a_max ∧
        hG.A₀ t x ≤ M_A₀ ∧ hG.B₀ t x ≤ M_B₀ ∧ hG.B₁ t x ≤ M_B₁ := by
  have ha_cont_c : ContinuousOn (fun t => (hG.a t : ℂ)) (Icc t₁ t₂) :=
    (hG.ha_ac.continuousOn (convex_timeInterval T)).mono ht_sub
  have ha_cont : ContinuousOn hG.a (Icc t₁ t₂) :=
    Complex.continuous_re.comp_continuousOn ha_cont_c
  have hIt_ne : (Icc t₁ t₂).Nonempty := nonempty_Icc.mpr ht₁₂
  obtain ⟨t_lo, ht_lo_mem, ht_lo⟩ := isCompact_Icc.exists_isMinOn hIt_ne ha_cont
  obtain ⟨t_hi, _, ht_hi⟩ := isCompact_Icc.exists_isMaxOn hIt_ne ha_cont
  let K : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc x₁ x₂
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := hIt_ne.prod (nonempty_Icc.mpr hx₁₂)
  have hK_sub0 : K ⊆ timeIntervalZero T ×ˢ univ := fun p hp =>
    ⟨timeInterval_subset_timeIntervalZero T (ht_sub hp.1), mem_univ _⟩
  have hK_sub : K ⊆ timeInterval T ×ˢ univ := fun p hp => ⟨ht_sub hp.1, mem_univ _⟩
  have hA₀_cont : ContinuousOn (fun p : ℝ × ℝ => hG.A₀_ext p.1 p.2 * Real.sqrt (hG.a p.1)) K :=
    (hG.hA₀_cont.mono hK_sub0).mul
      (Real.continuous_sqrt.comp_continuousOn (ha_cont.comp continuous_fst.continuousOn
        fun p hp => hp.1))
  obtain ⟨p_A₀, _, hp_A₀⟩ := hK_comp.exists_isMaxOn hK_ne hA₀_cont
  obtain ⟨p_B₀, _, hp_B₀⟩ := hK_comp.exists_isMaxOn hK_ne (hG.hB₀_cont.mono hK_sub0)
  obtain ⟨p_B₁, _, hp_B₁⟩ := hK_comp.exists_isMaxOn hK_ne (hG.hB₁_cont.mono hK_sub)
  refine ⟨hG.a t_lo, hG.a t_hi,
    max 0 (hG.A₀_ext p_A₀.1 p_A₀.2 * Real.sqrt (hG.a p_A₀.1)),
    max 0 (hG.B₀_ext p_B₀.1 p_B₀.2),
    max 0 (hG.B₁ p_B₁.1 p_B₁.2),
    hG.ha_pos t_lo (ht_sub ht_lo_mem), ht_lo ht_lo_mem |>.trans (ht_hi ht_lo_mem),
    le_max_left _ _, le_max_left _ _, le_max_left _ _, fun t ht x hx => ?_⟩
  have htT : t ∈ timeInterval T := ht_sub ht
  have hsqrt_pos : 0 < Real.sqrt (hG.a t) := Real.sqrt_pos.mpr (hG.ha_pos t htT)
  have hA₀_id : hG.A₀ t x = hG.A₀_ext t x * Real.sqrt (hG.a t) := by
    have h1 := hG.hA₀_eq t htT x
    exact (div_eq_iff hsqrt_pos.ne').mp h1
  refine ⟨ht_lo ht, ht_hi ht, ?_, ?_, ?_⟩
  · rw [hA₀_id]
    exact (hp_A₀ (mk_mem_prod ht hx)).trans (le_max_right _ _)
  · rw [hG.hB₀_eq t htT x]
    exact (hp_B₀ (mk_mem_prod ht hx)).trans (le_max_right _ _)
  · exact (hp_B₁ (mk_mem_prod ht hx)).trans (le_max_right _ _)

/-- Integrability of `D_t * F` on `[t₁, t₂] × ℝ` for fixed `x : ℝ`, and `D_t, D_{xx}` on the
3D box `([t₁, t₂] × [x₁, x₂]) × ℝ` for the PDE step. -/
private lemma integrable_greenDt_slice {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht_sub : Icc t₁ t₂ ⊆ timeInterval T) (x : ℝ) :
    Integrable
      (fun p : ℝ × ℝ =>
        greenDt T G hG.α (p.1, (x, p.2)) *
          F ((p.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
      ((volume.restrict (Icc t₁ t₂)).prod volume) := by
  obtain ⟨a_min, a_max, M_A₀, M_B₀, M_B₁, ha_min_pos, _, hM_A₀, _, _, hbox⟩ :=
    compact_box_bounds hG ht₁₂ le_rfl ht_sub (x₁ := x) (x₂ := x)
  obtain ⟨g_a, hg_a_loc, _, hg_a_ae⟩ :=
    hG.ha_ac.exists_density_ae_hasDerivAt (isOpen_timeInterval T) (convex_timeInterval T)
  have hg_a_int : IntegrableOn g_a (Icc t₁ t₂) volume :=
    (hg_a_loc.mono_set ht_sub).integrableOn_isCompact isCompact_Icc
  have hA₁_int : IntegrableOn (fun τ => hG.A₁ τ x) (Icc t₁ t₂) volume :=
    ((hG.hA₁_slice_t x).mono_set ht_sub).integrableOn_isCompact isCompact_Icc
  let g_a_mk : ℝ → ℂ := hg_a_int.aestronglyMeasurable.mk g_a
  let A₁_mk : ℝ → ℝ := hA₁_int.aestronglyMeasurable.mk (fun τ => hG.A₁ τ x)
  have hg_a_mk_meas : StronglyMeasurable g_a_mk :=
    hg_a_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hA₁_mk_meas : StronglyMeasurable A₁_mk := hA₁_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_a_eq : g_a =ᵐ[volume.restrict (Icc t₁ t₂)] g_a_mk :=
    hg_a_int.aestronglyMeasurable.ae_eq_mk
  have hA₁_eq : (fun τ => hG.A₁ τ x) =ᵐ[volume.restrict (Icc t₁ t₂)] A₁_mk :=
    hA₁_int.aestronglyMeasurable.ae_eq_mk
  obtain ⟨hsin2α_pos, hsinα_nn⟩ := sin_two_alpha_pos_and_sin_nonneg hG
  let p_exp : ℝ := a_min * Real.sin (2 * hG.α)
  have hp_pos : 0 < p_exp := mul_pos ha_min_pos hsin2α_pos
  let q_exp : ℝ := 2 * a_max * |x| * Real.sin hG.α + M_B₀ + M_B₁ + B + 1
  let H_t : ℝ → ℝ := fun τ => A * (2 * (|x| + 1) ^ 2 * M_A₀ * ‖g_a_mk τ‖ + |A₁_mk τ|)
  let w_y : ℝ → ℝ := fun y => Real.exp (-p_exp * y ^ 2 + q_exp * |y|)
  have hH_int : Integrable H_t (volume.restrict (Icc t₁ t₂)) := by
    have h1 : Integrable (fun τ => ‖g_a_mk τ‖) (volume.restrict (Icc t₁ t₂)) :=
      (hg_a_int.congr_fun_ae hg_a_eq).norm
    have h2 : Integrable (fun τ => |A₁_mk τ|) (volume.restrict (Icc t₁ t₂)) := by
      simpa [Real.norm_eq_abs] using (hA₁_int.congr_fun_ae hA₁_eq).norm
    exact ((h1.const_mul (2 * (|x| + 1) ^ 2 * M_A₀)).add h2).const_mul A
  have hw_int : Integrable w_y volume := integrable_exp_quad_lin_abs hp_pos q_exp
  have hdom : Integrable (fun p : ℝ × ℝ => H_t p.1 * w_y p.2)
      ((volume.restrict (Icc t₁ t₂)).prod volume) := hH_int.mul_prod hw_int
  have hF_cont := continuous_on_rotatedRay hG hf
  have hfn_meas : Measurable (fun p : ℝ × ℝ =>
      greenDt T G hG.α (p.1, (x, p.2)) *
        F ((p.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
    ((stronglyMeasurable_greenDt hG).measurable.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
      (hF_cont.measurable.comp measurable_snd)
  refine hdom.mono' hfn_meas.aestronglyMeasurable ?_
  have hS_meas : MeasurableSet {q : ℝ × ℝ |
      ‖greenDt T G hG.α (q.2, (x, q.1)) *
        F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤ H_t q.2 * w_y q.1} := by
    have hm1 : Measurable (fun q : ℝ × ℝ =>
        ‖greenDt T G hG.α (q.2, (x, q.1)) *
          F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖) :=
      (hfn_meas.comp measurable_swap).norm
    have hm2 : Measurable (fun q : ℝ × ℝ => H_t q.2 * w_y q.1) := by
      have hHm : Measurable H_t :=
        measurable_const.mul ((measurable_const.mul hg_a_mk_meas.measurable.norm).add
          (continuous_abs.measurable.comp hA₁_mk_meas.measurable))
      have hwm : Measurable w_y := by dsimp only [w_y]; fun_prop
      exact (hHm.comp measurable_snd).mul (hwm.comp measurable_fst)
    exact measurableSet_le hm1 hm2
  have hae_swapped : ∀ᵐ q : ℝ × ℝ ∂volume.prod (volume.restrict (Icc t₁ t₂)),
      ‖greenDt T G hG.α (q.2, (x, q.1)) *
        F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤ H_t q.2 * w_y q.1 := by
    rw [ae_prod_iff_ae_ae hS_meas]
    refine Filter.Eventually.of_forall fun y => ?_
    have hzS := ray_mem_doubleSector hG.hα₀ hG.hαπ y
    obtain ⟨g_G, _, _, hg_G_ae⟩ :=
      ((hG.hpde _ hzS).1.1 x).exists_density_ae_hasDerivAt
        (isOpen_timeInterval T) (convex_timeInterval T)
    have ha_sub : ∀ᵐ τ ∂volume.restrict (Icc t₁ t₂), HasDerivAt (fun s => (hG.a s : ℂ)) (g_a τ) τ :=
      ae_restrict_of_ae_restrict_of_subset ht_sub hg_a_ae
    have hG_sub : ∀ᵐ τ ∂volume.restrict (Icc t₁ t₂),
        HasDerivAt (fun s => G s x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) (g_G τ) τ :=
      ae_restrict_of_ae_restrict_of_subset ht_sub hg_G_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, ha_sub, hg_a_eq, hA₁_eq, hG_sub]
      with τ hτ ha_d hga_mk hA1_mk hG_d
    have hτT : τ ∈ timeInterval T := ht_sub hτ
    obtain ⟨ha_lo, ha_hi, hA₀_hi, hB₀_hi, hB₁_hi⟩ := hbox τ hτ x ⟨le_rfl, le_rfl⟩
    rw [greenDt_eq_of_hasDerivAt hτT hG_d, norm_mul]
    have hbd := norm_greenDt_le_of_hasDerivAt hG hτT ha_d hG_d
    have hF_bd : ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤
        A * Real.exp (B * |y|) := by
      simpa [norm_ray_eq_abs] using hbound _ (hG.hS hzS)
    have hpref_le : 2 * (|x| + 1) ^ 2 * hG.A₀ τ x * ‖g_a τ‖ + hG.A₁ τ x ≤
        2 * (|x| + 1) ^ 2 * M_A₀ * ‖g_a_mk τ‖ + |A₁_mk τ| := by
      rw [hga_mk, ← hA1_mk, abs_of_nonneg (hG.hA₁_nn τ hτT x)]
      gcongr
    have hexp_le : Real.exp (-hG.a τ * Real.sin (2 * hG.α) * y ^ 2 +
          (2 * hG.a τ * |x| * Real.sin hG.α + hG.B₀ τ x + hG.B₁ τ x + 1) * |y|) *
        Real.exp (B * |y|) ≤ w_y y := by
      rw [← Real.exp_add]
      dsimp only [w_y, p_exp, q_exp]
      refine Real.exp_le_exp.mpr ?_
      have hq1 : hG.a τ * Real.sin (2 * hG.α) * y ^ 2 ≥ a_min * Real.sin (2 * hG.α) * y ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ha_lo hsin2α_pos.le) (sq_nonneg y)
      have hq2 : 2 * hG.a τ * |x| * Real.sin hG.α ≤ 2 * a_max * |x| * Real.sin hG.α :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)) hsinα_nn
      nlinarith [abs_nonneg y]
    calc
      ‖g_G τ‖ * ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖
        ≤ ((2 * (|x| + 1) ^ 2 * hG.A₀ τ x * ‖g_a τ‖ + hG.A₁ τ x) *
            Real.exp (-hG.a τ * Real.sin (2 * hG.α) * y ^ 2 +
              (2 * hG.a τ * |x| * Real.sin hG.α + hG.B₀ τ x + hG.B₁ τ x + 1) * |y|)) *
          (A * Real.exp (B * |y|)) :=
          mul_le_mul hbd hF_bd (norm_nonneg _)
            (by have := hG.hA₀_nn τ hτT x; have := hG.hA₁_nn τ hτT x; positivity)
      _ = A * (2 * (|x| + 1) ^ 2 * hG.A₀ τ x * ‖g_a τ‖ + hG.A₁ τ x) *
            (Real.exp (-hG.a τ * Real.sin (2 * hG.α) * y ^ 2 +
              (2 * hG.a τ * |x| * Real.sin hG.α + hG.B₀ τ x + hG.B₁ τ x + 1) * |y|) *
            Real.exp (B * |y|)) := by ring
      _ ≤ H_t τ * w_y y := by
          dsimp only [H_t]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpref_le _hA) hexp_le
            (by positivity) (by positivity)
  exact (measurePreserving_swap (μ := volume.restrict (Icc t₁ t₂))
    (ν := volume)).quasiMeasurePreserving.ae hae_swapped

private lemma integrable_greenDx_and_Dxx_slice {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {t : ℝ} (ht : t ∈ timeInterval T) {x₁ x₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) :
    Integrable
      (fun p : ℝ × ℝ =>
        greenDx T G hG.α (t, (p.1, p.2)) *
          F ((p.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
      ((volume.restrict (Icc x₁ x₂)).prod volume) ∧
    Integrable
      (fun p : ℝ × ℝ =>
        greenDxx T G hG.α (t, (p.1, p.2)) *
          F ((p.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
      ((volume.restrict (Icc x₁ x₂)).prod volume) := by
  have ht_sub : Icc t t ⊆ timeInterval T := by
    intro s hs; rw [Icc_self, mem_singleton_iff] at hs; exact hs ▸ ht
  obtain ⟨a_min, a_max, M_A₀, M_B₀, M_B₁, ha_min_pos, _, hM_A₀, _, _, hbox⟩ :=
    compact_box_bounds hG le_rfl hx₁₂ ht_sub
  let X_max : ℝ := max |x₁| |x₂|
  have hX_le : ∀ w ∈ Icc x₁ x₂, |w| ≤ X_max := by
    intro w hw
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [le_abs_self (-x₁), abs_neg x₁, le_max_left |x₁| |x₂|, hw.1]
    · linarith [le_abs_self x₂, le_max_right |x₁| |x₂|, hw.2]
  have hA₁_int : IntegrableOn (fun w => hG.A₁ t w) (Icc x₁ x₂) volume :=
    ((hG.hA₁_slice_x t ht).mono_set (subset_univ _)).integrableOn_isCompact isCompact_Icc
  let A₁_mk : ℝ → ℝ := hA₁_int.aestronglyMeasurable.mk (fun w => hG.A₁ t w)
  have hA₁_mk_meas : StronglyMeasurable A₁_mk := hA₁_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hA₁_eq : (fun w => hG.A₁ t w) =ᵐ[volume.restrict (Icc x₁ x₂)] A₁_mk :=
    hA₁_int.aestronglyMeasurable.ae_eq_mk
  obtain ⟨hsin2α_pos, hsinα_nn⟩ := sin_two_alpha_pos_and_sin_nonneg hG
  let p_exp : ℝ := a_min * Real.sin (2 * hG.α)
  have hp_pos : 0 < p_exp := mul_pos ha_min_pos hsin2α_pos
  let q_exp : ℝ := 2 * a_max * X_max * Real.sin hG.α + M_B₀ + M_B₁ + B + 1
  let C_const : ℝ := (4 * a_max * (X_max + 1) + 2 * a_max + 8 * a_max ^ 2 * (X_max + 1) ^ 2) * M_A₀
  let C_A₁ : ℝ := 8 * a_max * (X_max + 1) + 1
  let H_x : ℝ → ℝ := fun w => A * (C_const + C_A₁ * |A₁_mk w|)
  let w_y : ℝ → ℝ := fun y => Real.exp (-p_exp * y ^ 2 + q_exp * |y|)
  have hH_int : Integrable H_x (volume.restrict (Icc x₁ x₂)) := by
    have hconst : Integrable (fun _ : ℝ => C_const) (volume.restrict (Icc x₁ x₂)) :=
      integrable_const C_const
    have hA1 : Integrable (fun w => |A₁_mk w|) (volume.restrict (Icc x₁ x₂)) := by
      simpa [Real.norm_eq_abs] using (hA₁_int.congr_fun_ae hA₁_eq).norm
    exact (hconst.add (hA1.const_mul C_A₁)).const_mul A
  have hw_int : Integrable w_y volume := integrable_exp_quad_lin_abs hp_pos q_exp
  have hdom : Integrable (fun p : ℝ × ℝ => H_x p.1 * w_y p.2)
      ((volume.restrict (Icc x₁ x₂)).prod volume) := hH_int.mul_prod hw_int
  have hF_cont := continuous_on_rotatedRay hG hf
  have hdx_meas : Measurable (fun p : ℝ × ℝ =>
      greenDx T G hG.α (t, (p.1, p.2)) *
        F ((p.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
    ((stronglyMeasurable_greenDx hG).measurable.comp
      (measurable_const.prodMk measurable_id)).mul (hF_cont.measurable.comp measurable_snd)
  have hdxx_meas : Measurable (fun p : ℝ × ℝ =>
      greenDxx T G hG.α (t, (p.1, p.2)) *
        F ((p.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
    ((stronglyMeasurable_greenDxx hG).measurable.comp
      (measurable_const.prodMk measurable_id)).mul (hF_cont.measurable.comp measurable_snd)
  have hexp_bound : ∀ w ∈ Icc x₁ x₂, ∀ y : ℝ,
      Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
          (2 * hG.a t * |w| * Real.sin hG.α + hG.B₀ t w + hG.B₁ t w + 1) * |y|) *
        Real.exp (B * |y|) ≤ w_y y := by
    intro w hw y
    obtain ⟨ha_lo, ha_hi, _, hB₀_hi, hB₁_hi⟩ := hbox t ⟨le_rfl, le_rfl⟩ w hw
    have hw_X := hX_le w hw
    rw [← Real.exp_add]
    dsimp only [w_y, p_exp, q_exp]
    refine Real.exp_le_exp.mpr ?_
    have hq1 : a_min * Real.sin (2 * hG.α) * y ^ 2 ≤ hG.a t * Real.sin (2 * hG.α) * y ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha_lo hsin2α_pos.le) (sq_nonneg y)
    have hq2 : 2 * hG.a t * |w| * Real.sin hG.α ≤ 2 * a_max * X_max * Real.sin hG.α := by
      have ha_nn : 0 ≤ hG.a t := (hG.ha_pos t ht).le
      have ham_nn : 0 ≤ a_max := ha_nn.trans ha_hi
      have h1 : hG.a t * |w| ≤ a_max * X_max :=
        mul_le_mul ha_hi hw_X (abs_nonneg w) ham_nn
      exact mul_le_mul_of_nonneg_right (by linarith) hsinα_nn
    nlinarith [abs_nonneg y]
  refine ⟨hdom.mono' hdx_meas.aestronglyMeasurable ?_,
    hdom.mono' hdxx_meas.aestronglyMeasurable ?_⟩
  · have hS_meas : MeasurableSet {q : ℝ × ℝ |
        ‖greenDx T G hG.α (t, (q.2, q.1)) *
          F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤ H_x q.2 * w_y q.1} := by
      have hHm : Measurable H_x :=
        measurable_const.mul
          (measurable_const.add
            (measurable_const.mul (continuous_abs.measurable.comp hA₁_mk_meas.measurable)))
      have hwm : Measurable w_y := by dsimp only [w_y]; fun_prop
      exact measurableSet_le (hdx_meas.comp measurable_swap).norm
        ((hHm.comp measurable_snd).mul (hwm.comp measurable_fst))
    have hae_swapped : ∀ᵐ q : ℝ × ℝ ∂volume.prod (volume.restrict (Icc x₁ x₂)),
        ‖greenDx T G hG.α (t, (q.2, q.1)) *
          F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤ H_x q.2 * w_y q.1 := by
      rw [ae_prod_iff_ae_ae hS_meas]
      refine Filter.Eventually.of_forall fun y => ?_
      have hzS := ray_mem_doubleSector hG.hα₀ hG.hαπ y
      have hF_bd : ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤
          A * Real.exp (B * |y|) := by
        simpa [norm_ray_eq_abs] using hbound _ (hG.hS hzS)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hA₁_eq] with w hw hA1_mk
      obtain ⟨_, ha_hi, hA₀_hi, _, _⟩ := hbox t ⟨le_rfl, le_rfl⟩ w hw
      have hw_X := hX_le w hw
      have hbd := (norm_greenDx_and_Dxx_le hG ht w y).1
      have ha_nn : 0 ≤ hG.a t := (hG.ha_pos t ht).le
      have ham_nn : 0 ≤ a_max := ha_nn.trans ha_hi
      have hX_nn : 0 ≤ X_max := (abs_nonneg w).trans hw_X
      have hpref_le : 4 * hG.a t * (|w| + 1) * hG.A₀ t w + hG.A₁ t w ≤
          C_const + C_A₁ * |A₁_mk w| := by
        rw [← hA1_mk, abs_of_nonneg (hG.hA₁_nn t ht w)]
        dsimp only [C_const, C_A₁]
        have h1 : 4 * hG.a t * (|w| + 1) ≤ 4 * a_max * (X_max + 1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have h2 : 4 * hG.a t * (|w| + 1) * hG.A₀ t w ≤ 4 * a_max * (X_max + 1) * M_A₀ :=
          mul_le_mul h1 hA₀_hi (hG.hA₀_nn t ht w) (by positivity)
        have h3 : (0 : ℝ) ≤ (2 * a_max + 8 * a_max ^ 2 * (X_max + 1) ^ 2) * M_A₀ := by positivity
        have h4 : hG.A₁ t w ≤ (8 * a_max * (X_max + 1) + 1) * hG.A₁ t w :=
          le_mul_of_one_le_left (hG.hA₁_nn t ht w)
            (le_add_of_nonneg_left (by positivity))
        linarith
      rw [norm_mul]
      calc
        ‖greenDx T G hG.α (t, (w, y))‖ * ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖
          ≤ ((4 * hG.a t * (|w| + 1) * hG.A₀ t w + hG.A₁ t w) *
              Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
                (2 * hG.a t * |w| * Real.sin hG.α + hG.B₀ t w + hG.B₁ t w + 1) * |y|)) *
            (A * Real.exp (B * |y|)) :=
            mul_le_mul hbd hF_bd (norm_nonneg _)
              (by have := hG.hA₀_nn t ht w; have := hG.hA₁_nn t ht w; positivity)
        _ = A * (4 * hG.a t * (|w| + 1) * hG.A₀ t w + hG.A₁ t w) *
              (Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
                (2 * hG.a t * |w| * Real.sin hG.α + hG.B₀ t w + hG.B₁ t w + 1) * |y|) *
              Real.exp (B * |y|)) := by ring
        _ ≤ H_x w * w_y y := by
            dsimp only [H_x]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpref_le hA) (hexp_bound w hw y)
              (by positivity) (by positivity)
    exact (measurePreserving_swap (μ := volume.restrict (Icc x₁ x₂))
      (ν := volume)).quasiMeasurePreserving.ae hae_swapped
  · have hS_meas : MeasurableSet {q : ℝ × ℝ |
        ‖greenDxx T G hG.α (t, (q.2, q.1)) *
          F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤ H_x q.2 * w_y q.1} := by
      have hHm : Measurable H_x :=
        measurable_const.mul
          (measurable_const.add
            (measurable_const.mul (continuous_abs.measurable.comp hA₁_mk_meas.measurable)))
      have hwm : Measurable w_y := by dsimp only [w_y]; fun_prop
      exact measurableSet_le (hdxx_meas.comp measurable_swap).norm
        ((hHm.comp measurable_snd).mul (hwm.comp measurable_fst))
    have hae_swapped : ∀ᵐ q : ℝ × ℝ ∂volume.prod (volume.restrict (Icc x₁ x₂)),
        ‖greenDxx T G hG.α (t, (q.2, q.1)) *
          F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤ H_x q.2 * w_y q.1 := by
      rw [ae_prod_iff_ae_ae hS_meas]
      refine Filter.Eventually.of_forall fun y => ?_
      have hzS := ray_mem_doubleSector hG.hα₀ hG.hαπ y
      obtain ⟨g_Gxx, _, _, hg_Gxx_ae⟩ :=
        ((hG.hpde _ hzS).1.2.2 t ht).exists_density_ae_hasDerivAt isOpen_univ convex_univ
      rw [Measure.restrict_univ] at hg_Gxx_ae
      have hF_bd : ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤
          A * Real.exp (B * |y|) := by
        simpa [norm_ray_eq_abs] using hbound _ (hG.hS hzS)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hA₁_eq,
        ae_restrict_of_ae hg_Gxx_ae] with w hw hA1_mk hGxx_d
      obtain ⟨_, ha_hi, hA₀_hi, _, _⟩ := hbox t ⟨le_rfl, le_rfl⟩ w hw
      have hw_X := hX_le w hw
      rw [greenDxx_eq_of_hasDerivAt hG ht hGxx_d, norm_mul]
      have hbd := (norm_greenDx_and_Dxx_le hG ht w y).2 hGxx_d
      have ha_nn : 0 ≤ hG.a t := (hG.ha_pos t ht).le
      have ham_nn : 0 ≤ a_max := ha_nn.trans ha_hi
      have hX_nn : 0 ≤ X_max := (abs_nonneg w).trans hw_X
      have hpref_le :
          (2 * hG.a t + 8 * hG.a t ^ 2 * (|w| + 1) ^ 2) * hG.A₀ t w +
            (8 * hG.a t * (|w| + 1) + 1) * hG.A₁ t w ≤
          C_const + C_A₁ * |A₁_mk w| := by
        rw [← hA1_mk, abs_of_nonneg (hG.hA₁_nn t ht w)]
        dsimp only [C_const, C_A₁]
        have ha2 : hG.a t ^ 2 ≤ a_max ^ 2 := sq_le_sq' (by linarith) ha_hi
        have hw2 : (|w| + 1) ^ 2 ≤ (X_max + 1) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg w, hX_nn]) (by linarith)
        have h1 : 2 * hG.a t + 8 * hG.a t ^ 2 * (|w| + 1) ^ 2 ≤
            4 * a_max * (X_max + 1) + 2 * a_max + 8 * a_max ^ 2 * (X_max + 1) ^ 2 := by
          have := mul_le_mul ha2 hw2 (sq_nonneg _) (sq_nonneg _)
          have : 0 ≤ 4 * a_max * (X_max + 1) := by positivity
          linarith
        have h2 := mul_le_mul h1 hA₀_hi (hG.hA₀_nn t ht w) (by positivity)
        have h3 : (8 * hG.a t * (|w| + 1) + 1) * hG.A₁ t w ≤
            (8 * a_max * (X_max + 1) + 1) * hG.A₁ t w := by
          refine mul_le_mul_of_nonneg_right ?_ (hG.hA₁_nn t ht w)
          have := mul_le_mul ha_hi (show |w| + 1 ≤ X_max + 1 by linarith)
            (by positivity) ham_nn
          linarith
        linarith
      calc
        ‖g_Gxx w‖ * ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖
          ≤ (((2 * hG.a t + 8 * hG.a t ^ 2 * (|w| + 1) ^ 2) * hG.A₀ t w +
              (8 * hG.a t * (|w| + 1) + 1) * hG.A₁ t w) *
              Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
                (2 * hG.a t * |w| * Real.sin hG.α + hG.B₀ t w + hG.B₁ t w + 1) * |y|)) *
            (A * Real.exp (B * |y|)) :=
            mul_le_mul hbd hF_bd (norm_nonneg _)
              (by have := hG.hA₀_nn t ht w; have := hG.hA₁_nn t ht w; positivity)
        _ = A * ((2 * hG.a t + 8 * hG.a t ^ 2 * (|w| + 1) ^ 2) * hG.A₀ t w +
              (8 * hG.a t * (|w| + 1) + 1) * hG.A₁ t w) *
              (Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
                (2 * hG.a t * |w| * Real.sin hG.α + hG.B₀ t w + hG.B₁ t w + 1) * |y|) *
              Real.exp (B * |y|)) := by ring
        _ ≤ H_x w * w_y y := by
            dsimp only [H_x]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpref_le hA) (hexp_bound w hw y)
              (by positivity) (by positivity)
    exact (measurePreserving_swap (μ := volume.restrict (Icc x₁ x₂))
      (ν := volume)).quasiMeasurePreserving.ae hae_swapped

/-- Local integrability and FTC identity for `waveDensityT`. -/
lemma waveFunction_time_ac_and_density {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) (x : ℝ) :
    LocallyIntegrableOn (fun t => waveDensityT hG F t x) (timeInterval T) ∧
    (∀ t₁ ∈ timeInterval T, ∀ t₂ ∈ timeInterval T,
      waveFunction G (fun y : ℝ => F y) t₂ x - waveFunction G (fun y : ℝ => F y) t₁ x =
        ∫ τ in t₁..t₂, waveDensityT hG F τ x) := by
  have hloc : LocallyIntegrableOn (fun t => waveDensityT hG F t x) (timeInterval T) := by
    intro t₀ ht₀
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_timeInterval T) t₀ ht₀
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := by positivity
    have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ timeInterval T := by
      intro s hs
      apply hr_ball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [δ] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hprod_int := integrable_greenDt_slice hG hf hA hB hbound (by linarith) hsub x
    have hint : IntegrableOn (fun τ => waveDensityT hG F τ x) (Icc (t₀ - δ) (t₀ + δ)) volume := by
      have h1 := (hprod_int.integral_prod_left).const_mul (Complex.exp (Complex.I * (hG.α : ℂ)))
      refine IntegrableOn.congr_fun h1 (fun τ hτ => ?_) measurableSet_Icc
      simp [waveDensityT, hsub hτ]
    exact ⟨Icc (t₀ - δ) (t₀ + δ),
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), hint⟩
  have hftc_le : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → t₁ ∈ timeInterval T → t₂ ∈ timeInterval T →
      waveFunction G (fun y : ℝ => F y) t₂ x - waveFunction G (fun y : ℝ => F y) t₁ x =
        ∫ τ in t₁..t₂, waveDensityT hG F τ x := by
    intro t₁ t₂ ht₁₂ ht₁ ht₂
    have hsub : Icc t₁ t₂ ⊆ timeInterval T := by
      rw [← segment_eq_Icc ht₁₂]
      exact (convex_timeInterval T).segment_subset ht₁ ht₂
    have hprod_icc := integrable_greenDt_slice hG hf hA hB hbound ht₁₂ hsub x
    have hprod_uioc : Integrable
        (Function.uncurry fun τ y =>
          greenDt T G hG.α (τ, (x, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
        ((volume.restrict (uIoc t₁ t₂)).prod volume) := by
      rw [uIoc_of_le ht₁₂]
      exact hprod_icc.mono_measure
        (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)
    have hcongr_t : EqOn (fun τ => waveDensityT hG F τ x)
        (fun τ => Complex.exp (Complex.I * (hG.α : ℂ)) *
          ∫ y : ℝ, greenDt T G hG.α (τ, (x, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) (uIoc t₁ t₂) := by
      intro τ hτ
      rw [uIoc_of_le ht₁₂] at hτ
      simp [waveDensityT, hsub (Ioc_subset_Icc_self hτ)]
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr_t),
      intervalIntegral.integral_const_mul, intervalIntegral_integral_swap hprod_uioc]
    have hslice_eq : ∀ y : ℝ,
        (∫ τ in t₁..t₂,
          greenDt T G hG.α (τ, (x, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
        G t₂ x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) -
          G t₁ x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
      intro y
      have hzS := ray_mem_doubleSector hG.hα₀ hG.hαπ y
      obtain ⟨g_G, _, hftc_G, hg_G_ae⟩ :=
        ((hG.hpde _ hzS).1.1 x).exists_density_ae_hasDerivAt
          (isOpen_timeInterval T) (convex_timeInterval T)
      have hae_ioc : ∀ᵐ τ ∂volume, τ ∈ uIoc t₁ t₂ →
          greenDt T G hG.α (τ, (x, y)) = g_G τ := by
        have h1 : ∀ᵐ τ ∂volume.restrict (timeInterval T),
            greenDt T G hG.α (τ, (x, y)) = g_G τ := by
          filter_upwards [ae_restrict_mem (isOpen_timeInterval T).measurableSet, hg_G_ae]
            with τ hτ hd
          exact greenDt_eq_of_hasDerivAt hτ hd
        rw [ae_restrict_iff' (isOpen_timeInterval T).measurableSet] at h1
        filter_upwards [h1] with τ hτ hmem
        rw [uIoc_of_le ht₁₂] at hmem
        exact hτ (hsub (Ioc_subset_Icc_self hmem))
      have hmul_eq : (∫ τ in t₁..t₂,
          greenDt T G hG.α (τ, (x, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
          (∫ τ in t₁..t₂, g_G τ) * F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr_ae
          (hae_ioc.mono fun τ hτ hmem => by rw [hτ hmem])
      rw [hmul_eq, ← hftc_G t₁ ht₁ t₂ ht₂, sub_mul]
    simp_rw [hslice_eq]
    have hint₂ := (waveFunction_tendsto_rotatedIntegral hG hf hA hB hbound ht₂ x).2.1
    have hint₁ := (waveFunction_tendsto_rotatedIntegral hG hf hA hB hbound ht₁ x).2.1
    rw [integral_sub hint₂ hint₁, mul_sub,
      ← waveFunction_eq_rotatedIntegral hG hf hA hB hbound ht₂ x,
      ← waveFunction_eq_rotatedIntegral hG hf hA hB hbound ht₁ x]
  refine ⟨hloc, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  rcases le_total t₁ t₂ with hle | hge
  · exact hftc_le hle ht₁ ht₂
  · rw [intervalIntegral.integral_symm, ← hftc_le hge ht₂ ht₁]
    ring

/-- Local integrability, FTC identities, and spatial derivative identity for `waveDensityX` and
`waveDensityXX`. -/
lemma waveFunction_space_ac_and_densities {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {t : ℝ} (ht : t ∈ timeInterval T) :
    LocallyIntegrableOn (fun x => waveDensityX hG F t x) univ ∧
    LocallyIntegrableOn (fun x => waveDensityXX hG F t x) univ ∧
    (∀ x₁ x₂ : ℝ,
      waveFunction G (fun y : ℝ => F y) t x₂ - waveFunction G (fun y : ℝ => F y) t x₁ =
        ∫ w in x₁..x₂, waveDensityX hG F t w) ∧
    (∀ x₁ x₂ : ℝ,
      waveDensityX hG F t x₂ - waveDensityX hG F t x₁ =
        ∫ w in x₁..x₂, waveDensityXX hG F t w) ∧
    (∀ x : ℝ,
      HasDerivAt (fun w => waveFunction G (fun y : ℝ => F y) t w) (waveDensityX hG F t x) x ∧
      deriv (fun w => waveFunction G (fun y : ℝ => F y) t w) x = waveDensityX hG F t x) := by
  have hloc_x : LocallyIntegrableOn (fun x => waveDensityX hG F t x) univ := by
    intro x₀ _
    have hprod := (integrable_greenDx_and_Dxx_slice hG hf hA hB hbound ht
      (show x₀ - 1 ≤ x₀ + 1 by linarith)).1
    have hint : IntegrableOn (fun w => waveDensityX hG F t w) (Icc (x₀ - 1) (x₀ + 1)) volume := by
      have h1 := (hprod.integral_prod_left).const_mul (Complex.exp (Complex.I * (hG.α : ℂ)))
      refine IntegrableOn.congr_fun h1 (fun w _ => ?_) measurableSet_Icc
      simp [waveDensityX, ht]
    exact ⟨Icc (x₀ - 1) (x₀ + 1),
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), hint⟩
  have hloc_xx : LocallyIntegrableOn (fun x => waveDensityXX hG F t x) univ := by
    intro x₀ _
    have hprod := (integrable_greenDx_and_Dxx_slice hG hf hA hB hbound ht
      (show x₀ - 1 ≤ x₀ + 1 by linarith)).2
    have hint : IntegrableOn (fun w => waveDensityXX hG F t w) (Icc (x₀ - 1) (x₀ + 1)) volume := by
      have h1 := (hprod.integral_prod_left).const_mul (Complex.exp (Complex.I * (hG.α : ℂ)))
      refine IntegrableOn.congr_fun h1 (fun w _ => ?_) measurableSet_Icc
      simp [waveDensityXX, ht]
    exact ⟨Icc (x₀ - 1) (x₀ + 1),
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), hint⟩
  have hftc_x_le : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ →
      waveFunction G (fun y : ℝ => F y) t x₂ - waveFunction G (fun y : ℝ => F y) t x₁ =
        ∫ w in x₁..x₂, waveDensityX hG F t w := by
    intro x₁ x₂ hx₁₂
    have hprod_icc := (integrable_greenDx_and_Dxx_slice hG hf hA hB hbound ht hx₁₂).1
    have hprod_uioc : Integrable
        (Function.uncurry fun w y =>
          greenDx T G hG.α (t, (w, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
        ((volume.restrict (uIoc x₁ x₂)).prod volume) := by
      rw [uIoc_of_le hx₁₂]
      exact hprod_icc.mono_measure
        (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)
    have hcongr_w : EqOn (fun w => waveDensityX hG F t w)
        (fun w => Complex.exp (Complex.I * (hG.α : ℂ)) *
          ∫ y : ℝ, greenDx T G hG.α (t, (w, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) (uIoc x₁ x₂) := by
      intro w _; simp [waveDensityX, ht]
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr_w),
      intervalIntegral.integral_const_mul, intervalIntegral_integral_swap hprod_uioc]
    have hslice_eq : ∀ y : ℝ,
        (∫ w in x₁..x₂,
          greenDx T G hG.α (t, (w, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
        G t x₂ ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) -
          G t x₁ ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
      intro y
      have hzS := ray_mem_doubleSector hG.hα₀ hG.hαπ y
      have hac := (hG.hpde _ hzS).1
      have hderiv_all : ∀ w : ℝ,
          HasDerivAt (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
            (greenDx T G hG.α (t, (w, y))) w := by
        intro w
        obtain ⟨hd, heq⟩ := greenDx_eq_deriv hG ht w y
        rwa [heq]
      have hcont_dx : Continuous (fun w => greenDx T G hG.α (t, (w, y))) := by
        have heq : (fun w => greenDx T G hG.α (t, (w, y))) =
            deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
          funext fun w => (greenDx_eq_deriv hG ht w y).2
        rw [heq]
        exact continuousOn_univ.mp ((hac.2.2 t ht).continuousOn convex_univ)
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv_all w)
          (hcont_dx.intervalIntegrable x₁ x₂), sub_mul]
    simp_rw [hslice_eq]
    have hint₂ := (waveFunction_tendsto_rotatedIntegral hG hf hA hB hbound ht x₂).2.1
    have hint₁ := (waveFunction_tendsto_rotatedIntegral hG hf hA hB hbound ht x₁).2.1
    rw [integral_sub hint₂ hint₁, mul_sub,
      ← waveFunction_eq_rotatedIntegral hG hf hA hB hbound ht x₂,
      ← waveFunction_eq_rotatedIntegral hG hf hA hB hbound ht x₁]
  have hftc_xx_le : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ →
      waveDensityX hG F t x₂ - waveDensityX hG F t x₁ =
        ∫ w in x₁..x₂, waveDensityXX hG F t w := by
    intro x₁ x₂ hx₁₂
    have hprod_icc2 := (integrable_greenDx_and_Dxx_slice hG hf hA hB hbound ht hx₁₂).2
    have hprod_uioc : Integrable
        (Function.uncurry fun w y =>
          greenDxx T G hG.α (t, (w, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
        ((volume.restrict (uIoc x₁ x₂)).prod volume) := by
      rw [uIoc_of_le hx₁₂]
      exact hprod_icc2.mono_measure
        (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)
    have hcongr_w : EqOn (fun w => waveDensityXX hG F t w)
        (fun w => Complex.exp (Complex.I * (hG.α : ℂ)) *
          ∫ y : ℝ, greenDxx T G hG.α (t, (w, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) (uIoc x₁ x₂) := by
      intro w _; simp [waveDensityXX, ht]
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr_w),
      intervalIntegral.integral_const_mul, intervalIntegral_integral_swap hprod_uioc]
    have hslice_eq : ∀ y : ℝ,
        (∫ w in x₁..x₂,
          greenDxx T G hG.α (t, (w, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
        greenDx T G hG.α (t, (x₂, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) -
          greenDx T G hG.α (t, (x₁, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
      intro y
      have hzS := ray_mem_doubleSector hG.hα₀ hG.hαπ y
      obtain ⟨g_Gxx, _, hftc_Gxx, hg_Gxx_ae⟩ :=
        ((hG.hpde _ hzS).1.2.2 t ht).exists_density_ae_hasDerivAt isOpen_univ convex_univ
      rw [Measure.restrict_univ] at hg_Gxx_ae
      have hae_eq : ∀ᵐ w ∂volume, greenDxx T G hG.α (t, (w, y)) = g_Gxx w := by
        filter_upwards [hg_Gxx_ae] with w hd using greenDxx_eq_of_hasDerivAt hG ht hd
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_congr_ae (hae_eq.mono fun w hw _ => hw),
        ← hftc_Gxx x₁ (mem_univ _) x₂ (mem_univ _),
        ← (greenDx_eq_deriv hG ht x₂ y).2, ← (greenDx_eq_deriv hG ht x₁ y).2, sub_mul]
    simp_rw [hslice_eq]
    have hint_pt : ∀ x₀ : ℝ, Integrable (fun y : ℝ =>
        greenDx T G hG.α (t, (x₀, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) volume := by
      intro x₀
      have ht_sub : Icc t t ⊆ timeInterval T := by
        intro s hs; rw [Icc_self, mem_singleton_iff] at hs; exact hs ▸ ht
      obtain ⟨a_min, a_max, M_A₀, M_B₀, M_B₁, ha_min_pos, _, _, _, _, hbox⟩ :=
        compact_box_bounds hG le_rfl le_rfl ht_sub (x₁ := x₀) (x₂ := x₀)
      obtain ⟨ha_lo, ha_hi, hA₀_hi, hB₀_hi, hB₁_hi⟩ := hbox t ⟨le_rfl, le_rfl⟩ x₀ ⟨le_rfl, le_rfl⟩
      obtain ⟨hsin2α_pos, hsinα_nn⟩ := sin_two_alpha_pos_and_sin_nonneg hG
      let p_exp : ℝ := a_min * Real.sin (2 * hG.α)
      let q_exp : ℝ := 2 * a_max * |x₀| * Real.sin hG.α + M_B₀ + M_B₁ + B + 1
      let C₀ : ℝ := A * (4 * hG.a t * (|x₀| + 1) * hG.A₀ t x₀ + hG.A₁ t x₀)
      have hdom := (integrable_exp_quad_lin_abs (mul_pos ha_min_pos hsin2α_pos)
        q_exp).const_mul C₀
      have hF_cont := continuous_on_rotatedRay hG hf
      have hm : Measurable (fun y : ℝ =>
          greenDx T G hG.α (t, (x₀, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
        ((stronglyMeasurable_greenDx hG).measurable.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul hF_cont.measurable
      refine hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      have hbd := (norm_greenDx_and_Dxx_le hG ht x₀ y).1
      have hF_bd : ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤
          A * Real.exp (B * |y|) := by
        simpa [norm_ray_eq_abs] using hbound _ (hG.hS (ray_mem_doubleSector hG.hα₀ hG.hαπ y))
      calc
        ‖greenDx T G hG.α (t, (x₀, y))‖ *
            ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖
          ≤ ((4 * hG.a t * (|x₀| + 1) * hG.A₀ t x₀ + hG.A₁ t x₀) *
              Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
                (2 * hG.a t * |x₀| * Real.sin hG.α + hG.B₀ t x₀ + hG.B₁ t x₀ + 1) * |y|)) *
            (A * Real.exp (B * |y|)) :=
            mul_le_mul hbd hF_bd (norm_nonneg _)
              (by have := hG.ha_pos t ht; have := hG.hA₀_nn t ht x₀
                  have := hG.hA₁_nn t ht x₀; positivity)
        _ = C₀ * (Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
              (2 * hG.a t * |x₀| * Real.sin hG.α + hG.B₀ t x₀ + hG.B₁ t x₀ + 1) * |y|) *
            Real.exp (B * |y|)) := by dsimp only [C₀]; ring
        _ ≤ C₀ * Real.exp (-p_exp * y ^ 2 + q_exp * |y|) := by
            refine mul_le_mul_of_nonneg_left ?_
              (by
                dsimp only [C₀]
                have := hG.ha_pos t ht; have := hG.hA₀_nn t ht x₀; have := hG.hA₁_nn t ht x₀
                positivity)
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            dsimp only [p_exp, q_exp]
            have hq1 : a_min * Real.sin (2 * hG.α) * y ^ 2 ≤
                hG.a t * Real.sin (2 * hG.α) * y ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ha_lo hsin2α_pos.le) (sq_nonneg y)
            have hq2 : 2 * hG.a t * |x₀| * Real.sin hG.α ≤ 2 * a_max * |x₀| * Real.sin hG.α :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x₀)) hsinα_nn
            nlinarith [abs_nonneg y]
    rw [integral_sub (hint_pt x₂) (hint_pt x₁), mul_sub]
    simp [waveDensityX, ht]
  have hftc_x : ∀ x₁ x₂ : ℝ,
      waveFunction G (fun y : ℝ => F y) t x₂ - waveFunction G (fun y : ℝ => F y) t x₁ =
        ∫ w in x₁..x₂, waveDensityX hG F t w := by
    intro x₁ x₂
    rcases le_total x₁ x₂ with hle | hge
    · exact hftc_x_le hle
    · rw [intervalIntegral.integral_symm, ← hftc_x_le hge]; ring
  have hftc_xx : ∀ x₁ x₂ : ℝ,
      waveDensityX hG F t x₂ - waveDensityX hG F t x₁ =
        ∫ w in x₁..x₂, waveDensityXX hG F t w := by
    intro x₁ x₂
    rcases le_total x₁ x₂ with hle | hge
    · exact hftc_xx_le hle
    · rw [intervalIntegral.integral_symm, ← hftc_xx_le hge]; ring
  have hac_dx : IsAbsContOn (fun x => waveDensityX hG F t x) univ :=
    ⟨fun x => waveDensityXX hG F t x, hloc_xx, fun x₁ _ x₂ _ => hftc_xx x₁ x₂⟩
  have hcont_dx : Continuous (fun x => waveDensityX hG F t x) :=
    continuousOn_univ.mp (hac_dx.continuousOn convex_univ)
  refine ⟨hloc_x, hloc_xx, hftc_x, hftc_xx, fun x => ?_⟩
  have hfn : (fun w => waveFunction G (fun y : ℝ => F y) t w) =
      fun w => waveFunction G (fun y : ℝ => F y) t 0 +
        ∫ s in (0 : ℝ)..w, waveDensityX hG F t s := by
    ext w
    rw [← hftc_x 0 w]
    ring
  have hd : HasDerivAt (fun w => waveFunction G (fun y : ℝ => F y) t w)
      (waveDensityX hG F t x) x := by
    rw [hfn]
    exact (intervalIntegral.integral_hasDerivAt_right (hcont_dx.intervalIntegrable 0 x)
      hcont_dx.stronglyMeasurable.stronglyMeasurableAtFilter hcont_dx.continuousAt).const_add _
  exact ⟨hd, hd.deriv⟩


/-! ### Main Regularity and PDE Theorems (Theorem 3.4) -/

/-- **Step 2 of Theorem 3.4** (`satz_Greensfunction`, `main.tex:494, 535-565`):
Under `GreensFunctionAssumptions` and exponential norm growth `‖F z‖ ≤ A * exp (B * ‖z‖)` on
`hG.Ω`, the wave function $\Psi(t, x; F)$ belongs to
$\mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$. -/
theorem waveFunction_inAC12 {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) :
    InAC12 T (waveFunction G (fun y : ℝ => F y)) := by
  refine ⟨fun x => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨hloc, hftc⟩ := waveFunction_time_ac_and_density hG hf hA hB hbound x
    exact ⟨fun τ => waveDensityT hG F τ x, hloc, hftc⟩
  · obtain ⟨hloc_x, _, hftc_x, _, _⟩ := waveFunction_space_ac_and_densities hG hf hA hB hbound ht
    exact ⟨fun w => waveDensityX hG F t w, hloc_x, fun x₁ _ x₂ _ => hftc_x x₁ x₂⟩
  · obtain ⟨_, hloc_xx, _, hftc_xx, hderiv_x⟩ :=
      waveFunction_space_ac_and_densities hG hf hA hB hbound ht
    have heq : (fun w => deriv (fun u => waveFunction G (fun y : ℝ => F y) t u) w) =
        fun w => waveDensityX hG F t w :=
      funext fun w => (hderiv_x w).2
    rw [heq]
    exact ⟨fun w => waveDensityXX hG F t w, hloc_xx, fun x₁ _ x₂ _ => hftc_xx x₁ x₂⟩


end Papers.arxiv_2102_11795
