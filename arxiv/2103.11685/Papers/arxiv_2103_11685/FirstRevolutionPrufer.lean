module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import Papers.arxiv_2103_11685.Characteristics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Prüfer Phase Lifts and Exponential Characteristic Energy Decay

This module provides the global Sturm–Liouville Prüfer phase lift on $\mathbb{R}$, the exact $2\pi$
period increment of the constant-coefficient damped oscillator comparison system, the angular sign
preservation lemma for $\cos\varphi + (\nu/2)\sin\varphi \le 0$, the Chaplygin quadrant-energy step
estimates, and the global exponential decay of $(P_c, E_c)$ for every $\nu > 0$ for Olga S.
Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the relativistic model of cold
collisional plasma* (`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.exists_angle_unit`, `Papers.arxiv_2103_11685.prufer_lift_of_sl`,
  `Papers.arxiv_2103_11685.constant_prufer_period`,
  `Papers.arxiv_2103_11685.cos_add_nu_half_sin_nonpos_of_mem_Icc`: Prüfer phase coordinates and
  constant-frequency comparison period $2\pi / \omega$ used in Proposition 2.1.
* `Papers.arxiv_2103_11685.quadrant_energy_step_firstRev`: Chaplygin quadrant-energy estimates
  on $[a, b]$ in odd and even quadrants.
* `Papers.arxiv_2103_11685.charPE_exp_decay_of_pos`: uniform exponential decay of
  $P_c(\rho_0, \theta)^2 + E_c(\rho_0, \theta)^2$ for every $\nu > 0$ via the quadratic–relativistic
  Lyapunov function $2(\gamma(P) - 1) + E^2 + 2 c P E$.

## Source correspondence

* Section 3.1 (supporting analysis for `\label{utv2.1}` and `\label{utv2.3}`):
  - Prüfer angle comparison and quadrant-energy bounds ->
    `Papers.arxiv_2103_11685.prufer_lift_of_sl`,
    `Papers.arxiv_2103_11685.constant_prufer_period`,
    `Papers.arxiv_2103_11685.quadrant_energy_step_firstRev`
  - Exponential stabilization along characteristics ->
    `Papers.arxiv_2103_11685.charPE_exp_decay_of_pos`

## Formalization Notes

None (supporting analytic lemmas for Sections 3.1–3.3).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_11685

/-! ### Prüfer phase lifts and constant-frequency comparison -/

/-- Any unit vector $(x, y)$ on $S^1$ admits an angle $\varphi_0 \in [-\pi, \pi]$ with
$\sin\varphi_0 = x$ and $\cos\varphi_0 = y$. -/
theorem exists_angle_unit {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ φ₀ : ℝ, φ₀ ∈ Icc (-Real.pi) Real.pi ∧ Real.sin φ₀ = x ∧ Real.cos φ₀ = y := by
  have hyn : -1 ≤ y := by nlinarith [sq_nonneg x]
  have hyp : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hsin_eq : Real.sin (Real.arccos y) ^ 2 = x ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.arccos y), Real.cos_arccos hyn hyp]
  have hsin_nn : 0 ≤ Real.sin (Real.arccos y) := by
    rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  rcases le_or_gt 0 x with hx | hx
  · refine ⟨Real.arccos y, ⟨by linarith [Real.arccos_nonneg y, Real.pi_pos], Real.arccos_le_pi y⟩,
      ?_, Real.cos_arccos hyn hyp⟩
    have hfac : (Real.sin (Real.arccos y) - x) * (Real.sin (Real.arccos y) + x) = 0 := by
      linarith
    rcases eq_or_lt_of_le hx with rfl | hxp
    · have : Real.sin (Real.arccos y) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.1 this
    · have hpos : 0 < Real.sin (Real.arccos y) + x := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hpos.ne')
  · refine ⟨-Real.arccos y, ⟨neg_le_neg (Real.arccos_le_pi y),
      by linarith [Real.arccos_nonneg y, Real.pi_pos]⟩, ?_,
      by rw [Real.cos_neg]; exact Real.cos_arccos hyn hyp⟩
    rw [Real.sin_neg]
    have hfac : (Real.sin (Real.arccos y) + x) * (Real.sin (Real.arccos y) - x) = 0 := by
      linarith
    have hpos : 0 < Real.sin (Real.arccos y) - x := by linarith
    have hsum : Real.sin (Real.arccos y) + x = 0 := (mul_eq_zero.1 hfac).resolve_right hpos.ne'
    linarith

/-- Global Prüfer polar lift of a nontrivial Sturm–Liouville solution $(y_1, y_2)$ on
$\mathbb{R}$ with $p \equiv 1$. -/
theorem prufer_lift_of_sl {q y₁ y₂ : ℝ → ℝ} (hq : Continuous q)
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ (1 : ℝ)) q y₁ y₂ univ)
    (h0 : y₁ 0 ^ 2 + y₂ 0 ^ 2 ≠ 0) (φ₀ : ℝ)
    (hsin0 : Real.sin φ₀ = y₁ 0 / √(y₁ 0 ^ 2 + y₂ 0 ^ 2))
    (hcos0 : Real.cos φ₀ = y₂ 0 / √(y₁ 0 ^ 2 + y₂ 0 ^ 2)) :
    let r : ℝ → ℝ := fun t ↦ √(y₁ t ^ 2 + y₂ t ^ 2)
    let Φ : ℝ → ℝ := fun t ↦ φ₀ + ∫ s in (0 : ℝ)..t, (y₂ s ^ 2 + q s * y₁ s ^ 2) / r s ^ 2
    ODE.IsPruferSolOn (fun _ ↦ (1 : ℝ)) q r Φ univ ∧
      Φ 0 = φ₀ ∧
      (∀ t, y₁ t = r t * Real.sin (Φ t) ∧ y₂ t = r t * Real.cos (Φ t)) := by
  intro r Φ
  have hy_ne : ∀ t, y₁ t ≠ 0 ∨ y₂ t ≠ 0 := by
    intro t
    by_contra hboth
    push Not at hboth
    have huniq := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
      hq.continuousOn (hy.mono (subset_univ _)) (a := min 0 t) (b := max 0 t)
      ⟨min_le_right _ _, le_max_right 0 t⟩ hboth.1 hboth.2
    have h0mem : (0 : ℝ) ∈ Icc (min 0 t) (max 0 t) := ⟨min_le_left _ _, le_max_left _ _⟩
    exact h0 (by simp [(huniq 0 h0mem).1, (huniq 0 h0mem).2])
  have hr_pos : ∀ t, 0 < r t := fun t ↦ by
    rcases hy_ne t with h1 | h2
    · exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _))
    · exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2))
  have hr_sq : ∀ t, r t ^ 2 = y₁ t ^ 2 + y₂ t ^ 2 := fun t ↦ Real.sq_sqrt (by positivity)
  have hy1_der : ∀ t, HasDerivAt y₁ (y₂ t) t := fun t ↦ by
    simpa [div_one] using (hy.hasDerivWithinAt_left (mem_univ t)).hasDerivAt univ_mem
  have hy2_der : ∀ t, HasDerivAt y₂ (-(q t * y₁ t)) t := fun t ↦
    (hy.hasDerivWithinAt_right (mem_univ t)).hasDerivAt univ_mem
  have hr_der : ∀ t, HasDerivAt r (y₁ t * y₂ t * (1 - q t) / r t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s ↦ y₁ s ^ 2 + y₂ s ^ 2)
        (2 * y₁ t * y₂ t + 2 * y₂ t * (-(q t * y₁ t))) t :=
      show HasDerivAt (fun s ↦ y₁ s ^ 2 + y₂ s ^ 2)
          (2 * y₁ t * y₂ t + 2 * y₂ t * (-(q t * y₁ t))) t from
        (((hy1_der t).pow 2).add ((hy2_der t).pow 2)).congr_deriv (by ring)
    have hrt_pos : 0 < y₁ t ^ 2 + y₂ t ^ 2 := by nlinarith [hr_pos t, hr_sq t]
    refine (hsq.sqrt hrt_pos.ne').congr_deriv ?_
    have hrt : r t = √(y₁ t ^ 2 + y₂ t ^ 2) := rfl
    rw [← hrt]
    field_simp [(hr_pos t).ne']
    ring
  let u₁ : ℝ → ℝ := fun t ↦ y₁ t / r t
  let u₂ : ℝ → ℝ := fun t ↦ y₂ t / r t
  let ω : ℝ → ℝ := fun t ↦ (y₂ t ^ 2 + q t * y₁ t ^ 2) / r t ^ 2
  have hy1_cont : Continuous y₁ := continuous_iff_continuousAt.2 fun t ↦ (hy1_der t).continuousAt
  have hy2_cont : Continuous y₂ := continuous_iff_continuousAt.2 fun t ↦ (hy2_der t).continuousAt
  have hω_cont : Continuous ω :=
    ((hy2_cont.pow 2).add (hq.mul (hy1_cont.pow 2))).div
      (continuous_iff_continuousAt.2 fun t ↦ ((hr_der t).pow 2).continuousAt)
      fun t ↦ (pow_pos (hr_pos t) 2).ne'
  have hΦ_der : ∀ t, HasDerivAt Φ (ω t) t := fun t ↦ by
    have hi := intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable 0 t)
      (hω_cont.stronglyMeasurableAtFilter _ _) (hω_cont.continuousAt (x := t))
    exact hi.const_add φ₀
  have hu1_der : ∀ t, HasDerivAt u₁ (ω t * u₂ t) t := fun t ↦ by
    refine ((hy1_der t).div (hr_der t) (hr_pos t).ne').congr_deriv ?_
    dsimp [ω, u₂]
    have hrs := hr_sq t
    have hrp := (hr_pos t).ne'
    field_simp [hrp]
    rw [hrs]; ring
  have hu2_der : ∀ t, HasDerivAt u₂ (-(ω t * u₁ t)) t := fun t ↦ by
    refine ((hy2_der t).div (hr_der t) (hr_pos t).ne').congr_deriv ?_
    dsimp [ω, u₁]
    have hrs := hr_sq t
    have hrp := (hr_pos t).ne'
    field_simp [hrp]
    rw [hrs]; ring
  let E : ℝ → ℝ := fun t ↦ (u₁ t - Real.sin (Φ t)) ^ 2 + (u₂ t - Real.cos (Φ t)) ^ 2
  have hE_der : ∀ t, HasDerivAt E 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ u₁ s - Real.sin (Φ s))
        (ω t * u₂ t - Real.cos (Φ t) * ω t) t :=
      (hu1_der t).sub ((Real.hasDerivAt_sin (Φ t)).comp t (hΦ_der t))
    have h2 : HasDerivAt (fun s ↦ u₂ s - Real.cos (Φ s))
        (-(ω t * u₁ t) - (-Real.sin (Φ t) * ω t)) t :=
      (hu2_der t).sub ((Real.hasDerivAt_cos (Φ t)).comp t (hΦ_der t))
    exact ((h1.pow 2).add (h2.pow 2)).congr_deriv (by ring)
  have hE_zero : ∀ t, E t = 0 := fun t ↦ by
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hE_der s).differentiableAt)
      (fun s ↦ (hE_der s).deriv) t 0
    have hE0 : E 0 = 0 := by
      dsimp [E, u₁, u₂, Φ, r]
      simp [hsin0, hcos0]
    linarith
  have hrep : ∀ t, y₁ t = r t * Real.sin (Φ t) ∧ y₂ t = r t * Real.cos (Φ t) := fun t ↦ by
    have ht := hE_zero t
    have h1 : u₁ t = Real.sin (Φ t) :=
      sub_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (u₂ t - Real.cos (Φ t))]))
    have h2 : u₂ t = Real.cos (Φ t) :=
      sub_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (u₁ t - Real.sin (Φ t))]))
    exact ⟨by rw [← h1]; dsimp [u₁]; exact (mul_div_cancel₀ _ (hr_pos t).ne').symm,
      by rw [← h2]; dsimp [u₂]; exact (mul_div_cancel₀ _ (hr_pos t).ne').symm⟩
  have hprufer : ODE.IsPruferSolOn (fun _ ↦ (1 : ℝ)) q r Φ univ := by
    rw [ODE.isPruferSolOn_iff]
    intro t _
    obtain ⟨h1, h2⟩ := hrep t
    refine ⟨zero_lt_one, hr_pos t, ?_, ?_⟩
    · refine (hΦ_der t).hasDerivWithinAt.congr_deriv ?_
      dsimp [ω]
      rw [h1, h2]
      have hrp := (hr_pos t).ne'
      rw [mul_pow, mul_pow]
      field_simp [hrp]
    · refine (hr_der t).hasDerivWithinAt.congr_deriv ?_
      rw [h1, h2]
      have hrp := (hr_pos t).ne'
      field_simp [hrp]
  exact ⟨hprufer, by simp [Φ], hrep⟩

/-- Constant-frequency harmonic oscillator Prüfer phase increases by exactly $2\pi$ over one
period $2\pi / \omega$, so $\Phi_+(t) < \varphi_0 + 2\pi$ for $t \in [0, 2\pi / \omega)$. -/
theorem constant_prufer_period {ω x₀ y₀ : ℝ} (hω : 0 < ω) (hxy : x₀ ^ 2 + y₀ ^ 2 ≠ 0)
    (φ₀ : ℝ) (hsin0 : Real.sin φ₀ = x₀ / √(x₀ ^ 2 + y₀ ^ 2))
    (hcos0 : Real.cos φ₀ = y₀ / √(x₀ ^ 2 + y₀ ^ 2)) :
    let v₁ : ℝ → ℝ := fun t ↦ x₀ * Real.cos (ω * t) + (y₀ / ω) * Real.sin (ω * t)
    let v₂ : ℝ → ℝ := fun t ↦ -ω * x₀ * Real.sin (ω * t) + y₀ * Real.cos (ω * t)
    let rPlus : ℝ → ℝ := fun t ↦ √(v₁ t ^ 2 + v₂ t ^ 2)
    let PhiPlus : ℝ → ℝ := fun t ↦
      φ₀ + ∫ s in (0 : ℝ)..t, (v₂ s ^ 2 + ω ^ 2 * v₁ s ^ 2) / rPlus s ^ 2
    ODE.IsPruferSolOn (fun _ ↦ (1 : ℝ)) (fun _ ↦ ω ^ 2) rPlus PhiPlus univ ∧
      PhiPlus 0 = φ₀ ∧
      ∀ t ∈ Ico 0 (2 * Real.pi / ω), PhiPlus t < φ₀ + 2 * Real.pi := by
  intro v₁ v₂ rPlus PhiPlus
  have hv_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ (1 : ℝ)) (fun _ ↦ ω ^ 2) v₁ v₂ univ := by
    rw [ODE.isSturmLiouvilleSolOn_iff]
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have h1 := ((Real.hasDerivAt_cos _).comp t hlin).const_mul x₀
    have h2 := ((Real.hasDerivAt_sin _).comp t hlin).const_mul (y₀ / ω)
    have h3 := ((Real.hasDerivAt_sin _).comp t hlin).const_mul (-ω * x₀)
    have h4 := ((Real.hasDerivAt_cos _).comp t hlin).const_mul y₀
    refine ⟨zero_lt_one, ?_, ?_⟩
    · rw [div_one]
      exact (h1.add h2).hasDerivWithinAt.congr_deriv (by dsimp [v₂]; field_simp [hω.ne'])
    · exact (h3.add h4).hasDerivWithinAt.congr_deriv (by dsimp [v₁]; field_simp [hω.ne']; ring)
  have hv0 : v₁ 0 ^ 2 + v₂ 0 ^ 2 ≠ 0 := by simpa [v₁, v₂] using hxy
  have hsin' : Real.sin φ₀ = v₁ 0 / √(v₁ 0 ^ 2 + v₂ 0 ^ 2) := by simpa [v₁, v₂] using hsin0
  have hcos' : Real.cos φ₀ = v₂ 0 / √(v₁ 0 ^ 2 + v₂ 0 ^ 2) := by simpa [v₁, v₂] using hcos0
  obtain ⟨hpruf, hPhi0, hrep⟩ := prufer_lift_of_sl continuous_const hv_sl hv0 φ₀ hsin' hcos'
  let T : ℝ := 2 * Real.pi / ω
  have hT_pos : 0 < T := div_pos (by positivity) hω
  have hv_per : ∀ t, v₁ (t + T) = v₁ t ∧ v₂ (t + T) = v₂ t := fun t ↦ by
    have hωT : ω * (t + T) = ω * t + 2 * Real.pi := by dsimp [T]; field_simp [hω.ne']
    simp [v₁, v₂, hωT, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hPhi_der_pos : ∀ t, 0 < deriv PhiPlus t := fun t ↦ by
    have hd := (hpruf.hasDerivWithinAt_phase (mem_univ t)).hasDerivAt univ_mem
    rw [hd.deriv]
    have h1 : 0 ≤ Real.cos (PhiPlus t) ^ 2 := sq_nonneg _
    rcases eq_or_lt_of_le (sq_nonneg (Real.sin (PhiPlus t))) with hs | hs
    · have hc : Real.cos (PhiPlus t) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq (PhiPlus t)]
      rw [div_one, hc]; positivity
    · exact add_pos_of_nonneg_of_pos (div_nonneg h1 zero_le_one)
        (mul_pos (sq_pos_of_pos hω) hs)
  have hPhi_strict : StrictMono PhiPlus := strictMono_of_deriv_pos hPhi_der_pos
  have hPhi_per_const : ∀ t, PhiPlus (t + T) - PhiPlus t = PhiPlus T - PhiPlus 0 := fun t ↦ by
    let g : ℝ → ℝ := fun s ↦ PhiPlus (s + T) - PhiPlus s
    have hgd : ∀ s, HasDerivAt g 0 s := fun s ↦ by
      have h1 := ((hpruf.hasDerivWithinAt_phase (mem_univ (s + T))).hasDerivAt univ_mem).comp s
        ((hasDerivAt_id s).add_const T)
      have h2 := (hpruf.hasDerivWithinAt_phase (mem_univ s)).hasDerivAt univ_mem
      refine (h1.sub h2).congr_deriv ?_
      have hcs : Real.cos (PhiPlus (s + T)) ^ 2 = Real.cos (PhiPlus s) ^ 2 := by
        have hv12 := hv_per s
        have hr1 : rPlus (s + T) = rPlus s := by
          change √(v₁ (s + T) ^ 2 + v₂ (s + T) ^ 2) = √(v₁ s ^ 2 + v₂ s ^ 2)
          rw [hv12.1, hv12.2]
        have hrpos := (hpruf.pos_radius (mem_univ s)).ne'
        have hc := (hrep (s + T)).2
        change v₂ (s + T) = rPlus (s + T) * Real.cos (PhiPlus (s + T)) at hc
        have hc0 := (hrep s).2
        change v₂ s = rPlus s * Real.cos (PhiPlus s) at hc0
        rw [hv12.2, hr1, hc0] at hc
        rw [mul_left_cancel₀ hrpos hc]
      have hss : Real.sin (PhiPlus (s + T)) ^ 2 = Real.sin (PhiPlus s) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (PhiPlus (s + T)), Real.sin_sq_add_cos_sq (PhiPlus s), hcs]
      rw [div_one, div_one, hcs, hss]; ring
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hgd s).differentiableAt)
      (fun s ↦ (hgd s).deriv) t 0
    simpa [g] using hconst
  have hz_exists : ∃ z₁ ∈ Ico 0 (Real.pi / ω), v₁ z₁ = 0 := by
    have hpi : 0 < Real.pi / ω := div_pos Real.pi_pos hω
    by_cases h0z : v₁ 0 = 0
    · exact ⟨0, left_mem_Ico.2 hpi, h0z⟩
    · have hpi_eq : v₁ (Real.pi / ω) = -v₁ 0 := by
        have hωpi : ω * (Real.pi / ω) = Real.pi := mul_div_cancel₀ _ hω.ne'
        simp [v₁, hωpi]
      have hiv : 0 ∈ Set.uIcc (v₁ 0) (v₁ (Real.pi / ω)) := by
        rw [hpi_eq]; rcases lt_or_gt_of_ne h0z with h | h <;>
          [exact Set.mem_uIcc.2 (Or.inl ⟨h.le, by linarith⟩);
           exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, h.le⟩)]
      obtain ⟨z₁, hz₁, hzv⟩ := intermediate_value_uIcc
        (hv_sl.continuousOn_left.mono (subset_univ _)) hiv
      rw [Set.uIcc_of_le hpi.le] at hz₁
      rcases eq_or_lt_of_le hz₁.2 with rfl | hlt
      · exact False.elim (h0z (by linarith [hpi_eq]))
      · exact ⟨z₁, ⟨hz₁.1, hlt⟩, hzv⟩
  obtain ⟨z₁, _, hvz₁⟩ := hz_exists
  have hsinz₁ : Real.sin (PhiPlus z₁) = 0 := by
    have h1 := (hrep z₁).1
    change v₁ z₁ = rPlus z₁ * Real.sin (PhiPlus z₁) at h1
    rw [hvz₁] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (hpruf.ne_zero_radius (mem_univ z₁))
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsinz₁
  have hPhi_z1 : PhiPlus z₁ = k * Real.pi := hk.symm
  have hz_half : ∀ t, v₁ (t + Real.pi / ω) = -v₁ t := fun t ↦ by
    have hωp : ω * (t + Real.pi / ω) = ω * t + Real.pi := by field_simp [hω.ne']
    simp [v₁, hωp, Real.cos_add_pi, Real.sin_add_pi]; ring
  let z₂ := z₁ + Real.pi / ω
  let z₃ := z₁ + T
  have hz₂_zero : v₁ z₂ = 0 := by rw [show z₂ = z₁ + Real.pi / ω from rfl, hz_half, hvz₁, neg_zero]
  have hz₃_zero : v₁ z₃ = 0 := by rw [show z₃ = z₁ + T from rfl, (hv_per z₁).1, hvz₁]
  have hv_ne_between : ∀ t ∈ Ioo z₁ z₂, v₁ t ≠ 0 := fun t ht hvt ↦ by
    have hlin : v₁ t = v₁ z₁ * Real.cos (ω * (t - z₁)) +
        (v₂ z₁ / ω) * Real.sin (ω * (t - z₁)) := by
      have harg : ω * t = ω * z₁ + ω * (t - z₁) := by ring
      have hc := Real.cos_add (ω * z₁) (ω * (t - z₁))
      have hs := Real.sin_add (ω * z₁) (ω * (t - z₁))
      dsimp [v₁] at hvt ⊢; dsimp [v₂]
      rw [harg, hc, hs]
      field_simp [hω.ne']
      ring
    rw [hvz₁, zero_mul, zero_add] at hlin
    have hv2_ne : v₂ z₁ ≠ 0 := fun hz ↦ by
      have := (hrep z₁).2; rw [hz] at this
      have hc0 := (mul_eq_zero.1 this.symm).resolve_left (hpruf.ne_zero_radius (mem_univ z₁))
      nlinarith [Real.sin_sq_add_cos_sq (PhiPlus z₁), hsinz₁]
    have hsin_nz : Real.sin (ω * (t - z₁)) ≠ 0 := by
      have harg : 0 < ω * (t - z₁) ∧ ω * (t - z₁) < Real.pi :=
        ⟨mul_pos hω (sub_pos.2 ht.1),
          by have : t - z₁ < Real.pi / ω := by dsimp [z₂] at ht; linarith [ht.2]
             exact (lt_div_iff₀' hω).1 this⟩
      exact (Real.sin_pos_of_pos_of_lt_pi harg.1 harg.2).ne'
    exact absurd hvt (by rw [hlin]; exact mul_ne_zero (div_ne_zero hv2_ne hω.ne') hsin_nz)
  have hPhi_z2 : PhiPlus z₂ = (k + 1) * Real.pi := by
    have hsinz₂ : Real.sin (PhiPlus z₂) = 0 := by
      have h1 := (hrep z₂).1
      change v₁ z₂ = rPlus z₂ * Real.sin (PhiPlus z₂) at h1
      rw [hz₂_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (hpruf.ne_zero_radius (mem_univ z₂))
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsinz₂
    have hlt : k < m := by
      have h1 : PhiPlus z₁ < PhiPlus z₂ :=
        hPhi_strict (by dsimp [z₂]; linarith [div_pos Real.pi_pos hω])
      rw [hPhi_z1, ← hm] at h1
      have := lt_of_mul_lt_mul_right h1 Real.pi_pos.le
      exact_mod_cast this
    have hno_jump : m ≤ k + 1 := by
      by_contra hgt; push Not at hgt
      have hm_ge : ((k + 1 : ℤ) : ℝ) * Real.pi < PhiPlus z₂ := by
        rw [← hm]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : k + 1 < m)) Real.pi_pos
      have hk1_gt : PhiPlus z₁ < ((k + 1 : ℤ) : ℝ) * Real.pi := by
        rw [hPhi_z1]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : k < k + 1)) Real.pi_pos
      have hiv : ((k + 1 : ℤ) : ℝ) * Real.pi ∈ Set.Icc (PhiPlus z₁) (PhiPlus z₂) :=
        ⟨hk1_gt.le, hm_ge.le⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc
        (by dsimp [z₂]; linarith [div_pos Real.pi_pos hω])
        (hpruf.continuousOn_phase.mono (subset_univ _)) hiv
      have hti : t ∈ Ioo z₁ z₂ :=
        ⟨lt_of_le_of_ne ht.1 fun h ↦ by linarith [h ▸ hft, hk1_gt],
         lt_of_le_of_ne ht.2 fun h ↦ by linarith [h ▸ hft, hm_ge]⟩
      have hv0t : v₁ t = 0 := by
        have hv1 := (hrep t).1
        change v₁ t = rPlus t * Real.sin (PhiPlus t) at hv1
        change PhiPlus t = ((k + 1 : ℤ) : ℝ) * Real.pi at hft
        rw [hv1, hft, Real.sin_int_mul_pi, mul_zero]
      exact hv_ne_between t hti hv0t
    have : m = k + 1 := by omega
    rw [← hm, this]; push_cast; ring
  have hPhi_z3 : PhiPlus z₃ = (k + 2) * Real.pi := by
    have hsinz₃ : Real.sin (PhiPlus z₃) = 0 := by
      have h1 := (hrep z₃).1
      change v₁ z₃ = rPlus z₃ * Real.sin (PhiPlus z₃) at h1
      rw [hz₃_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (hpruf.ne_zero_radius (mem_univ z₃))
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsinz₃
    have hz2_lt_z3 : z₂ < z₃ := by
      dsimp [z₂, z₃, T]
      have : Real.pi / ω < 2 * (Real.pi / ω) := by linarith [div_pos Real.pi_pos hω]
      linarith [show 2 * Real.pi / ω = 2 * (Real.pi / ω) by ring]
    have hlt : k + 1 < m := by
      have h1 : PhiPlus z₂ < PhiPlus z₃ := hPhi_strict hz2_lt_z3
      rw [hPhi_z2, ← hm] at h1
      have : (k + 1 : ℝ) < m := lt_of_mul_lt_mul_right h1 Real.pi_pos.le
      exact_mod_cast this
    have hv_ne_23 : ∀ t ∈ Ioo z₂ z₃, v₁ t ≠ 0 := fun t ht hvt ↦ by
      have hsub_mem : t - Real.pi / ω ∈ Ioo z₁ z₂ := by
        have ht1 : z₁ + Real.pi / ω < t := ht.1
        have ht2 : t < z₁ + 2 * Real.pi / ω := ht.2
        have h2 : 2 * Real.pi / ω - Real.pi / ω = Real.pi / ω := by ring
        exact ⟨by linarith, by dsimp [z₂]; linarith⟩
      have h := hz_half (t - Real.pi / ω)
      rw [sub_add_cancel] at h
      have hz0 : v₁ (t - Real.pi / ω) = 0 := by linarith
      exact hv_ne_between (t - Real.pi / ω) hsub_mem hz0
    have hno_jump : m ≤ k + 2 := by
      by_contra hgt; push Not at hgt
      have hm_ge : ((k + 2 : ℤ) : ℝ) * Real.pi < PhiPlus z₃ := by
        rw [← hm]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : k + 2 < m)) Real.pi_pos
      have hk2_gt : PhiPlus z₂ < ((k + 2 : ℤ) : ℝ) * Real.pi := by
        rw [hPhi_z2]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : k + 1 < k + 2)) Real.pi_pos
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hz2_lt_z3.le
        (hpruf.continuousOn_phase.mono (subset_univ _)) ⟨hk2_gt.le, hm_ge.le⟩
      have hti : t ∈ Ioo z₂ z₃ :=
        ⟨lt_of_le_of_ne ht.1 fun h ↦ by linarith [h ▸ hft, hk2_gt],
         lt_of_le_of_ne ht.2 fun h ↦ by linarith [h ▸ hft, hm_ge]⟩
      have hv0t : v₁ t = 0 := by
        have hv1 := (hrep t).1
        change v₁ t = rPlus t * Real.sin (PhiPlus t) at hv1
        change PhiPlus t = ((k + 2 : ℤ) : ℝ) * Real.pi at hft
        rw [hv1, hft, Real.sin_int_mul_pi, mul_zero]
      exact hv_ne_23 t hti hv0t
    have : m = k + 2 := by omega
    rw [← hm, this]; push_cast; ring
  have hPhi_diff_T : PhiPlus T - PhiPlus 0 = 2 * Real.pi := by
    have h := (hPhi_per_const z₁).symm
    change PhiPlus T - PhiPlus 0 = PhiPlus z₃ - PhiPlus z₁ at h
    rw [hPhi_z3, hPhi_z1] at h
    linarith
  refine ⟨hpruf, hPhi0, fun t ht ↦ ?_⟩
  have hlt := hPhi_strict ht.2
  linarith [hPhi_diff_T, hPhi0]

/-- Sign preservation of $\cos\varphi + (\nu/2)\sin\varphi \le 0$ on $[\pi, \varphi_0 + 2\pi]$
when $\varphi_0 \in [-\pi, 0)$ satisfies the initial condition. -/
theorem cos_add_nu_half_sin_nonpos_of_mem_Icc {ν φ₀ φ : ℝ} (hν0 : 0 ≤ ν)
    (hφ0 : φ₀ ∈ Ico (-Real.pi) 0)
    (hinit : Real.cos φ₀ + (ν / 2) * Real.sin φ₀ ≤ 0)
    (hφ : φ ∈ Icc Real.pi (φ₀ + 2 * Real.pi)) :
    Real.cos φ + (ν / 2) * Real.sin φ ≤ 0 := by
  let ψ : ℝ → ℝ := fun x ↦ Real.cos x + (ν / 2) * Real.sin x
  rcases le_or_gt φ (3 * Real.pi / 2) with hlo | hhi
  · have hc : Real.cos φ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos, hφ.1]) (by linarith)
    have hs : Real.sin φ ≤ 0 := by
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (x := φ - Real.pi)
        (by linarith [hφ.1]) (by linarith [Real.pi_pos])
      rwa [Real.sin_sub_pi, neg_nonneg] at hsn
    nlinarith
  · have hmono : MonotoneOn ψ (Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        ((Real.continuous_cos.add (continuous_const.mul Real.continuous_sin)).continuousOn)
        ((Real.differentiable_cos.add
          (differentiable_const _ |>.mul Real.differentiable_sin)).differentiableOn)
        fun x hx ↦ ?_
      have hx_icc := interior_subset hx
      have hdx : HasDerivAt ψ (-Real.sin x + (ν / 2) * Real.cos x) x :=
        (Real.hasDerivAt_cos x).add ((Real.hasDerivAt_sin x).const_mul (ν / 2))
      rw [hdx.deriv]
      have hs : Real.sin x ≤ 0 := by
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (x := x - Real.pi)
          (by linarith [hx_icc.1, Real.pi_pos]) (by linarith [hx_icc.2])
        rwa [Real.sin_sub_pi, neg_nonneg] at hsn
      have hc : 0 ≤ Real.cos x := by
        rw [← Real.cos_two_pi_sub x]
        exact Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hx_icc.2, Real.pi_pos], by linarith [hx_icc.1, Real.pi_pos]⟩
      nlinarith
    have hφ_le : φ ≤ φ₀ + 2 * Real.pi := hφ.2
    have htop : φ₀ + 2 * Real.pi ∈ Icc (3 * Real.pi / 2) (2 * Real.pi) :=
      ⟨by linarith [hhi, hφ.2], by linarith [hφ0.2]⟩
    have hbot : φ ∈ Icc (3 * Real.pi / 2) (2 * Real.pi) :=
      ⟨hhi.le, hφ_le.trans (by linarith [hφ0.2])⟩
    have hle := hmono hbot htop hφ_le
    have hper : ψ (φ₀ + 2 * Real.pi) = ψ φ₀ := by
      dsimp [ψ]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    dsimp [ψ] at hle hper
    linarith

/-- Chaplygin quadrant-energy step bounds on $[a, b]$ in odd quadrants ($\widetilde{P}\widetilde{E}
\le 0$) and even quadrants ($\widetilde{P}\widetilde{E} \ge 0$). -/
theorem quadrant_energy_step_firstRev {ν Km : ℝ} (hν : 0 ≤ ν) (hKm_pos : 0 < Km)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ a b : ℝ}
    (hab : a ≤ b) (hKm_le : ∀ θ ∈ Icc a b, Km ≤ relCurvature (charP ν P₀ E₀ ρ₀ θ)) :
    ((∀ θ ∈ Icc a b, charPTilde ν P₀ E₀ ρ₀ θ * charETilde ν P₀ E₀ ρ₀ θ ≤ 0) →
      Km * charPTilde ν P₀ E₀ ρ₀ b ^ 2 + charETilde ν P₀ E₀ ρ₀ b ^ 2 ≤
        Km * charPTilde ν P₀ E₀ ρ₀ a ^ 2 + charETilde ν P₀ E₀ ρ₀ a ^ 2) ∧
    ((∀ θ ∈ Icc a b, 0 ≤ charPTilde ν P₀ E₀ ρ₀ θ * charETilde ν P₀ E₀ ρ₀ θ) →
      charPTilde ν P₀ E₀ ρ₀ b ^ 2 + charETilde ν P₀ E₀ ρ₀ b ^ 2 ≤
        charPTilde ν P₀ E₀ ρ₀ a ^ 2 + charETilde ν P₀ E₀ ρ₀ a ^ 2) := by
  have hd_odd (t : ℝ) : HasDerivAt
      (fun s ↦ Km * charPTilde ν P₀ E₀ ρ₀ s ^ 2 + charETilde ν P₀ E₀ ρ₀ s ^ 2)
      (-2 * ν * Km * charPTilde ν P₀ E₀ ρ₀ t ^ 2 +
        2 * (relCurvature (charP ν P₀ E₀ ρ₀ t) - Km) *
          (charPTilde ν P₀ E₀ ρ₀ t * charETilde ν P₀ E₀ ρ₀ t)) t := by
    obtain ⟨hPt, hEt⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t
    exact (((hPt.pow 2).const_mul Km).add (hEt.pow 2)).congr_deriv (by ring)
  have hd_even (t : ℝ) : HasDerivAt
      (fun s ↦ charPTilde ν P₀ E₀ ρ₀ s ^ 2 + charETilde ν P₀ E₀ ρ₀ s ^ 2)
      (-2 * ν * charPTilde ν P₀ E₀ ρ₀ t ^ 2 -
        2 * (1 - relCurvature (charP ν P₀ E₀ ρ₀ t)) *
          (charPTilde ν P₀ E₀ ρ₀ t * charETilde ν P₀ E₀ ρ₀ t)) t := by
    obtain ⟨hPt, hEt⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t
    exact ((hPt.pow 2).add (hEt.pow 2)).congr_deriv (by ring)
  constructor
  · intro hsign
    refine (antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t _ ↦ (hd_odd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd_odd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_)
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    rw [interior_Icc] at ht; rw [(hd_odd t).deriv]
    have h1 := mul_nonneg (mul_nonneg hν hKm_pos.le) (sq_nonneg (charPTilde ν P₀ E₀ ρ₀ t))
    have h2 := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.2 (hKm_le t (Ioo_subset_Icc_self ht))) (hsign t (Ioo_subset_Icc_self ht))
    linarith
  · intro hsign
    refine (antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t _ ↦ (hd_even t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd_even t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_)
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    rw [interior_Icc] at ht; rw [(hd_even t).deriv]
    have h1 := mul_nonneg hν (sq_nonneg (charPTilde ν P₀ E₀ ρ₀ t))
    have h2 := mul_nonneg (sub_relCurvature_nonneg (charP ν P₀ E₀ ρ₀ t))
      (hsign t (Ioo_subset_Icc_self ht))
    linarith

/-! ### Exponential decay of $(P_c, E_c)$ for every $\nu > 0$ -/

/-- Uniform exponential decay of $(P_c(\rho_0, \theta), E_c(\rho_0, \theta))$ for any positive
collision rate $\nu > 0$: if $\mathcal{E}(P_0(\rho_0), E_0(\rho_0)) \le 2\Gamma$ ($\Gamma \ge 1$),
then with $c = \min(\nu / (4\Gamma),\, 1 / (4\nu\Gamma))$ we have
$P_c(\rho_0, \theta)^2 + E_c(\rho_0, \theta)^2 \le 4\Gamma(P_0(\rho_0)^2 + E_0(\rho_0)^2)
e^{-(c/2)\theta}$ for all $\theta \ge 0$. -/
theorem charPE_exp_decay_of_pos {ν Γ : ℝ} (hν : 0 < ν) (hΓ : 1 ≤ Γ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ)
    (hEn : charEnergy (P₀ ρ₀) (E₀ ρ₀) ≤ 2 * Γ) :
    let c := min (ν / (4 * Γ)) (1 / (4 * ν * Γ))
    ∀ θ ≥ 0, charP ν P₀ E₀ ρ₀ θ ^ 2 + charE ν P₀ E₀ ρ₀ θ ^ 2 ≤
      4 * Γ * (P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2) * Real.exp (-(c / 2 * θ)) := by
  intro c θ hθ
  have hc_pos : 0 < c := lt_min (div_pos hν (by positivity)) (div_pos zero_lt_one (by positivity))
  have hc_le1 : c ≤ ν / (4 * Γ) := min_le_left _ _
  have hc_le2 : c ≤ 1 / (4 * ν * Γ) := min_le_right _ _
  have hc_le_4G : c ≤ 1 / (4 * Γ) := by
    have hsq : c ^ 2 ≤ (1 / (4 * Γ)) ^ 2 := by
      calc c ^ 2 = c * c := by ring
        _ ≤ (ν / (4 * Γ)) * (1 / (4 * ν * Γ)) :=
            mul_le_mul hc_le1 hc_le2 hc_pos.le (by positivity)
        _ = (1 / (4 * Γ)) ^ 2 := by field_simp [hν.ne', (by linarith : Γ ≠ 0)]
    exact le_of_sq_le_sq hsq (by positivity)
  let Pc := charP ν P₀ E₀ ρ₀
  let Ec := charE ν P₀ E₀ ρ₀
  let M : ℝ → ℝ := fun t ↦ 2 * (lorentzGamma (Pc t) - 1) + Ec t ^ 2 + 2 * c * Pc t * Ec t
  let M' : ℝ → ℝ := fun t ↦ -2 * ν * Pc t * relVelocity (Pc t) +
    2 * c * ((-Ec t - ν * Pc t) * Ec t + Pc t * relVelocity (Pc t))
  have hM_der : ∀ s ∈ Ici (0 : ℝ), HasDerivAt M (M' s) s := fun s _ ↦ by
    have hE := (hasDerivAt_charEnergy_char ν P₀ E₀ ρ₀ s).sub_const 2
    have hE' : HasDerivAt (fun t ↦ 2 * (lorentzGamma (Pc t) - 1) + Ec t ^ 2)
        (-2 * ν * Pc s * relVelocity (Pc s)) s :=
      hE.congr_of_eventuallyEq (.of_forall fun t ↦ by
        dsimp [Pc, Ec]; rw [charEnergy_apply, lorentzGamma_apply]; ring)
    have hmul := (hasDerivAt_charP ν P₀ E₀ ρ₀ s).mul (hasDerivAt_charE ν P₀ E₀ ρ₀ s)
    have hmul' : HasDerivAt (fun t ↦ 2 * c * Pc t * Ec t)
        (2 * c * ((-Ec s - ν * Pc s) * Ec s + Pc s * relVelocity (Pc s))) s :=
      ((hmul.const_mul (2 * c)).congr_of_eventuallyEq (.of_forall fun t ↦ by
        simp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
    exact (hE'.add hmul').congr_deriv (by dsimp [M'])
  have hΓ_bound : ∀ s ≥ 0, lorentzGamma (Pc s) ≤ Γ := fun s hs ↦ by
    dsimp [Pc]; rw [lorentzGamma_apply]
    have h1 := (sqrt_one_add_sq_le_charEnergy_div_two (charP ν P₀ E₀ ρ₀ s)
      (charE ν P₀ E₀ ρ₀ s)).trans
      (div_le_div_of_nonneg_right ((charEnergy_char_le hν.le P₀ E₀ ρ₀ hs).trans hEn) zero_le_two)
    linarith
  have hM_bounds : ∀ s ≥ 0,
      1 / (2 * Γ) * Pc s ^ 2 + (1 / 2 : ℝ) * Ec s ^ 2 ≤ M s ∧ M s ≤ 2 * (Pc s ^ 2 + Ec s ^ 2) :=
    fun s hs ↦ by
      have hg_bd := hΓ_bound s hs
      have hg1 : 1 ≤ lorentzGamma (Pc s) := one_le_lorentzGamma _
      have hdiff : Pc s ^ 2 = (lorentzGamma (Pc s) - 1) * (lorentzGamma (Pc s) + 1) := by
        nlinarith [lorentzGamma_sq (Pc s)]
      have hlow_g : 1 / Γ * Pc s ^ 2 ≤ 2 * (lorentzGamma (Pc s) - 1) := by
        rw [hdiff, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        nlinarith [sub_nonneg.2 hg1]
      have hhi_g : 2 * (lorentzGamma (Pc s) - 1) ≤ Pc s ^ 2 := by
        rw [hdiff]; nlinarith [sub_nonneg.2 hg1]
      have hcross : |2 * c * Pc s * Ec s| ≤ 1 / (2 * Γ) * Pc s ^ 2 + (1 / 2 : ℝ) * Ec s ^ 2 := by
        have hc2 : 2 * c ≤ 1 / √Γ := by
          have h1 : √Γ ≤ Γ := calc
            √Γ ≤ √(Γ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hΓ])
            _ = Γ := Real.sqrt_sq (by linarith)
          have h2 : 2 * c ≤ 1 / Γ := by
            have hhalf : 2 * (1 / (4 * Γ)) = 1 / (2 * Γ) := by ring
            have hle : 1 / (2 * Γ) ≤ 1 / Γ := div_le_div_of_nonneg_left zero_le_one (by positivity)
              (by linarith)
            linarith
          exact h2.trans (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (by linarith)) h1)
        have hsq := sq_nonneg (1 / √Γ * |Pc s| - |Ec s|)
        rw [sub_sq, mul_pow, one_div_pow, Real.sq_sqrt (by positivity), sq_abs, sq_abs] at hsq
        have h1 : 1 / √Γ * (|Pc s| * |Ec s|) ≤ 1 / (2 * Γ) * Pc s ^ 2 + (1 / 2 : ℝ) * Ec s ^ 2 := by
          nlinarith [show 1 / Γ * Pc s ^ 2 = 2 * (1 / (2 * Γ) * Pc s ^ 2) by ring]
        have h2 := mul_le_mul_of_nonneg_right hc2
          (mul_nonneg (abs_nonneg (Pc s)) (abs_nonneg (Ec s)))
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hc_pos, mul_assoc]
        nlinarith
      have hhalf : (1 / Γ : ℝ) * Pc s ^ 2 = 2 * (1 / (2 * Γ) * Pc s ^ 2) := by ring
      have hle1 : 1 / (2 * Γ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      dsimp [M]
      exact ⟨by linarith [(abs_le.1 hcross).1],
        by nlinarith [(abs_le.1 hcross).2, mul_le_mul_of_nonneg_right hle1 (sq_nonneg (Pc s)),
          sq_nonneg (Ec s)]⟩
  have hM_le : ∀ s ∈ Ici (0 : ℝ), M' s ≤ -(c / 2) * M s := fun s hs ↦ by
    have hg_bd := hΓ_bound s hs
    have hpv : 1 / Γ * Pc s ^ 2 ≤ Pc s * relVelocity (Pc s) := by
      rw [relVelocity_eq_div_lorentzGamma, ← mul_div_assoc, div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ (by positivity) (lorentzGamma_pos _), sq]
      exact mul_le_mul_of_nonneg_left hg_bd (mul_self_nonneg (Pc s))
    have hνc : ν / 2 ≤ ν - c := by
      have : c ≤ ν / 4 :=
        hc_le1.trans (div_le_div_of_nonneg_left hν.le (by positivity) (by linarith))
      linarith
    have h1 : -2 * (ν - c) * (Pc s * relVelocity (Pc s)) ≤ -(ν / Γ) * Pc s ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hpv (by linarith : 0 ≤ 2 * (ν - c))
      have h2 : ν / Γ * Pc s ^ 2 ≤ 2 * (ν - c) * (1 / Γ * Pc s ^ 2) := by
        calc ν / Γ * Pc s ^ 2 = 2 * (ν / 2) * (1 / Γ * Pc s ^ 2) := by ring
          _ ≤ 2 * (ν - c) * (1 / Γ * Pc s ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h2 : |2 * c * ν * Pc s * Ec s| ≤ (ν / (2 * Γ)) * Pc s ^ 2 + c * Ec s ^ 2 := by
      have hsq := sq_nonneg (√(ν / (2 * Γ)) * |Pc s| - √c * |Ec s|)
      have h_prod : 2 * √(ν / (2 * Γ)) * √c * (|Pc s| * |Ec s|) ≤
          (ν / (2 * Γ)) * Pc s ^ 2 + c * Ec s ^ 2 := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ν / (2 * Γ)),
          Real.sq_sqrt hc_pos.le, sq_abs (Pc s), sq_abs (Ec s)]
      have hcoeff : 2 * c * ν ≤ 2 * √(ν / (2 * Γ)) * √c := by
        have hle_sq : (2 * c * ν) ^ 2 ≤ (2 * √(ν / (2 * Γ)) * √c) ^ 2 := by
          have hR : (2 * √(ν / (2 * Γ)) * √c) ^ 2 = 4 * (ν / (2 * Γ)) * c := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hc_pos.le]; ring
          have hcν : c * ν ≤ 1 / (4 * Γ) := by
            have := mul_le_mul_of_nonneg_right hc_le2 hν.le
            rwa [div_mul_eq_mul_div, one_mul, show ν / (4 * ν * Γ) = 1 / (4 * Γ) by
              field_simp [hν.ne']] at this
          have hgoal : c * ν ^ 2 ≤ ν / (2 * Γ) := by
            calc c * ν ^ 2 = (c * ν) * ν := by ring
              _ ≤ (1 / (4 * Γ)) * ν := mul_le_mul_of_nonneg_right hcν hν.le
              _ ≤ ν / (2 * Γ) := by rw [one_div_mul_eq_div]; gcongr; norm_num
          rw [hR]
          nlinarith [mul_le_mul_of_nonneg_left hgoal (by positivity : 0 ≤ 4 * c)]
        exact le_of_sq_le_sq hle_sq (by positivity)
      have h3 := mul_le_mul_of_nonneg_right hcoeff
        (mul_nonneg (abs_nonneg (Pc s)) (abs_nonneg (Ec s)))
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * c), abs_of_pos hν,
        mul_assoc]
      nlinarith
    rw [show M' s = -2 * (ν - c) * (Pc s * relVelocity (Pc s)) -
      2 * c * Ec s ^ 2 - 2 * c * ν * Pc s * Ec s by dsimp [M']; ring]
    have hc_le_rate : c ≤ ν / (2 * Γ) := by
      have h1' : ν / (4 * Γ) ≤ ν / (2 * Γ) := div_le_div_of_nonneg_left hν.le (by positivity)
        (by linarith)
      exact hc_le1.trans h1'
    have hsplit : ν / Γ * Pc s ^ 2 = ν / (2 * Γ) * Pc s ^ 2 + ν / (2 * Γ) * Pc s ^ 2 := by ring
    nlinarith [(abs_le.1 h2).1, (hM_bounds s hs).2,
      mul_le_mul_of_nonneg_right hc_le_rate (sq_nonneg (Pc s))]
  have hdec := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hM_der hM_le hθ
  simp only [sub_zero] at hdec
  have h1 := (hM_bounds θ hθ).1
  have h2 : 1 / (2 * Γ) * (Pc θ ^ 2 + Ec θ ^ 2) ≤ M θ := by
    have : 1 / (2 * Γ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    nlinarith [sq_nonneg (Ec θ)]
  have hM0 : M 0 ≤ 2 * (P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2) := by
    have hb := (hM_bounds 0 le_rfl).2
    simpa [Pc, Ec] using hb
  have hM_top : M θ ≤ 2 * (P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2) * Real.exp (-(c / 2 * θ)) :=
    hdec.trans (mul_le_mul_of_nonneg_right hM0 (Real.exp_pos _).le)
  calc Pc θ ^ 2 + Ec θ ^ 2 = (2 * Γ) * (1 / (2 * Γ) * (Pc θ ^ 2 + Ec θ ^ 2)) := by
        field_simp [(by linarith : Γ ≠ 0)]
    _ ≤ (2 * Γ) * M θ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (2 * Γ) * (2 * (P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2) * Real.exp (-(c / 2 * θ))) :=
        mul_le_mul_of_nonneg_left hM_top (by positivity)
    _ = 4 * Γ * (P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2) * Real.exp (-(c / 2 * θ)) := by ring

end Papers.arxiv_2103_11685

end

end
