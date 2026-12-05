module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06699.TwoTorus

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Invariant Wedges and Unbounded Orbits of Asymptotic Torus Maps

This module formalizes in Lean under standard Lean axioms the main discrete-dynamical theorems of
Subsection 3.2 of A. Boscaggin, W. Dambrosio, and D. Papini, *Unbounded solutions to a system of
coupled asymmetric oscillators at resonance* (`arXiv:2103.06699v1`).

## Main declarations

- `Papers.«arxiv-2103.06699».exists_torusWedge_mapsTo_and_radial_growth_of_isDPlus`: quantitative
  master theorem giving positive invariance of `torusWedge`, linear step growth, and radial
  divergence for all `R ≥ R₀`.
- `Papers.«arxiv-2103.06699».exists_torusWedge_mapsTo_of_isDPlus`: invariant wedge theorem
  (Theorem 3.3, `\label{teo-astr}`).
- `Papers.«arxiv-2103.06699».exists_torusWedge_mapsTo_and_tendsto_atTop_of_isDPlus`: unbounded
  forward-orbit theorem (Theorem 3.4, `\label{teo-astr2}`).
- `Papers.«arxiv-2103.06699».exists_torusWedge_mapsTo_and_radial_growth_of_isDMinus_neg`,
  `exists_torusWedge_mapsTo_and_tendsto_atTop_of_isDMinus_neg`,
  `exists_torusWedge_preimage_subset_and_backward_orbit_of_isDMinus`: `𝒟⁻` backward-orbit duality
  and injective preimage invariance (Remark 3.5, `\label{rem-invarianteneg2}`).
- `Papers.«arxiv-2103.06699».exists_torusWedge_mapsTo_and_tendsto_atTop_neg_sin_benchmark`:
  non-vacuity benchmark on `L(θ) = (-sin θ₀, -sin θ₁)`.

## Source correspondence

- Theorem 3.3 (`\label{teo-astr}`, equation `\label{eq-invariantepos}`):
  `exists_torusWedge_mapsTo_of_isDPlus`,
  `exists_torusWedge_mapsTo_and_radial_growth_of_isDPlus`.
- Theorem 3.4 (`\label{teo-astr2}`):
  `exists_torusWedge_mapsTo_and_tendsto_atTop_of_isDPlus`.
- Remark 3.5 (`\label{rem-invarianteneg2}`):
  `exists_torusWedge_mapsTo_and_tendsto_atTop_of_isDMinus_neg`,
  `exists_torusWedge_preimage_subset_and_backward_orbit_of_isDMinus`.

## Formalization notes

- **Notes on Theorem 3.3 (`\label{teo-astr}`) and Remark 3.5
  (`\label{rem-invarianteneg2}`) of `arXiv:2103.06699v1`**:
  1. In Part 1 of the proof of Theorem 3.3 (`\label{eq-scelta6}`), pairing `‖G(θ, r)‖ < a₀ Θ / 8`
     with `R ≥ a₀ / 2` and `R₀ ≥ √2 / ε₀` avoids any positivity assumption on `L*` and ensures
     `‖(1 / r₁, 1 / r₂)‖₂ ≤ ε₀` without altering the statement of Theorem 3.3.
  2. In Remark 3.5 (`\label{rem-invarianteneg2}`), backward-time dynamics reverse the resonance
     drift `L ↦ -L`; when `f` is injective and has `g = asymptoticDiscreteMap (-L) G F` as a right
     inverse on large radii, `g`-invariance of `E` yields both `f ⁻¹' E ⊆ E` and backward orbits
     diverging radially to `+∞`
     (`exists_torusWedge_preimage_subset_and_backward_orbit_of_isDMinus`).
-/

public section

namespace Papers.arxiv_2103_06699

open Matrix

/-! ### 4. Invariant wedges, radial growth, and unbounded orbits -/

open scoped Matrix.Norms.L2Operator

private lemma norm_sq_euclid_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma norm_div_vec_le {v r : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hr0 : R ≤ r 0) (hr1 : R ≤ r 1) :
    ‖(WithLp.toLp 2 fun i ↦ v i / r i : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖v‖ / R := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [div_pow, norm_sq_euclid_two, norm_sq_euclid_two]
  have hr0_pos : 0 < r 0 := hR.trans_le hr0
  have hr1_pos : 0 < r 1 := hR.trans_le hr1
  have h0 : (v 0 / r 0) ^ 2 ≤ (v 0 / R) ^ 2 := by
    rw [← sq_abs (v 0 / r 0), ← sq_abs (v 0 / R), abs_div, abs_div,
      abs_of_pos hr0_pos, abs_of_pos hR]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (abs_nonneg _) hR hr0) 2
  have h1 : (v 1 / r 1) ^ 2 ≤ (v 1 / R) ^ 2 := by
    rw [← sq_abs (v 1 / r 1), ← sq_abs (v 1 / R), abs_div, abs_div,
      abs_of_pos hr1_pos, abs_of_pos hR]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (abs_nonneg _) hR hr1) 2
  exact (add_le_add h0 h1).trans_eq (by ring)

private lemma norm_mul_vec_le (ε w : EuclideanSpace ℝ (Fin 2)) :
    ‖(WithLp.toLp 2 fun i ↦ ε i * w i : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖ε‖ * ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_sq_euclid_two, norm_sq_euclid_two w]
  have h0 : (ε 0) ^ 2 ≤ ‖ε‖ ^ 2 := by
    rw [← sq_abs (ε 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm ε 0) 2
  have h1 : (ε 1) ^ 2 ≤ ‖ε‖ ^ 2 := by
    rw [← sq_abs (ε 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm ε 1) 2
  calc
    (ε 0 * w 0) ^ 2 + (ε 1 * w 1) ^ 2 = (ε 0) ^ 2 * (w 0) ^ 2 + (ε 1) ^ 2 * (w 1) ^ 2 := by ring
    _ ≤ ‖ε‖ ^ 2 * (w 0) ^ 2 + ‖ε‖ ^ 2 * (w 1) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right h0 (sq_nonneg _))
        (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    _ = ‖ε‖ ^ 2 * ((w 0) ^ 2 + (w 1) ^ 2) := by ring

private lemma inv_vec_mem_dCone {A : Matrix (Fin 2) (Fin 2) ℝ} {ε₀ η R : ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hε₀ : 0 < ε₀) (hR_cone : Real.sqrt 2 / ε₀ ≤ R)
    (hr0 : R ≤ r 0) (hr1 : R ≤ r 1)
    (hlo : A 0 0 / A 1 1 - η ≤ r 0 / r 1) (hhi : r 0 / r 1 ≤ A 0 0 / A 1 1 + η) :
    (WithLp.toLp 2 fun i ↦ 1 / r i : EuclideanSpace ℝ (Fin 2)) ∈ dCone A ε₀ η := by
  have hR_pos : 0 < R := (div_pos (Real.sqrt_pos.mpr zero_lt_two) hε₀).trans_le hR_cone
  have hr0_pos : 0 < r 0 := hR_pos.trans_le hr0
  have hr1_pos : 0 < r 1 := hR_pos.trans_le hr1
  let ε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ 1 / r i
  have hratio : ε 1 / ε 0 = r 0 / r 1 := by
    change (1 / r 1) / (1 / r 0) = r 0 / r 1
    field_simp [hr0_pos.ne', hr1_pos.ne']
  rw [mem_dCone_iff]
  refine ⟨one_div_pos.mpr hr0_pos, one_div_pos.mpr hr1_pos, ?_, ?_, ?_⟩
  · rwa [hratio]
  · rwa [hratio]
  · let ones : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hones_norm : ‖ones‖ = Real.sqrt 2 := by
      have hsq : ‖ones‖ ^ 2 = 2 := by
        rw [norm_sq_euclid_two]
        norm_num [ones]
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hsq.trans h2.symm)
    have hε_eq : ε = WithLp.toLp 2 fun i ↦ ones i / r i := rfl
    calc
      ‖ε‖ ≤ ‖ones‖ / R := hε_eq ▸ norm_div_vec_le hR_pos hr0 hr1
      _ = Real.sqrt 2 / R := by rw [hones_norm]
      _ ≤ ε₀ := (div_le_iff₀ hR_pos).mpr
        ((div_le_iff₀ hε₀).mp hR_cone |>.trans_eq (mul_comm R ε₀))

private lemma radial_step_and_ratio_invariance
    {J : Matrix (Fin 2) (Fin 2) ℝ} {r F_val : EuclideanSpace ℝ (Fin 2)}
    {R lam η γ gap_r : ℝ}
    (hr0 : R ≤ r 0) (hr1 : R ≤ r 1) (hR_pos : 0 < R)
    (hlo : lam - η ≤ r 0 / r 1) (hhi : r 0 / r 1 ≤ lam + η)
    (hlam_pos : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < lam)
    (hγ_pos : 0 < γ) (hgap_pos : 0 < gap_r)
    (hJ0 : J 0 0 ≤ -2 * γ) (hJ1 : J 1 1 ≤ -2 * γ)
    (hJ_hi : gap_r / 2 ≤ J 0 0 - (lam + η) * J 1 1)
    (hJ_lo : gap_r / 2 ≤ (lam - η) * J 1 1 - J 0 0)
    (hF_γ : ‖F_val‖ < γ)
    (hF_gap : ‖F_val‖ < gap_r / (4 * (1 + lam + η))) :
    let ρ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ r i - J i i + F_val i
    (∀ i : Fin 2, r i + γ ≤ ρ i) ∧ R ≤ ρ 0 ∧ R ≤ ρ 1 ∧
      lam - η ≤ ρ 0 / ρ 1 ∧ ρ 0 / ρ 1 ≤ lam + η := by
  intro ρ
  have hr1_pos : 0 < r 1 := hR_pos.trans_le hr1
  have hF0_abs : |F_val 0| ≤ ‖F_val‖ := abs_coord_le_norm F_val 0
  have hF1_abs : |F_val 1| ≤ ‖F_val‖ := abs_coord_le_norm F_val 1
  have hstep : ∀ i : Fin 2, r i + γ ≤ ρ i := by
    intro i
    fin_cases i
    · have hF0 : -γ ≤ F_val 0 := by linarith [neg_abs_le (F_val 0)]
      change r 0 + γ ≤ r 0 - J 0 0 + F_val 0
      linarith
    · have hF1 : -γ ≤ F_val 1 := by linarith [neg_abs_le (F_val 1)]
      change r 1 + γ ≤ r 1 - J 1 1 + F_val 1
      linarith
  have hρ0_ge : R ≤ ρ 0 := by linarith [hstep 0]
  have hρ1_ge : R ≤ ρ 1 := by linarith [hstep 1]
  have hρ1_pos : 0 < ρ 1 := hR_pos.trans_le hρ1_ge
  have hscale_pos : 0 < 1 + lam + η := by linarith
  have hF_prod : (1 + lam + η) * ‖F_val‖ < gap_r / 4 := by
    have hmul := mul_lt_mul_of_pos_left hF_gap hscale_pos
    have hcancel : (1 + lam + η) * (gap_r / (4 * (1 + lam + η))) = gap_r / 4 := by
      field_simp [hscale_pos.ne']
    linarith
  have hF_hi : -(gap_r / 4) ≤ (lam + η) * F_val 1 - F_val 0 := by
    have habs : |(lam + η) * F_val 1 - F_val 0| ≤ (1 + lam + η) * ‖F_val‖ := by
      calc
        |(lam + η) * F_val 1 - F_val 0| ≤ |(lam + η) * F_val 1| + |F_val 0| := abs_sub _ _
        _ = (lam + η) * |F_val 1| + |F_val 0| := by
          rw [abs_mul, abs_of_pos (add_pos hlam_pos hη_pos)]
        _ ≤ (lam + η) * ‖F_val‖ + ‖F_val‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hF1_abs (by linarith)) hF0_abs
        _ = (1 + lam + η) * ‖F_val‖ := by ring
    linarith [neg_abs_le ((lam + η) * F_val 1 - F_val 0)]
  have hF_lo : -(gap_r / 4) ≤ F_val 0 - (lam - η) * F_val 1 := by
    have habs : |F_val 0 - (lam - η) * F_val 1| ≤ (1 + lam + η) * ‖F_val‖ := by
      calc
        |F_val 0 - (lam - η) * F_val 1| ≤ |F_val 0| + |(lam - η) * F_val 1| := abs_sub _ _
        _ = |F_val 0| + (lam - η) * |F_val 1| := by
          rw [abs_mul, abs_of_pos (sub_pos.mpr hη_lt)]
        _ ≤ ‖F_val‖ + (lam + η) * ‖F_val‖ := by
          refine add_le_add hF0_abs ?_
          calc
            (lam - η) * |F_val 1| ≤ (lam - η) * ‖F_val‖ :=
              mul_le_mul_of_nonneg_left hF1_abs (by linarith)
            _ ≤ (lam + η) * ‖F_val‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = (1 + lam + η) * ‖F_val‖ := by ring
    linarith [neg_abs_le (F_val 0 - (lam - η) * F_val 1)]
  have hr_hi : r 0 ≤ (lam + η) * r 1 := (div_le_iff₀ hr1_pos).mp hhi
  have hr_lo : (lam - η) * r 1 ≤ r 0 := (le_div_iff₀ hr1_pos).mp hlo
  refine ⟨hstep, hρ0_ge, hρ1_ge, ?_, ?_⟩
  · rw [le_div_iff₀ hρ1_pos]
    change (lam - η) * (r 1 - J 1 1 + F_val 1) ≤ r 0 - J 0 0 + F_val 0
    have hid :
        (r 0 - J 0 0 + F_val 0) - (lam - η) * (r 1 - J 1 1 + F_val 1) =
          (r 0 - (lam - η) * r 1) + ((lam - η) * J 1 1 - J 0 0) +
            (F_val 0 - (lam - η) * F_val 1) := by ring
    linarith
  · rw [div_le_iff₀ hρ1_pos]
    change r 0 - J 0 0 + F_val 0 ≤ (lam + η) * (r 1 - J 1 1 + F_val 1)
    have hid :
        (lam + η) * (r 1 - J 1 1 + F_val 1) - (r 0 - J 0 0 + F_val 0) =
          ((lam + η) * r 1 - r 0) + (J 0 0 - (lam + η) * J 1 1) +
            ((lam + η) * F_val 1 - F_val 0) := by ring
    linarith

private lemma angular_step_invariance
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {θ ω r G_val : EuclideanSpace ℝ (Fin 2)}
    {R Θ a₀ ε₀ η L_max : ℝ}
    (hR_pos : 0 < R) (hΘ_pos : 0 < Θ) (ha₀_pos : 0 < a₀) (hε₀_pos : 0 < ε₀)
    (hr0 : R ≤ r 0) (hr1 : R ≤ r 1)
    (hlo : A 0 0 / A 1 1 - η ≤ r 0 / r 1) (hhi : r 0 / r 1 ≤ A 0 0 / A 1 1 + η)
    (hθ_ball : ‖θ - ω‖ ≤ Θ)
    (hB_bound : ∀ ε ∈ dCone A ε₀ η, ‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖)
    (hrem_bound : ‖L θ - Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - ω)‖ ≤ a₀ / 4 * ‖θ - ω‖)
    (hL_half : ‖θ - ω‖ ≤ Θ / 2 → ‖L θ‖ ≤ L_max)
    (hG_bound : ‖G_val‖ < a₀ * Θ / 8)
    (hR_Lmax : 4 * L_max / Θ ≤ R)
    (hR_a0 : a₀ / 2 ≤ R)
    (hR_cone : Real.sqrt 2 / ε₀ ≤ R) :
    ‖(WithLp.toLp 2 fun i ↦ θ i + L θ i / r i + G_val i / r i :
        EuclideanSpace ℝ (Fin 2)) - ω‖ ≤ Θ := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ θ i + L θ i / r i + G_val i / r i
  by_cases hhalf : ‖θ - ω‖ ≤ Θ / 2
  · have hsplit :
        u - ω = (θ - ω) + (WithLp.toLp 2 fun i ↦ L θ i / r i) +
          (WithLp.toLp 2 fun i ↦ G_val i / r i) := by
      ext i
      simp [u]
      ring
    have hL_div :
        ‖(WithLp.toLp 2 fun i ↦ L θ i / r i : EuclideanSpace ℝ (Fin 2))‖ ≤ Θ / 4 := by
      calc
        ‖(WithLp.toLp 2 fun i ↦ L θ i / r i : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖L θ‖ / R :=
          norm_div_vec_le hR_pos hr0 hr1
        _ ≤ L_max / R := div_le_div_of_nonneg_right (hL_half hhalf) hR_pos.le
        _ ≤ Θ / 4 := by
          rw [div_le_div_iff₀ hR_pos zero_lt_four]
          have h1 := (div_le_iff₀ hΘ_pos).mp hR_Lmax
          linarith
    have hG_div :
        ‖(WithLp.toLp 2 fun i ↦ G_val i / r i : EuclideanSpace ℝ (Fin 2))‖ ≤ Θ / 4 := by
      calc
        ‖(WithLp.toLp 2 fun i ↦ G_val i / r i : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖G_val‖ / R :=
          norm_div_vec_le hR_pos hr0 hr1
        _ ≤ (a₀ * Θ / 8) / R := div_le_div_of_nonneg_right hG_bound.le hR_pos.le
        _ ≤ Θ / 4 := by
          rw [div_le_div_iff₀ hR_pos zero_lt_four]
          have h1 : a₀ * Θ / 2 ≤ R * Θ := by
            have := mul_le_mul_of_nonneg_right hR_a0 hΘ_pos.le
            linarith
          linarith
    calc
      ‖u - ω‖ ≤ ‖θ - ω‖ + ‖(WithLp.toLp 2 fun i ↦ L θ i / r i : EuclideanSpace ℝ (Fin 2))‖ +
          ‖(WithLp.toLp 2 fun i ↦ G_val i / r i : EuclideanSpace ℝ (Fin 2))‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ Θ / 2 + Θ / 4 + Θ / 4 := by linarith
      _ = Θ := by ring
  · push Not at hhalf
    let ε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ 1 / r i
    let rem : EuclideanSpace ℝ (Fin 2) := L θ - Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - ω)
    have hε_cone : ε ∈ dCone A ε₀ η :=
      inv_vec_mem_dCone hε₀_pos hR_cone hr0 hr1 hlo hhi
    have hB_le : ‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖ := hB_bound ε hε_cone
    have hdecomp :
        u - ω = Matrix.toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) (θ - ω) +
          (WithLp.toLp 2 fun i ↦ ε i * rem i) +
          (WithLp.toLp 2 fun i ↦ ε i * G_val i) := by
      ext i
      simp only [u, ε, rem, PiLp.add_apply, PiLp.sub_apply,
        toEuclideanCLM_dPerturb_apply_eq]
      ring
    have hterm1 :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) (θ - ω)‖ ≤
          (1 - a₀ / 2 * ‖ε‖) * ‖θ - ω‖ := by
      calc
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) (θ - ω)‖ ≤
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε)‖ * ‖θ - ω‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε)).le_opNorm (θ - ω)
        _ = ‖dPerturb A ε‖ * ‖θ - ω‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)]
        _ ≤ (1 - a₀ / 2 * ‖ε‖) * ‖θ - ω‖ :=
          mul_le_mul_of_nonneg_right hB_le (norm_nonneg _)
    have hterm2 :
        ‖(WithLp.toLp 2 fun i ↦ ε i * rem i : EuclideanSpace ℝ (Fin 2))‖ ≤
          (a₀ / 4 * ‖ε‖) * ‖θ - ω‖ := by
      calc
        ‖(WithLp.toLp 2 fun i ↦ ε i * rem i : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖ε‖ * ‖rem‖ :=
          norm_mul_vec_le ε rem
        _ ≤ ‖ε‖ * (a₀ / 4 * ‖θ - ω‖) :=
          mul_le_mul_of_nonneg_left hrem_bound (norm_nonneg _)
        _ = (a₀ / 4 * ‖ε‖) * ‖θ - ω‖ := by ring
    have hG_le_θ : ‖G_val‖ ≤ a₀ / 4 * ‖θ - ω‖ := by
      have hΘ_le : Θ ≤ 2 * ‖θ - ω‖ := by linarith
      calc
        ‖G_val‖ ≤ a₀ * Θ / 8 := hG_bound.le
        _ ≤ a₀ * (2 * ‖θ - ω‖) / 8 := by
          have := mul_le_mul_of_nonneg_left hΘ_le ha₀_pos.le
          linarith
        _ = a₀ / 4 * ‖θ - ω‖ := by ring
    have hterm3 :
        ‖(WithLp.toLp 2 fun i ↦ ε i * G_val i : EuclideanSpace ℝ (Fin 2))‖ ≤
          (a₀ / 4 * ‖ε‖) * ‖θ - ω‖ := by
      calc
        ‖(WithLp.toLp 2 fun i ↦ ε i * G_val i : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖ε‖ * ‖G_val‖ :=
          norm_mul_vec_le ε G_val
        _ ≤ ‖ε‖ * (a₀ / 4 * ‖θ - ω‖) :=
          mul_le_mul_of_nonneg_left hG_le_θ (norm_nonneg _)
        _ = (a₀ / 4 * ‖ε‖) * ‖θ - ω‖ := by ring
    calc
      ‖u - ω‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) (θ - ω)‖ +
          ‖(WithLp.toLp 2 fun i ↦ ε i * rem i : EuclideanSpace ℝ (Fin 2))‖ +
          ‖(WithLp.toLp 2 fun i ↦ ε i * G_val i : EuclideanSpace ℝ (Fin 2))‖ := by
        rw [hdecomp]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (1 - a₀ / 2 * ‖ε‖) * ‖θ - ω‖ + (a₀ / 4 * ‖ε‖) * ‖θ - ω‖ +
          (a₀ / 4 * ‖ε‖) * ‖θ - ω‖ := by linarith
      _ = ‖θ - ω‖ := by ring
      _ ≤ Θ := hθ_ball

private lemma exists_local_jacobian_and_taylor_radius
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω : EuclideanSpace ℝ (Fin 2)}
    (hL_c1 : ContDiff ℝ 1 L) (hω_zero : L ω = 0)
    (hω_dplus : IsDPlus (planarJacobian L ω))
    {a₀ η : ℝ} (ha₀_pos : 0 < a₀) (hη_pos : 0 < η) :
    let A := planarJacobian L ω
    let lam := A 0 0 / A 1 1
    let γ := min (-A 0 0) (-A 1 1) / 4
    let gap_r := (-A 1 1) * η
    ∃ Θ ∈ Set.Ioo 0 Real.pi,
      ∀ θ : EuclideanSpace ℝ (Fin 2), ‖θ - ω‖ ≤ Θ →
        planarJacobian L θ 0 0 ≤ -2 * γ ∧
        planarJacobian L θ 1 1 ≤ -2 * γ ∧
        gap_r / 2 ≤ planarJacobian L θ 0 0 - (lam + η) * planarJacobian L θ 1 1 ∧
        gap_r / 2 ≤ (lam - η) * planarJacobian L θ 1 1 - planarJacobian L θ 0 0 ∧
        ‖L θ - Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - ω)‖ ≤ a₀ / 4 * ‖θ - ω‖ := by
  intro A lam γ gap_r
  have ha00 : A 0 0 < 0 := hω_dplus.apply_zero_zero_neg
  have ha11 : A 1 1 < 0 := hω_dplus.apply_one_one_neg
  have hγ_pos : 0 < γ := div_pos (lt_min (neg_pos.mpr ha00) (neg_pos.mpr ha11)) zero_lt_four
  have hgap_pos : 0 < gap_r := mul_pos (neg_pos.mpr ha11) hη_pos
  have hJ_cont : Continuous (planarJacobian L) := continuous_planarJacobian hL_c1
  have h00_cont : Continuous fun θ ↦ planarJacobian L θ 0 0 :=
    (continuous_apply_apply 0 0).comp hJ_cont
  have h11_cont : Continuous fun θ ↦ planarJacobian L θ 1 1 :=
    (continuous_apply_apply 1 1).comp hJ_cont
  have hω_00 : planarJacobian L ω 0 0 < -2 * γ := by
    have hle : 4 * γ ≤ -A 0 0 := by
      dsimp [γ]
      linarith [min_le_left (-A 0 0) (-A 1 1)]
    change A 0 0 < -2 * γ
    linarith
  have hω_11 : planarJacobian L ω 1 1 < -2 * γ := by
    have hle : 4 * γ ≤ -A 1 1 := by
      dsimp [γ]
      linarith [min_le_right (-A 0 0) (-A 1 1)]
    change A 1 1 < -2 * γ
    linarith
  have hω_hi : gap_r / 2 < planarJacobian L ω 0 0 - (lam + η) * planarJacobian L ω 1 1 := by
    have hid : A 0 0 - (lam + η) * A 1 1 = gap_r := by
      dsimp [lam, gap_r]
      field_simp [ha11.ne]
      ring
    change gap_r / 2 < A 0 0 - (lam + η) * A 1 1
    linarith
  have hω_lo : gap_r / 2 < (lam - η) * planarJacobian L ω 1 1 - planarJacobian L ω 0 0 := by
    have hid : (lam - η) * A 1 1 - A 0 0 = gap_r := by
      dsimp [lam, gap_r]
      field_simp [ha11.ne]
      ring
    change gap_r / 2 < (lam - η) * A 1 1 - A 0 0
    linarith
  have hev1 : ∀ᶠ θ in nhds ω, planarJacobian L θ 0 0 < -2 * γ :=
    (isOpen_lt h00_cont continuous_const).mem_nhds hω_00
  have hev2 : ∀ᶠ θ in nhds ω, planarJacobian L θ 1 1 < -2 * γ :=
    (isOpen_lt h11_cont continuous_const).mem_nhds hω_11
  have hev3 : ∀ᶠ θ in nhds ω,
      gap_r / 2 < planarJacobian L θ 0 0 - (lam + η) * planarJacobian L θ 1 1 :=
    (isOpen_lt continuous_const (h00_cont.sub (continuous_const.mul h11_cont))).mem_nhds hω_hi
  have hev4 : ∀ᶠ θ in nhds ω,
      gap_r / 2 < (lam - η) * planarJacobian L θ 1 1 - planarJacobian L θ 0 0 :=
    (isOpen_lt continuous_const ((continuous_const.mul h11_cont).sub h00_cont)).mem_nhds hω_lo
  have hfderiv : HasFDerivAt L (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ω :=
    hasFDerivAt_planarJacobian (hL_c1.differentiable one_ne_zero ω)
  have hev5 : ∀ᶠ θ in nhds ω,
      ‖L θ - Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - ω)‖ ≤ a₀ / 4 * ‖θ - ω‖ := by
    simpa only [hω_zero, sub_zero] using hfderiv.isLittleO.bound (div_pos ha₀_pos zero_lt_four)
  have hev := hev1.and (hev2.and (hev3.and (hev4.and hev5)))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let Θ : ℝ := min (Real.pi / 2) (δ / 2)
  have hΘ_pos : 0 < Θ := lt_min (half_pos Real.pi_pos) (half_pos hδ_pos)
  have hΘ_lt_pi : Θ < Real.pi :=
    (min_le_left (Real.pi / 2) (δ / 2)).trans_lt (half_lt_self Real.pi_pos)
  refine ⟨Θ, ⟨hΘ_pos, hΘ_lt_pi⟩, fun θ hθ ↦ ?_⟩
  have hdist : dist θ ω < δ := by
    rw [dist_eq_norm]
    exact hθ.trans_lt ((min_le_right (Real.pi / 2) (δ / 2)).trans_lt (half_lt_self hδ_pos))
  obtain ⟨h1, h2, h3, h4, h5⟩ := hδ_ball hdist
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5⟩

private lemma tendsto_radial_iterate_atTop
    {f : TwoTorus × EuclideanSpace ℝ (Fin 2) → TwoTorus × EuclideanSpace ℝ (Fin 2)}
    {S : Set (TwoTorus × EuclideanSpace ℝ (Fin 2))} {γ : ℝ}
    (hMaps : Set.MapsTo f S S)
    (hStep : ∀ z ∈ S, ∀ i : Fin 2, z.2 i + γ ≤ (f z).2 i)
    (hγ_pos : 0 < γ) {z : TwoTorus × EuclideanSpace ℝ (Fin 2)} (hz : z ∈ S) (i : Fin 2) :
    Filter.Tendsto (fun k : ℕ ↦ ((f^[k] z).2) i) Filter.atTop Filter.atTop := by
  have hiter : ∀ k : ℕ, f^[k] z ∈ S ∧ z.2 i + (k : ℝ) * γ ≤ ((f^[k] z).2) i := by
    intro k
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hMaps ih.1, ?_⟩
      have hgrow := hStep (f^[k] z) ih.1 i
      push_cast
      linarith
  have hlin : Filter.Tendsto (fun k : ℕ ↦ z.2 i + (k : ℝ) * γ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop (z.2 i)
      (tendsto_natCast_atTop_atTop.atTop_mul_const hγ_pos)
  exact Filter.tendsto_atTop_mono (fun k ↦ (hiter k).2) hlin

/-- Quantitative master invariance and radial-growth theorem: if `L` is `C¹` and planar
`2π`-periodic with `L ω = 0` and `IsDPlus (planarJacobian L ω)`, and the planar `2π`-periodic
remainders `G` and `F` vanish uniformly as `r 0, r 1 → +∞`, then there exist `R₀ > 0`,
`Θ ∈ (0, π)`, `lam > 0`, `η ∈ (0, lam)`, and `γ > 0` such that for every `R ≥ R₀`,
`torusWedge (toTwoTorus ω) R Θ lam η` is positively invariant under `asymptoticDiscreteMap L G F`,
each radial component increases by at least `γ` per step, and forward iterates diverge to `+∞` in
both radial coordinates. -/
theorem exists_torusWedge_mapsTo_and_radial_growth_of_isDPlus
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω : EuclideanSpace ℝ (Fin 2)}
    (hL_c1 : ContDiff ℝ 1 L)
    (hL_per : IsPlanarTwoPiPeriodic L)
    (hG_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ G θ r))
    (hF_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ F θ r))
    (hω_zero : L ω = 0)
    (hω_dplus : IsDPlus (planarJacobian L ω))
    (hG_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖G θ r‖ < ε)
    (hF_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖F θ r‖ < ε) :
    ∃ R₀ > 0, ∃ Θ ∈ Set.Ioo 0 Real.pi, ∃ lam > 0, ∃ η ∈ Set.Ioo 0 lam, ∃ γ > 0,
      ∀ R ≥ R₀,
        Set.MapsTo (asymptoticDiscreteMap L G F)
          (torusWedge (toTwoTorus ω) R Θ lam η)
          (torusWedge (toTwoTorus ω) R Θ lam η) ∧
        (∀ z ∈ torusWedge (toTwoTorus ω) R Θ lam η, ∀ i : Fin 2,
          z.2 i + γ ≤ (asymptoticDiscreteMap L G F z).2 i) ∧
        (∀ z ∈ torusWedge (toTwoTorus ω) R Θ lam η, ∀ i : Fin 2,
          Filter.Tendsto (fun k : ℕ ↦ (((asymptoticDiscreteMap L G F)^[k] z).2) i)
            Filter.atTop Filter.atTop) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := planarJacobian L ω
  obtain ⟨a₀, ha₀_pos, ε₀, hε₀_pos, η, hη_pos, hη_lt, hB_bound⟩ :=
    exists_lt_div_l2_opNorm_dPerturb_le_of_isDPlus hω_dplus
  let lam : ℝ := A 0 0 / A 1 1
  have hlam_pos : 0 < lam := hω_dplus.div_diag_pos
  let γ : ℝ := min (-A 0 0) (-A 1 1) / 4
  have hγ_pos : 0 < γ :=
    div_pos (lt_min (neg_pos.mpr hω_dplus.apply_zero_zero_neg)
      (neg_pos.mpr hω_dplus.apply_one_one_neg)) zero_lt_four
  let gap_r : ℝ := (-A 1 1) * η
  have hgap_pos : 0 < gap_r := mul_pos (neg_pos.mpr hω_dplus.apply_one_one_neg) hη_pos
  obtain ⟨Θ, hΘ_mem, hΘ_local⟩ :=
    exists_local_jacobian_and_taylor_radius hL_c1 hω_zero hω_dplus ha₀_pos hη_pos
  have hΘ_pos : 0 < Θ := hΘ_mem.1
  have hball_compact : IsCompact (Metric.closedBall ω (Θ / 2)) := isCompact_closedBall ω (Θ / 2)
  obtain ⟨M_L, hM_L⟩ :=
    hball_compact.bddAbove_image hL_c1.continuous.norm.continuousOn
  let L_max : ℝ := max 0 M_L
  have hL_half : ∀ θ : EuclideanSpace ℝ (Fin 2), ‖θ - ω‖ ≤ Θ / 2 → ‖L θ‖ ≤ L_max := by
    intro θ hθ
    have hmem : θ ∈ Metric.closedBall ω (Θ / 2) := by rwa [Metric.mem_closedBall, dist_eq_norm]
    exact (hM_L (Set.mem_image_of_mem _ hmem)).trans (le_max_right 0 M_L)
  have hF_eps_pos : 0 < min γ (gap_r / (4 * (1 + lam + η))) :=
    lt_min hγ_pos (div_pos hgap_pos (by positivity))
  obtain ⟨R_F, hR_F⟩ := hF_lim _ hF_eps_pos
  obtain ⟨R_G, hR_G⟩ := hG_lim (a₀ * Θ / 8) (by positivity)
  let R₃ : ℝ := max 1 (max R_F R_G)
  let R_cone : ℝ := Real.sqrt 2 / ε₀
  let R₀ : ℝ := max R₃ (max (4 * L_max / Θ) (max (a₀ / 2) R_cone))
  have hR₀_pos : 0 < R₀ :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_left R₃ _))
  refine ⟨R₀, hR₀_pos, Θ, hΘ_mem, lam, hlam_pos, η, ⟨hη_pos, hη_lt⟩, γ, hγ_pos, ?_⟩
  intro R hR
  have hR_pos : 0 < R := hR₀_pos.trans_le hR
  have hR₃_le : R₃ ≤ R := (le_max_left R₃ _).trans hR
  have hRF_le : R_F ≤ R := ((le_max_left R_F R_G).trans (le_max_right 1 _)).trans hR₃_le
  have hRG_le : R_G ≤ R := ((le_max_right R_F R_G).trans (le_max_right 1 _)).trans hR₃_le
  have hR_Lmax : 4 * L_max / Θ ≤ R :=
    ((le_max_left _ _).trans (le_max_right R₃ _)).trans hR
  have hR_a0 : a₀ / 2 ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right R₃ _))).trans hR
  have hR_cone : R_cone ≤ R :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right R₃ _))).trans hR
  have hCore : ∀ z ∈ torusWedge (toTwoTorus ω) R Θ lam η,
      asymptoticDiscreteMap L G F z ∈ torusWedge (toTwoTorus ω) R Θ lam η ∧
        ∀ i : Fin 2, z.2 i + γ ≤ (asymptoticDiscreteMap L G F z).2 i := by
    intro z hz
    rw [mem_torusWedge_iff] at hz
    obtain ⟨hr0, hr1, hlo, hhi, hθbar⟩ := hz
    obtain ⟨θ, hθ_proj, _, hθ_norm⟩ := exists_lift_toTwoTorus_norm_eq z.1 ω
    have hθ_ball : ‖θ - ω‖ ≤ Θ := hθ_norm.trans_le hθbar
    have hz_eq : z = (toTwoTorus θ, z.2) := Prod.ext hθ_proj.symm rfl
    have hmap_eq :
        asymptoticDiscreteMap L G F z =
          (toTwoTorus (asymptoticDiscreteLift 0 L G F (θ, z.2)).1,
           (asymptoticDiscreteLift 0 L G F (θ, z.2)).2) := by
      rw [hz_eq]
      exact asymptoticDiscreteMap_toTwoTorus hL_per hG_per hF_per 0 θ z.2
    obtain ⟨hJ0, hJ1, hJ_hi, hJ_lo, hrem⟩ := hΘ_local θ hθ_ball
    have hF_small := hR_F θ z.2 (hRF_le.trans hr0) (hRF_le.trans hr1)
    have hG_small := hR_G θ z.2 (hRG_le.trans hr0) (hRG_le.trans hr1)
    obtain ⟨hstep, hρ0, hρ1, hρ_lo, hρ_hi⟩ :=
      radial_step_and_ratio_invariance hr0 hr1 hR_pos hlo hhi hlam_pos hη_pos hη_lt
        hγ_pos hgap_pos hJ0 hJ1 hJ_hi hJ_lo
        (hF_small.trans_le (min_le_left _ _))
        (hF_small.trans_le (min_le_right _ _))
    have hu_norm :
        ‖(asymptoticDiscreteLift 0 L G F (θ, z.2)).1 - ω‖ ≤ Θ := by
      have hu_simp :
          (asymptoticDiscreteLift 0 L G F (θ, z.2)).1 =
            WithLp.toLp 2 fun i ↦ θ i + L θ i / z.2 i + G θ z.2 i / z.2 i := by
        ext i
        simp
      rw [hu_simp]
      exact angular_step_invariance hR_pos hΘ_pos ha₀_pos hε₀_pos hr0 hr1 hlo hhi hθ_ball
        hB_bound hrem (hL_half θ) hG_small hR_Lmax hR_a0 hR_cone
    refine ⟨?_, ?_⟩
    · rw [hmap_eq, mem_torusWedge_iff]
      simp only [asymptoticDiscreteLift_snd]
      exact ⟨hρ0, hρ1, hρ_lo, hρ_hi,
        (norm_toTwoTorus_sub_le _ ω).trans hu_norm⟩
    · intro i
      rw [hmap_eq]
      simp only [asymptoticDiscreteLift_snd]
      exact hstep i
  have hMaps :
      Set.MapsTo (asymptoticDiscreteMap L G F)
        (torusWedge (toTwoTorus ω) R Θ lam η)
        (torusWedge (toTwoTorus ω) R Θ lam η) :=
    fun z hz ↦ (hCore z hz).1
  have hStep :
      ∀ z ∈ torusWedge (toTwoTorus ω) R Θ lam η, ∀ i : Fin 2,
        z.2 i + γ ≤ (asymptoticDiscreteMap L G F z).2 i :=
    fun z hz i ↦ (hCore z hz).2 i
  refine ⟨hMaps, hStep, fun z hz i ↦ tendsto_radial_iterate_atTop hMaps hStep hγ_pos hz i⟩

/-- Existence of a positively invariant radial-angular torus wedge around `toTwoTorus ω` when
`L ω = 0`, `planarJacobian L ω` is a `𝒟⁺`-matrix, and `G` and `F` tend to `0` uniformly as
`r 0, r 1 → +∞`. -/
theorem exists_torusWedge_mapsTo_of_isDPlus
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω : EuclideanSpace ℝ (Fin 2)}
    (hL_c1 : ContDiff ℝ 1 L) (hL_per : IsPlanarTwoPiPeriodic L)
    (hG_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ G θ r))
    (hF_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ F θ r))
    (hω_zero : L ω = 0) (hω_dplus : IsDPlus (planarJacobian L ω))
    (hG_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖G θ r‖ < ε)
    (hF_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖F θ r‖ < ε) :
    ∃ R > 0, ∃ Θ ∈ Set.Ioo 0 Real.pi, ∃ lam > 0, ∃ η ∈ Set.Ioo 0 lam,
      Set.MapsTo (asymptoticDiscreteMap L G F)
        (torusWedge (toTwoTorus ω) R Θ lam η) (torusWedge (toTwoTorus ω) R Θ lam η) := by
  obtain ⟨R₀, hR₀, Θ, hΘ, lam, hlam, η, hη, _, _, hAll⟩ :=
    exists_torusWedge_mapsTo_and_radial_growth_of_isDPlus
      hL_c1 hL_per hG_per hF_per hω_zero hω_dplus hG_lim hF_lim
  exact ⟨R₀, hR₀, Θ, hΘ, lam, hlam, η, hη, (hAll R₀ le_rfl).1⟩

/-- Existence of a positively invariant torus wedge on which both radial components of every orbit
of `asymptoticDiscreteMap L G F` diverge to `+∞` as `k → +∞`. -/
theorem exists_torusWedge_mapsTo_and_tendsto_atTop_of_isDPlus
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω : EuclideanSpace ℝ (Fin 2)}
    (hL_c1 : ContDiff ℝ 1 L) (hL_per : IsPlanarTwoPiPeriodic L)
    (hG_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ G θ r))
    (hF_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ F θ r))
    (hω_zero : L ω = 0) (hω_dplus : IsDPlus (planarJacobian L ω))
    (hG_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖G θ r‖ < ε)
    (hF_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖F θ r‖ < ε) :
    ∃ R > 0, ∃ Θ ∈ Set.Ioo 0 Real.pi, ∃ lam > 0, ∃ η ∈ Set.Ioo 0 lam,
      Set.MapsTo (asymptoticDiscreteMap L G F)
        (torusWedge (toTwoTorus ω) R Θ lam η) (torusWedge (toTwoTorus ω) R Θ lam η) ∧
      ∀ z ∈ torusWedge (toTwoTorus ω) R Θ lam η, ∀ i : Fin 2,
        Filter.Tendsto (fun k : ℕ ↦ (((asymptoticDiscreteMap L G F)^[k] z).2) i)
          Filter.atTop Filter.atTop := by
  obtain ⟨R₀, hR₀, Θ, hΘ, lam, hlam, η, hη, _, _, hAll⟩ :=
    exists_torusWedge_mapsTo_and_radial_growth_of_isDPlus
      hL_c1 hL_per hG_per hF_per hω_zero hω_dplus hG_lim hF_lim
  obtain ⟨hMaps, _, hTendsto⟩ := hAll R₀ le_rfl
  exact ⟨R₀, hR₀, Θ, hΘ, lam, hlam, η, hη, hMaps, hTendsto⟩

/-- Quantitative `𝒟⁻` duality: when `L ω = 0` and `IsDMinus (planarJacobian L ω)`, the negated
resonance map `asymptoticDiscreteMap (-L) G F` admits `R₀ > 0`, `Θ ∈ (0, π)`, `lam > 0`,
`η ∈ (0, lam)`, and `γ > 0` such that for every `R ≥ R₀`, `torusWedge (toTwoTorus ω) R Θ lam η`
is positively invariant with linear radial growth and divergence to `+∞`. -/
theorem exists_torusWedge_mapsTo_and_radial_growth_of_isDMinus_neg
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω : EuclideanSpace ℝ (Fin 2)}
    (hL_c1 : ContDiff ℝ 1 L) (hL_per : IsPlanarTwoPiPeriodic L)
    (hG_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ G θ r))
    (hF_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ F θ r))
    (hω_zero : L ω = 0) (hω_dminus : IsDMinus (planarJacobian L ω))
    (hG_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖G θ r‖ < ε)
    (hF_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖F θ r‖ < ε) :
    ∃ R₀ > 0, ∃ Θ ∈ Set.Ioo 0 Real.pi, ∃ lam > 0, ∃ η ∈ Set.Ioo 0 lam, ∃ γ > 0,
      ∀ R ≥ R₀,
        Set.MapsTo (asymptoticDiscreteMap (-L) G F)
          (torusWedge (toTwoTorus ω) R Θ lam η) (torusWedge (toTwoTorus ω) R Θ lam η) ∧
        (∀ z ∈ torusWedge (toTwoTorus ω) R Θ lam η, ∀ i : Fin 2,
          z.2 i + γ ≤ (asymptoticDiscreteMap (-L) G F z).2 i) ∧
        (∀ z ∈ torusWedge (toTwoTorus ω) R Θ lam η, ∀ i : Fin 2,
          Filter.Tendsto (fun k : ℕ ↦ (((asymptoticDiscreteMap (-L) G F)^[k] z).2) i)
            Filter.atTop Filter.atTop) := by
  have hneg_zero : (-L) ω = 0 := by simp [hω_zero]
  have hneg_dplus : IsDPlus (planarJacobian (-L) ω) := by
    rw [planarJacobian_neg]
    exact hω_dminus.neg
  exact exists_torusWedge_mapsTo_and_radial_growth_of_isDPlus
    hL_c1.neg hL_per.neg hG_per hF_per hneg_zero hneg_dplus hG_lim hF_lim

/-- `𝒟⁻` duality for unbounded backward-drift orbits: when `L ω = 0` and
`IsDMinus (planarJacobian L ω)`, there exists a positively invariant torus wedge on which every
orbit of `asymptoticDiscreteMap (-L) G F` diverges radially to `+∞`. -/
theorem exists_torusWedge_mapsTo_and_tendsto_atTop_of_isDMinus_neg
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω : EuclideanSpace ℝ (Fin 2)}
    (hL_c1 : ContDiff ℝ 1 L) (hL_per : IsPlanarTwoPiPeriodic L)
    (hG_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ G θ r))
    (hF_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ F θ r))
    (hω_zero : L ω = 0) (hω_dminus : IsDMinus (planarJacobian L ω))
    (hG_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖G θ r‖ < ε)
    (hF_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖F θ r‖ < ε) :
    ∃ R > 0, ∃ Θ ∈ Set.Ioo 0 Real.pi, ∃ lam > 0, ∃ η ∈ Set.Ioo 0 lam,
      Set.MapsTo (asymptoticDiscreteMap (-L) G F)
        (torusWedge (toTwoTorus ω) R Θ lam η) (torusWedge (toTwoTorus ω) R Θ lam η) ∧
      ∀ z ∈ torusWedge (toTwoTorus ω) R Θ lam η, ∀ i : Fin 2,
        Filter.Tendsto (fun k : ℕ ↦ (((asymptoticDiscreteMap (-L) G F)^[k] z).2) i)
          Filter.atTop Filter.atTop := by
  obtain ⟨R₀, hR₀, Θ, hΘ, lam, hlam, η, hη, _, _, hAll⟩ :=
    exists_torusWedge_mapsTo_and_radial_growth_of_isDMinus_neg
      hL_c1 hL_per hG_per hF_per hω_zero hω_dminus hG_lim hF_lim
  obtain ⟨hMaps, _, hTendsto⟩ := hAll R₀ le_rfl
  exact ⟨R₀, hR₀, Θ, hΘ, lam, hlam, η, hη, hMaps, hTendsto⟩

/-- Injective backward-orbit invariance when `(planarJacobian L ω)` is a `𝒟⁻`-matrix: if an
injective map `f` on `TwoTorus × ℝ²` admits `asymptoticDiscreteMap (-L) G F` as a right inverse on
large radii `{z | R_dom ≤ z.2 0 ∧ R_dom ≤ z.2 1}`, then there exists a wedge
`E = torusWedge (toTwoTorus ω) R Θ lam η` satisfying `f ⁻¹' E ⊆ E` and admitting for every
`z₀ ∈ E` a backward orbit `orb : ℕ → TwoTorus × EuclideanSpace ℝ (Fin 2)` with `orb 0 = z₀`,
`f (orb (k + 1)) = orb k`, and `(orb k).2 i → +∞` as `k → +∞`. -/
theorem exists_torusWedge_preimage_subset_and_backward_orbit_of_isDMinus
    {f : TwoTorus × EuclideanSpace ℝ (Fin 2) → TwoTorus × EuclideanSpace ℝ (Fin 2)}
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω : EuclideanSpace ℝ (Fin 2)} {R_dom : ℝ}
    (hf_inj : Function.Injective f)
    (h_inv : ∀ z : TwoTorus × EuclideanSpace ℝ (Fin 2), R_dom ≤ z.2 0 → R_dom ≤ z.2 1 →
      f (asymptoticDiscreteMap (-L) G F z) = z)
    (hL_c1 : ContDiff ℝ 1 L) (hL_per : IsPlanarTwoPiPeriodic L)
    (hG_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ G θ r))
    (hF_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ F θ r))
    (hω_zero : L ω = 0) (hω_dminus : IsDMinus (planarJacobian L ω))
    (hG_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖G θ r‖ < ε)
    (hF_lim : ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
      R ≤ r 0 → R ≤ r 1 → ‖F θ r‖ < ε) :
    ∃ R > 0, ∃ Θ ∈ Set.Ioo 0 Real.pi, ∃ lam > 0, ∃ η ∈ Set.Ioo 0 lam,
      f ⁻¹' torusWedge (toTwoTorus ω) R Θ lam η ⊆ torusWedge (toTwoTorus ω) R Θ lam η ∧
      ∀ z₀ ∈ torusWedge (toTwoTorus ω) R Θ lam η,
        ∃ orb : ℕ → TwoTorus × EuclideanSpace ℝ (Fin 2),
          orb 0 = z₀ ∧
          (∀ k : ℕ, orb k ∈ torusWedge (toTwoTorus ω) R Θ lam η) ∧
          (∀ k : ℕ, f (orb (k + 1)) = orb k) ∧
          (∀ i : Fin 2, Filter.Tendsto (fun k : ℕ ↦ ((orb k).2) i) Filter.atTop Filter.atTop) := by
  obtain ⟨R₀, hR₀, Θ, hΘ, lam, hlam, η, hη, _, _, hAll⟩ :=
    exists_torusWedge_mapsTo_and_radial_growth_of_isDMinus_neg
      hL_c1 hL_per hG_per hF_per hω_zero hω_dminus hG_lim hF_lim
  let R : ℝ := max R₀ R_dom
  have hR_pos : 0 < R := hR₀.trans_le (le_max_left R₀ R_dom)
  obtain ⟨hMaps, _, hTendsto⟩ := hAll R (le_max_left R₀ R_dom)
  let g := asymptoticDiscreteMap (-L) G F
  have hfg : ∀ z ∈ torusWedge (toTwoTorus ω) R Θ lam η, f (g z) = z := by
    intro z hz
    rw [mem_torusWedge_iff] at hz
    exact h_inv z ((le_max_right R₀ R_dom).trans hz.1) ((le_max_right R₀ R_dom).trans hz.2.1)
  refine ⟨R, hR_pos, Θ, hΘ, lam, hlam, η, hη, ?_, ?_⟩
  · intro w hw
    have hfw : f w ∈ torusWedge (toTwoTorus ω) R Θ lam η := hw
    have heq : f (g (f w)) = f w := hfg (f w) hfw
    rw [← hf_inj heq]
    exact hMaps hfw
  · intro z₀ hz₀
    refine ⟨fun k ↦ g^[k] z₀, rfl, ?_, ?_, fun i ↦ hTendsto z₀ hz₀ i⟩
    · intro k
      exact hMaps.iterate k hz₀
    · intro k
      dsimp only
      rw [Function.iterate_succ_apply']
      exact hfg (g^[k] z₀) (hMaps.iterate k hz₀)

/-- Non-vacuity benchmark: the decoupled `2π`-periodic resonance field
`L θ = (-sin (θ 0), -sin (θ 1))` with `G = 0`, `F = 0`, and `ω = 0` satisfies all hypotheses of
`exists_torusWedge_mapsTo_and_tendsto_atTop_of_isDPlus` (`planarJacobian L 0 = -1 ∈ 𝒟⁺`), yielding
an invariant torus wedge around `0 : TwoTorus` on which every orbit diverges radially to `+∞`. -/
theorem exists_torusWedge_mapsTo_and_tendsto_atTop_neg_sin_benchmark :
    ∃ R > 0, ∃ Θ ∈ Set.Ioo 0 Real.pi, ∃ lam > 0, ∃ η ∈ Set.Ioo 0 lam,
      Set.MapsTo
        (asymptoticDiscreteMap (fun θ ↦ WithLp.toLp 2 fun i ↦ -Real.sin (θ i)) 0 0)
        (torusWedge 0 R Θ lam η) (torusWedge 0 R Θ lam η) ∧
      ∀ z ∈ torusWedge 0 R Θ lam η, ∀ i : Fin 2,
        Filter.Tendsto
          (fun k : ℕ ↦
            (((asymptoticDiscreteMap
              (fun θ ↦ WithLp.toLp 2 fun i ↦ -Real.sin (θ i)) 0 0)^[k] z).2) i)
          Filter.atTop Filter.atTop := by
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ WithLp.toLp 2 fun i ↦ -Real.sin (θ i)
  have hL_c1 : ContDiff ℝ 1 L := by
    rw [contDiff_piLp]
    intro i
    exact (Real.contDiff_sin.comp (contDiff_piLp_apply (p := 2) (i := i))).neg
  have hL_per : IsPlanarTwoPiPeriodic L := by
    rw [isPlanarTwoPiPeriodic_iff]
    refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩ <;> · ext i; fin_cases i <;> simp [L, Real.sin_add_two_pi]
  have hzero_per : ∀ r : EuclideanSpace ℝ (Fin 2),
      IsPlanarTwoPiPeriodic
        (fun θ : EuclideanSpace ℝ (Fin 2) ↦
          (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
            EuclideanSpace ℝ (Fin 2)) θ r) :=
    fun _ ↦ isPlanarTwoPiPeriodic_iff.mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hL0 : L 0 = 0 := by ext i; simp [L]
  have hJ0 : planarJacobian L 0 = -1 := by
    have hdiff : DifferentiableAt ℝ L 0 := hL_c1.differentiable one_ne_zero 0
    ext i j
    rw [planarJacobian_apply_eq_deriv hdiff, Matrix.neg_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hfn :
          (fun s : ℝ ↦ L ((0 : EuclideanSpace ℝ (Fin 2)) + s • EuclideanSpace.single 0 1) 0) =
            -Real.sin := by ext s; simp [L]
      rw [hfn, ((Real.hasDerivAt_sin 0).neg).deriv]; simp
    · have hfn :
          (fun s : ℝ ↦ L ((0 : EuclideanSpace ℝ (Fin 2)) + s • EuclideanSpace.single 1 1) 0) =
            fun _ ↦ 0 := by ext s; simp [L]
      rw [hfn]; simp
    · have hfn :
          (fun s : ℝ ↦ L ((0 : EuclideanSpace ℝ (Fin 2)) + s • EuclideanSpace.single 0 1) 1) =
            fun _ : ℝ ↦ 0 := by ext s; simp [L]
      rw [hfn]; simp
    · have hfn :
          (fun s : ℝ ↦ L ((0 : EuclideanSpace ℝ (Fin 2)) + s • EuclideanSpace.single 1 1) 1) =
            -Real.sin := by ext s; simp [L]
      rw [hfn, ((Real.hasDerivAt_sin 0).neg).deriv]; simp
  have hJ_dplus : IsDPlus (planarJacobian L 0) := by rw [hJ0]; exact isDPlus_neg_one
  have hzero_lim :
      ∀ ε > 0, ∃ R : ℝ, ∀ θ r : EuclideanSpace ℝ (Fin 2),
        R ≤ r 0 → R ≤ r 1 →
          ‖(0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
              EuclideanSpace ℝ (Fin 2)) θ r‖ < ε :=
    fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa⟩
  simpa only [toTwoTorus_zero] using
    exists_torusWedge_mapsTo_and_tendsto_atTop_of_isDPlus
      hL_c1 hL_per hzero_per hzero_per hL0 hJ_dplus hzero_lim hzero_lim

end Papers.arxiv_2103_06699

end

