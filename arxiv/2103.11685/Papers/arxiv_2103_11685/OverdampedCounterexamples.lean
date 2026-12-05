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

public import Papers.arxiv_2103_11685.Characteristics

import TauCeti.Analysis.ODE.Gronwall

/-!
# Counterexamples to Literal Proposition 2.3

This module formalizes two explicit smooth bounded non-simple-wave counterexamples showing that
the literal printed statement of Proposition 2.3 (`\label{utv2.3}`, lines 492–496) in Olga S.
Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the relativistic model of cold
collisional plasma* (`arXiv:2103.11685`) fails unless one assumes both uniform positivity of the
initial electron density ($1 - E_0' \ge \delta > 0$) and boundedness of the first derivatives
$(P_0', E_0')$.

## Main declarations

* `Papers.arxiv_2103_11685.not_prop2_3_literal`: $(P_0, E_0) = (0, 2\sin\rho)$ is $C^\infty$,
  bounded, and not a simple wave, yet has negative initial electron density $1 - E_0'(0) = -1 < 0$
  and blows up in finite time for **every** $\nu > 0$.
* `Papers.arxiv_2103_11685.not_prop2_3_even_positive_density`: $(P_0, E_0) = (\sin(\rho^2), 0)$
  is $C^\infty$, bounded, non-simple-wave, and satisfies strictly positive initial electron density
  $1 - E_0' \equiv 1 > 0$ everywhere on $\mathbb{R}$, yet still blows up in finite time before
  $\theta = \frac{1}{2(1 + \nu)}$ for **every** $\nu > 0$ because $P_0'$ is unbounded.

## Source correspondence

* Section 3.1 (`\label{utv2.3}`, lines 492–496):
  - `Papers.arxiv_2103_11685.not_prop2_3_literal`
  - `Papers.arxiv_2103_11685.not_prop2_3_even_positive_density`

## Formalization Notes

Proposition 2.3 (`\label{utv2.3}`, lines 492–496) omits both uniform positivity of initial
electron density $1 - E_0'(\rho) \ge \delta > 0$ and uniform boundedness of $(P_0', E_0')$.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_11685

/-! ### Counterexamples refuting literal Proposition 2.3 -/

private lemma charP_charE_zero_of_init_zero (ν : ℝ) {P₀ E₀ : ℝ → ℝ} {ρ₀ : ℝ}
    (hP : P₀ ρ₀ = 0) (hE : E₀ ρ₀ = 0) (θ : ℝ) :
    charP ν P₀ E₀ ρ₀ θ = 0 ∧ charE ν P₀ E₀ ρ₀ θ = 0 := by
  have h0 := eq_charFlow_of_hasDerivAt (ν := ν) (P₀ := P₀) (E₀ := E₀) (ρ₀ := ρ₀)
    (P := fun _ ↦ 0) (E := fun _ ↦ 0) (ρ := fun _ ↦ ρ₀)
    hP.symm hE.symm rfl
    (fun _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ))
    (fun _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ))
    (fun _ ↦ by simpa using hasDerivAt_const _ ρ₀) θ
  exact ⟨h0.1.symm, h0.2.1.symm⟩

private lemma lin_osc_decay {ν : ℝ} (hν : 0 < ν) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ : ℝ}
    (hP : P₀ ρ₀ = 0) (hE : E₀ ρ₀ = 0) :
    Tendsto (charETilde ν P₀ E₀ ρ₀) atTop (𝓝 0) := by
  let c := ν / (2 * (1 + ν ^ 2))
  have hc_pos : 0 < c := div_pos hν (by positivity)
  let Pt := charPTilde ν P₀ E₀ ρ₀
  let Et := charETilde ν P₀ E₀ ρ₀
  let L : ℝ → ℝ := fun t ↦ Pt t ^ 2 + 2 * c * Pt t * Et t + (1 + c * ν) * Et t ^ 2
  let L' : ℝ → ℝ := fun t ↦ 2 * Pt t * (-Et t - ν * Pt t) +
    2 * c * ((-Et t - ν * Pt t) * Et t + Pt t ^ 2) + 2 * (1 + c * ν) * Et t * Pt t
  have hL_der : ∀ s ∈ Ici (0 : ℝ), HasDerivAt L (L' s) s := fun s _ ↦ by
    obtain ⟨hPt, hEt⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ s
    have hK1 : relCurvature (charP ν P₀ E₀ ρ₀ s) = 1 := by
      rw [(charP_charE_zero_of_init_zero ν hP hE s).1, relCurvature_zero]
    rw [hK1, one_mul] at hEt
    have hfun : (fun t ↦ 2 * c * Pt t * Et t) = fun t ↦ (2 * c) * (Pt t * Et t) :=
      funext fun _ ↦ by ring
    exact (((hPt.pow 2).add (hfun ▸ (hPt.mul hEt).const_mul (2 * c))).add
      ((hEt.pow 2).const_mul (1 + c * ν))).congr_deriv (by dsimp [L']; norm_num; ring)
  have hL_bounds : ∀ s, (1 / 2 : ℝ) * (Pt s ^ 2 + Et s ^ 2) ≤ L s ∧
      L s ≤ 2 * (Pt s ^ 2 + Et s ^ 2) := fun s ↦ by
    have hc_le4 : c ≤ 1 / 4 := by
      dsimp [c]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (ν - 1)]
    have habs1 : -(c * (Pt s ^ 2 + Et s ^ 2)) ≤ 2 * c * Pt s * Et s := by
      nlinarith [sq_nonneg (Pt s + Et s), hc_pos]
    have habs2 : 2 * c * Pt s * Et s ≤ c * (Pt s ^ 2 + Et s ^ 2) := by
      nlinarith [sq_nonneg (Pt s - Et s), hc_pos]
    have h1cν_hi : 1 + c * ν ≤ 3 / 2 := by
      dsimp [c]; rw [div_mul_eq_mul_div]
      have hle : ν * ν / (2 * (1 + ν ^ 2)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have h1cν_lo : 1 ≤ 1 + c * ν := le_add_of_nonneg_right (mul_nonneg hc_pos.le hν.le)
    dsimp [L]
    exact ⟨by nlinarith [sq_nonneg (Pt s), sq_nonneg (Et s)],
      by nlinarith [sq_nonneg (Pt s), sq_nonneg (Et s)]⟩
  have hL_le : ∀ s ∈ Ici (0 : ℝ), L' s ≤ -(c / 2) * L s := fun s _ ↦ by
    have h1ν : 1 + ν ^ 2 ≠ 0 := by positivity
    have hc_eq : ν - c = c + 2 * ν ^ 2 * c := by dsimp [c]; field_simp [h1ν]; ring
    have hcoeff : -2 * (ν - c) ≤ -2 * c := by nlinarith [sq_nonneg ν, hc_pos]
    rw [show L' s = -2 * (ν - c) * Pt s ^ 2 - 2 * c * Et s ^ 2 by dsimp [L']; ring]
    nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (Pt s)), (hL_bounds s).2]
  have hdecay : ∀ θ ≥ 0, Et θ ^ 2 ≤ 2 * L 0 * Real.exp (-(c / 2 * θ)) := fun θ hθ ↦ by
    have hd := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hL_der hL_le hθ
    simp only [sub_zero] at hd
    nlinarith [(hL_bounds θ).1, sq_nonneg (Pt θ)]
  have hexp0 : Tendsto (fun θ ↦ 2 * L 0 * Real.exp (-(c / 2 * θ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun θ ↦ Real.exp (-(c / 2 * θ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (by simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0))
    simpa using h1.const_mul (2 * L 0)
  exact tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
    (g := fun θ ↦ √(2 * L 0 * Real.exp (-(c / 2 * θ))))
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun θ hθ ↦ by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hdecay θ hθ))
    (by
      have hrt := (Real.continuous_sqrt.tendsto 0).comp hexp0
      rw [Real.sqrt_zero] at hrt
      exact hrt))

/-- First counterexample refuting literal Proposition 2.3: the $C^\infty$,
bounded, non-simple-wave initial data $P_0 = 0$, $E_0(\rho) = 2 \sin \rho$ has negative initial
electron density $1 - E_0'(0) = -1 < 0$ and blows up in finite time ($J(0, \theta_*) = 0$) for
**every** collision rate $\nu > 0$. -/
theorem not_prop2_3_literal :
    let P₀ : ℝ → ℝ := fun _ ↦ 0
    let E₀ : ℝ → ℝ := fun ρ ↦ 2 * Real.sin ρ
    ContDiff ℝ ∞ P₀ ∧ ContDiff ℝ ∞ E₀ ∧
    (∃ M, ∀ ρ, |P₀ ρ| ≤ M ∧ |E₀ ρ| ≤ M) ∧
    (∀ ν : ℝ, ¬ IsSimpleWaveData ν P₀ E₀) ∧
    ∀ ν > 0, ∃ θs > 0, charJacobian ν P₀ E₀ 0 θs = 0 ∧
      charETilde ν P₀ E₀ 0 θs ≠ 0 ∧
      ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Ici 0) P E := by
  intro P₀ E₀
  have hP₀ : ContDiff ℝ ∞ P₀ := contDiff_const
  have hE₀ : ContDiff ℝ ∞ E₀ := contDiff_const.mul Real.contDiff_sin
  have hE₀_der : ∀ ρ, HasDerivAt E₀ (2 * Real.cos ρ) ρ := fun ρ ↦
    (Real.hasDerivAt_sin ρ).const_mul 2
  refine ⟨hP₀, hE₀, ⟨2, fun ρ ↦ ⟨by simp [P₀], ?_⟩⟩, ?_, fun ν hν ↦ ?_⟩
  · simpa [E₀, abs_mul] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ρ) zero_le_two
  · intro ν hsw
    rw [isSimpleWaveData_iff] at hsw
    obtain ⟨w, -, hrel, -⟩ := hsw
    have hcomp := ((Real.hasDerivAt_sin 0).const_mul 2).unique
      ((hasDerivAt_const (0 : ℝ) (w 0)).congr_of_eventuallyEq
        (.of_forall fun r ↦ by simpa [P₀, E₀] using hrel r))
    norm_num at hcomp
  · have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le (by simp)
    have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le (by simp)
    have hP₀2 : ContDiff ℝ 2 P₀ := hP₀.of_le (by simp)
    have hE₀2 : ContDiff ℝ 2 E₀ := hE₀.of_le (by simp)
    have hlim := lin_osc_decay hν hP₀2 hE₀2 (ρ₀ := 0) rfl (by simp [E₀])
    have hJ_lim : Tendsto (charJacobian ν P₀ E₀ 0) atTop (𝓝 (-1)) := by
      have hfun : charJacobian ν P₀ E₀ 0 = fun t ↦ -1 + charETilde ν P₀ E₀ 0 t :=
        funext fun t ↦ by
          rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀1 hE₀1 0 t,
            (hE₀_der 0).deriv, Real.cos_zero]
          ring
      rw [hfun]
      simpa using tendsto_const_nhds.add hlim
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℝ)).and
      (hJ_lim.eventually (isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) < -(1 / 2)))))
    have hJT := hT T le_rfl
    have hJ_cont : ContinuousOn (charJacobian ν P₀ E₀ 0) (Icc 0 T) := fun t _ ↦
      (hasDerivAt_charJacobian (ν := ν) hP₀2 hE₀2 0 t).continuousAt.continuousWithinAt
    have hJ0 : charJacobian ν P₀ E₀ 0 0 = 1 := charJacobian_zero hP₀1 hE₀1 0
    obtain ⟨θs, hθs_mem, hθs_eq⟩ := intermediate_value_Icc' (by linarith : 0 ≤ T) hJ_cont
      ⟨(by linarith [hJT.2] : charJacobian ν P₀ E₀ 0 T ≤ 0), by rw [hJ0]; norm_num⟩
    have hθs_pos : 0 < θs := lt_of_le_of_ne hθs_mem.1 fun h ↦ by linarith [h.symm ▸ hθs_eq, hJ0]
    have hEt_val : charETilde ν P₀ E₀ 0 θs = 1 := by
      have hsub := charETilde_sub_charJacobian (ν := ν) hP₀1 hE₀1 0 θs
      rw [(hE₀_der 0).deriv, Real.cos_zero, hθs_eq] at hsub
      linarith
    refine ⟨θs, hθs_pos, hθs_eq, by rw [hEt_val]; norm_num, fun ⟨P, E, hsol⟩ ↦ ?_⟩
    exact not_isC1PlasmaSolution_of_charJacobian_eq_zero hP₀1 hE₀1 hθs_pos.le hθs_eq
      (Or.inr (by rw [hEt_val]; norm_num))
      ⟨P, E, hsol.mono (left_mem_Icc.2 hθs_pos.le) Icc_subset_Ici_self⟩

/-- Second counterexample refuting literal Proposition 2.3 even under strictly
positive electron density: the $C^\infty$, bounded, non-simple-wave initial data $P_0(\rho) =
\sin(\rho^2)$, $E_0(\rho) = 0$ satisfies $1 - E_0'(\rho) \equiv 1 > 0$ everywhere on $\mathbb{R}$,
yet blows up in finite time before $\theta = \frac{1}{2(1+\nu)}$ for **every** $\nu > 0$ because
$P_0'$ is unbounded. -/
theorem not_prop2_3_even_positive_density :
    let P₀ : ℝ → ℝ := fun ρ ↦ Real.sin (ρ ^ 2)
    let E₀ : ℝ → ℝ := fun _ ↦ 0
    ContDiff ℝ ∞ P₀ ∧ ContDiff ℝ ∞ E₀ ∧
    (∃ M, ∀ ρ, |P₀ ρ| ≤ M ∧ |E₀ ρ| ≤ M) ∧
    (∀ ρ, 0 < 1 - deriv E₀ ρ) ∧
    (∀ ν : ℝ, ¬ IsSimpleWaveData ν P₀ E₀) ∧
    ∀ ν > 0, ∃ ρ₀ : ℝ, ∃ θs ∈ Ioo 0 (1 / (2 * (1 + ν))),
      charJacobian ν P₀ E₀ ρ₀ θs = 0 ∧
      charETilde ν P₀ E₀ ρ₀ θs ≠ 0 ∧
      ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Ici 0) P E := by
  intro P₀ E₀
  have hP₀ : ContDiff ℝ ∞ P₀ := Real.contDiff_sin.comp (contDiff_id.pow 2)
  have hE₀ : ContDiff ℝ ∞ E₀ := contDiff_const
  have hP₀_der : ∀ ρ, HasDerivAt P₀ (2 * ρ * Real.cos (ρ ^ 2)) ρ := fun ρ ↦ by
    change HasDerivAt (fun x ↦ Real.sin (x ^ 2)) (2 * ρ * Real.cos (ρ ^ 2)) ρ
    refine (((Real.hasDerivAt_sin (ρ ^ 2)).comp ρ (hasDerivAt_pow 2 ρ)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_deriv ?_
    norm_num; ring
  refine ⟨hP₀, hE₀, ⟨1, fun ρ ↦ ⟨Real.abs_sin_le_one _, by simp [E₀]⟩⟩,
    fun ρ ↦ by simp [E₀], ?_, fun ν hν ↦ ?_⟩
  · intro ν hsw
    obtain ⟨w, hw_diff, hrel, hw_ode⟩ := (isSimpleWaveData_iff ν P₀ E₀).1 hsw
    let ρ₁ := √(Real.pi / 4)
    have hP4_pos : 0 < P₀ ρ₁ := by
      dsimp [P₀, ρ₁]; rw [Real.sq_sqrt (by positivity)]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hcomp := ((hw_diff (P₀ ρ₁)).hasDerivAt.comp ρ₁ (hP₀_der ρ₁)).deriv
    have h0 : (fun ρ ↦ w (P₀ ρ)) = fun _ ↦ 0 := funext fun ρ ↦ by
      simpa [E₀] using (hrel ρ).symm
    rw [show (fun x ↦ w (P₀ x)) = w ∘ P₀ from rfl] at h0
    rw [h0, deriv_const] at hcomp
    have hcos4 : Real.cos (ρ₁ ^ 2) ≠ 0 := by
      dsimp [ρ₁]; rw [Real.sq_sqrt (by positivity), Real.cos_pi_div_four]; positivity
    have hfac : 2 * ρ₁ * Real.cos (ρ₁ ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') hcos4
    have hdw : deriv w (P₀ ρ₁) = 0 := (mul_eq_zero.1 hcomp.symm).resolve_right hfac
    have hode1 := hw_ode ρ₁
    rw [hdw, mul_zero, zero_eq_neg, relVelocity_eq_zero_iff] at hode1
    exact hP4_pos.ne' hode1
  · obtain ⟨k, hk⟩ := exists_nat_gt ((2 * (1 + ν)) ^ 2 / Real.pi)
    let ρ₀ := √((2 * (k : ℝ) + 1) * Real.pi)
    have hρ₀_sq : ρ₀ ^ 2 = (2 * (k : ℝ) + 1) * Real.pi := Real.sq_sqrt (by positivity)
    have hP_at : P₀ ρ₀ = 0 := by
      dsimp [P₀]
      rw [hρ₀_sq, show (2 * (k : ℝ) + 1) * Real.pi = Real.pi + k * (2 * Real.pi) by ring]
      simp
    have hcos_at : Real.cos (ρ₀ ^ 2) = -1 := by
      rw [hρ₀_sq, show (2 * (k : ℝ) + 1) * Real.pi = Real.pi + k * (2 * Real.pi) by ring]
      simp
    have hβ_val : deriv P₀ ρ₀ = -(2 * ρ₀) := by rw [(hP₀_der ρ₀).deriv, hcos_at]; ring
    have hρ₀_gt : 2 * (1 + ν) < ρ₀ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (1 + ν))]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hk_lt : (2 * (1 + ν)) ^ 2 < (k : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).1 hk
      nlinarith [Real.pi_pos]
    let Pt := charPTilde ν P₀ E₀ ρ₀
    let Et := charETilde ν P₀ E₀ ρ₀
    have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le (by simp)
    have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le (by simp)
    have hP₀2 : ContDiff ℝ 2 P₀ := hP₀.of_le (by simp)
    have hE₀2 : ContDiff ℝ 2 E₀ := hE₀.of_le (by simp)
    have hK1 : ∀ t, relCurvature (charP ν P₀ E₀ ρ₀ t) = 1 := fun t ↦ by
      rw [(charP_charE_zero_of_init_zero ν hP_at rfl t).1, relCurvature_zero]
    have hEn_le : ∀ t ≥ 0, Pt t ^ 2 + Et t ^ 2 ≤ (2 * ρ₀) ^ 2 := fun t ht ↦ by
      have hder : ∀ s ∈ Icc 0 t, HasDerivAt (fun r ↦ Pt r ^ 2 + Et r ^ 2)
          (-2 * ν * Pt s ^ 2) s := fun s _ ↦ by
        obtain ⟨h1, h2⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀2 hE₀2 ρ₀ s
        rw [hK1 s, one_mul] at h2
        exact ((h1.pow 2).add (h2.pow 2)).congr_deriv (by ring)
      have hanti : AntitoneOn (fun r ↦ Pt r ^ 2 + Et r ^ 2) (Icc 0 t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
          (fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [(hder s (interior_subset hs)).deriv]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have h0 := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
      have heq0 : Pt 0 ^ 2 + Et 0 ^ 2 = (2 * ρ₀) ^ 2 := by
        simp [Pt, Et, hβ_val, E₀]
      linarith
    have hPt_le_step : ∀ t ∈ Icc 0 (1 / (2 * (1 + ν))), Pt t ≤ -ρ₀ := fun t ht ↦ by
      have hbd : ∀ s ∈ Icc 0 t, deriv Pt s ≤ 2 * ρ₀ * (1 + ν) := fun s hs ↦ by
        obtain ⟨h1, -⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀2 hE₀2 ρ₀ s
        rw [h1.deriv]
        have hs_n : 0 ≤ s := hs.1
        have hsq := hEn_le s hs_n
        have hEt_bd : |Et s| ≤ 2 * ρ₀ :=
          le_of_sq_le_sq (by nlinarith [sq_abs (Et s), sq_nonneg (Pt s)]) (by positivity)
        have hPt_bd : |Pt s| ≤ 2 * ρ₀ :=
          le_of_sq_le_sq (by nlinarith [sq_abs (Pt s), sq_nonneg (Et s)]) (by positivity)
        have hEt_lo := (abs_le.1 hEt_bd).1
        have hPt_lo := (abs_le.1 hPt_bd).1
        nlinarith
      have hanti : AntitoneOn (fun s ↦ Pt s - 2 * ρ₀ * (1 + ν) * s) (Icc 0 t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
          (fun s _ ↦ ((hasDerivAt_charPTilde_charETilde (ν := ν) hP₀2 hE₀2 ρ₀ s).1.sub
            ((hasDerivAt_id s).const_mul (2 * ρ₀ * (1 + ν)))).continuousAt.continuousWithinAt)
          (fun s _ ↦ ((hasDerivAt_charPTilde_charETilde (ν := ν) hP₀2 hE₀2 ρ₀ s).1.sub
            ((hasDerivAt_id s).const_mul
              (2 * ρ₀ * (1 + ν)))).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            have hs_icc := interior_subset hs
            have hd : HasDerivAt (fun x ↦ Pt x - 2 * ρ₀ * (1 + ν) * x)
                (deriv Pt s - 2 * ρ₀ * (1 + ν)) s := by
              have h1 := (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀2 hE₀2 ρ₀ s).1
              have hd0 := (h1.sub ((hasDerivAt_id s).const_mul (2 * ρ₀ * (1 + ν))))
              exact (hd0.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
                (by rw [h1.deriv]; ring)
            rw [hd.deriv]
            linarith [hbd s hs_icc]
      have hm := hanti (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1
      dsimp only at hm
      have h0 : Pt 0 - 2 * ρ₀ * (1 + ν) * 0 = -2 * ρ₀ := by simp [Pt, hβ_val]
      have hle : 2 * ρ₀ * (1 + ν) * t ≤ ρ₀ := by
        have := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * ρ₀ * (1 + ν))
        have h_cancel : 2 * ρ₀ * (1 + ν) * (1 / (2 * (1 + ν))) = ρ₀ := by
          field_simp [(by positivity : 1 + ν ≠ 0)]
        linarith
      linarith
    let T := 1 / (2 * (1 + ν))
    have hT_pos : 0 < T := by positivity
    have hEt_at_T : Et T ≤ -(ρ₀ * T) := by
      have hanti : AntitoneOn (fun s ↦ Et s + ρ₀ * s) (Icc 0 T) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
          (fun s _ ↦ ((hasDerivAt_charPTilde_charETilde (ν := ν) hP₀2 hE₀2 ρ₀ s).2.add
            ((hasDerivAt_id s).const_mul ρ₀)).continuousAt.continuousWithinAt)
          (fun s _ ↦ ((hasDerivAt_charPTilde_charETilde (ν := ν) hP₀2 hE₀2 ρ₀ s).2.add
            ((hasDerivAt_id s).const_mul ρ₀)).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            have hs_icc := interior_subset hs
            obtain ⟨-, h2⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀2 hE₀2 ρ₀ s
            rw [hK1 s, one_mul] at h2
            have hd : HasDerivAt (fun x ↦ Et x + ρ₀ * x) (Pt s + ρ₀) s :=
              ((h2.add ((hasDerivAt_id s).const_mul ρ₀)).congr_of_eventuallyEq
                (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
            rw [hd.deriv]
            linarith [hPt_le_step s hs_icc]
      have hm := hanti (left_mem_Icc.2 hT_pos.le) (right_mem_Icc.2 hT_pos.le) hT_pos.le
      dsimp only at hm
      have h0 : Et 0 + ρ₀ * 0 = 0 := by simp [Et, E₀]
      linarith
    have hJT_neg : charJacobian ν P₀ E₀ ρ₀ T < 0 := by
      rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀1 hE₀1 ρ₀ T]
      have hE0' : deriv E₀ ρ₀ = 0 := by simp [E₀]
      have h1_lt : 1 < ρ₀ * T := by
        dsimp [T]; rw [mul_one_div, lt_div_iff₀ (by positivity)]
        linarith
      linarith
    have hJ_cont : ContinuousOn (charJacobian ν P₀ E₀ ρ₀) (Icc 0 T) := fun t _ ↦
      (hasDerivAt_charJacobian (ν := ν) hP₀2 hE₀2 ρ₀ t).continuousAt.continuousWithinAt
    have hJ0 : charJacobian ν P₀ E₀ ρ₀ 0 = 1 := charJacobian_zero hP₀1 hE₀1 ρ₀
    obtain ⟨θs, hθs_mem, hθs_eq⟩ := intermediate_value_Icc' hT_pos.le hJ_cont
      ⟨hJT_neg.le, by rw [hJ0]; norm_num⟩
    have hθs_pos : 0 < θs := lt_of_le_of_ne hθs_mem.1 fun h ↦ by linarith [h.symm ▸ hθs_eq, hJ0]
    have hθs_lt : θs < T := lt_of_le_of_ne hθs_mem.2 fun h ↦ by linarith [h.symm ▸ hθs_eq, hJT_neg]
    have hEt_val : charETilde ν P₀ E₀ ρ₀ θs = -1 := by
      have hsub := charETilde_sub_charJacobian (ν := ν) hP₀1 hE₀1 ρ₀ θs
      have hE0' : deriv E₀ ρ₀ = 0 := by simp [E₀]
      change charETilde ν P₀ E₀ ρ₀ θs - charJacobian ν P₀ E₀ ρ₀ θs = deriv E₀ ρ₀ - 1 at hsub
      linarith
    refine ⟨ρ₀, θs, ⟨hθs_pos, hθs_lt⟩, hθs_eq, by rw [hEt_val]; norm_num, fun ⟨P, E, hsol⟩ ↦ ?_⟩
    exact not_isC1PlasmaSolution_of_charJacobian_eq_zero hP₀1 hE₀1 hθs_pos.le hθs_eq
      (Or.inr (by rw [hEt_val]; norm_num))
      ⟨P, E, hsol.mono (left_mem_Icc.2 hθs_pos.le) Icc_subset_Ici_self⟩

end Papers.arxiv_2103_11685

end

end
