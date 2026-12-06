module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Usman A. Gillani, Rehana Rahim, Khalid
   Saifullah, "The non-Kerr black hole with acceleration", arXiv:2106.02095 (v1),
   https://arxiv.org/abs/2106.02095, DOI: https://doi.org/10.1140/epjc/s10052-021-09641-4.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2106_02095.HorizonTopology
public import Papers.arxiv_2106_02095.SpacetimeGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ergosphere, Redshift, and `(r, ε)` Parameter Regimes (Figs. 2, 3, 5, 6)

Formal verification of the charged and uncharged ergosphere configurations (Figs. `2` and `5`) and
equatorial `(r, ε)` horizon/redshift/singularity curves and turning-point thresholds (Figs. `3` and
`6`) from Section 2 of Gillani, Rahim, and Saifullah, *The non-Kerr black hole with acceleration*,
`arXiv:2106.02095v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2106_02095.chgegro1_spherical_horizon`,
  `Papers.arxiv_2106_02095.chgegro1_ergosphere`,
  `Papers.arxiv_2106_02095.chgegro2_spherical_horizon`,
  `Papers.arxiv_2106_02095.chgegro2_ergosphere`,
  `Papers.arxiv_2106_02095.not_isConnected_chergo3_horizon`,
  `Papers.arxiv_2106_02095.chergo3_outer_redshift_and_ergosphere`: Fig. `2`
  charged spherical-horizon ergospheres (`chgegro1`, `chgegro2`) and outer redshift enclosing two
  disconnected horizon lobes (`chergo3`).
* `Papers.arxiv_2106_02095.nchgegro1_spherical_horizon`,
  `Papers.arxiv_2106_02095.nchgegro1_ergosphere`,
  `Papers.arxiv_2106_02095.nchgegro2_spherical_horizon`,
  `Papers.arxiv_2106_02095.nchgegro2_ergosphere`,
  `Papers.arxiv_2106_02095.not_isConnected_nchgegro3_horizon`,
  `Papers.arxiv_2106_02095.nchgegro3_outer_redshift_and_ergosphere`: Fig. `5`
  uncharged spherical-horizon ergospheres (`nchgegro1`, `nchgegro2`) and outer redshift enclosing
  two disconnected horizon lobes (`nchgegro3`).
* `Papers.arxiv_2106_02095.fig3_fig6_redshift_unique_and_triple_intersection`,
  `Papers.arxiv_2106_02095.fig3_fig6_a_half_turning_point`,
  `Papers.arxiv_2106_02095.fig3_fig6_a_three_quarters_turning_point`,
  `Papers.arxiv_2106_02095.fig3_fig6_a_nine_tenths_turning_point`: Figs. `3`
  and `6` `(r, ε)` triple intersection and turning-point horizon-absence
  theorems for `a ∈ {1/2, 3/4, 9/10}`, `α = 9/1000`, `q ∈ [0, 1/100000]`.

## Source correspondence

* `ThermoAccNkerr_v10.tex` (`arXiv:2106.02095v1`):
  - Sec. 2.1, Fig. `2` (`chgegro1.pdf`, `chgegro2.pdf`, `chergo3.pdf`) and Fig. `3`
    (`chargredshift1.pdf`--`chargredshift3.pdf`).
  - Sec. 2.2, Fig. `5` (`nchgegro1.pdf`--`nchgegro3.pdf`) and Fig. `6`
    (`redshift1.pdf`--`redshift3.pdf`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_02095

open Metric Set

/-! ### 1. Shared Analytic and Topological Helpers -/

private lemma continuousOn_horizonFn_r_eg {M a q α ε lo hi θ : ℝ} (hlo : 0 < lo) :
    ContinuousOn (fun r ↦ horizonFn M a q α ε r θ) (Set.Icc lo hi) := by
  have hQ : Continuous (fun r : ℝ ↦ radialMetricPoly M a q α r) := by
    simp only [radialMetricPoly_def]; fun_prop
  have hrho : Continuous (fun r : ℝ ↦ rhoSq a r θ) := by
    simp only [rhoSq_def]; fun_prop
  have hrho_ne : ∀ r ∈ Set.Icc lo hi, (rhoSq a r θ) ^ 2 ≠ 0 := fun r hr ↦
    pow_ne_zero 2 (rhoSq_pos_of_ne_zero (hlo.trans_le hr.1).ne').ne'
  have hh : ContinuousOn (fun r : ℝ ↦ deformFn M a ε r θ) (Set.Icc lo hi) := by
    simp only [deformFn_def]
    exact (continuous_const.mul continuous_id).continuousOn.div
      (hrho.pow 2).continuousOn hrho_ne
  have hfun : (fun r ↦ horizonFn M a q α ε r θ) =
      fun r ↦ radialMetricPoly M a q α r + a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2 := by
    ext r; exact horizonFn_def M a q α ε r θ
  rw [hfun]
  exact hQ.continuousOn.add ((continuousOn_const.mul hh).mul continuousOn_const)

private lemma continuous_redshiftFn_r_eg (M a q α θ : ℝ) :
    Continuous (fun r ↦ redshiftFn M a q α r θ) := by
  have hf : (fun r ↦ redshiftFn M a q α r θ) = fun r ↦
      (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2) -
        a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2 := by
    ext r; rw [redshiftFn_def, radialMetricPoly_def]
  rw [hf]; fun_prop

private lemma exists_horizon_Ioo_neg_pos_eg {M a q α ε lo hi θ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi)
    (h1 : horizonFn M a q α ε lo θ < 0) (h2 : 0 < horizonFn M a q α ε hi θ) :
    ∃ rp ∈ Set.Ioo lo hi, horizonFn M a q α ε rp θ = 0 := by
  rcases intermediate_value_Icc hlt.le (continuousOn_horizonFn_r_eg hlo) ⟨h1.le, h2.le⟩ with
    ⟨rp, hmem, hrp⟩
  refine ⟨rp, ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩, hrp⟩
  · intro heq; subst heq; linarith
  · intro heq; subst heq; linarith

private lemma exists_redshift_Ioo_neg_pos_eg {M a q α lo hi θ : ℝ} (hlt : lo < hi)
    (h1 : redshiftFn M a q α lo θ < 0) (h2 : 0 < redshiftFn M a q α hi θ) :
    ∃ rinf ∈ Set.Ioo lo hi, redshiftFn M a q α rinf θ = 0 := by
  rcases intermediate_value_Icc hlt.le (continuous_redshiftFn_r_eg M a q α θ).continuousOn
      ⟨h1.le, h2.le⟩ with ⟨rinf, hmem, hrinf⟩
  refine ⟨rinf, ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩, hrinf⟩
  · intro heq; subst heq; linarith
  · intro heq; subst heq; linarith

private lemma horizonFn_equatorial_eq_eg {M a q α ε r : ℝ} (hr : r ≠ 0) :
    horizonFn M a q α ε r (Real.pi / 2) =
      (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2) +
        a ^ 2 * ε * M ^ 3 / r ^ 3 := by
  rw [horizonFn_def, radialMetricPoly_def, deformFn_def, rhoSq_def, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  field_simp [hr]
  ring

private lemma redshiftFn_equatorial_eq_eg (M a q α r : ℝ) :
    redshiftFn M a q α r (Real.pi / 2) =
      (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2) - a ^ 2 := by
  rw [redshiftFn_def, radialMetricPoly_def, polarMetricPoly_def, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  ring

private lemma horizonFn_pos_of_Q_pos_eg {M a q α ε r θ : ℝ}
    (hQ : 0 < radialMetricPoly M a q α r) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hr : 0 < r) :
    0 < horizonFn M a q α ε r θ := by
  rw [horizonFn_def]
  have hh : 0 ≤ a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2 := by
    rw [deformFn_def]; positivity
  linarith

private lemma horizonFn_pos_on_band_eg {a q α ε lo hi cQ r θ : ℝ}
    (hlo : 0 < lo) (hr : r ∈ Set.Icc lo hi) (hθ : |Real.cos θ| ≤ 1 / 10)
    (hαhi : 0 ≤ 1 - α ^ 2 * hi ^ 2)
    (hdelta : cQ ≤ a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2) (hcQ : cQ ≤ 0)
    (hε0 : 0 ≤ ε)
    (hbound : 0 < cQ * (1 - α ^ 2 * lo ^ 2) +
      a ^ 2 * (ε * lo / (hi ^ 2 + a ^ 2 * (1 / 100)) ^ 2) * (99 / 100)) :
    0 < horizonFn 1 a q α ε r θ := by
  have hc2 : Real.cos θ ^ 2 ≤ 1 / 100 := by
    have h1 := sq_le_sq' (abs_le.mp hθ).1 (abs_le.mp hθ).2
    nlinarith
  have hs2 : 99 / 100 ≤ Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hQ_lb : cQ * (1 - α ^ 2 * lo ^ 2) ≤ radialMetricPoly 1 a q α r := by
    rw [radialMetricPoly_def]
    have h1 : 1 - α ^ 2 * r ^ 2 ≤ 1 - α ^ 2 * lo ^ 2 := by
      have : lo ^ 2 ≤ r ^ 2 := by nlinarith [hr.1]
      nlinarith [sq_nonneg α]
    have h0 : 0 ≤ 1 - α ^ 2 * r ^ 2 := by
      have : r ^ 2 ≤ hi ^ 2 := by nlinarith [hr.1, hr.2]
      nlinarith [sq_nonneg α]
    exact (mul_le_mul_of_nonpos_left h1 hcQ).trans (mul_le_mul_of_nonneg_right hdelta h0)
  have hρ_pos : 0 < rhoSq a r θ := rhoSq_pos_of_ne_zero (hlo.trans_le hr.1).ne'
  have hρ_ub : rhoSq a r θ ≤ hi ^ 2 + a ^ 2 * (1 / 100) := by
    rw [rhoSq_def]
    have hr2 : r ^ 2 ≤ hi ^ 2 := by nlinarith [hr.1, hr.2]
    linarith [mul_le_mul_of_nonneg_left hc2 (sq_nonneg a)]
  have hρ2_ub : (rhoSq a r θ) ^ 2 ≤ (hi ^ 2 + a ^ 2 * (1 / 100)) ^ 2 := by nlinarith [hρ_pos.le]
  have hdef_lb : ε * lo / (hi ^ 2 + a ^ 2 * (1 / 100)) ^ 2 ≤ deformFn 1 a ε r θ := by
    rw [deformFn_def, one_pow, mul_one]
    have hnum : ε * lo ≤ ε * r := mul_le_mul_of_nonneg_left hr.1 hε0
    have hden_pos : 0 < (rhoSq a r θ) ^ 2 := pow_pos hρ_pos 2
    exact (div_le_div_of_nonneg_left (mul_nonneg hε0 hlo.le) hden_pos hρ2_ub).trans
      (div_le_div_of_nonneg_right hnum hden_pos.le)
  have hdef_nn : 0 ≤ ε * lo / (hi ^ 2 + a ^ 2 * (1 / 100)) ^ 2 := by positivity
  have hterm_lb : a ^ 2 * (ε * lo / (hi ^ 2 + a ^ 2 * (1 / 100)) ^ 2) * (99 / 100) ≤
      a ^ 2 * deformFn 1 a ε r θ * Real.sin θ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdef_lb (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 99 / 100)
    have h3 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg (sq_nonneg a) (hdef_nn.trans hdef_lb))
    exact h2.trans h3
  rw [horizonFn_def]
  linarith

private lemma not_isPreconnected_horizonSurface3D_gap_eg
    {M a q α ε rMin rMax : ℝ} (hrMin : 0 ≤ rMin)
    (hgap : ∀ r ∈ Set.Ioo rMin rMax, ∀ θ : ℝ, Real.cos θ = 0 →
      horizonFn M a q α ε r θ ≠ 0)
    (hnorth : ∃ r ∈ Set.Ioo rMin rMax, horizonFn M a q α ε r 0 = 0)
    (hsouth : ∃ r ∈ Set.Ioo rMin rMax, horizonFn M a q α ε r Real.pi = 0) :
    ¬ IsPreconnected (horizonSurface3D M a q α ε rMin rMax) := by
  intro hpre
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {p | 0 < p 2}
  let V : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 2 < 0}
  have hU : IsOpen U := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous
  have hV : IsOpen V := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous continuous_const
  have hcov : horizonSurface3D M a q α ε rMin rMax ⊆ U ∪ V := by
    intro p hp
    rw [mem_horizonSurface3D_iff] at hp
    rcases hp with ⟨r, hr, θ, _, φ, hH0, rfl⟩
    have hp2_ne : (sphericalToCartesian r θ φ) 2 ≠ 0 := by
      rw [sphericalToCartesian_two]
      exact mul_ne_zero (hrMin.trans_lt hr.1).ne' fun hcos ↦ hgap r hr θ hcos hH0
    exact (lt_or_gt_of_ne hp2_ne).symm
  obtain ⟨r₁, hr₁, hH₁⟩ := hnorth
  obtain ⟨r₂, hr₂, hH₂⟩ := hsouth
  have hneU : (horizonSurface3D M a q α ε rMin rMax ∩ U).Nonempty :=
    ⟨sphericalToCartesian r₁ 0 0,
      mem_horizonSurface3D_iff.mpr ⟨r₁, hr₁, 0, ⟨le_rfl, Real.pi_nonneg⟩, 0, hH₁, rfl⟩,
      by simp [U, hrMin.trans_lt hr₁.1]⟩
  have hneV : (horizonSurface3D M a q α ε rMin rMax ∩ V).Nonempty :=
    ⟨sphericalToCartesian r₂ Real.pi 0,
      mem_horizonSurface3D_iff.mpr
        ⟨r₂, hr₂, Real.pi, ⟨Real.pi_nonneg, le_rfl⟩, 0, hH₂, rfl⟩,
      by simp [V, hrMin.trans_lt hr₂.1]⟩
  obtain ⟨p, -, hpU, hpV⟩ := hpre U V hU hV hcov hneU hneV
  exact lt_asymm (show (0 : ℝ) < p 2 from hpU) (show p 2 < 0 from hpV)

private lemma hasDerivAt_horizonFnCos_eg (M a q α ε c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x ↦ horizonFnCos M a q α ε x c)
      (2 * (r - M) * (1 - α ^ 2 * r ^ 2) -
        2 * α ^ 2 * r * (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) +
        a ^ 2 * ε * M ^ 3 * (1 - c ^ 2) * (a ^ 2 * c ^ 2 - 3 * r ^ 2) /
          (r ^ 2 + a ^ 2 * c ^ 2) ^ 3) r := by
  have hρ_pos : 0 < r ^ 2 + a ^ 2 * c ^ 2 := by
    have : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
    linarith [mul_nonneg (sq_nonneg a) (sq_nonneg c)]
  have h0 : HasDerivAt (fun x : ℝ ↦ (2 * M) * x) (2 * M) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * M)
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun x : ℝ ↦ a ^ 2 + q ^ 2 - 2 * M * x + x ^ 2) (-2 * M + 2 * r) r :=
    (((hasDerivAt_const r (a ^ 2 + q ^ 2)).fun_sub h0).fun_add hp).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - α ^ 2 * x ^ 2) (-2 * α ^ 2 * r) r :=
    ((hasDerivAt_const r 1).fun_sub (hp.const_mul (α ^ 2))).congr_deriv (by ring)
  have hQ : HasDerivAt (fun x : ℝ ↦ radialMetricPoly M a q α x)
      (2 * (r - M) * (1 - α ^ 2 * r ^ 2) -
        2 * α ^ 2 * r * (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2)) r := by
    have hfun : (fun x : ℝ ↦ radialMetricPoly M a q α x) =
        fun x ↦ (a ^ 2 + q ^ 2 - 2 * M * x + x ^ 2) * (1 - α ^ 2 * x ^ 2) := by
      ext x; exact radialMetricPoly_def M a q α x
    rw [hfun]
    exact (h1.fun_mul h2).congr_deriv (by ring)
  have hρ : HasDerivAt (fun x : ℝ ↦ x ^ 2 + a ^ 2 * c ^ 2) (2 * r) r :=
    (hp.fun_add (hasDerivAt_const r (a ^ 2 * c ^ 2))).congr_deriv (by ring)
  have hρ2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + a ^ 2 * c ^ 2) ^ 2)
      (4 * r * (r ^ 2 + a ^ 2 * c ^ 2)) r :=
    (hρ.pow 2).congr_deriv (by ring)
  have hnum : HasDerivAt (fun x : ℝ ↦ ε * M ^ 3 * x) (ε * M ^ 3) r := by
    simpa using (hasDerivAt_id r).const_mul (ε * M ^ 3)
  have hdiv : HasDerivAt (fun x : ℝ ↦ ε * M ^ 3 * x / (x ^ 2 + a ^ 2 * c ^ 2) ^ 2)
      ((ε * M ^ 3 * (r ^ 2 + a ^ 2 * c ^ 2) ^ 2 -
          ε * M ^ 3 * r * (4 * r * (r ^ 2 + a ^ 2 * c ^ 2))) /
        ((r ^ 2 + a ^ 2 * c ^ 2) ^ 2) ^ 2) r :=
    hnum.div hρ2 (pow_ne_zero 2 hρ_pos.ne')
  have hterm : HasDerivAt
      (fun x : ℝ ↦ a ^ 2 * (ε * M ^ 3 * x / (x ^ 2 + a ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2))
      (a ^ 2 * ε * M ^ 3 * (1 - c ^ 2) * (a ^ 2 * c ^ 2 - 3 * r ^ 2) /
        (r ^ 2 + a ^ 2 * c ^ 2) ^ 3) r := by
    refine ((hdiv.const_mul (a ^ 2)).mul_const (1 - c ^ 2)).congr_deriv ?_
    field_simp [hρ_pos.ne']; ring
  have hfun : (fun x ↦ horizonFnCos M a q α ε x c) =
      fun x ↦ radialMetricPoly M a q α x +
        a ^ 2 * (ε * M ^ 3 * x / (x ^ 2 + a ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) := by
    ext x; exact horizonFnCos_def M a q α ε x c
  rw [hfun]
  exact hQ.fun_add hterm

private lemma continuousOn_horizonFnCos_r_eg (M a q α ε c rMin rMax : ℝ) (hr0 : 0 < rMin) :
    ContinuousOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax) := fun _ hr ↦
  (hasDerivAt_horizonFnCos_eg M a q α ε c (hr0.trans_le hr.1)).continuousAt.continuousWithinAt

private lemma neg_deform_spherical_horizon_package {a q α ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (haq : a ^ 2 + q ^ 2 ≤ 81 / 100)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 10) (hε : ε ≤ 0)
    (hhi : 0 < (a ^ 2 + q ^ 2) * (1 - α ^ 2 * 2 ^ 2) + a ^ 2 * ε * 2 / 4 ^ 2) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        horizonSurface3D 1 a q α ε 1 2) ∧
      IsConnected (horizonSurface3D 1 a q α ε 1 2) ∧
      IsCompact (horizonSurface3D 1 a q α ε 1 2) := by
  have hneg_Icc : ∀ r ∈ Set.Icc (1 : ℝ) (7 / 5), ∀ θ : ℝ,
      horizonFn 1 a q α ε r θ < 0 := by
    intro r hr θ
    rw [horizonFn_def, radialMetricPoly_def, deformFn_def]
    have hdelta : a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2 ≤ -3 / 100 := by nlinarith [hr.1, hr.2]
    have h1a : 0 < 1 - α ^ 2 * r ^ 2 := by nlinarith [hr.1, hr.2]
    have hQ := mul_neg_of_neg_of_pos (lt_of_le_of_lt hdelta (by norm_num)) h1a
    have hr_pos : 0 < r := by linarith [hr.1]
    have hdef : a ^ 2 * (ε * 1 ^ 3 * r / (rhoSq a r θ) ^ 2) * Real.sin θ ^ 2 ≤ 0 := by
      have hdiv : ε * 1 ^ 3 * r / (rhoSq a r θ) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hdiv) (sq_nonneg _)
    linarith
  have hsurf : horizonSurface3D 1 a q α ε 1 2 = horizonSurface3D 1 a q α ε (7 / 5) 2 := by
    ext p
    simp only [mem_horizonSurface3D_iff]
    constructor
    · rintro ⟨r, hr, θ, hθ, φ, hH, rfl⟩
      refine ⟨r, ⟨?_, hr.2⟩, θ, hθ, φ, hH, rfl⟩
      by_contra hle; push Not at hle
      have := hneg_Icc r ⟨hr.1.le, hle⟩ θ
      linarith
    · rintro ⟨r, hr, θ, hθ, φ, hH, rfl⟩
      exact ⟨r, ⟨by linarith [hr.1], hr.2⟩, θ, hθ, φ, hH, rfl⟩
  have hlo_b : ∀ c ∈ Set.Icc (-1 : ℝ) 1, horizonFnCos 1 a q α ε (7 / 5) c < 0 := by
    intro c hc
    rw [horizonFnCos_def, radialMetricPoly_def]
    have hQ : (a ^ 2 + q ^ 2 - 2 * 1 * (7 / 5) + (7 / 5) ^ 2) *
        (1 - α ^ 2 * (7 / 5) ^ 2) < 0 := by
      have h1 : a ^ 2 + q ^ 2 - 2 * 1 * (7 / 5) + (7 / 5) ^ 2 < 0 := by nlinarith
      have h2 : 0 < 1 - α ^ 2 * (7 / 5) ^ 2 := by nlinarith
      exact mul_neg_of_neg_of_pos h1 h2
    have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have hdef : a ^ 2 * (ε * 1 ^ 3 * (7 / 5) /
        ((7 / 5 : ℝ) ^ 2 + a ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a)
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _))) h1mc2
    linarith
  have hhi_b : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < horizonFnCos 1 a q α ε 2 c := by
    intro c hc
    rw [horizonFnCos_def, radialMetricPoly_def]
    have hQ_eq : a ^ 2 + q ^ 2 - 2 * 1 * 2 + 2 ^ 2 = a ^ 2 + q ^ 2 := by ring
    have h1mc2_le : 1 - c ^ 2 ≤ 1 := by linarith [sq_nonneg c]
    have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have hden_lb : (4 : ℝ) ^ 2 ≤ (2 ^ 2 + a ^ 2 * c ^ 2) ^ 2 := by
      have : (4 : ℝ) ≤ 2 ^ 2 + a ^ 2 * c ^ 2 := by
        linarith [mul_nonneg (sq_nonneg a) (sq_nonneg c)]
      nlinarith
    have hdef_lb : a ^ 2 * ε * 2 / 4 ^ 2 ≤
        a ^ 2 * (ε * 1 ^ 3 * 2 / ((2 : ℝ) ^ 2 + a ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) := by
      have hdiv_ge : ε * 2 / 4 ^ 2 ≤ ε * 1 ^ 3 * 2 / ((2 : ℝ) ^ 2 + a ^ 2 * c ^ 2) ^ 2 := by
        have h1 : 0 ≤ -ε * 2 := by linarith
        have hle := div_le_div_of_nonneg_left h1 (by norm_num : (0 : ℝ) < 4 ^ 2) hden_lb
        have heq1 : (-ε * 2) / ((2 : ℝ) ^ 2 + a ^ 2 * c ^ 2) ^ 2 =
            -(ε * 1 ^ 3 * 2 / ((2 : ℝ) ^ 2 + a ^ 2 * c ^ 2) ^ 2) := by ring
        have heq2 : (-ε * 2) / (4 : ℝ) ^ 2 = -(ε * 2 / 4 ^ 2) := by ring
        linarith only [hle, heq1, heq2]
      have h1 : a ^ 2 * (ε * 2 / 4 ^ 2) ≤
          a ^ 2 * (ε * 1 ^ 3 * 2 / ((2 : ℝ) ^ 2 + a ^ 2 * c ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv_ge (sq_nonneg a)
      have hnonpos : a ^ 2 * (ε * 1 ^ 3 * 2 / ((2 : ℝ) ^ 2 + a ^ 2 * c ^ 2) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
      nlinarith
    rw [hQ_eq]
    linarith
  have hmono : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos 1 a q α ε r c) (Set.Icc (7 / 5) 2) := by
    intro c hc
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (continuousOn_horizonFnCos_r_eg 1 a q α ε c (7 / 5) 2 (by norm_num))
      (f' := fun r ↦ 2 * (r - 1) * (1 - α ^ 2 * r ^ 2) -
        2 * α ^ 2 * r * (a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2) +
        a ^ 2 * ε * 1 ^ 3 * (1 - c ^ 2) * (a ^ 2 * c ^ 2 - 3 * r ^ 2) /
          (r ^ 2 + a ^ 2 * c ^ 2) ^ 3)
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr
      exact (hasDerivAt_horizonFnCos_eg 1 a q α ε c (by linarith [hr.1])).hasDerivWithinAt
    · rw [interior_Icc] at hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
      have ha2c2 : a ^ 2 * c ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg c]
      have h1mc2 : 0 ≤ 1 - c ^ 2 := by linarith
      have hdiff_c : a ^ 2 * c ^ 2 - 3 * r ^ 2 ≤ 0 := by nlinarith [hr.1]
      have hρ_pos : 0 < r ^ 2 + a ^ 2 * c ^ 2 := by
        have : 0 < r ^ 2 := by nlinarith [hr.1]
        linarith [mul_nonneg (sq_nonneg a) (sq_nonneg c)]
      have hnum_nn : 0 ≤ a ^ 2 * ε * 1 ^ 3 * (1 - c ^ 2) * (a ^ 2 * c ^ 2 - 3 * r ^ 2) := by
        have h1 : a ^ 2 * ε * 1 ^ 3 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hε)
            (by norm_num)
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h1 h1mc2) hdiff_c
      have hdef_nn : 0 ≤ a ^ 2 * ε * 1 ^ 3 * (1 - c ^ 2) * (a ^ 2 * c ^ 2 - 3 * r ^ 2) /
          (r ^ 2 + a ^ 2 * c ^ 2) ^ 3 :=
        div_nonneg hnum_nn (pow_nonneg hρ_pos.le 3)
      have hα2 : α ^ 2 ≤ 1 / 100 := by nlinarith
      have hr2 : r ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2]
      have ht1 : 2 * (2 / 5 : ℝ) * (96 / 100) ≤ 2 * (r - 1) * (1 - α ^ 2 * r ^ 2) := by
        have h1 : (2 / 5 : ℝ) ≤ r - 1 := by linarith [hr.1]
        have h2 : (96 / 100 : ℝ) ≤ 1 - α ^ 2 * r ^ 2 := by nlinarith
        nlinarith
      have ht2 : 2 * α ^ 2 * r * (a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2) ≤
          2 * (1 / 100 : ℝ) * 2 * (81 / 100) := by
        have hdelta_ub : a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2 ≤ 81 / 100 := by nlinarith [hr.1, hr.2]
        have hr_le : r ≤ 2 := hr.2.le
        have hr_nn : 0 ≤ 2 * α ^ 2 * r := by positivity
        calc 2 * α ^ 2 * r * (a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2)
            ≤ 2 * α ^ 2 * r * (81 / 100) := mul_le_mul_of_nonneg_left hdelta_ub hr_nn
          _ ≤ 2 * (1 / 100) * 2 * (81 / 100) := by nlinarith
      linarith
  rw [hsurf]
  exact ⟨⟨horizonSurface3DSphereHomeomorph (by norm_num) (by norm_num) hlo_b hhi_b hmono⟩,
    isConnected_horizonSurface3D_of_strictMono (by norm_num) (by norm_num) hlo_b hhi_b hmono,
    isCompact_horizonSurface3D_of_strictMono (by norm_num) (by norm_num) hlo_b hhi_b hmono⟩

private lemma equatorial_ergo_and_exterior_eg {M a q α ε rlo rhi r0 : ℝ}
    (hr : rlo < rhi) (hr0 : 0 < r0)
    (hR_lo : (a ^ 2 + q ^ 2 - 2 * M * rlo + rlo ^ 2) * (1 - α ^ 2 * rlo ^ 2) - a ^ 2 < 0)
    (hR_hi : 0 < (a ^ 2 + q ^ 2 - 2 * M * rhi + rhi ^ 2) * (1 - α ^ 2 * rhi ^ 2) - a ^ 2)
    (h1h : 0 < 1 + ε * M ^ 3 / r0 ^ 3)
    (hH0 : 0 < (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) * (1 - α ^ 2 * r0 ^ 2) +
      a ^ 2 * (ε * M ^ 3 / r0 ^ 3))
    (hR0 : (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) * (1 - α ^ 2 * r0 ^ 2) - a ^ 2 < 0)
    (hg33 : 0 < (r0 ^ 2 + a ^ 2) ^ 2 -
      (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) * (1 - α ^ 2 * r0 ^ 2) * a ^ 2 *
        (1 + ε * M ^ 3 / r0 ^ 3))
    (hdet : -((a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) * (1 - α ^ 2 * r0 ^ 2) - a ^ 2) *
        ((r0 ^ 2 + a ^ 2) ^ 2 - (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) *
          (1 - α ^ 2 * r0 ^ 2) * a ^ 2 * (1 + ε * M ^ 3 / r0 ^ 3)) -
      a ^ 2 * ((r0 ^ 2 + a ^ 2) - (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) *
        (1 - α ^ 2 * r0 ^ 2)) ^ 2 * (1 + ε * M ^ 3 / r0 ^ 3) < 0) :
    (∃ rinf ∈ Set.Ioo rlo rhi, redshiftFn M a q α rinf (Real.pi / 2) = 0) ∧
    ![0, r0, Real.pi / 2, 0] ∈
      ergosphereSet M a q α ε ∩ (exteriorDomain M a q α ε : Set (Fin 4 → ℝ)) ∧
    0 < metricMatrix M a q α ε r0 (Real.pi / 2) 0 0 := by
  have hrinf := exists_redshift_Ioo_neg_pos_eg hr
    (by rw [redshiftFn_equatorial_eq_eg]; exact hR_lo)
    (by rw [redshiftFn_equatorial_eq_eg]; exact hR_hi)
  have hΩ : conformalFactor α r0 (Real.pi / 2) = 1 := by
    rw [conformalFactor_def, Real.cos_pi_div_two]; ring
  have hρ : rhoSq a r0 (Real.pi / 2) = r0 ^ 2 := by
    rw [rhoSq_def, Real.cos_pi_div_two]; ring
  have hP : polarMetricPoly M a q α (Real.pi / 2) = 1 := by
    rw [polarMetricPoly_def, Real.cos_pi_div_two]; ring
  have hh : deformFn M a ε r0 (Real.pi / 2) = ε * M ^ 3 / r0 ^ 3 := by
    rw [deformFn_def, hρ]; field_simp [hr0.ne']
  have hH : horizonFn M a q α ε r0 (Real.pi / 2) =
      (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) * (1 - α ^ 2 * r0 ^ 2) +
        a ^ 2 * (ε * M ^ 3 / r0 ^ 3) := by
    rw [horizonFn_def, radialMetricPoly_def, hh, Real.sin_pi_div_two]; ring
  have hR : redshiftFn M a q α r0 (Real.pi / 2) =
      (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) * (1 - α ^ 2 * r0 ^ 2) - a ^ 2 :=
    redshiftFn_equatorial_eq_eg M a q α r0
  have hx1 : (![0, r0, Real.pi / 2, 0] : Fin 4 → ℝ) 1 = r0 := rfl
  have hx2 : (![0, r0, Real.pi / 2, 0] : Fin 4 → ℝ) 2 = Real.pi / 2 := rfl
  have herg : ![0, r0, Real.pi / 2, 0] ∈ ergosphereSet M a q α ε := by
    rw [mem_ergosphereSet_iff]
    simp only [hx1, hx2, hΩ, hρ, hP, hh, hH, hR]
    exact ⟨one_ne_zero, sq_pos_of_pos hr0, zero_lt_one, h1h, hH0, hR0⟩
  have hext : ![0, r0, Real.pi / 2, 0] ∈ exteriorDomain M a q α ε := by
    have hg33_pos : 0 < metricMatrix M a q α ε r0 (Real.pi / 2) 3 3 := by
      simp only [metricMatrix_phiphi, hΩ, hρ, hP, radialMetricPoly_def, hh, Real.sin_pi_div_two]
      have hdiv : ((1 : ℝ) ^ 2 * (1 * (r0 ^ 2 + a ^ 2) ^ 2 / r0 ^ 2 -
          (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) * (1 - α ^ 2 * r0 ^ 2) * a ^ 2 * 1 ^ 2 *
            (1 + ε * M ^ 3 / r0 ^ 3) / r0 ^ 2)) / 1 ^ 2 =
          ((r0 ^ 2 + a ^ 2) ^ 2 - (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) *
            (1 - α ^ 2 * r0 ^ 2) * a ^ 2 * (1 + ε * M ^ 3 / r0 ^ 3)) / r0 ^ 2 := by
        field_simp [hr0.ne']
      rw [hdiv]
      exact div_pos hg33 (sq_pos_of_pos hr0)
    have hdet_eq : metricMatrix M a q α ε r0 (Real.pi / 2) 0 0 *
          metricMatrix M a q α ε r0 (Real.pi / 2) 3 3 -
          metricMatrix M a q α ε r0 (Real.pi / 2) 0 3 ^ 2 =
        ((1 + ε * M ^ 3 / r0 ^ 3) / r0 ^ 4) *
          (-((a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) * (1 - α ^ 2 * r0 ^ 2) - a ^ 2) *
            ((r0 ^ 2 + a ^ 2) ^ 2 - (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) *
              (1 - α ^ 2 * r0 ^ 2) * a ^ 2 * (1 + ε * M ^ 3 / r0 ^ 3)) -
          a ^ 2 * ((r0 ^ 2 + a ^ 2) - (a ^ 2 + q ^ 2 - 2 * M * r0 + r0 ^ 2) *
            (1 - α ^ 2 * r0 ^ 2)) ^ 2 * (1 + ε * M ^ 3 / r0 ^ 3)) := by
      simp only [metricMatrix_tt, metricMatrix_phiphi, metricMatrix_tphi,
        hΩ, hρ, hP, radialMetricPoly_def, hh, Real.sin_pi_div_two]
      field_simp [hr0.ne']
    simp only [mem_exteriorDomain_iff, hx1, hx2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hg33_pos, ?_⟩
    · rw [hΩ]; exact one_ne_zero
    · rw [hρ]; exact sq_pos_of_pos hr0
    · rw [Real.sin_pi_div_two]; exact one_ne_zero
    · rw [hP]; exact zero_lt_one
    · rw [hh]; exact h1h
    · rw [← horizonFn_def, hH]; exact hH0
    · rw [hdet_eq]; exact mul_neg_of_pos_of_neg (div_pos h1h (pow_pos hr0 4)) hdet
  exact ⟨hrinf, ⟨herg, hext⟩, ergosphereSet_gtt_pos herg⟩

private lemma horizonSurface3D_norm_lt_eg {a q α ε rMax : ℝ}
    (haq : 4 / 5 ≤ a ^ 2 + q ^ 2) (hα : α ^ 2 * rMax ^ 2 ≤ 1) (hε : 0 ≤ ε)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ horizonSurface3D 1 a q α ε 0 rMax) :
    ‖p‖ < 3 / 2 := by
  rcases mem_horizonSurface3D_iff.mp hp with ⟨r, hr, θ, _, φ, hH, rfl⟩
  rw [norm_sphericalToCartesian hr.1.le]
  by_contra hge
  push Not at hge
  have h1a : 0 < 1 - α ^ 2 * r ^ 2 := by
    have : r ^ 2 < rMax ^ 2 := by nlinarith [hr.1, hr.2]
    nlinarith [sq_nonneg α]
  have hQ : 0 < radialMetricPoly 1 a q α r := by
    rw [radialMetricPoly_def]
    have hδ : 0 < a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
    exact mul_pos hδ h1a
  exact (horizonFn_pos_of_Q_pos_eg hQ hε zero_le_one hr.1).ne' hH

/-! ### 2. Fig. 2: Charged Non-Kerr Accelerating Ergospheres -/

/-- Fig. `2` (`chgegro1.pdf`): `M = 1, a = 4/5, q = 2/5, α = 9/100, ε = -3` has a spherical
event horizon in `(1, 2)` homeomorphic to the unit sphere (connected and compact). -/
theorem chgegro1_spherical_horizon :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        horizonSurface3D 1 (4 / 5) (2 / 5) (9 / 100) (-3) 1 2) ∧
      IsConnected (horizonSurface3D 1 (4 / 5) (2 / 5) (9 / 100) (-3) 1 2) ∧
      IsCompact (horizonSurface3D 1 (4 / 5) (2 / 5) (9 / 100) (-3) 1 2) :=
  neg_deform_spherical_horizon_package (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Fig. `2` (`chgegro1.pdf`): equatorial outer horizon root `r_+ ∈ (17/10, 9/5)`, outer infinite
redshift root `r_∞ ∈ (9/5, 2)`, and exterior ergosphere witness with `0 < g_{tt}`. -/
theorem chgegro1_ergosphere :
    (∃ rp ∈ Set.Ioo (17 / 10 : ℝ) (9 / 5),
      horizonFn 1 (4 / 5) (2 / 5) (9 / 100) (-3) rp (Real.pi / 2) = 0) ∧
    (∃ rinf ∈ Set.Ioo (9 / 5 : ℝ) 2,
      redshiftFn 1 (4 / 5) (2 / 5) (9 / 100) rinf (Real.pi / 2) = 0) ∧
    ![0, 9 / 5, Real.pi / 2, 0] ∈
      ergosphereSet 1 (4 / 5) (2 / 5) (9 / 100) (-3) ∩
        (exteriorDomain 1 (4 / 5) (2 / 5) (9 / 100) (-3) : Set (Fin 4 → ℝ)) ∧
    0 < metricMatrix 1 (4 / 5) (2 / 5) (9 / 100) (-3) (9 / 5) (Real.pi / 2) 0 0 :=
  ⟨exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num)
      (by rw [horizonFn_equatorial_eq_eg (by norm_num)]; norm_num)
      (by rw [horizonFn_equatorial_eq_eg (by norm_num)]; norm_num),
    equatorial_ergo_and_exterior_eg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Fig. `2` (`chgegro2.pdf`): `M = 1, a = 4/5, q = 2/5, α = 1/1000, ε = -3` has a spherical
event horizon in `(1, 2)` homeomorphic to the unit sphere (connected and compact). -/
theorem chgegro2_spherical_horizon :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        horizonSurface3D 1 (4 / 5) (2 / 5) (1 / 1000) (-3) 1 2) ∧
      IsConnected (horizonSurface3D 1 (4 / 5) (2 / 5) (1 / 1000) (-3) 1 2) ∧
      IsCompact (horizonSurface3D 1 (4 / 5) (2 / 5) (1 / 1000) (-3) 1 2) :=
  neg_deform_spherical_horizon_package (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Fig. `2` (`chgegro2.pdf`): equatorial outer horizon root `r_+ ∈ (17/10, 9/5)`, outer infinite
redshift root `r_∞ ∈ (9/5, 2)`, and exterior ergosphere witness with `0 < g_{tt}`. -/
theorem chgegro2_ergosphere :
    (∃ rp ∈ Set.Ioo (17 / 10 : ℝ) (9 / 5),
      horizonFn 1 (4 / 5) (2 / 5) (1 / 1000) (-3) rp (Real.pi / 2) = 0) ∧
    (∃ rinf ∈ Set.Ioo (9 / 5 : ℝ) 2,
      redshiftFn 1 (4 / 5) (2 / 5) (1 / 1000) rinf (Real.pi / 2) = 0) ∧
    ![0, 9 / 5, Real.pi / 2, 0] ∈
      ergosphereSet 1 (4 / 5) (2 / 5) (1 / 1000) (-3) ∩
        (exteriorDomain 1 (4 / 5) (2 / 5) (1 / 1000) (-3) : Set (Fin 4 → ℝ)) ∧
    0 < metricMatrix 1 (4 / 5) (2 / 5) (1 / 1000) (-3) (9 / 5) (Real.pi / 2) 0 0 :=
  ⟨exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num)
      (by rw [horizonFn_equatorial_eq_eg (by norm_num)]; norm_num)
      (by rw [horizonFn_equatorial_eq_eg (by norm_num)]; norm_num),
    equatorial_ergo_and_exterior_eg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- For `chergo3.pdf` (`M = 1, a = 4/5, q = 2/5, α = 1/1000, ε = 3`), `horizonFn` is strictly
positive near the equator `|cos θ| ≤ 1/10` on `r ∈ (0, 1000)`. -/
theorem chergo3_equatorial_pos {r θ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1000)
    (hθ : |Real.cos θ| ≤ 1 / 10) :
    0 < horizonFn 1 (4 / 5) (2 / 5) (1 / 1000) 3 r θ := by
  have h1a : 0 < 1 - (1 / 1000 : ℝ) ^ 2 * r ^ 2 := by nlinarith [hr.1, hr.2]
  by_cases hlow : r ≤ 1 / 2
  · exact horizonFn_pos_of_Q_pos_eg
      (by rw [radialMetricPoly_def]; exact mul_pos (by nlinarith) h1a)
      (by norm_num) zero_le_one hr.1
  · by_cases hhigh : 3 / 2 ≤ r
    · exact horizonFn_pos_of_Q_pos_eg
        (by rw [radialMetricPoly_def]; exact mul_pos (by nlinarith) h1a)
        (by norm_num) zero_le_one hr.1
    · push Not at hlow hhigh
      by_cases hmid : r ≤ 11 / 10
      · exact horizonFn_pos_on_band_eg (lo := 1 / 2) (hi := 11 / 10) (cQ := -1 / 5)
          (by norm_num) ⟨hlow.le, hmid⟩ hθ (by norm_num)
          (by nlinarith [sq_nonneg (r - 1)]) (by norm_num) (by norm_num) (by norm_num)
      · exact horizonFn_pos_on_band_eg (lo := 11 / 10) (hi := 3 / 2) (cQ := -1 / 5)
          (by norm_num) ⟨(not_le.mp hmid).le, hhigh.le⟩ hθ (by norm_num)
          (by nlinarith [sq_nonneg (r - 1)]) (by norm_num) (by norm_num) (by norm_num)

/-- North polar root in `(7/5, 3/2)` for `chergo3.pdf`. -/
theorem chergo3_north_cap_exists :
    ∃ r ∈ Set.Ioo (7 / 5 : ℝ) (3 / 2),
      horizonFn 1 (4 / 5) (2 / 5) (1 / 1000) 3 r 0 = 0 :=
  exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)

/-- South polar root in `(7/5, 3/2)` for `chergo3.pdf`. -/
theorem chergo3_south_cap_exists :
    ∃ r ∈ Set.Ioo (7 / 5 : ℝ) (3 / 2),
      horizonFn 1 (4 / 5) (2 / 5) (1 / 1000) 3 r Real.pi = 0 :=
  exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)

/-- The `chergo3.pdf` event horizon on `r ∈ (0, 1000)` is not preconnected. -/
theorem not_isPreconnected_chergo3_horizon :
    ¬ IsPreconnected (horizonSurface3D 1 (4 / 5) (2 / 5) (1 / 1000) 3 0 1000) := by
  apply not_isPreconnected_horizonSurface3D_gap_eg le_rfl
  · intro r hr θ hcos
    exact (chergo3_equatorial_pos hr (by rw [hcos, abs_zero]; norm_num)).ne'
  · obtain ⟨r, hr, hH⟩ := chergo3_north_cap_exists
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hH⟩
  · obtain ⟨r, hr, hH⟩ := chergo3_south_cap_exists
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hH⟩

/-- The `chergo3.pdf` event horizon on `r ∈ (0, 1000)` is disconnected. -/
theorem not_isConnected_chergo3_horizon :
    ¬ IsConnected (horizonSurface3D 1 (4 / 5) (2 / 5) (1 / 1000) 3 0 1000) :=
  fun hc ↦ not_isPreconnected_chergo3_horizon hc.isPreconnected

/-- Every point of the disconnected `chergo3.pdf` event horizon lobes lies inside radius `3/2`,
strictly inside the outer equatorial infinite redshift surface `r_∞ ∈ (9/5, 2)`. -/
theorem chergo3_outer_redshift_and_ergosphere :
    (∀ p ∈ horizonSurface3D 1 (4 / 5) (2 / 5) (1 / 1000) 3 0 1000, ‖p‖ < 3 / 2) ∧
    (∃ rinf ∈ Set.Ioo (9 / 5 : ℝ) 2,
      redshiftFn 1 (4 / 5) (2 / 5) (1 / 1000) rinf (Real.pi / 2) = 0) ∧
    ![0, 9 / 5, Real.pi / 2, 0] ∈
      ergosphereSet 1 (4 / 5) (2 / 5) (1 / 1000) 3 ∩
        (exteriorDomain 1 (4 / 5) (2 / 5) (1 / 1000) 3 : Set (Fin 4 → ℝ)) ∧
    0 < metricMatrix 1 (4 / 5) (2 / 5) (1 / 1000) 3 (9 / 5) (Real.pi / 2) 0 0 :=
  ⟨fun _ hp ↦ horizonSurface3D_norm_lt_eg (by norm_num) (by norm_num) (by norm_num) hp,
    equatorial_ergo_and_exterior_eg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### 3. Fig. 5: Uncharged Non-Kerr Accelerating Ergospheres -/

/-- Fig. `5` (`nchgegro1.pdf`): `M = 1, a = 9/10, q = 0, α = 1/10, ε = -9/20` has a spherical
event horizon in `(1, 2)` homeomorphic to the unit sphere (connected and compact). -/
theorem nchgegro1_spherical_horizon :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        horizonSurface3D 1 (9 / 10) 0 (1 / 10) (-9 / 20) 1 2) ∧
      IsConnected (horizonSurface3D 1 (9 / 10) 0 (1 / 10) (-9 / 20) 1 2) ∧
      IsCompact (horizonSurface3D 1 (9 / 10) 0 (1 / 10) (-9 / 20) 1 2) :=
  neg_deform_spherical_horizon_package (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Fig. `5` (`nchgegro1.pdf`): equatorial outer horizon root `r_+ ∈ (3/2, 8/5)`, outer redshift
root `r_∞ ∈ (2, 21/10)`, and exterior ergosphere witness with `0 < g_{tt}` (`q = 0`). -/
theorem nchgegro1_ergosphere :
    (∃ rp ∈ Set.Ioo (3 / 2 : ℝ) (8 / 5),
      horizonFn 1 (9 / 10) 0 (1 / 10) (-9 / 20) rp (Real.pi / 2) = 0) ∧
    (∃ rinf ∈ Set.Ioo (2 : ℝ) (21 / 10),
      redshiftFn 1 (9 / 10) 0 (1 / 10) rinf (Real.pi / 2) = 0) ∧
    ![0, 8 / 5, Real.pi / 2, 0] ∈
      ergosphereSet 1 (9 / 10) 0 (1 / 10) (-9 / 20) ∩
        (exteriorDomain 1 (9 / 10) 0 (1 / 10) (-9 / 20) : Set (Fin 4 → ℝ)) ∧
    0 < unchargedMetricMatrix 1 (9 / 10) (1 / 10) (-9 / 20) (8 / 5) (Real.pi / 2) 0 0 := by
  have ⟨hrinf, hmem, hgtt⟩ := equatorial_ergo_and_exterior_eg (M := 1) (a := 9 / 10) (q := 0)
    (α := 1 / 10) (ε := -9 / 20) (rlo := 2) (rhi := 21 / 10) (r0 := 8 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [metricMatrix_charge_zero] at hgtt
  exact ⟨exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num)
      (by rw [horizonFn_equatorial_eq_eg (by norm_num)]; norm_num)
      (by rw [horizonFn_equatorial_eq_eg (by norm_num)]; norm_num),
    hrinf, hmem, hgtt⟩

/-- Fig. `5` (`nchgegro2.pdf`): `M = 1, a = 9/10, q = 0, α = 1/100, ε = -9/20` has a spherical
event horizon in `(1, 2)` homeomorphic to the unit sphere (connected and compact). -/
theorem nchgegro2_spherical_horizon :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        horizonSurface3D 1 (9 / 10) 0 (1 / 100) (-9 / 20) 1 2) ∧
      IsConnected (horizonSurface3D 1 (9 / 10) 0 (1 / 100) (-9 / 20) 1 2) ∧
      IsCompact (horizonSurface3D 1 (9 / 10) 0 (1 / 100) (-9 / 20) 1 2) :=
  neg_deform_spherical_horizon_package (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Fig. `5` (`nchgegro2.pdf`): equatorial outer horizon root `r_+ ∈ (3/2, 8/5)`, outer redshift
root `r_∞ ∈ (2, 21/10)`, and exterior ergosphere witness with `0 < g_{tt}` (`q = 0`). -/
theorem nchgegro2_ergosphere :
    (∃ rp ∈ Set.Ioo (3 / 2 : ℝ) (8 / 5),
      horizonFn 1 (9 / 10) 0 (1 / 100) (-9 / 20) rp (Real.pi / 2) = 0) ∧
    (∃ rinf ∈ Set.Ioo (2 : ℝ) (21 / 10),
      redshiftFn 1 (9 / 10) 0 (1 / 100) rinf (Real.pi / 2) = 0) ∧
    ![0, 8 / 5, Real.pi / 2, 0] ∈
      ergosphereSet 1 (9 / 10) 0 (1 / 100) (-9 / 20) ∩
        (exteriorDomain 1 (9 / 10) 0 (1 / 100) (-9 / 20) : Set (Fin 4 → ℝ)) ∧
    0 < unchargedMetricMatrix 1 (9 / 10) (1 / 100) (-9 / 20) (8 / 5) (Real.pi / 2) 0 0 := by
  have ⟨hrinf, hmem, hgtt⟩ := equatorial_ergo_and_exterior_eg (M := 1) (a := 9 / 10) (q := 0)
    (α := 1 / 100) (ε := -9 / 20) (rlo := 2) (rhi := 21 / 10) (r0 := 8 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [metricMatrix_charge_zero] at hgtt
  exact ⟨exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num)
      (by rw [horizonFn_equatorial_eq_eg (by norm_num)]; norm_num)
      (by rw [horizonFn_equatorial_eq_eg (by norm_num)]; norm_num),
    hrinf, hmem, hgtt⟩

/-- For `nchgegro3.pdf` (`M = 1, a = 9/10, q = 0, α = 1/100, ε = 9/20`), `horizonFn` is strictly
positive near the equator `|cos θ| ≤ 1/10` on `r ∈ (0, 100)`. -/
theorem nchgegro3_equatorial_pos {r θ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 100)
    (hθ : |Real.cos θ| ≤ 1 / 10) :
    0 < horizonFn 1 (9 / 10) 0 (1 / 100) (9 / 20) r θ := by
  have h1a : 0 < 1 - (1 / 100 : ℝ) ^ 2 * r ^ 2 := by nlinarith [hr.1, hr.2]
  by_cases hlow : r ≤ 14 / 25
  · exact horizonFn_pos_of_Q_pos_eg
      (by rw [radialMetricPoly_def]; exact mul_pos (by nlinarith) h1a)
      (by norm_num) zero_le_one hr.1
  · by_cases hhigh : 36 / 25 ≤ r
    · exact horizonFn_pos_of_Q_pos_eg
        (by rw [radialMetricPoly_def]; exact mul_pos (by nlinarith) h1a)
        (by norm_num) zero_le_one hr.1
    · push Not at hlow hhigh
      by_cases h07 : r ≤ 7 / 10
      · exact horizonFn_pos_on_band_eg (lo := 14 / 25) (hi := 7 / 10) (cQ := -1 / 10)
          (by norm_num) ⟨hlow.le, h07⟩ hθ (by norm_num)
          (by nlinarith [h07]) (by norm_num) (by norm_num) (by norm_num)
      · by_cases h10 : r ≤ 1
        · exact horizonFn_pos_on_band_eg (lo := 7 / 10) (hi := 1) (cQ := -19 / 100)
            (by norm_num) ⟨(not_le.mp h07).le, h10⟩ hθ (by norm_num)
            (by nlinarith [sq_nonneg (r - 1)]) (by norm_num) (by norm_num) (by norm_num)
        · by_cases h11 : r ≤ 11 / 10
          · exact horizonFn_pos_on_band_eg (lo := 1) (hi := 11 / 10) (cQ := -19 / 100)
              (by norm_num) ⟨(not_le.mp h10).le, h11⟩ hθ (by norm_num)
              (by nlinarith [sq_nonneg (r - 1)]) (by norm_num) (by norm_num) (by norm_num)
          · by_cases h12 : r ≤ 6 / 5
            · exact horizonFn_pos_on_band_eg (lo := 11 / 10) (hi := 6 / 5) (cQ := -18 / 100)
                (by norm_num) ⟨(not_le.mp h11).le, h12⟩ hθ (by norm_num)
                (by nlinarith [not_le.mp h11]) (by norm_num) (by norm_num) (by norm_num)
            · by_cases h13 : r ≤ 13 / 10
              · exact horizonFn_pos_on_band_eg (lo := 6 / 5) (hi := 13 / 10) (cQ := -15 / 100)
                  (by norm_num) ⟨(not_le.mp h12).le, h13⟩ hθ (by norm_num)
                  (by nlinarith [not_le.mp h12]) (by norm_num) (by norm_num) (by norm_num)
              · exact horizonFn_pos_on_band_eg (lo := 13 / 10) (hi := 36 / 25) (cQ := -1 / 10)
                  (by norm_num) ⟨(not_le.mp h13).le, hhigh.le⟩ hθ (by norm_num)
                  (by nlinarith [not_le.mp h13]) (by norm_num) (by norm_num) (by norm_num)

/-- North polar root in `(7/5, 3/2)` for `nchgegro3.pdf`. -/
theorem nchgegro3_north_cap_exists :
    ∃ r ∈ Set.Ioo (7 / 5 : ℝ) (3 / 2),
      horizonFn 1 (9 / 10) 0 (1 / 100) (9 / 20) r 0 = 0 :=
  exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)

/-- South polar root in `(7/5, 3/2)` for `nchgegro3.pdf`. -/
theorem nchgegro3_south_cap_exists :
    ∃ r ∈ Set.Ioo (7 / 5 : ℝ) (3 / 2),
      horizonFn 1 (9 / 10) 0 (1 / 100) (9 / 20) r Real.pi = 0 :=
  exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)

/-- The `nchgegro3.pdf` event horizon on `r ∈ (0, 100)` is not preconnected. -/
theorem not_isPreconnected_nchgegro3_horizon :
    ¬ IsPreconnected (horizonSurface3D 1 (9 / 10) 0 (1 / 100) (9 / 20) 0 100) := by
  apply not_isPreconnected_horizonSurface3D_gap_eg le_rfl
  · intro r hr θ hcos
    exact (nchgegro3_equatorial_pos hr (by rw [hcos, abs_zero]; norm_num)).ne'
  · obtain ⟨r, hr, hH⟩ := nchgegro3_north_cap_exists
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hH⟩
  · obtain ⟨r, hr, hH⟩ := nchgegro3_south_cap_exists
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hH⟩

/-- The `nchgegro3.pdf` event horizon on `r ∈ (0, 100)` is disconnected. -/
theorem not_isConnected_nchgegro3_horizon :
    ¬ IsConnected (horizonSurface3D 1 (9 / 10) 0 (1 / 100) (9 / 20) 0 100) :=
  fun hc ↦ not_isPreconnected_nchgegro3_horizon hc.isPreconnected

/-- Every point of the disconnected `nchgegro3.pdf` event horizon lobes lies inside radius `3/2`,
strictly inside the outer equatorial infinite redshift surface `r_∞ ∈ (2, 21/10)`. -/
theorem nchgegro3_outer_redshift_and_ergosphere :
    (∀ p ∈ horizonSurface3D 1 (9 / 10) 0 (1 / 100) (9 / 20) 0 100, ‖p‖ < 3 / 2) ∧
    (∃ rinf ∈ Set.Ioo (2 : ℝ) (21 / 10),
      redshiftFn 1 (9 / 10) 0 (1 / 100) rinf (Real.pi / 2) = 0) ∧
    ![0, 9 / 5, Real.pi / 2, 0] ∈
      ergosphereSet 1 (9 / 10) 0 (1 / 100) (9 / 20) ∩
        (exteriorDomain 1 (9 / 10) 0 (1 / 100) (9 / 20) : Set (Fin 4 → ℝ)) ∧
    0 < unchargedMetricMatrix 1 (9 / 10) (1 / 100) (9 / 20) (9 / 5) (Real.pi / 2) 0 0 := by
  have ⟨hrinf, hmem, hgtt⟩ := equatorial_ergo_and_exterior_eg (M := 1) (a := 9 / 10) (q := 0)
    (α := 1 / 100) (ε := 9 / 20) (rlo := 2) (rhi := 21 / 10) (r0 := 9 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [metricMatrix_charge_zero] at hgtt
  exact ⟨fun _ hp ↦ horizonSurface3D_norm_lt_eg (by norm_num) (by norm_num) (by norm_num) hp,
    hrinf, hmem, hgtt⟩

/-! ### 4. Figs. 3 & 6: `(r, ε)` Curves -/

/-- Figs. `3` and `6` (`M = 1, α = 9/1000, θ = π/2`): for every `a ∈ [1/2, 9/10]` and
`q ∈ [0, 1/100000]`, the `ε`-independent infinite redshift surface has a unique radius
`r_∞ ∈ (2, 2001/1000)` in `[2, 3]`, and intersects `1 + h = 0` and `horizonFn = 0` simultaneously
at `ε = -r_∞³`. -/
theorem fig3_fig6_redshift_unique_and_triple_intersection {a q : ℝ}
    (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ 9 / 10) (hq_lo : 0 ≤ q) (hq_hi : q ≤ 1 / 100000) :
    ∃! rinf ∈ Set.Icc (2 : ℝ) 3,
      redshiftFn 1 a q (9 / 1000) rinf (Real.pi / 2) = 0 ∧
      rinf ∈ Set.Ioo (2 : ℝ) (2001 / 1000) ∧
      (∀ ε : ℝ, 1 + deformFn 1 a ε rinf (Real.pi / 2) = 0 ↔ ε = -rinf ^ 3) ∧
      1 + deformFn 1 a (-rinf ^ 3) rinf (Real.pi / 2) = 0 ∧
      horizonFn 1 a q (9 / 1000) (-rinf ^ 3) rinf (Real.pi / 2) = 0 := by
  have ha2_lo : 1 / 4 ≤ a ^ 2 := by nlinarith
  have ha2_hi : a ^ 2 ≤ 81 / 100 := by nlinarith
  have hq2_hi : q ^ 2 ≤ 1 / 10000000000 := by nlinarith
  have hlo : redshiftFn 1 a q (9 / 1000) 2 (Real.pi / 2) < 0 := by
    rw [redshiftFn_equatorial_eq_eg]
    have heq : (a ^ 2 + q ^ 2 - 2 * 1 * 2 + 2 ^ 2) * (1 - (9 / 1000 : ℝ) ^ 2 * 2 ^ 2) - a ^ 2 =
        q ^ 2 * (1 - 324 / 1000000) - 324 / 1000000 * a ^ 2 := by ring
    nlinarith
  have hhi : 0 < redshiftFn 1 a q (9 / 1000) (2001 / 1000) (Real.pi / 2) := by
    rw [redshiftFn_equatorial_eq_eg]
    have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
    nlinarith
  rcases exists_redshift_Ioo_neg_pos_eg (by norm_num) hlo hhi with ⟨rinf, hrinf, hR0⟩
  have hstrict : StrictMonoOn (fun r ↦ redshiftFn 1 a q (9 / 1000) r (Real.pi / 2))
      (Set.Icc (2 : ℝ) 3) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rw [redshiftFn_equatorial_eq_eg, redshiftFn_equatorial_eq_eg]
    have hdiff : ((a ^ 2 + q ^ 2 - 2 * 1 * r₂ + r₂ ^ 2) * (1 - (9 / 1000 : ℝ) ^ 2 * r₂ ^ 2) -
          a ^ 2) -
        ((a ^ 2 + q ^ 2 - 2 * 1 * r₁ + r₁ ^ 2) * (1 - (9 / 1000 : ℝ) ^ 2 * r₁ ^ 2) - a ^ 2) =
        (r₂ - r₁) * ((r₁ + r₂) * (1 - (9 / 1000 : ℝ) ^ 2 * (r₁ ^ 2 + r₂ ^ 2)) - 2 +
          2 * (9 / 1000 : ℝ) ^ 2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) -
          (9 / 1000 : ℝ) ^ 2 * (r₁ + r₂) * (a ^ 2 + q ^ 2)) := by ring
    have h1 : 4 ≤ r₁ + r₂ := by linarith [hr₁.1, hr₂.1]
    have h2 : 98 / 100 ≤ 1 - (9 / 1000 : ℝ) ^ 2 * (r₁ ^ 2 + r₂ ^ 2) := by
      nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
    have h3 : 0 ≤ 2 * (9 / 1000 : ℝ) ^ 2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by
      have hr1_0 : 0 ≤ r₁ := by linarith [hr₁.1]
      have hr2_0 : 0 ≤ r₂ := by linarith [hr₂.1]
      positivity
    have h4 : (9 / 1000 : ℝ) ^ 2 * (r₁ + r₂) * (a ^ 2 + q ^ 2) ≤ 6 * (81 / 1000000) := by
      have hsum : r₁ + r₂ ≤ 6 := by linarith [hr₁.2, hr₂.2]
      have haq : 0 ≤ a ^ 2 + q ^ 2 := by positivity
      have haq_ub : a ^ 2 + q ^ 2 ≤ 1 := by linarith
      have hsum_nn : 0 ≤ r₁ + r₂ := by linarith [hr₁.1, hr₂.1]
      nlinarith
    have hfac : 0 < (r₁ + r₂) * (1 - (9 / 1000 : ℝ) ^ 2 * (r₁ ^ 2 + r₂ ^ 2)) - 2 +
        2 * (9 / 1000 : ℝ) ^ 2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) -
        (9 / 1000 : ℝ) ^ 2 * (r₁ + r₂) * (a ^ 2 + q ^ 2) := by nlinarith
    linarith [mul_pos (sub_pos.mpr hlt) hfac]
  have hrinf_Icc : rinf ∈ Set.Icc (2 : ℝ) 3 := ⟨hrinf.1.le, by linarith [hrinf.2]⟩
  have htrip := equatorial_triple_intersection_of_redshift_eq_zero (a := a) one_ne_zero
    (by linarith [hrinf.1]) hR0
  simp only [div_one] at htrip
  refine ⟨rinf, ⟨hrinf_Icc, hR0, hrinf, ?_, htrip.1, htrip.2⟩, ?_⟩
  · intro ε
    simpa [div_one] using
      (one_add_deformFn_equatorial_eq_zero_iff (M := 1) (a := a) (ε := ε) one_ne_zero
        (by linarith [hrinf.1]))
  · intro r' ⟨hr'Icc, hR', _⟩
    rcases lt_trichotomy r' rinf with hlt | heq | hgt
    · exfalso; have := hstrict hr'Icc hrinf_Icc hlt; linarith
    · exact heq
    · exfalso; have := hstrict hrinf_Icc hr'Icc hgt; linarith

private lemma horizon_pos_turning_pt_eg {a q ε B : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε)
    (hpoly : ∀ r : ℝ, 0 < r → (2 * r - r ^ 2 - a ^ 2) * r ^ 3 ≤ B)
    (hB : B < a ^ 2 * ε) :
    ∀ r ∈ Set.Ioo (0 : ℝ) (1000 / 9), 0 < horizonFn 1 a q (9 / 1000) ε r (Real.pi / 2) := by
  intro r hr
  rw [horizonFn_equatorial_eq_eg hr.1.ne']
  have h1a_pos : 0 < 1 - (9 / 1000 : ℝ) ^ 2 * r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1a_le : 1 - (9 / 1000 : ℝ) ^ 2 * r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  have hr3_pos : 0 < r ^ 3 := pow_pos hr.1 3
  by_cases hpos : 0 ≤ a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2
  · have hQ : 0 ≤ (a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2) * (1 - (9 / 1000 : ℝ) ^ 2 * r ^ 2) :=
      mul_nonneg hpos h1a_pos.le
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hdef : 0 < a ^ 2 * ε * 1 ^ 3 / r ^ 3 := by positivity
    linarith
  · push Not at hpos
    have hQ1 : a ^ 2 - 2 * r + r ^ 2 ≤ a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2 := by
      linarith [sq_nonneg q]
    have hQ2 : (a ^ 2 - 2 * r + r ^ 2) * 1 ≤
        (a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2) * (1 - (9 / 1000 : ℝ) ^ 2 * r ^ 2) := by
      have hsub : a ^ 2 - 2 * r + r ^ 2 < 0 := by linarith
      nlinarith
    have hQ3 : -((2 * r - r ^ 2 - a ^ 2) * r ^ 3) ≤
        ((a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2) * (1 - (9 / 1000 : ℝ) ^ 2 * r ^ 2)) * r ^ 3 := by
      have := mul_le_mul_of_nonneg_right hQ2 hr3_pos.le
      linarith
    have hnum : 0 < ((a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2) * (1 - (9 / 1000 : ℝ) ^ 2 * r ^ 2) +
        a ^ 2 * ε * 1 ^ 3 / r ^ 3) * r ^ 3 := by
      have hr3_eq : (a ^ 2 * ε * 1 ^ 3 / r ^ 3) * r ^ 3 = a ^ 2 * ε := by
        field_simp [hr.1.ne']
      have hpb := hpoly r hr.1
      linarith
    exact (mul_pos_iff_of_pos_right hr3_pos).mp hnum

/-- Figs. `3` and `6`, `a = 1/2`: for `0 ≤ q ≤ 1/100000`, subcritical `ε = 1` admits an
equatorial event horizon in `(3/2, 2)`, whereas supercritical `ε = 7` eliminates all horizons on
`r ∈ (0, 1000/9)`. -/
theorem fig3_fig6_a_half_turning_point {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 100000) :
    (∃ rp ∈ Set.Ioo (3 / 2 : ℝ) 2,
      horizonFn 1 (1 / 2) q (9 / 1000) 1 rp (Real.pi / 2) = 0) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) (1000 / 9),
      0 < horizonFn 1 (1 / 2) q (9 / 1000) 7 r (Real.pi / 2)) := by
  have hq2 : q ^ 2 ≤ 1 / 10000000000 := by nlinarith
  refine ⟨?_, ?_⟩
  · refine exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num) ?_ ?_
    · rw [horizonFn_equatorial_eq_eg (by norm_num)]; nlinarith
    · rw [horizonFn_equatorial_eq_eg (by norm_num)]; nlinarith [sq_nonneg q]
  · refine horizon_pos_turning_pt_eg (by norm_num) (B := 27 / 16) (by norm_num) (fun r hr ↦ ?_)
      (by norm_num)
    have hid : 27 / 16 - (2 * r - r ^ 2 - (1 / 2 : ℝ) ^ 2) * r ^ 3 =
        (r - 3 / 2) ^ 2 * (r ^ 3 + r ^ 2 + r + 3 / 4) := by ring
    have hnn : 0 ≤ (r - 3 / 2) ^ 2 * (r ^ 3 + r ^ 2 + r + 3 / 4) := by positivity
    linarith

/-- Figs. `3` and `6`, `a = 3/4`: for `0 ≤ q ≤ 1/100000`, subcritical `ε = 1/2` admits an
equatorial event horizon in `(27/20, 2)`, whereas supercritical `ε = 3/2` eliminates all horizons on
`r ∈ (0, 1000/9)`. -/
theorem fig3_fig6_a_three_quarters_turning_point {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 100000) :
    (∃ rp ∈ Set.Ioo (27 / 20 : ℝ) 2,
      horizonFn 1 (3 / 4) q (9 / 1000) (1 / 2) rp (Real.pi / 2) = 0) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) (1000 / 9),
      0 < horizonFn 1 (3 / 4) q (9 / 1000) (3 / 2) r (Real.pi / 2)) := by
  have hq2 : q ^ 2 ≤ 1 / 10000000000 := by nlinarith
  refine ⟨?_, ?_⟩
  · refine exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num) ?_ ?_
    · rw [horizonFn_equatorial_eq_eg (by norm_num)]; nlinarith
    · rw [horizonFn_equatorial_eq_eg (by norm_num)]; nlinarith [sq_nonneg q]
  · refine horizon_pos_turning_pt_eg (by norm_num) (B := 1240029 / 1600000) (by norm_num)
      (fun r hr ↦ ?_) (by norm_num)
    have hid : 1240029 / 1600000 - (2 * r - r ^ 2 - (3 / 4 : ℝ) ^ 2) * r ^ 3 =
        (r - 27 / 20) ^ 2 *
          (r ^ 3 + 7 / 10 * r ^ 2 + 63 / 100 * r + 1701 / 4000) := by ring
    have hnn : 0 ≤ (r - 27 / 20) ^ 2 *
        (r ^ 3 + 7 / 10 * r ^ 2 + 63 / 100 * r + 1701 / 4000) := by positivity
    linarith

/-- Figs. `3` and `6`, `a = 9/10`: for `0 ≤ q ≤ 1/100000`, subcritical `ε = 1/10` admits an
equatorial event horizon in `(6/5, 2)`, whereas supercritical `ε = 1/2` eliminates all horizons on
`r ∈ (0, 1000/9)`. -/
theorem fig3_fig6_a_nine_tenths_turning_point {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 100000) :
    (∃ rp ∈ Set.Ioo (6 / 5 : ℝ) 2,
      horizonFn 1 (9 / 10) q (9 / 1000) (1 / 10) rp (Real.pi / 2) = 0) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) (1000 / 9),
      0 < horizonFn 1 (9 / 10) q (9 / 1000) (1 / 2) r (Real.pi / 2)) := by
  have hq2 : q ^ 2 ≤ 1 / 10000000000 := by nlinarith
  refine ⟨?_, ?_⟩
  · refine exists_horizon_Ioo_neg_pos_eg (by norm_num) (by norm_num) ?_ ?_
    · rw [horizonFn_equatorial_eq_eg (by norm_num)]; nlinarith
    · rw [horizonFn_equatorial_eq_eg (by norm_num)]; nlinarith [sq_nonneg q]
  · refine horizon_pos_turning_pt_eg (by norm_num) (B := 2 / 5) (by norm_num) (fun r hr ↦ ?_)
      (by norm_num)
    by_cases hr1 : r ≤ 14 / 25
    · have hnonpos : 2 * r - r ^ 2 - (9 / 10 : ℝ) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (r - 1)]
      have hmul := mul_nonpos_of_nonpos_of_nonneg hnonpos (pow_nonneg hr.le 3)
      linarith
    · by_cases hr2 : 36 / 25 ≤ r
      · have hnonpos : 2 * r - r ^ 2 - (9 / 10 : ℝ) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (r - 1)]
        have hmul := mul_nonpos_of_nonpos_of_nonneg hnonpos (pow_nonneg hr.le 3)
        linarith
      · push Not at hr1 hr2
        by_cases h12 : r ≤ 6 / 5
        · have h1 : 2 * r - r ^ 2 - (9 / 10 : ℝ) ^ 2 ≤ 19 / 100 := by
            nlinarith [sq_nonneg (r - 1)]
          have h3 : r ^ 3 ≤ (6 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hr.le h12 3
          have hm := mul_le_mul h1 h3 (pow_nonneg hr.le 3) (by norm_num)
          linarith
        · by_cases h13 : r ≤ 13 / 10
          · have h1 : 2 * r - r ^ 2 - (9 / 10 : ℝ) ^ 2 ≤ 15 / 100 := by nlinarith [not_le.mp h12]
            have h3 : r ^ 3 ≤ (13 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hr.le h13 3
            have hm := mul_le_mul h1 h3 (pow_nonneg hr.le 3) (by norm_num)
            linarith
          · have h1 : 2 * r - r ^ 2 - (9 / 10 : ℝ) ^ 2 ≤ 1 / 10 := by nlinarith [not_le.mp h13]
            have h3 : r ^ 3 ≤ (36 / 25 : ℝ) ^ 3 := pow_le_pow_left₀ hr.le hr2.le 3
            have hm := mul_le_mul h1 h3 (pow_nonneg hr.le 3) (by norm_num)
            linarith

end Papers.arxiv_2106_02095
