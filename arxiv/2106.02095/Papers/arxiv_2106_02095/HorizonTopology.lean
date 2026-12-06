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

public import Papers.arxiv_2106_02095.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Event Horizon Topology of Accelerating Non-Kerr Black Holes

Rigorous topological classification of the 3D Boyer--Lindquist Cartesian embeddings of event
horizons for the charged and uncharged accelerating non-Kerr black holes, establishing the
transition between disjoined two-cap horizons and connected spherical horizons.

## Main declarations

* `Papers.arxiv_2106_02095.sphericalToCartesian`,
  `Papers.arxiv_2106_02095.horizonSurface3D`: 3D Cartesian coordinate embedding and event
  horizon locus in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2106_02095.not_isPreconnected_chargedDisjoint_horizon`,
  `Papers.arxiv_2106_02095.not_isConnected_chargedDisjoint_horizon`,
  `Papers.arxiv_2106_02095.not_isPreconnected_unchargedDisjoint_horizon`,
  `Papers.arxiv_2106_02095.not_isConnected_unchargedDisjoint_horizon`: equatorial positivity
  gaps and polar-cap roots proving disconnected two-cap horizon topology.
* `Papers.arxiv_2106_02095.horizonFnCos`,
  `Papers.arxiv_2106_02095.horizonSurface3DSphereHomeomorph`: general radial-profile
  homeomorphism with the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
* `Papers.arxiv_2106_02095.chargedSpherical_horizon_homeomorph_sphere`,
  `Papers.arxiv_2106_02095.isConnected_chargedSpherical_horizon`,
  `Papers.arxiv_2106_02095.isCompact_chargedSpherical_horizon`,
  `Papers.arxiv_2106_02095.unchargedSpherical_horizon_homeomorph_sphere`,
  `Papers.arxiv_2106_02095.isConnected_unchargedSpherical_horizon`,
  `Papers.arxiv_2106_02095.isCompact_unchargedSpherical_horizon`: connected compact spherical
  horizon topology for the charged and uncharged parameter regimes.

## Source correspondence

* `ThermoAccNkerr_v10.tex` (`arXiv:2106.02095v1`):
  - Sec. 2.1, Eq. (`2.4a`), Fig. `1` (`EHorizon1.pdf`, `EHorizon2.pdf`): charged disjoined
    two-cap (`M = 1, ε = 0.5, a = 0.7, q = 0.6, α = 0.1`) and spherical (`M = 1, ε = -0.7,
    a = 0.7, q = 0.6, α = 0.07`) event horizons.
  - Sec. 2.2, Fig. `4` (`EHorizonAcc1.pdf`, `EHorizonAcc2.pdf`): uncharged disjoined two-cap
    (`M = 1, ε = 0.4, a = 0.89, α = 0.1`) and spherical (`M = 1, ε = 0.04, a = 0.4, α = 0.06`)
    event horizons.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_02095

open Metric Set

/-! ### 1. 3D Cartesian Horizon Embedding -/

/-- Spherical-to-Cartesian coordinate embedding `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ,
r cos θ)` in `EuclideanSpace ℝ (Fin 3)`. -/
def sphericalToCartesian (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

theorem sphericalToCartesian_def (r θ φ : ℝ) :
    sphericalToCartesian r θ φ =
      WithLp.toLp 2
        ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] := by
  rfl

theorem sphericalToCartesian_apply (r θ φ : ℝ) (i : Fin 3) :
    sphericalToCartesian r θ φ i =
      ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] i := by
  rfl

@[simp]
theorem sphericalToCartesian_zero (r θ φ : ℝ) :
    sphericalToCartesian r θ φ 0 = r * Real.sin θ * Real.cos φ := by rfl

@[simp]
theorem sphericalToCartesian_one (r θ φ : ℝ) :
    sphericalToCartesian r θ φ 1 = r * Real.sin θ * Real.sin φ := by rfl

@[simp]
theorem sphericalToCartesian_two (r θ φ : ℝ) :
    sphericalToCartesian r θ φ 2 = r * Real.cos θ := by rfl

@[simp]
theorem norm_sphericalToCartesian {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    ‖sphericalToCartesian r θ φ‖ = r := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, sphericalToCartesian_zero, sphericalToCartesian_one,
    sphericalToCartesian_two]
  have hsq :
      (r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
        (r * Real.cos θ) ^ 2 = r ^ 2 := by
    calc
      (r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
          (r * Real.cos θ) ^ 2
        = r ^ 2 * (Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
            Real.cos θ ^ 2) := by ring
      _ = r ^ 2 * (Real.sin θ ^ 2 * 1 + Real.cos θ ^ 2) := by
            rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := by rw [mul_one, Real.sin_sq_add_cos_sq, mul_one]
  rw [hsq, Real.sqrt_sq hr]

/-- The 3D event horizon surface embedded in `EuclideanSpace ℝ (Fin 3)` for radial range
`(rMin, rMax)` and polar range `[0, π]`. -/
def horizonSurface3D (M a q α ε rMin rMax : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ r ∈ Set.Ioo rMin rMax, ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ : ℝ,
    horizonFn M a q α ε r θ = 0 ∧ sphericalToCartesian r θ φ = p}

theorem horizonSurface3D_def (M a q α ε rMin rMax : ℝ) :
    horizonSurface3D M a q α ε rMin rMax =
      {p | ∃ r ∈ Set.Ioo rMin rMax, ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ : ℝ,
        horizonFn M a q α ε r θ = 0 ∧ sphericalToCartesian r θ φ = p} := by rfl

@[simp]
theorem mem_horizonSurface3D_iff {M a q α ε rMin rMax : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ horizonSurface3D M a q α ε rMin rMax ↔
      ∃ r ∈ Set.Ioo rMin rMax, ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ : ℝ,
        horizonFn M a q α ε r θ = 0 ∧ sphericalToCartesian r θ φ = p := Iff.rfl

/-! ### 2. Disjoined Two-Cap Horizon Topology -/

private lemma continuousOn_horizonFn_r (M a q α ε θ rMin rMax : ℝ) (hr0 : 0 < rMin) :
    ContinuousOn (fun r ↦ horizonFn M a q α ε r θ) (Set.Icc rMin rMax) := by
  have hQ : Continuous (fun r : ℝ ↦ radialMetricPoly M a q α r) := by
    simp only [radialMetricPoly_def]; fun_prop
  have hrho : Continuous (fun r : ℝ ↦ rhoSq a r θ) := by
    simp only [rhoSq_def]; fun_prop
  have hrho_ne : ∀ r ∈ Set.Icc rMin rMax, (rhoSq a r θ) ^ 2 ≠ 0 := fun r hr ↦
    pow_ne_zero 2 (rhoSq_pos_of_ne_zero (hr0.trans_le hr.1).ne').ne'
  have hh : ContinuousOn (fun r : ℝ ↦ deformFn M a ε r θ) (Set.Icc rMin rMax) := by
    simp only [deformFn_def]
    exact (continuous_const.mul continuous_id).continuousOn.div
      (hrho.pow 2).continuousOn hrho_ne
  have hfun : (fun r ↦ horizonFn M a q α ε r θ) =
      fun r ↦ radialMetricPoly M a q α r + a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2 := by
    funext r; exact horizonFn_def M a q α ε r θ
  rw [hfun]
  exact hQ.continuousOn.add ((continuousOn_const.mul hh).mul continuousOn_const)

private lemma polar_root_exists_Ioo {M a q α ε θ : ℝ}
    (h1 : horizonFn M a q α ε 1 θ < 0) (h2 : 0 < horizonFn M a q α ε 2 θ) :
    ∃ r ∈ Set.Ioo (1 : ℝ) 2, horizonFn M a q α ε r θ = 0 := by
  have hcont := continuousOn_horizonFn_r M a q α ε θ 1 2 zero_lt_one
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨h1.le, h2.le⟩
  refine ⟨r, ⟨lt_of_le_of_ne hrIcc.1 ?_, lt_of_le_of_ne hrIcc.2 ?_⟩, hr0⟩
  · rintro rfl; exact h1.ne hr0
  · rintro rfl; exact h2.ne' hr0

private lemma not_isPreconnected_horizonSurface3D_of_equatorial_gap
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

private lemma horizonFn_pos_of_Q_pos {M a q α ε r θ : ℝ}
    (hQ : 0 < radialMetricPoly M a q α r) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hr : 0 < r) :
    0 < horizonFn M a q α ε r θ := by
  rw [horizonFn_def]
  have hrρ : 0 ≤ a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2 := by
    rw [deformFn_def]; positivity
  linarith

private lemma horizonFn_pos_on_subinterval_le_one {a q α ε lo hi r θ : ℝ}
    (hlo : 0 < lo) (hhi : hi ≤ 1)
    (hr : r ∈ Set.Icc lo hi) (hθ : |Real.cos θ| ≤ 1 / 10)
    (hα0 : 0 ≤ α) (hα1 : α * hi ≤ 1)
    (hδneg : (1 - hi) ^ 2 + (a ^ 2 + q ^ 2 - 1) ≤ 0) (hε0 : 0 ≤ ε)
    (hbound : 0 < ((1 - hi) ^ 2 + (a ^ 2 + q ^ 2 - 1)) * (1 - α ^ 2 * lo ^ 2) +
      a ^ 2 * (ε * lo / (hi ^ 2 + a ^ 2 * (1 / 100)) ^ 2) * (99 / 100)) :
    0 < horizonFn 1 a q α ε r θ := by
  have hc2 : Real.cos θ ^ 2 ≤ 1 / 100 := by
    have h1 := sq_le_sq' (abs_le.mp hθ).1 (abs_le.mp hθ).2
    nlinarith
  have hs2 : 99 / 100 ≤ Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hdelta_lb : (1 - hi) ^ 2 + (a ^ 2 + q ^ 2 - 1) ≤ a ^ 2 + q ^ 2 - 2 * 1 * r + r ^ 2 := by
    have h1 : 1 - hi ≤ 1 - r := by linarith [hr.2]
    have h0 : 0 ≤ 1 - hi := by linarith
    have hsq : (1 - hi) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith
    linarith
  have hQ_lb : ((1 - hi) ^ 2 + (a ^ 2 + q ^ 2 - 1)) * (1 - α ^ 2 * lo ^ 2) ≤
      radialMetricPoly 1 a q α r := by
    rw [radialMetricPoly_def]
    have hfac1 : 1 - α ^ 2 * r ^ 2 ≤ 1 - α ^ 2 * lo ^ 2 := by
      have : lo ^ 2 ≤ r ^ 2 := by nlinarith [hr.1]
      nlinarith [sq_nonneg α]
    have hfac0 : 0 ≤ 1 - α ^ 2 * r ^ 2 := by
      have hαr : α * r ≤ 1 := (mul_le_mul_of_nonneg_left hr.2 hα0).trans hα1
      have h0 : 0 ≤ α * r := mul_nonneg hα0 (hlo.le.trans hr.1)
      nlinarith
    exact (mul_le_mul_of_nonpos_left hfac1 hδneg).trans
      (mul_le_mul_of_nonneg_right hdelta_lb hfac0)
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

private lemma horizonFn_pos_of_poly_Ioo_one_three_halves
    {a q α ε r θ : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) (3 / 2)) (hθ : |Real.cos θ| ≤ 1 / 10)
    (hQneg : radialMetricPoly 1 a q α r ≤ 0) (hε0 : 0 ≤ ε)
    (hP : 0 < (r ^ 2 + a ^ 2 * (1 / 100)) ^ 2 * radialMetricPoly 1 a q α r +
      a ^ 2 * ε * r * (99 / 100)) :
    0 < horizonFn 1 a q α ε r θ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr.1
  have hc2 : Real.cos θ ^ 2 ≤ 1 / 100 := by
    have h1 := sq_le_sq' (abs_le.mp hθ).1 (abs_le.mp hθ).2
    nlinarith
  have hs2 : 99 / 100 ≤ Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hρ_pos : 0 < rhoSq a r θ := rhoSq_pos_of_ne_zero hr_pos.ne'
  have hρ_ub : rhoSq a r θ ≤ r ^ 2 + a ^ 2 * (1 / 100) := by
    rw [rhoSq_def]; linarith [mul_le_mul_of_nonneg_left hc2 (sq_nonneg a)]
  have hρ2_ub : (rhoSq a r θ) ^ 2 ≤ (r ^ 2 + a ^ 2 * (1 / 100)) ^ 2 := by nlinarith [hρ_pos.le]
  have hρ2_pos : 0 < (rhoSq a r θ) ^ 2 := pow_pos hρ_pos 2
  have hnum_lb : (r ^ 2 + a ^ 2 * (1 / 100)) ^ 2 * radialMetricPoly 1 a q α r +
      a ^ 2 * ε * r * (99 / 100) ≤
      (rhoSq a r θ) ^ 2 * radialMetricPoly 1 a q α r +
        a ^ 2 * ε * 1 ^ 3 * r * Real.sin θ ^ 2 := by
    have h1 := mul_le_mul_of_nonpos_right hρ2_ub hQneg
    have h2 : a ^ 2 * ε * r * (99 / 100) ≤ a ^ 2 * ε * 1 ^ 3 * r * Real.sin θ ^ 2 := by
      have haer : 0 ≤ a ^ 2 * ε * r := by positivity
      simpa using mul_le_mul_of_nonneg_left hs2 haer
    linarith
  have heq : (rhoSq a r θ) ^ 2 * horizonFn 1 a q α ε r θ =
      (rhoSq a r θ) ^ 2 * radialMetricPoly 1 a q α r +
        a ^ 2 * ε * 1 ^ 3 * r * Real.sin θ ^ 2 := by
    rw [horizonFn_def, deformFn_def]; field_simp [hρ2_pos.ne']
  exact pos_of_mul_pos_right (heq ▸ hP.trans_le hnum_lb) hρ2_pos.le

private lemma chargedDisjoint_poly_pos {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    0 < (r ^ 2 + (7 / 10 : ℝ) ^ 2 * (1 / 100)) ^ 2 *
        radialMetricPoly 1 (7 / 10) (3 / 5) (1 / 10) r +
      (7 / 10 : ℝ) ^ 2 * (1 / 2) * r * (99 / 100) := by
  rw [radialMetricPoly_def]
  set t : ℝ := r - 6 / 5
  have ht_lo : -1 / 5 ≤ t := by dsimp [t]; linarith [hr.1]
  have ht_hi : t ≤ 3 / 10 := by dsimp [t]; linarith [hr.2]
  have ht_abs : t ^ 2 ≤ 9 / 100 := by nlinarith
  have hpoly :
      (r ^ 2 + (7 / 10 : ℝ) ^ 2 * (1 / 100)) ^ 2 *
          (((7 / 10 : ℝ) ^ 2 + (3 / 5) ^ 2 - 2 * 1 * r + r ^ 2) * (1 - (1 / 10) ^ 2 * r ^ 2)) +
        (7 / 10 : ℝ) ^ 2 * (1 / 2) * r * (99 / 100) =
      (50559384953 / 781250000000 + 399011664161 / 1250000000000 * t + t ^ 2) +
        t ^ 2 * ((2854719316171 / 1000000000000 + 240769395193 / 25000000000 * t) +
          t ^ 2 * (100332556599 / 10000000000 + 5969263 / 1250000 * t) +
          t ^ 4 * (378101 / 500000 - 19 / 250 * t - 1 / 100 * t ^ 2)) := by
    have hr_eq : r = 6 / 5 + t := by dsimp [t]; ring
    rw [hr_eq]; ring
  have hq : 0 < 50559384953 / 781250000000 + 399011664161 / 1250000000000 * t + t ^ 2 := by
    nlinarith [sq_nonneg (t + 399011664161 / 2500000000000)]
  have hR1 : 0 ≤ 2854719316171 / 1000000000000 + 240769395193 / 25000000000 * t := by nlinarith
  have hR2 : 0 ≤ 100332556599 / 10000000000 + 5969263 / 1250000 * t := by nlinarith
  have hR3 : 0 ≤ 378101 / 500000 - 19 / 250 * t - 1 / 100 * t ^ 2 := by nlinarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht4 : 0 ≤ t ^ 4 := by positivity
  rw [hpoly]
  nlinarith [mul_nonneg ht2 (add_nonneg (add_nonneg hR1 (mul_nonneg ht2 hR2)) (mul_nonneg ht4 hR3))]

/-- For the charged Fig. 1 left parameters, `horizonFn` is strictly positive near the equator
`|cos θ| ≤ 1/10` throughout `r ∈ (0, 10)`. -/
theorem chargedDisjoint_equatorial_pos {r θ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 10)
    (hθ : |Real.cos θ| ≤ 1 / 10) :
    0 < horizonFn 1 (7 / 10) (3 / 5) (1 / 10) (1 / 2) r θ := by
  have h1a : 0 < (1 - (1 / 10 : ℝ) ^ 2 * r ^ 2) := by nlinarith [hr.1, hr.2]
  by_cases hlow : r ≤ 1 / 2
  · exact horizonFn_pos_of_Q_pos (by rw [radialMetricPoly_def]; exact mul_pos (by nlinarith) h1a)
      (by norm_num) zero_le_one hr.1
  · by_cases hhigh : 3 / 2 ≤ r
    · exact horizonFn_pos_of_Q_pos (by rw [radialMetricPoly_def]; exact mul_pos (by nlinarith) h1a)
        (by norm_num) zero_le_one hr.1
    · push Not at hlow hhigh
      by_cases h34 : r ≤ 3 / 4
      · exact horizonFn_pos_on_subinterval_le_one (by norm_num) (by norm_num)
          ⟨hlow.le, h34⟩ hθ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · by_cases h1 : r ≤ 1
        · exact horizonFn_pos_on_subinterval_le_one (by norm_num) le_rfl
            ⟨(not_le.mp h34).le, h1⟩ hθ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
        · have hr13 : r ∈ Set.Icc (1 : ℝ) (3 / 2) := ⟨(not_le.mp h1).le, hhigh.le⟩
          by_cases hQpos : 0 < radialMetricPoly 1 (7 / 10) (3 / 5) (1 / 10) r
          · exact horizonFn_pos_of_Q_pos hQpos (by norm_num) zero_le_one hr.1
          · exact horizonFn_pos_of_poly_Ioo_one_three_halves hr13 hθ (not_lt.mp hQpos)
              (by norm_num) (chargedDisjoint_poly_pos hr13)

/-- North polar root in `(1, 2)` for the charged Fig. 1 left horizon. -/
theorem chargedDisjoint_north_cap_exists :
    ∃ r ∈ Set.Ioo (1 : ℝ) 2, horizonFn 1 (7 / 10) (3 / 5) (1 / 10) (1 / 2) r 0 = 0 :=
  polar_root_exists_Ioo (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)

/-- South polar root in `(1, 2)` for the charged Fig. 1 left horizon. -/
theorem chargedDisjoint_south_cap_exists :
    ∃ r ∈ Set.Ioo (1 : ℝ) 2, horizonFn 1 (7 / 10) (3 / 5) (1 / 10) (1 / 2) r Real.pi = 0 :=
  polar_root_exists_Ioo (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)

/-- The charged Fig. 1 left event horizon surface is not preconnected. -/
theorem not_isPreconnected_chargedDisjoint_horizon :
    ¬ IsPreconnected (horizonSurface3D 1 (7 / 10) (3 / 5) (1 / 10) (1 / 2) 0 10) := by
  apply not_isPreconnected_horizonSurface3D_of_equatorial_gap le_rfl
  · intro r hr θ hcos
    exact (chargedDisjoint_equatorial_pos hr (by rw [hcos, abs_zero]; norm_num)).ne'
  · obtain ⟨r, hr, hH⟩ := chargedDisjoint_north_cap_exists
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hH⟩
  · obtain ⟨r, hr, hH⟩ := chargedDisjoint_south_cap_exists
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hH⟩

/-- The charged Fig. 1 left event horizon surface is disconnected. -/
theorem not_isConnected_chargedDisjoint_horizon :
    ¬ IsConnected (horizonSurface3D 1 (7 / 10) (3 / 5) (1 / 10) (1 / 2) 0 10) :=
  fun hc ↦ not_isPreconnected_chargedDisjoint_horizon hc.isPreconnected

private lemma unchargedDisjoint_poly_pos {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    0 < (r ^ 2 + (89 / 100 : ℝ) ^ 2 * (1 / 100)) ^ 2 *
        radialMetricPoly 1 (89 / 100) 0 (1 / 10) r +
      (89 / 100 : ℝ) ^ 2 * (2 / 5) * r * (99 / 100) := by
  rw [radialMetricPoly_def]
  set t : ℝ := r - 6 / 5
  have ht_lo : -1 / 5 ≤ t := by dsimp [t]; linarith [hr.1]
  have ht_hi : t ≤ 3 / 10 := by dsimp [t]; linarith [hr.2]
  have ht_abs : t ^ 2 ≤ 9 / 100 := by nlinarith
  have hpoly :
      (r ^ 2 + (89 / 100 : ℝ) ^ 2 * (1 / 100)) ^ 2 *
          (((89 / 100 : ℝ) ^ 2 + 0 ^ 2 - 2 * 1 * r + r ^ 2) * (1 - (1 / 10) ^ 2 * r ^ 2)) +
        (89 / 100 : ℝ) ^ 2 * (2 / 5) * r * (99 / 100) =
      (23028518843016797 / 781250000000000000 -
          1838827323447283 / 1250000000000000000 * t + t ^ 2) +
        t ^ 2 * ((2385273679566958639 / 1000000000000000000 +
            2347308014625913 / 250000000000000 * t) +
          t ^ 2 * (999328145609559 / 100000000000000 + 597408127 / 125000000 * t) +
          t ^ 4 * (37836029 / 50000000 - 19 / 250 * t - 1 / 100 * t ^ 2)) := by
    have hr_eq : r = 6 / 5 + t := by dsimp [t]; ring
    rw [hr_eq]; ring
  have hq : 0 < 23028518843016797 / 781250000000000000 -
      1838827323447283 / 1250000000000000000 * t + t ^ 2 := by
    nlinarith [sq_nonneg (t - 1838827323447283 / 2500000000000000000)]
  have hR1 : 0 ≤ 2385273679566958639 / 1000000000000000000 +
      2347308014625913 / 250000000000000 * t := by nlinarith
  have hR2 : 0 ≤ 999328145609559 / 100000000000000 + 597408127 / 125000000 * t := by nlinarith
  have hR3 : 0 ≤ 37836029 / 50000000 - 19 / 250 * t - 1 / 100 * t ^ 2 := by nlinarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht4 : 0 ≤ t ^ 4 := by positivity
  rw [hpoly]
  nlinarith [mul_nonneg ht2 (add_nonneg (add_nonneg hR1 (mul_nonneg ht2 hR2)) (mul_nonneg ht4 hR3))]

/-- For the uncharged Fig. 4 left parameters, `horizonFn` is strictly positive near the equator
`|cos θ| ≤ 1/10` throughout `r ∈ (0, 10)`. -/
theorem unchargedDisjoint_equatorial_pos {r θ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 10)
    (hθ : |Real.cos θ| ≤ 1 / 10) :
    0 < horizonFn 1 (89 / 100) 0 (1 / 10) (2 / 5) r θ := by
  have h1a : 0 < (1 - (1 / 10 : ℝ) ^ 2 * r ^ 2) := by nlinarith [hr.1, hr.2]
  by_cases hlow : r ≤ 1 / 2
  · exact horizonFn_pos_of_Q_pos (by rw [radialMetricPoly_def]; exact mul_pos (by nlinarith) h1a)
      (by norm_num) zero_le_one hr.1
  · by_cases hhigh : 3 / 2 ≤ r
    · exact horizonFn_pos_of_Q_pos (by rw [radialMetricPoly_def]; exact mul_pos (by nlinarith) h1a)
        (by norm_num) zero_le_one hr.1
    · push Not at hlow hhigh
      by_cases h34 : r ≤ 3 / 4
      · exact horizonFn_pos_on_subinterval_le_one (by norm_num) (by norm_num)
          ⟨hlow.le, h34⟩ hθ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · by_cases h1 : r ≤ 1
        · exact horizonFn_pos_on_subinterval_le_one (by norm_num) le_rfl
            ⟨(not_le.mp h34).le, h1⟩ hθ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
        · have hr13 : r ∈ Set.Icc (1 : ℝ) (3 / 2) := ⟨(not_le.mp h1).le, hhigh.le⟩
          by_cases hQpos : 0 < radialMetricPoly 1 (89 / 100) 0 (1 / 10) r
          · exact horizonFn_pos_of_Q_pos hQpos (by norm_num) zero_le_one hr.1
          · exact horizonFn_pos_of_poly_Ioo_one_three_halves hr13 hθ (not_lt.mp hQpos)
              (by norm_num) (unchargedDisjoint_poly_pos hr13)

/-- North polar root in `(1, 2)` for the uncharged Fig. 4 left horizon. -/
theorem unchargedDisjoint_north_cap_exists :
    ∃ r ∈ Set.Ioo (1 : ℝ) 2, horizonFn 1 (89 / 100) 0 (1 / 10) (2 / 5) r 0 = 0 :=
  polar_root_exists_Ioo (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)

/-- South polar root in `(1, 2)` for the uncharged Fig. 4 left horizon. -/
theorem unchargedDisjoint_south_cap_exists :
    ∃ r ∈ Set.Ioo (1 : ℝ) 2, horizonFn 1 (89 / 100) 0 (1 / 10) (2 / 5) r Real.pi = 0 :=
  polar_root_exists_Ioo (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)
    (by simp [horizonFn_def, radialMetricPoly_def]; norm_num)

/-- The uncharged Fig. 4 left event horizon surface is not preconnected. -/
theorem not_isPreconnected_unchargedDisjoint_horizon :
    ¬ IsPreconnected (horizonSurface3D 1 (89 / 100) 0 (1 / 10) (2 / 5) 0 10) := by
  apply not_isPreconnected_horizonSurface3D_of_equatorial_gap le_rfl
  · intro r hr θ hcos
    exact (unchargedDisjoint_equatorial_pos hr (by rw [hcos, abs_zero]; norm_num)).ne'
  · obtain ⟨r, hr, hH⟩ := unchargedDisjoint_north_cap_exists
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hH⟩
  · obtain ⟨r, hr, hH⟩ := unchargedDisjoint_south_cap_exists
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hH⟩

/-- The uncharged Fig. 4 left event horizon surface is disconnected. -/
theorem not_isConnected_unchargedDisjoint_horizon :
    ¬ IsConnected (horizonSurface3D 1 (89 / 100) 0 (1 / 10) (2 / 5) 0 10) :=
  fun hc ↦ not_isPreconnected_unchargedDisjoint_horizon hc.isPreconnected

/-! ### 3. Connected Spherical Horizon Topology -/

/-- The event horizon numerator expressed directly in terms of `r` and `c = cos θ`. -/
def horizonFnCos (M a q α ε r c : ℝ) : ℝ :=
  radialMetricPoly M a q α r +
    a ^ 2 * (ε * M ^ 3 * r / (r ^ 2 + a ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2)

theorem horizonFnCos_def (M a q α ε r c : ℝ) :
    horizonFnCos M a q α ε r c =
      radialMetricPoly M a q α r +
        a ^ 2 * (ε * M ^ 3 * r / (r ^ 2 + a ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) := by rfl

@[simp]
theorem horizonFnCos_cos (M a q α ε r θ : ℝ) :
    horizonFnCos M a q α ε r (Real.cos θ) = horizonFn M a q α ε r θ := by
  rw [horizonFnCos_def, horizonFn_def, deformFn_def, rhoSq_def]
  rw [eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)]

private lemma continuousOn_horizonFnCos_r (M a q α ε c rMin rMax : ℝ) (hr0 : 0 < rMin) :
    ContinuousOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax) := by
  have hQ : Continuous (fun r : ℝ ↦ radialMetricPoly M a q α r) := by
    simp only [radialMetricPoly_def]; fun_prop
  have hden : ∀ r ∈ Set.Icc rMin rMax, (r ^ 2 + a ^ 2 * c ^ 2) ^ 2 ≠ 0 := fun r hr ↦ by
    have : 0 < r ^ 2 := sq_pos_of_ne_zero (hr0.trans_le hr.1).ne'
    exact pow_ne_zero 2 (by linarith [mul_nonneg (sq_nonneg a) (sq_nonneg c)])
  have hfrac : ContinuousOn (fun r : ℝ ↦ ε * M ^ 3 * r / (r ^ 2 + a ^ 2 * c ^ 2) ^ 2)
      (Set.Icc rMin rMax) :=
    (continuous_const.mul continuous_id).continuousOn.div
      ((continuous_pow 2 |>.add continuous_const).pow 2).continuousOn hden
  have hfun : (fun r ↦ horizonFnCos M a q α ε r c) =
      fun r ↦ radialMetricPoly M a q α r +
        a ^ 2 * (ε * M ^ 3 * r / (r ^ 2 + a ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) := by
    funext r; exact horizonFnCos_def M a q α ε r c
  rw [hfun]
  exact hQ.continuousOn.add ((continuousOn_const.mul hfrac).mul continuousOn_const)

private lemma continuous_horizonFnCos_c (M a q α ε r : ℝ) (hr : 0 < r) :
    Continuous (fun c ↦ horizonFnCos M a q α ε r c) := by
  have hden : ∀ c : ℝ, (r ^ 2 + a ^ 2 * c ^ 2) ^ 2 ≠ 0 := fun c ↦ by
    have : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
    exact pow_ne_zero 2 (by linarith [mul_nonneg (sq_nonneg a) (sq_nonneg c)])
  have hfun : (fun c ↦ horizonFnCos M a q α ε r c) =
      fun c ↦ radialMetricPoly M a q α r +
        a ^ 2 * (ε * M ^ 3 * r / (r ^ 2 + a ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) := by
    funext c; exact horizonFnCos_def M a q α ε r c
  rw [hfun]
  refine continuous_const.add
    ((continuous_const.mul ?_).mul (continuous_const.sub (continuous_pow 2)))
  exact continuous_const.div
    ((continuous_const.add (continuous_const.mul (continuous_pow 2))).pow 2) hden

private lemma existsUnique_root_horizonFnCos {M a q α ε rMin rMax : ℝ}
    (hr0 : 0 < rMin) (hrm : rMin < rMax)
    (hlo : ∀ c ∈ Set.Icc (-1 : ℝ) 1, horizonFnCos M a q α ε rMin c < 0)
    (hhi : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < horizonFnCos M a q α ε rMax c)
    (hmono : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax)) :
    ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      ∃! r : ℝ, r ∈ Set.Ioo rMin rMax ∧ horizonFnCos M a q α ε r c = 0 := by
  intro c hc
  have hcont := continuousOn_horizonFnCos_r M a q α ε c rMin rMax hr0
  obtain ⟨r, hrIcc, hr0eq⟩ := intermediate_value_Icc hrm.le hcont ⟨(hlo c hc).le, (hhi c hc).le⟩
  have hrIoo : r ∈ Set.Ioo rMin rMax := by
    refine ⟨lt_of_le_of_ne hrIcc.1 ?_, lt_of_le_of_ne hrIcc.2 ?_⟩
    · rintro rfl; exact (hlo c hc).ne hr0eq
    · rintro rfl; exact (hhi c hc).ne' hr0eq
  refine ⟨r, ⟨hrIoo, hr0eq⟩, fun r' ⟨hr'Ioo, hr'eq⟩ ↦ ?_⟩
  rcases lt_trichotomy r' r with hlt | heq | hgt
  · exfalso; have := hmono c hc ⟨hr'Ioo.1.le, hr'Ioo.2.le⟩ hrIcc hlt; linarith
  · exact heq
  · exfalso; have := hmono c hc hrIcc ⟨hr'Ioo.1.le, hr'Ioo.2.le⟩ hgt; linarith

private noncomputable def rootCos {M a q α ε rMin rMax : ℝ}
    (hr0 : 0 < rMin) (hrm : rMin < rMax)
    (hlo : ∀ c ∈ Set.Icc (-1 : ℝ) 1, horizonFnCos M a q α ε rMin c < 0)
    (hhi : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < horizonFnCos M a q α ε rMax c)
    (hmono : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax))
    (c : ℝ) : ℝ :=
  if hc : c ∈ Set.Icc (-1 : ℝ) 1 then
    (existsUnique_root_horizonFnCos hr0 hrm hlo hhi hmono c hc).exists.choose
  else rMin

private lemma rootCos_spec {M a q α ε rMin rMax : ℝ}
    (hr0 : 0 < rMin) (hrm : rMin < rMax)
    (hlo : ∀ c ∈ Set.Icc (-1 : ℝ) 1, horizonFnCos M a q α ε rMin c < 0)
    (hhi : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < horizonFnCos M a q α ε rMax c)
    (hmono : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax))
    {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    rootCos hr0 hrm hlo hhi hmono c ∈ Set.Ioo rMin rMax ∧
      horizonFnCos M a q α ε (rootCos hr0 hrm hlo hhi hmono c) c = 0 := by
  dsimp [rootCos]; rw [dite_eq_left hc]
  exact (existsUnique_root_horizonFnCos hr0 hrm hlo hhi hmono c hc).exists.choose_spec

private lemma rootCos_eq {M a q α ε rMin rMax : ℝ}
    (hr0 : 0 < rMin) (hrm : rMin < rMax)
    (hlo : ∀ c ∈ Set.Icc (-1 : ℝ) 1, horizonFnCos M a q α ε rMin c < 0)
    (hhi : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < horizonFnCos M a q α ε rMax c)
    (hmono : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax))
    {c r : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo rMin rMax) (hH : horizonFnCos M a q α ε r c = 0) :
    rootCos hr0 hrm hlo hhi hmono c = r :=
  (existsUnique_root_horizonFnCos hr0 hrm hlo hhi hmono c hc).unique
    (rootCos_spec hr0 hrm hlo hhi hmono hc) ⟨hr, hH⟩

private lemma continuousOn_rootCos {M a q α ε rMin rMax : ℝ}
    (hr0 : 0 < rMin) (hrm : rMin < rMax)
    (hlo : ∀ c ∈ Set.Icc (-1 : ℝ) 1, horizonFnCos M a q α ε rMin c < 0)
    (hhi : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < horizonFnCos M a q α ε rMax c)
    (hmono : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax)) :
    ContinuousOn (rootCos hr0 hrm hlo hhi hmono) (Set.Icc (-1 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro c₀ hc₀ ε' hε'
  set r₀ := rootCos hr0 hrm hlo hhi hmono c₀
  obtain ⟨hr₀_mem, hF₀⟩ := rootCos_spec hr0 hrm hlo hhi hmono hc₀
  let δ := min (ε' / 2) (min (r₀ - rMin) (rMax - r₀))
  have hδ : 0 < δ := lt_min (half_pos hε') (lt_min (sub_pos.mpr hr₀_mem.1) (sub_pos.mpr hr₀_mem.2))
  have hδ1 : δ ≤ ε' / 2 := min_le_left _ _
  have hδ2 : δ ≤ r₀ - rMin := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ rMax - r₀ := (min_le_right _ _).trans (min_le_right _ _)
  let r₁ := r₀ - δ
  let r₂ := r₀ + δ
  have hr₁_Icc : r₁ ∈ Set.Icc rMin rMax := ⟨by linarith, by linarith [hr₀_mem.2]⟩
  have hr₂_Icc : r₂ ∈ Set.Icc rMin rMax := ⟨by linarith [hr₀_mem.1], by linarith⟩
  have hr₀_Icc : r₀ ∈ Set.Icc rMin rMax := ⟨hr₀_mem.1.le, hr₀_mem.2.le⟩
  have hF₁ : horizonFnCos M a q α ε r₁ c₀ < 0 :=
    hF₀ ▸ hmono c₀ hc₀ hr₁_Icc hr₀_Icc (by dsimp [r₁]; linarith)
  have hF₂ : 0 < horizonFnCos M a q α ε r₂ c₀ :=
    hF₀ ▸ hmono c₀ hc₀ hr₀_Icc hr₂_Icc (by dsimp [r₂]; linarith)
  obtain ⟨η₁, hη₁, hb₁⟩ := Metric.continuousAt_iff.mp
    (continuous_horizonFnCos_c M a q α ε r₁ (hr0.trans_le hr₁_Icc.1)).continuousAt
    (-(horizonFnCos M a q α ε r₁ c₀)) (neg_pos.mpr hF₁)
  obtain ⟨η₂, hη₂, hb₂⟩ := Metric.continuousAt_iff.mp
    (continuous_horizonFnCos_c M a q α ε r₂ (hr0.trans_le hr₂_Icc.1)).continuousAt
    (horizonFnCos M a q α ε r₂ c₀) hF₂
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun c hc hdc ↦ ?_⟩
  have hc₁ : horizonFnCos M a q α ε r₁ c < 0 := by
    have hd := hb₁ (hdc.trans_le (min_le_left η₁ η₂))
    rw [Real.dist_eq, abs_lt] at hd; linarith [hd.2]
  have hc₂ : 0 < horizonFnCos M a q α ε r₂ c := by
    have hd := hb₂ (hdc.trans_le (min_le_right η₁ η₂))
    rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1]
  obtain ⟨hrc_mem, hrc0⟩ := rootCos_spec hr0 hrm hlo hhi hmono hc
  have hrc_Icc : rootCos hr0 hrm hlo hhi hmono c ∈ Set.Icc rMin rMax :=
    ⟨hrc_mem.1.le, hrc_mem.2.le⟩
  have hlt1 : r₁ < rootCos hr0 hrm hlo hhi hmono c := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hc₁; linarith
    · have := hmono c hc hrc_Icc hr₁_Icc hlt; linarith
  have hlt2 : rootCos hr0 hrm hlo hhi hmono c < r₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hc₂; linarith
    · have := hmono c hc hr₂_Icc hrc_Icc hlt; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> dsimp [r₁, r₂] at hlt1 hlt2 <;> linarith

private lemma sphere_coord2_mem_Icc {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    u 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hsq : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hnorm, one_pow] at hsq
  exact ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)],
    by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]⟩

private lemma sphere_point_eq_sphericalToCartesian {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {r : ℝ} :
    ∃ φ : ℝ, sphericalToCartesian r (Real.arccos (u 2)) φ = r • u := by
  have hu2 := sphere_coord2_mem_Icc hu
  have hnorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hsq : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
    have := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 ↦ ℝ) u
    rw [hnorm, one_pow, Fin.sum_univ_three] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hsin : Real.sin (Real.arccos (u 2)) = √((u 0) ^ 2 + (u 1) ^ 2) := by
    rw [Real.sin_arccos]; congr 1; linarith
  have hcos : Real.cos (Real.arccos (u 2)) = u 2 := Real.cos_arccos hu2.1 hu2.2
  by_cases hxy : u 0 = 0 ∧ u 1 = 0
  · refine ⟨0, ?_⟩
    have hsin0 : Real.sin (Real.arccos (u 2)) = 0 := by rw [hsin, hxy.1, hxy.2]; norm_num
    rw [WithLp.ext_iff]; funext i
    change sphericalToCartesian r (Real.arccos (u 2)) 0 i = (r • u) i
    rw [sphericalToCartesian_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · simp [hxy.1, hsin0]
    · simp [hxy.2, hsin0]
    · simp [hcos]
  · let z : ℂ := ⟨u 0, u 1⟩
    have hz_ne : z ≠ 0 := fun hz ↦ hxy ⟨congrArg Complex.re hz, congrArg Complex.im hz⟩
    have hz_norm : ‖z‖ = Real.sin (Real.arccos (u 2)) := by
      rw [hsin, Complex.norm_def]; congr 1; simp [Complex.normSq_apply, z, sq]
    let φ := Complex.arg z
    refine ⟨φ, ?_⟩
    have hcos_arg : Real.cos φ = u 0 / Real.sin (Real.arccos (u 2)) := by
      rw [Complex.cos_arg hz_ne, hz_norm]
    have hsin_arg : Real.sin φ = u 1 / Real.sin (Real.arccos (u 2)) := by
      rw [Complex.sin_arg, hz_norm]
    have hsin_ne : Real.sin (Real.arccos (u 2)) ≠ 0 := hz_norm ▸ norm_ne_zero_iff.mpr hz_ne
    rw [WithLp.ext_iff]; funext i
    change sphericalToCartesian r (Real.arccos (u 2)) φ i = (r • u) i
    rw [sphericalToCartesian_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · simp [hcos_arg]; field_simp [hsin_ne]
    · simp [hsin_arg]; field_simp [hsin_ne]
    · simp [hcos]

/-- Homeomorphism between the unit sphere `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 3)` and
`horizonSurface3D M a q α ε rMin rMax` when `horizonFnCos · c` crosses `0` strictly monotonically
on `[rMin, rMax]` for every `c ∈ [-1, 1]`. -/
def horizonSurface3DSphereHomeomorph {M a q α ε rMin rMax : ℝ}
    (hr0 : 0 < rMin) (hrm : rMin < rMax)
    (hlo : ∀ c ∈ Set.Icc (-1 : ℝ) 1, horizonFnCos M a q α ε rMin c < 0)
    (hhi : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < horizonFnCos M a q α ε rMax c)
    (hmono : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      horizonSurface3D M a q α ε rMin rMax where
  toFun u :=
    ⟨rootCos hr0 hrm hlo hhi hmono (u.1 2) • u.1, by
      have hu2 := sphere_coord2_mem_Icc u.2
      obtain ⟨hr_mem, hH⟩ := rootCos_spec hr0 hrm hlo hhi hmono hu2
      obtain ⟨φ, hφ⟩ := sphere_point_eq_sphericalToCartesian u.2
        (r := rootCos hr0 hrm hlo hhi hmono (u.1 2))
      rw [mem_horizonSurface3D_iff]
      refine ⟨rootCos hr0 hrm hlo hhi hmono (u.1 2), hr_mem, Real.arccos (u.1 2),
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, φ, ?_, hφ⟩
      rw [← horizonFnCos_cos, Real.cos_arccos hu2.1 hu2.2, hH]⟩
  invFun p :=
    ⟨‖p.1‖⁻¹ • p.1, by
      obtain ⟨r, hr, θ, _, φ, _, hp_eq⟩ := mem_horizonSurface3D_iff.mp p.2
      have hr_pos : 0 < r := hr0.trans hr.1
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, ← hp_eq,
        norm_sphericalToCartesian hr_pos.le, inv_mul_cancel₀ hr_pos.ne']⟩
  left_inv u := by
    ext1
    have hu2 := sphere_coord2_mem_Icc u.2
    have hr_pos : 0 < rootCos hr0 hrm hlo hhi hmono (u.1 2) :=
      hr0.trans (rootCos_spec hr0 hrm hlo hhi hmono hu2).1.1
    have hns : ‖rootCos hr0 hrm hlo hhi hmono (u.1 2) • u.1‖ =
        rootCos hr0 hrm hlo hhi hmono (u.1 2) := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    dsimp only
    rw [hns, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
  right_inv p := by
    ext1
    obtain ⟨r, hr, θ, _, φ, hH, hp_eq⟩ := mem_horizonSurface3D_iff.mp p.2
    have hr_pos : 0 < r := hr0.trans hr.1
    have hnorm_p : ‖p.1‖ = r := by rw [← hp_eq, norm_sphericalToCartesian hr_pos.le]
    have hcos_mem : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hcoord2 : (‖p.1‖⁻¹ • p.1) 2 = Real.cos θ := by
      rw [PiLp.smul_apply, smul_eq_mul, hnorm_p, ← hp_eq, sphericalToCartesian_two]
      field_simp [hr_pos.ne']
    have hroot : rootCos hr0 hrm hlo hhi hmono ((‖p.1‖⁻¹ • p.1) 2) = ‖p.1‖ := by
      rw [hcoord2, hnorm_p]
      exact rootCos_eq hr0 hrm hlo hhi hmono hcos_mem hr (by rw [horizonFnCos_cos, hH])
    dsimp only
    rw [hroot, smul_smul, mul_inv_cancel₀ (hnorm_p ▸ hr_pos.ne'), one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc2 : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.1 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_subtype_val
    have hroot_cont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        rootCos hr0 hrm hlo hhi hmono (u.1 2)) :=
      (continuousOn_rootCos hr0 hrm hlo hhi hmono).comp_continuous hc2 fun u ↦
        sphere_coord2_mem_Icc u.2
    exact hroot_cont.smul continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hne : ∀ p : horizonSurface3D M a q α ε rMin rMax, ‖p.1‖ ≠ 0 := fun p ↦ by
      obtain ⟨r, hr, θ, _, φ, _, hp_eq⟩ := mem_horizonSurface3D_iff.mp p.2
      rw [← hp_eq, norm_sphericalToCartesian (hr0.trans hr.1).le]
      exact (hr0.trans hr.1).ne'
    exact (continuous_subtype_val.norm.inv₀ hne).smul continuous_subtype_val

@[simp]
theorem horizonSurface3DSphereHomeomorph_symm_coe {M a q α ε rMin rMax : ℝ}
    (hr0 : 0 < rMin) (hrm : rMin < rMax)
    (hlo : ∀ c ∈ Set.Icc (-1 : ℝ) 1, horizonFnCos M a q α ε rMin c < 0)
    (hhi : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < horizonFnCos M a q α ε rMax c)
    (hmono : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax))
    (p : horizonSurface3D M a q α ε rMin rMax) :
    ((horizonSurface3DSphereHomeomorph hr0 hrm hlo hhi hmono).symm p :
      EuclideanSpace ℝ (Fin 3)) = ‖p.1‖⁻¹ • p.1 := by rfl

/-- Under the radial-monotonicity hypotheses, `horizonSurface3D M a q α ε rMin rMax` is
connected. -/
theorem isConnected_horizonSurface3D_of_strictMono {M a q α ε rMin rMax : ℝ}
    (hr0 : 0 < rMin) (hrm : rMin < rMax)
    (hlo : ∀ c ∈ Set.Icc (-1 : ℝ) 1, horizonFnCos M a q α ε rMin c < 0)
    (hhi : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < horizonFnCos M a q α ε rMax c)
    (hmono : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax)) :
    IsConnected (horizonSurface3D M a q α ε rMin rMax) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hCS : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  have hCH : ConnectedSpace (horizonSurface3D M a q α ε rMin rMax) :=
    (horizonSurface3DSphereHomeomorph hr0 hrm hlo hhi hmono).connectedSpace_iff.mp hCS
  exact isConnected_iff_connectedSpace.mpr hCH

/-- Under the radial-monotonicity hypotheses, `horizonSurface3D M a q α ε rMin rMax` is
compact. -/
theorem isCompact_horizonSurface3D_of_strictMono {M a q α ε rMin rMax : ℝ}
    (hr0 : 0 < rMin) (hrm : rMin < rMax)
    (hlo : ∀ c ∈ Set.Icc (-1 : ℝ) 1, horizonFnCos M a q α ε rMin c < 0)
    (hhi : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < horizonFnCos M a q α ε rMax c)
    (hmono : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos M a q α ε r c) (Set.Icc rMin rMax)) :
    IsCompact (horizonSurface3D M a q α ε rMin rMax) := by
  have hCS : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hCH : CompactSpace (horizonSurface3D M a q α ε rMin rMax) :=
    (horizonSurface3DSphereHomeomorph hr0 hrm hlo hhi hmono).compactSpace
  exact isCompact_iff_compactSpace.mpr hCH

private lemma hasDerivAt_horizonFnCos (M a q α ε c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x ↦ horizonFnCos M a q α ε x c)
      (2 * (r - M) * (1 - α ^ 2 * r ^ 2) -
        2 * α ^ 2 * r * (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) +
        a ^ 2 * ε * M ^ 3 * (1 - c ^ 2) * (a ^ 2 * c ^ 2 - 3 * r ^ 2) /
          (r ^ 2 + a ^ 2 * c ^ 2) ^ 3) r := by
  have hρ_pos : 0 < r ^ 2 + a ^ 2 * c ^ 2 := by
    have : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
    linarith [mul_nonneg (sq_nonneg a) (sq_nonneg c)]
  have h1 : HasDerivAt (fun x : ℝ ↦ a ^ 2 + q ^ 2 - 2 * M * x + x ^ 2) (-2 * M + 2 * r) r := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ a ^ 2 + q ^ 2 - 2 * M * x) (0 - 2 * M * 1) r :=
      (hasDerivAt_const r _).sub ((hasDerivAt_id r).const_mul (2 * M))
    convert hd1.add (hasDerivAt_pow 2 r) using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - α ^ 2 * x ^ 2) (-2 * α ^ 2 * r) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_pow 2 r).const_mul (α ^ 2)) using 1
    ring
  have hQ : HasDerivAt (fun x : ℝ ↦ radialMetricPoly M a q α x)
      (2 * (r - M) * (1 - α ^ 2 * r ^ 2) -
        2 * α ^ 2 * r * (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2)) r := by
    have hfun : (fun x : ℝ ↦ radialMetricPoly M a q α x) =
        fun x ↦ (a ^ 2 + q ^ 2 - 2 * M * x + x ^ 2) * (1 - α ^ 2 * x ^ 2) := by
      funext x; exact radialMetricPoly_def M a q α x
    rw [hfun]
    convert h1.mul h2 using 1; ring
  have hρ : HasDerivAt (fun x : ℝ ↦ x ^ 2 + a ^ 2 * c ^ 2) (2 * r) r := by
    convert (hasDerivAt_pow 2 r).add (hasDerivAt_const r (a ^ 2 * c ^ 2)) using 1
    ring
  have hρ2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + a ^ 2 * c ^ 2) ^ 2)
      (4 * r * (r ^ 2 + a ^ 2 * c ^ 2)) r := by
    convert hρ.pow 2 using 1
    ring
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
    convert (hdiv.const_mul (a ^ 2)).mul_const (1 - c ^ 2) using 1
    field_simp [hρ_pos.ne']; ring
  have hfun : (fun x ↦ horizonFnCos M a q α ε x c) =
      fun x ↦ radialMetricPoly M a q α x +
        a ^ 2 * (ε * M ^ 3 * x / (x ^ 2 + a ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) := by
    funext x; exact horizonFnCos_def M a q α ε x c
  rw [hfun]
  exact hQ.add hterm

/-- On `[1, 5/4]`, the charged Fig. 1 right horizon numerator is strictly negative for all `θ`. -/
theorem chargedSpherical_neg_on_Icc {r θ : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) (5 / 4)) :
    horizonFn 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) r θ < 0 := by
  rw [horizonFn_def, radialMetricPoly_def, deformFn_def]
  have h1 : (7 / 10 : ℝ) ^ 2 + (3 / 5) ^ 2 - 2 * 1 * r + r ^ 2 < 0 := by nlinarith [hr.1, hr.2]
  have h2 : 0 < 1 - (7 / 100 : ℝ) ^ 2 * r ^ 2 := by nlinarith [hr.1, hr.2]
  have hQ := mul_neg_of_neg_of_pos h1 h2
  have hdef : (7 / 10 : ℝ) ^ 2 * ((-7 / 10) * 1 ^ 3 * r / (rhoSq (7 / 10) r θ) ^ 2) *
      Real.sin θ ^ 2 ≤ 0 := by
    have hdiv := div_nonpos_of_nonpos_of_nonneg (by linarith [hr.1] :
      (-7 / 10 : ℝ) * 1 ^ 3 * r ≤ 0) (sq_nonneg (rhoSq (7 / 10) r θ))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdiv) (sq_nonneg _)
  linarith

/-- For the charged Fig. 1 right parameters, the event horizon surface on `(1, 2)` coincides
with that on `(5/4, 2)`. -/
theorem chargedSpherical_surface_eq :
    horizonSurface3D 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) 1 2 =
      horizonSurface3D 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) (5 / 4) 2 := by
  ext p
  simp only [mem_horizonSurface3D_iff]
  constructor
  · rintro ⟨r, hr, θ, hθ, φ, hH, rfl⟩
    refine ⟨r, ⟨?_, hr.2⟩, θ, hθ, φ, hH, rfl⟩
    by_contra hle; push Not at hle
    have := chargedSpherical_neg_on_Icc ⟨hr.1.le, hle⟩ (θ := θ)
    linarith
  · rintro ⟨r, hr, θ, hθ, φ, hH, rfl⟩
    exact ⟨r, ⟨by linarith [hr.1], hr.2⟩, θ, hθ, φ, hH, rfl⟩

private lemma chargedSpherical_strictMono :
    ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) r c)
        (Set.Icc (5 / 4) 2) := by
  intro c hc
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (continuousOn_horizonFnCos_r 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) c (5 / 4) 2 (by norm_num))
    (f' := fun r ↦ 2 * (r - 1) * (1 - (7 / 100 : ℝ) ^ 2 * r ^ 2) -
      2 * (7 / 100 : ℝ) ^ 2 * r * ((7 / 10 : ℝ) ^ 2 + (3 / 5) ^ 2 - 2 * 1 * r + r ^ 2) +
      (7 / 10 : ℝ) ^ 2 * (-7 / 10) * 1 ^ 3 * (1 - c ^ 2) *
        ((7 / 10 : ℝ) ^ 2 * c ^ 2 - 3 * r ^ 2) / (r ^ 2 + (7 / 10 : ℝ) ^ 2 * c ^ 2) ^ 3)
    (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rw [interior_Icc] at hr
    exact (hasDerivAt_horizonFnCos 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) c
      (by linarith [hr.1])).hasDerivWithinAt
  · rw [interior_Icc] at hr
    have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    have h1mc2 : 0 ≤ 1 - c ^ 2 := by linarith
    have hρ_pos : 0 < r ^ 2 + (7 / 10 : ℝ) ^ 2 * c ^ 2 := by
      have : 0 < r ^ 2 := by nlinarith [hr.1]
      linarith [mul_nonneg (sq_nonneg (7 / 10 : ℝ)) (sq_nonneg c)]
    have hdiff : (7 / 10 : ℝ) ^ 2 * c ^ 2 - 3 * r ^ 2 ≤ 0 := by nlinarith [hr.1]
    have hdef_nn : 0 ≤ (7 / 10 : ℝ) ^ 2 * (-7 / 10) * 1 ^ 3 * (1 - c ^ 2) *
        ((7 / 10 : ℝ) ^ 2 * c ^ 2 - 3 * r ^ 2) / (r ^ 2 + (7 / 10 : ℝ) ^ 2 * c ^ 2) ^ 3 :=
      div_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h1mc2) hdiff) (pow_nonneg hρ_pos.le 3)
    have hA : (1 / 4 : ℝ) ≤ r - 1 := by linarith [hr.1]
    have hB : (9804 / 10000 : ℝ) ≤ 1 - (7 / 100 : ℝ) ^ 2 * r ^ 2 := by nlinarith [hr.1, hr.2]
    have hterm1 : 2 * (1 / 4 : ℝ) * (9804 / 10000) ≤
        2 * (r - 1) * (1 - (7 / 100 : ℝ) ^ 2 * r ^ 2) := by nlinarith [hA, hB]
    have hterm2 : 2 * (7 / 100 : ℝ) ^ 2 * r *
        ((7 / 10 : ℝ) ^ 2 + (3 / 5) ^ 2 - 2 * 1 * r + r ^ 2) ≤ (196 / 10000) * (85 / 100) := by
      nlinarith [hr.1, hr.2]
    linarith

private lemma chargedSpherical_bounds :
    (∀ c ∈ Set.Icc (-1 : ℝ) 1,
      horizonFnCos 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) (5 / 4) c < 0) ∧
    (∀ c ∈ Set.Icc (-1 : ℝ) 1,
      0 < horizonFnCos 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) 2 c) := by
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [horizonFnCos_def, radialMetricPoly_def]
    have hQ : ((7 / 10 : ℝ) ^ 2 + (3 / 5) ^ 2 - 2 * 1 * (5 / 4) + (5 / 4) ^ 2) *
        (1 - (7 / 100 : ℝ) ^ 2 * (5 / 4) ^ 2) < 0 := by norm_num
    have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have hdef : (7 / 10 : ℝ) ^ 2 * ((-7 / 10) * 1 ^ 3 * (5 / 4) /
        ((5 / 4 : ℝ) ^ 2 + (7 / 10) ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))) h1mc2
    linarith
  · rw [horizonFnCos_def, radialMetricPoly_def]
    have hQ : (83334 / 100000 : ℝ) ≤ ((7 / 10 : ℝ) ^ 2 + (3 / 5) ^ 2 - 2 * 1 * 2 + 2 ^ 2) *
        (1 - (7 / 100 : ℝ) ^ 2 * 2 ^ 2) := by norm_num
    have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have h1mc2_le : 1 - c ^ 2 ≤ 1 := by linarith [sq_nonneg c]
    have hρ_lb : 16 ≤ ((2 : ℝ) ^ 2 + (7 / 10) ^ 2 * c ^ 2) ^ 2 := by
      have : (4 : ℝ) ≤ 2 ^ 2 + (7 / 10) ^ 2 * c ^ 2 := by
        linarith [mul_nonneg (sq_nonneg (7 / 10 : ℝ)) (sq_nonneg c)]
      nlinarith
    have hdiv_ub : (7 / 5 : ℝ) / ((2 : ℝ) ^ 2 + (7 / 10) ^ 2 * c ^ 2) ^ 2 ≤ 7 / 80 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hdef : -(49 / 100 : ℝ) * (7 / 80) ≤
        (7 / 10 : ℝ) ^ 2 * ((-7 / 10) * 1 ^ 3 * 2 /
          ((2 : ℝ) ^ 2 + (7 / 10) ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) := by
      have h1 : (7 / 10 : ℝ) ^ 2 * ((-7 / 10) * 1 ^ 3 * 2 /
          ((2 : ℝ) ^ 2 + (7 / 10) ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) =
          -((49 / 100 : ℝ) * ((7 / 5 : ℝ) / ((2 : ℝ) ^ 2 + (7 / 10) ^ 2 * c ^ 2) ^ 2) *
            (1 - c ^ 2)) := by ring
      rw [h1]
      have hnn : 0 ≤ (7 / 5 : ℝ) / ((2 : ℝ) ^ 2 + (7 / 10) ^ 2 * c ^ 2) ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv_ub (by norm_num : (0 : ℝ) ≤ 49 / 100)) h1mc2
      have h3 := mul_le_mul_of_nonneg_left h1mc2_le (by norm_num : (0 : ℝ) ≤ 49 / 100 * (7 / 80))
      linarith
    linarith

/-- The charged Fig. 1 right event horizon surface is homeomorphic to the unit 2-sphere. -/
theorem chargedSpherical_horizon_homeomorph_sphere :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      horizonSurface3D 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) 1 2) := by
  rw [chargedSpherical_surface_eq]
  exact ⟨horizonSurface3DSphereHomeomorph (by norm_num) (by norm_num)
    chargedSpherical_bounds.1 chargedSpherical_bounds.2 chargedSpherical_strictMono⟩

/-- The charged Fig. 1 right event horizon surface is connected. -/
theorem isConnected_chargedSpherical_horizon :
    IsConnected (horizonSurface3D 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) 1 2) := by
  rw [chargedSpherical_surface_eq]
  exact isConnected_horizonSurface3D_of_strictMono (by norm_num) (by norm_num)
    chargedSpherical_bounds.1 chargedSpherical_bounds.2 chargedSpherical_strictMono

/-- The charged Fig. 1 right event horizon surface is compact. -/
theorem isCompact_chargedSpherical_horizon :
    IsCompact (horizonSurface3D 1 (7 / 10) (3 / 5) (7 / 100) (-7 / 10) 1 2) := by
  rw [chargedSpherical_surface_eq]
  exact isCompact_horizonSurface3D_of_strictMono (by norm_num) (by norm_num)
    chargedSpherical_bounds.1 chargedSpherical_bounds.2 chargedSpherical_strictMono

private lemma unchargedSpherical_strictMono :
    ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      StrictMonoOn (fun r ↦ horizonFnCos 1 (2 / 5) 0 (3 / 50) (1 / 25) r c)
        (Set.Icc (8 / 5) 2) := by
  intro c hc
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (continuousOn_horizonFnCos_r 1 (2 / 5) 0 (3 / 50) (1 / 25) c (8 / 5) 2 (by norm_num))
    (f' := fun r ↦ 2 * (r - 1) * (1 - (3 / 50 : ℝ) ^ 2 * r ^ 2) -
      2 * (3 / 50 : ℝ) ^ 2 * r * ((2 / 5 : ℝ) ^ 2 + 0 ^ 2 - 2 * 1 * r + r ^ 2) +
      (2 / 5 : ℝ) ^ 2 * (1 / 25) * 1 ^ 3 * (1 - c ^ 2) *
        ((2 / 5 : ℝ) ^ 2 * c ^ 2 - 3 * r ^ 2) / (r ^ 2 + (2 / 5 : ℝ) ^ 2 * c ^ 2) ^ 3)
    (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rw [interior_Icc] at hr
    exact (hasDerivAt_horizonFnCos 1 (2 / 5) 0 (3 / 50) (1 / 25) c
      (by linarith [hr.1])).hasDerivWithinAt
  · rw [interior_Icc] at hr
    have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    have h1mc2 : 0 ≤ 1 - c ^ 2 := by linarith
    have h1mc2_le : 1 - c ^ 2 ≤ 1 := by linarith [sq_nonneg c]
    have hr_pos : 0 < r := by linarith [hr.1]
    have hr2_lb : (8 / 5 : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith [hr.1]
    have hr4_lb : (8 / 5 : ℝ) ^ 4 ≤ r ^ 4 := by nlinarith
    have hρ_lb : r ^ 2 ≤ r ^ 2 + (2 / 5 : ℝ) ^ 2 * c ^ 2 := by
      linarith [mul_nonneg (sq_nonneg (2 / 5 : ℝ)) (sq_nonneg c)]
    have hρ3_lb : r ^ 6 ≤ (r ^ 2 + (2 / 5 : ℝ) ^ 2 * c ^ 2) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ r ^ 2) hρ_lb 3
      simpa [← pow_mul] using this
    have hdef_lb : -(3 * (4 / 25 : ℝ) * (1 / 25) / (8 / 5) ^ 4) ≤
        (2 / 5 : ℝ) ^ 2 * (1 / 25) * 1 ^ 3 * (1 - c ^ 2) *
          ((2 / 5 : ℝ) ^ 2 * c ^ 2 - 3 * r ^ 2) / (r ^ 2 + (2 / 5 : ℝ) ^ 2 * c ^ 2) ^ 3 := by
      have h1 : -(3 * (4 / 25 : ℝ) * (1 / 25) * r ^ 2) ≤
          (2 / 5 : ℝ) ^ 2 * (1 / 25) * 1 ^ 3 * (1 - c ^ 2) *
            ((2 / 5 : ℝ) ^ 2 * c ^ 2 - 3 * r ^ 2) := by
        have : 0 ≤ (4 / 25 : ℝ) * (1 / 25) * (1 - c ^ 2) := by positivity
        nlinarith
      have hden_pos : 0 < (r ^ 2 + (2 / 5 : ℝ) ^ 2 * c ^ 2) ^ 3 := by positivity
      have h2 : -(3 * (4 / 25 : ℝ) * (1 / 25) * r ^ 2) / r ^ 6 ≤
          -(3 * (4 / 25 : ℝ) * (1 / 25) * r ^ 2) / (r ^ 2 + (2 / 5 : ℝ) ^ 2 * c ^ 2) ^ 3 := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hρ3_lb
      have h3 : -(3 * (4 / 25 : ℝ) * (1 / 25) * r ^ 2) / r ^ 6 =
          -(3 * (4 / 25 : ℝ) * (1 / 25)) / r ^ 4 := by
        field_simp [hr_pos.ne']
      have h4 : -(3 * (4 / 25 : ℝ) * (1 / 25) / (8 / 5) ^ 4) ≤
          -(3 * (4 / 25 : ℝ) * (1 / 25)) / r ^ 4 := by
        rw [neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hr4_lb
      have h5 := div_le_div_of_nonneg_right h1 hden_pos.le
      linarith
    have hterm1 : 2 * (3 / 5 : ℝ) * (2464 / 2500) ≤
        2 * (r - 1) * (1 - (3 / 50 : ℝ) ^ 2 * r ^ 2) := by nlinarith [hr.1, hr.2]
    have hterm2 : 2 * (3 / 50 : ℝ) ^ 2 * r * ((2 / 5 : ℝ) ^ 2 + 0 ^ 2 - 2 * 1 * r + r ^ 2) ≤
        (36 / 2500) * (4 / 25) := by nlinarith [hr.1, hr.2]
    have hval : (3 * (4 / 25 : ℝ) * (1 / 25) / (8 / 5) ^ 4) + (36 / 2500) * (4 / 25) <
        2 * (3 / 5 : ℝ) * (2464 / 2500) := by norm_num
    linarith

private lemma unchargedSpherical_bounds :
    (∀ c ∈ Set.Icc (-1 : ℝ) 1,
      horizonFnCos 1 (2 / 5) 0 (3 / 50) (1 / 25) (8 / 5) c < 0) ∧
    (∀ c ∈ Set.Icc (-1 : ℝ) 1,
      0 < horizonFnCos 1 (2 / 5) 0 (3 / 50) (1 / 25) 2 c) := by
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [horizonFnCos_def, radialMetricPoly_def]
    have hQ : ((2 / 5 : ℝ) ^ 2 + 0 ^ 2 - 2 * 1 * (8 / 5) + (8 / 5) ^ 2) *
        (1 - (3 / 50 : ℝ) ^ 2 * (8 / 5) ^ 2) ≤ -47 / 100 := by norm_num
    have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have h1mc2_le : 1 - c ^ 2 ≤ 1 := by linarith [sq_nonneg c]
    have hρ_lb : (8 / 5 : ℝ) ^ 4 ≤ ((8 / 5 : ℝ) ^ 2 + (2 / 5) ^ 2 * c ^ 2) ^ 2 := by
      have : (8 / 5 : ℝ) ^ 2 ≤ (8 / 5 : ℝ) ^ 2 + (2 / 5) ^ 2 * c ^ 2 := by
        linarith [mul_nonneg (sq_nonneg (2 / 5 : ℝ)) (sq_nonneg c)]
      nlinarith
    have hdiv_ub : (8 / 125 : ℝ) / ((8 / 5 : ℝ) ^ 2 + (2 / 5) ^ 2 * c ^ 2) ^ 2 ≤
        (8 / 125 : ℝ) / (8 / 5) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hρ_lb
    have hdef : (2 / 5 : ℝ) ^ 2 * ((1 / 25) * 1 ^ 3 * (8 / 5) /
        ((8 / 5 : ℝ) ^ 2 + (2 / 5) ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) ≤
        (4 / 25 : ℝ) * ((8 / 125 : ℝ) / (8 / 5) ^ 4) * 1 := by
      have heq : (2 / 5 : ℝ) ^ 2 * ((1 / 25) * 1 ^ 3 * (8 / 5) /
          ((8 / 5 : ℝ) ^ 2 + (2 / 5) ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) =
          (4 / 25 : ℝ) * ((8 / 125 : ℝ) / ((8 / 5 : ℝ) ^ 2 + (2 / 5) ^ 2 * c ^ 2) ^ 2) *
            (1 - c ^ 2) := by ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv_ub (by norm_num : (0 : ℝ) ≤ 4 / 25)) h1mc2
      have h2 := mul_le_mul_of_nonneg_left h1mc2_le
        (by norm_num : (0 : ℝ) ≤ (4 / 25 : ℝ) * ((8 / 125 : ℝ) / (8 / 5) ^ 4))
      exact h1.trans h2
    have hnum : (4 / 25 : ℝ) * ((8 / 125 : ℝ) / (8 / 5) ^ 4) * 1 < 47 / 100 := by norm_num
    linarith
  · rw [horizonFnCos_def, radialMetricPoly_def]
    have hQ : 0 < ((2 / 5 : ℝ) ^ 2 + 0 ^ 2 - 2 * 1 * 2 + 2 ^ 2) *
        (1 - (3 / 50 : ℝ) ^ 2 * 2 ^ 2) := by norm_num
    have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have hdef : 0 ≤ (2 / 5 : ℝ) ^ 2 * ((1 / 25) * 1 ^ 3 * 2 /
        ((2 : ℝ) ^ 2 + (2 / 5) ^ 2 * c ^ 2) ^ 2) * (1 - c ^ 2) := by positivity
    linarith

/-- On `[1, 8/5]`, the uncharged Fig. 4 right horizon numerator is strictly negative for all
`θ`. -/
theorem unchargedSpherical_neg_on_Icc {r θ : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) (8 / 5)) :
    horizonFn 1 (2 / 5) 0 (3 / 50) (1 / 25) r θ < 0 := by
  rw [horizonFn_def, radialMetricPoly_def, deformFn_def]
  have h1 : (2 / 5 : ℝ) ^ 2 + 0 ^ 2 - 2 * 1 * r + r ^ 2 ≤ -12 / 25 := by
    nlinarith [hr.1, hr.2]
  have h2 : (61924 / 62500 : ℝ) ≤ 1 - (3 / 50 : ℝ) ^ 2 * r ^ 2 := by
    nlinarith [hr.1, hr.2]
  have hQ : ((2 / 5 : ℝ) ^ 2 + 0 ^ 2 - 2 * 1 * r + r ^ 2) * (1 - (3 / 50 : ℝ) ^ 2 * r ^ 2) ≤
      (-12 / 25 : ℝ) * (61924 / 62500) := by nlinarith
  have hρ_lb : (1 : ℝ) ≤ rhoSq (2 / 5) r θ := by
    rw [rhoSq_def]
    have hr2 : (1 : ℝ) ≤ r ^ 2 := by nlinarith [hr.1]
    linarith [mul_nonneg (sq_nonneg (2 / 5 : ℝ)) (sq_nonneg (Real.cos θ))]
  have hρ2_lb : (1 : ℝ) ≤ (rhoSq (2 / 5) r θ) ^ 2 := by nlinarith
  have hdiv_ub : (1 / 25 : ℝ) * 1 ^ 3 * r / (rhoSq (2 / 5) r θ) ^ 2 ≤ 8 / 125 := by
    have hnum_le : (1 / 25 : ℝ) * 1 ^ 3 * r ≤ 8 / 125 := by linarith [hr.2]
    have hden_pos : 0 < (rhoSq (2 / 5) r θ) ^ 2 := by linarith
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
      (div_le_self (by norm_num) hρ2_lb)
  have hs2_le : Real.sin θ ^ 2 ≤ 1 := by
    linarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  have hdef_ub : (2 / 5 : ℝ) ^ 2 * ((1 / 25) * 1 ^ 3 * r / (rhoSq (2 / 5) r θ) ^ 2) *
      Real.sin θ ^ 2 ≤ (4 / 25 : ℝ) * (8 / 125) := by
    have h1' : (2 / 5 : ℝ) ^ 2 * ((1 / 25) * 1 ^ 3 * r / (rhoSq (2 / 5) r θ) ^ 2) ≤
        (4 / 25 : ℝ) * (8 / 125) := by
      have := mul_le_mul_of_nonneg_left hdiv_ub (sq_nonneg (2 / 5 : ℝ))
      linarith
    have hnn : 0 ≤ (2 / 5 : ℝ) ^ 2 * ((1 / 25) * 1 ^ 3 * r / (rhoSq (2 / 5) r θ) ^ 2) := by
      have : 0 ≤ r := by linarith [hr.1]
      positivity
    exact (mul_le_mul_of_nonneg_left hs2_le hnn).trans (by linarith)
  have hnum : (-12 / 25 : ℝ) * (61924 / 62500) + (4 / 25 : ℝ) * (8 / 125) < 0 := by norm_num
  linarith

/-- For the uncharged Fig. 4 right parameters, the event horizon surface on `(1, 2)` coincides
with that on `(8/5, 2)`. -/
theorem unchargedSpherical_surface_eq :
    horizonSurface3D 1 (2 / 5) 0 (3 / 50) (1 / 25) 1 2 =
      horizonSurface3D 1 (2 / 5) 0 (3 / 50) (1 / 25) (8 / 5) 2 := by
  ext p
  simp only [mem_horizonSurface3D_iff]
  constructor
  · rintro ⟨r, hr, θ, hθ, φ, hH, rfl⟩
    refine ⟨r, ⟨?_, hr.2⟩, θ, hθ, φ, hH, rfl⟩
    by_contra hle; push Not at hle
    have := unchargedSpherical_neg_on_Icc ⟨hr.1.le, hle⟩ (θ := θ)
    linarith
  · rintro ⟨r, hr, θ, hθ, φ, hH, rfl⟩
    exact ⟨r, ⟨by linarith [hr.1], hr.2⟩, θ, hθ, φ, hH, rfl⟩

/-- The uncharged Fig. 4 right event horizon surface is homeomorphic to the unit 2-sphere. -/
theorem unchargedSpherical_horizon_homeomorph_sphere :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      horizonSurface3D 1 (2 / 5) 0 (3 / 50) (1 / 25) 1 2) := by
  rw [unchargedSpherical_surface_eq]
  exact ⟨horizonSurface3DSphereHomeomorph (by norm_num) (by norm_num)
    unchargedSpherical_bounds.1 unchargedSpherical_bounds.2 unchargedSpherical_strictMono⟩

/-- The uncharged Fig. 4 right event horizon surface is connected. -/
theorem isConnected_unchargedSpherical_horizon :
    IsConnected (horizonSurface3D 1 (2 / 5) 0 (3 / 50) (1 / 25) 1 2) := by
  rw [unchargedSpherical_surface_eq]
  exact isConnected_horizonSurface3D_of_strictMono (by norm_num) (by norm_num)
    unchargedSpherical_bounds.1 unchargedSpherical_bounds.2 unchargedSpherical_strictMono

/-- The uncharged Fig. 4 right event horizon surface is compact. -/
theorem isCompact_unchargedSpherical_horizon :
    IsCompact (horizonSurface3D 1 (2 / 5) 0 (3 / 50) (1 / 25) 1 2) := by
  rw [unchargedSpherical_surface_eq]
  exact isCompact_horizonSurface3D_of_strictMono (by norm_num) (by norm_num)
    unchargedSpherical_bounds.1 unchargedSpherical_bounds.2 unchargedSpherical_strictMono

end Papers.arxiv_2106_02095
