module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative
public import Papers.arxiv_2101_05532.SubcriticalAntifunnel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2101_05532.QSS
import Papers.arxiv_2101_05532.SubcriticalLyapunov

/-!
# Chart-$U_1$ Cubic Barrier for Subcritical Trajectories Asymptotic to $P_1$

Quadratic-cubic chart-$U_1$ barrier estimate showing that every trajectory of `sphereField` in the
open upper hemisphere converging to `equatorP1` as $t \to -\infty$ enters and remains in
`ReactionRates.rightAntifunnel` for sufficiently negative times, with $c(t) \to e_T$.

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.eventually_rightAntifunnel_of_tendsto_P1`.

## Source correspondence

* `openMM1.tex` §6, Proposition `` and Appendix B proof (lines 719--721,
  1023--1025): chart-$U_1$ center-manifold trapping of trajectories emanating from $P_1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function MeasureTheory Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

namespace ReactionRates

/-! ### 5. Uniqueness up to Time Shift and Planar Distinguished Trajectory -/

private lemma u1_barrier_algebra {k0 k1 k2 km1 eT M x₂ x₃ : ℝ} (hk1 : k1 ≠ 0) :
    let α := (km1 + k2) * eT / k1
    let w := x₂ - eT * x₃ + α * x₃ ^ 2
    let f1 := -k1 * x₂ + k1 * eT * x₃ - k1 * x₂ ^ 2 + (k1 * eT - km1 - k2) * x₂ * x₃ -
      km1 * x₂ ^ 2 * x₃ - k0 * x₂ * x₃ ^ 2
    let f2 := -x₃ * (k1 * x₂ - k1 * eT * x₃ + km1 * x₂ * x₃ + k0 * x₃ ^ 2)
    let c₀ := eT * (eT * km1 * (km1 + k2) ^ 2 * x₃ ^ 2 +
      k1 * (k2 * eT - k0) * (km1 + k2) * x₃ + k1 * (km1 + k2) ^ 2) / k1 ^ 2
    w * (f1 - (eT - 2 * α * x₃) * f2) - 3 * M ^ 2 * x₃ ^ 5 * f2 =
      -k1 * w ^ 2 - w ^ 2 * ((k2 + km1) * x₃ + (eT * km1 + k0) * x₃ ^ 2) -
      w ^ 3 * (k1 + km1 * x₃) + w * c₀ * x₃ ^ 3 +
      3 * M ^ 2 * w * x₃ ^ 6 * (k1 + km1 * x₃) -
      3 * M ^ 2 * (k2 * eT - k0) * x₃ ^ 8 -
      3 * M ^ 2 * eT * km1 * (km1 + k2) / k1 * x₃ ^ 9 := by
  intro α w f1 f2 c₀
  dsimp [f1, f2, w, α, c₀]; field_simp [hk1]; ring

private lemma u1_barrier_deriv_le (r : ReactionRates) (hk0 : 0 ≤ r.k0) (hk1 : 0 < r.k1)
    (hk2 : 0 < r.k2) (hkm1 : 0 ≤ r.km1) (heT : 0 < r.eT) (hcap : r.k0 < r.k2 * r.eT)
    {M x₂ x₃ : ℝ} (hM : 0 < M) (hx3_pos : 0 < x₃) (hx3_le1 : x₃ ≤ 1) :
    let α := (r.km1 + r.k2) * r.eT / r.k1
    let w := x₂ - r.eT * x₃ + α * x₃ ^ 2
    let K₀ := r.eT * (r.eT * r.km1 * (r.km1 + r.k2) ^ 2 +
      r.k1 * (r.k2 * r.eT - r.k0) * (r.km1 + r.k2) + r.k1 * (r.km1 + r.k2) ^ 2) / r.k1 ^ 2
    K₀ / M ≤ r.k1 / 4 → |w| * (r.k1 + r.km1) ≤ r.k1 / 16 → M * x₃ ^ 3 < |w| →
    w * ((r.poincareU1Field (x₂, x₃)).1 - (r.eT - 2 * α * x₃) * (r.poincareU1Field (x₂, x₃)).2) -
      3 * M ^ 2 * x₃ ^ 5 * (r.poincareU1Field (x₂, x₃)).2 ≤ 0 := by
  intro α w K₀ hKM hw_abs_le hw_gt_M
  have hsum : 0 < r.km1 + r.k2 := add_pos_of_nonneg_of_pos hkm1 hk2
  have hsub : 0 < r.k2 * r.eT - r.k0 := sub_pos.mpr hcap
  let c₀ := r.eT * (r.eT * r.km1 * (r.km1 + r.k2) ^ 2 * x₃ ^ 2 +
    r.k1 * (r.k2 * r.eT - r.k0) * (r.km1 + r.k2) * x₃ + r.k1 * (r.km1 + r.k2) ^ 2) / r.k1 ^ 2
  have hc0_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hc0_le : c₀ ≤ K₀ := by
    dsimp [c₀, K₀]
    have hx3_sq : x₃ ^ 2 ≤ 1 := by nlinarith
    have hm1 : r.eT * r.km1 * (r.km1 + r.k2) ^ 2 * x₃ ^ 2 ≤
        r.eT * r.km1 * (r.km1 + r.k2) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hx3_sq (by positivity)
    have hm2 : r.k1 * (r.k2 * r.eT - r.k0) * (r.km1 + r.k2) * x₃ ≤
        r.k1 * (r.k2 * r.eT - r.k0) * (r.km1 + r.k2) := by
      simpa using mul_le_mul_of_nonneg_left hx3_le1 (by positivity)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ heT.le) (sq_nonneg r.k1)
    linarith only [hm1, hm2]
  have hid : w * ((r.poincareU1Field (x₂, x₃)).1 - (r.eT - 2 * α * x₃) *
      (r.poincareU1Field (x₂, x₃)).2) - 3 * M ^ 2 * x₃ ^ 5 * (r.poincareU1Field (x₂, x₃)).2 =
      -r.k1 * w ^ 2 - w ^ 2 * ((r.k2 + r.km1) * x₃ + (r.eT * r.km1 + r.k0) * x₃ ^ 2) -
      w ^ 3 * (r.k1 + r.km1 * x₃) + w * c₀ * x₃ ^ 3 +
      3 * M ^ 2 * w * x₃ ^ 6 * (r.k1 + r.km1 * x₃) -
      3 * M ^ 2 * (r.k2 * r.eT - r.k0) * x₃ ^ 8 -
      3 * M ^ 2 * r.eT * r.km1 * (r.km1 + r.k2) / r.k1 * x₃ ^ 9 := by
    rw [poincareU1Field_fst, poincareU1Field_snd]
    exact u1_barrier_algebra (M := M) (x₂ := x₂) (x₃ := x₃) hk1.ne'
  rw [hid]
  have hcoeff_pos : 0 < r.k1 + r.km1 * x₃ :=
    add_pos_of_pos_of_nonneg hk1 (mul_nonneg hkm1 hx3_pos.le)
  have hcoeff_le : r.k1 + r.km1 * x₃ ≤ r.k1 + r.km1 := by
    linarith only [mul_le_of_le_one_right hkm1 hx3_le1]
  have ht1 : -(w ^ 3 * (r.k1 + r.km1 * x₃)) ≤ r.k1 / 16 * w ^ 2 := by
    have h1 : -(w ^ 3 * (r.k1 + r.km1 * x₃)) ≤ |w| ^ 3 * (r.k1 + r.km1) := by
      calc -(w ^ 3 * (r.k1 + r.km1 * x₃)) ≤ |-(w ^ 3 * (r.k1 + r.km1 * x₃))| := le_abs_self _
        _ = |w| ^ 3 * (r.k1 + r.km1 * x₃) := by
          rw [abs_neg, abs_mul, abs_pow, abs_of_pos hcoeff_pos]
        _ ≤ |w| ^ 3 * (r.k1 + r.km1) := mul_le_mul_of_nonneg_left hcoeff_le (by positivity)
    have h2 : |w| ^ 3 * (r.k1 + r.km1) = (|w| * (r.k1 + r.km1)) * w ^ 2 := by
      rw [pow_succ', ← sq_abs w]; ring
    have h3 : (|w| * (r.k1 + r.km1)) * w ^ 2 ≤ (r.k1 / 16) * w ^ 2 :=
      mul_le_mul_of_nonneg_right hw_abs_le (sq_nonneg w)
    linarith only [h1, h2, h3]
  have ht2 : 3 * M ^ 2 * w * x₃ ^ 6 * (r.k1 + r.km1 * x₃) ≤ 3 * r.k1 / 16 * w ^ 2 := by
    have hsq : M ^ 2 * x₃ ^ 6 < w ^ 2 := by
      calc M ^ 2 * x₃ ^ 6 = (M * x₃ ^ 3) ^ 2 := by ring
        _ < w ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos (mul_pos hM (pow_pos hx3_pos 3))])
    have h1 : 3 * M ^ 2 * w * x₃ ^ 6 * (r.k1 + r.km1 * x₃) ≤
        3 * (M ^ 2 * x₃ ^ 6) * (|w| * (r.k1 + r.km1)) := by
      calc 3 * M ^ 2 * w * x₃ ^ 6 * (r.k1 + r.km1 * x₃)
          = 3 * (M ^ 2 * x₃ ^ 6) * (w * (r.k1 + r.km1 * x₃)) := by ring
        _ ≤ 3 * (M ^ 2 * x₃ ^ 6) * (|w| * (r.k1 + r.km1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (le_abs_self w) hcoeff_le hcoeff_pos.le (abs_nonneg w))
              (by positivity)
    have h2 : 3 * (M ^ 2 * x₃ ^ 6) * (|w| * (r.k1 + r.km1)) ≤ 3 * w ^ 2 * (r.k1 / 16) := by
      have h3 : 0 ≤ |w| * (r.k1 + r.km1) :=
        mul_nonneg (abs_nonneg w) (add_pos_of_pos_of_nonneg hk1 hkm1).le
      calc 3 * (M ^ 2 * x₃ ^ 6) * (|w| * (r.k1 + r.km1))
          ≤ 3 * w ^ 2 * (|w| * (r.k1 + r.km1)) := by gcongr
        _ ≤ 3 * w ^ 2 * (r.k1 / 16) := mul_le_mul_of_nonneg_left hw_abs_le (by positivity)
    linarith only [h1, h2]
  have ht3 : w * c₀ * x₃ ^ 3 ≤ r.k1 / 4 * w ^ 2 := by
    have h1 : w * c₀ * x₃ ^ 3 ≤ |w| * K₀ * x₃ ^ 3 :=
      calc w * c₀ * x₃ ^ 3 ≤ |w| * c₀ * x₃ ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self w) hc0_nn)
            (pow_nonneg hx3_pos.le 3)
        _ ≤ |w| * K₀ * x₃ ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0_le (abs_nonneg w))
            (pow_nonneg hx3_pos.le 3)
    have h2 : |w| * K₀ * x₃ ^ 3 = (K₀ / M) * (|w| * (M * x₃ ^ 3)) := by
      rw [div_mul_eq_mul_div]; field_simp [hM.ne']
    have h3 : (K₀ / M) * (|w| * (M * x₃ ^ 3)) ≤ (r.k1 / 4) * w ^ 2 := by
      have hw2 : |w| * (M * x₃ ^ 3) ≤ w ^ 2 := by
        rw [← sq_abs w, sq]; exact mul_le_mul_of_nonneg_left hw_gt_M.le (abs_nonneg w)
      exact mul_le_mul hKM hw2 (by positivity) (div_nonneg hk1.le (by norm_num))
    exact (h1.trans_eq h2).trans h3
  have hnn0 : 0 ≤ r.k1 * w ^ 2 := mul_nonneg hk1.le (sq_nonneg w)
  have hnn1 : 0 ≤ w ^ 2 * ((r.k2 + r.km1) * x₃ + (r.eT * r.km1 + r.k0) * x₃ ^ 2) := by positivity
  have hnn2 : 0 ≤ 3 * M ^ 2 * (r.k2 * r.eT - r.k0) * x₃ ^ 8 := by positivity
  have hnn3 : 0 ≤ 3 * M ^ 2 * r.eT * r.km1 * (r.km1 + r.k2) / r.k1 * x₃ ^ 9 := by positivity
  linarith only [ht1, ht2, ht3, hnn0, hnn1, hnn2, hnn3]

lemma eventually_rightAntifunnel_of_tendsto_P1 {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγS : ∀ t, γ t ∈ poincareSphere) (hγ2 : ∀ t, 0 < γ t 2)
    (hγd : ∀ t, HasDerivAt γ (r.sphereField (γ t)) t)
    (hbot : Tendsto γ atBot (𝓝 equatorP1)) :
    ∃ T₁ : ℝ, (∀ t ≤ T₁, r.stationaryPt.1 + 1 ≤ (centralProj (γ t)).1 ∧
        (centralProj (γ t)).2 < r.sNullcline (centralProj (γ t)).1 ∧
        centralProj (γ t) ∈ r.rightAntifunnel) ∧
      Tendsto (fun t ↦ (centralProj (γ t)).1) atBot atTop ∧
      Tendsto (fun t ↦ (centralProj (γ t)).2) atBot (𝓝 r.eT) := by
  obtain ⟨hk1, hk2, heT, hsum, hs_nn, _, _⟩ := r.subcritical_pos hr hgen hcap
  have hk0 : 0 ≤ r.k0 := (isNonneg_iff.mp hr).1
  have hkm1 : 0 ≤ r.km1 := (isNonneg_iff.mp hr).2.2.2.2
  have hγ0_lim : Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) := by
    simpa [Function.comp_def, equatorP1_zero] using
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto
        equatorP1).comp hbot
  have hγ1_lim : Tendsto (fun t ↦ γ t 1) atBot (𝓝 0) := by
    simpa [Function.comp_def, equatorP1_one] using
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto
        equatorP1).comp hbot
  have hγ2_lim : Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) := by
    simpa [Function.comp_def, equatorP1_two] using
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto
        equatorP1).comp hbot
  let u : ℝ → ℝ × ℝ := fun t ↦ projChartU1 (γ t)
  have hu1_lim : Tendsto (fun t ↦ (u t).1) atBot (𝓝 0) := by
    have h := hγ1_lim.div hγ0_lim one_ne_zero; rw [zero_div] at h
    exact h.congr fun t ↦ (projChartU1_fst (γ t)).symm
  have hu2_lim : Tendsto (fun t ↦ (u t).2) atBot (𝓝 0) := by
    have h := hγ2_lim.div hγ0_lim one_ne_zero; rw [zero_div] at h
    exact h.congr fun t ↦ (projChartU1_snd (γ t)).symm
  let α := (r.km1 + r.k2) * r.eT / r.k1
  let w₂ : ℝ → ℝ := fun t ↦ (u t).1 - r.eT * (u t).2 + α * (u t).2 ^ 2
  have hw2_lim : Tendsto w₂ atBot (𝓝 0) := by
    simpa [w₂] using (hu1_lim.sub (hu2_lim.const_mul r.eT)).add ((hu2_lim.pow 2).const_mul α)
  let K₀ := r.eT * (r.eT * r.km1 * (r.km1 + r.k2) ^ 2 +
    r.k1 * (r.k2 * r.eT - r.k0) * (r.km1 + r.k2) + r.k1 * (r.km1 + r.k2) ^ 2) / r.k1 ^ 2
  let M := max 1 (4 * K₀ / r.k1)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKM : K₀ / M ≤ r.k1 / 4 := by
    rw [div_le_iff₀ hM]
    have := mul_le_mul_of_nonneg_left (le_max_right 1 (4 * K₀ / r.k1))
      (div_pos hk1 (by norm_num : (0 : ℝ) < 4)).le
    have heq : r.k1 / 4 * (4 * K₀ / r.k1) = K₀ := by field_simp [hk1.ne']
    linarith
  let S_cut :=
    max (r.stationaryPt.1 + 1) (max 1 (M * (r.k1 + r.km1) / (r.k2 * r.eT - r.k0) + 1))
  have hScut : 1 ≤ S_cut := le_trans (le_max_left _ _) (le_max_right _ _)
  have hev : ∀ᶠ t in atBot,
      0 < γ t 0 ∧ (u t).2 ≤ min 1 S_cut⁻¹ ∧ |w₂ t| ≤ r.k1 / (16 * (r.k1 + r.km1)) := by
    have h1 : ∀ᶠ t in atBot, (0 : ℝ) < γ t 0 := hγ0_lim.eventually (Ioi_mem_nhds zero_lt_one)
    have h2 : ∀ᶠ t in atBot, (u t).2 ≤ min 1 S_cut⁻¹ :=
      (hu2_lim.eventually (Iio_mem_nhds
        (lt_min zero_lt_one (inv_pos.mpr (zero_lt_one.trans_le hScut))))).mono fun _ h ↦ h.le
    have h3 : ∀ᶠ t in atBot, |w₂ t| ≤ r.k1 / (16 * (r.k1 + r.km1)) := by
      have hpos : 0 < r.k1 / (16 * (r.k1 + r.km1)) := by positivity
      exact (hw2_lim.eventually (Metric.ball_mem_nhds 0 hpos)).mono fun _ h ↦ by
        simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using h.le
    exact h1.and (h2.and h3)
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp hev
  let T₁ := T₀ - 1
  have hT₁_lt : ∀ t ≤ T₁, t < T₀ := fun t ht ↦ by dsimp [T₁] at ht; linarith
  let B : ℝ → ℝ := fun t ↦ w₂ t ^ 2 - M ^ 2 * (u t).2 ^ 6
  let B' : ℝ → ℝ := fun t ↦
    2 * γ t 0 * (w₂ t * ((r.poincareU1Field (u t)).1 - (r.eT - 2 * α * (u t).2) *
      (r.poincareU1Field (u t)).2) - 3 * M ^ 2 * (u t).2 ^ 5 * (r.poincareU1Field (u t)).2)
  have hB_lim : Tendsto B atBot (𝓝 0) := by
    simpa [B] using (hw2_lim.pow 2).sub ((hu2_lim.pow 6).const_mul (M ^ 2))
  have hB_deriv : ∀ t ≤ T₁, HasDerivAt B (B' t) t := fun t ht ↦ by
    have hud : HasDerivAt u ((γ t 0) • r.poincareU1Field (u t)) t :=
      (r.hasDerivWithinAt_projChartU1_of_sphereField (J := Iio T₀) (fun s _ ↦ hγS s)
        (fun s hs ↦ (hT₀ s hs.le).1.ne') (fun s _ ↦ (hγd s).hasDerivWithinAt)
        (hT₁_lt t ht)).hasDerivAt (Iio_mem_nhds (hT₁_lt t ht))
    have hu1d : HasDerivAt (fun s ↦ (u s).1) (γ t 0 * (r.poincareU1Field (u t)).1) t :=
      (hd_fst hud).congr_deriv (by simp)
    have hu2d : HasDerivAt (fun s ↦ (u s).2) (γ t 0 * (r.poincareU1Field (u t)).2) t :=
      (hd_snd hud).congr_deriv (by simp)
    have hw2d : HasDerivAt w₂ (γ t 0 * ((r.poincareU1Field (u t)).1 -
        (r.eT - 2 * α * (u t).2) * (r.poincareU1Field (u t)).2)) t := by
      have hsq : HasDerivAt (fun s ↦ α * (u s).2 ^ 2)
          (α * (2 * (u t).2 ^ 1 * (γ t 0 * (r.poincareU1Field (u t)).2))) t :=
        (hu2d.pow 2).const_mul α
      exact ((hu1d.sub (hu2d.const_mul r.eT)).add hsq).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s ↦ w₂ s ^ 2) (2 * w₂ t * (γ t 0 * ((r.poincareU1Field (u t)).1 -
        (r.eT - 2 * α * (u t).2) * (r.poincareU1Field (u t)).2))) t :=
      (hw2d.pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ M ^ 2 * (u s).2 ^ 6)
        (M ^ 2 * (6 * (u t).2 ^ 5 * (γ t 0 * (r.poincareU1Field (u t)).2))) t :=
      (hu2d.pow 6).const_mul (M ^ 2)
    exact (h1.sub h2).congr_deriv (by dsimp [B']; ring)
  have hB_le0 : ∀ t ≤ T₁, 0 < B t → B' t ≤ 0 := fun t ht hBt ↦ by
    obtain ⟨hγ0_pos, hu2_le, hw_bd⟩ := hT₀ t (hT₁_lt t ht).le
    have hx3_pos : 0 < (u t).2 := by
      dsimp [u]; rw [projChartU1_snd]; exact div_pos (hγ2 t) hγ0_pos
    have hw_gt_M : M * (u t).2 ^ 3 < |w₂ t| := by
      have hsq : (M * (u t).2 ^ 3) ^ 2 < w₂ t ^ 2 := by
        rw [mul_pow, show ((u t).2 ^ 3) ^ 2 = (u t).2 ^ 6 by ring]
        dsimp [B] at hBt; linarith
      have hab := sq_lt_sq.mp hsq
      rwa [abs_of_pos (mul_pos hM (pow_pos hx3_pos 3))] at hab
    have hw_abs : |w₂ t| * (r.k1 + r.km1) ≤ r.k1 / 16 := by
      have h16 : r.k1 / (16 * (r.k1 + r.km1)) * (r.k1 + r.km1) = r.k1 / 16 := by
        have hne : r.k1 + r.km1 ≠ 0 := (add_pos_of_pos_of_nonneg hk1 hkm1).ne'
        field_simp [hne]
      exact (mul_le_mul_of_nonneg_right hw_bd (add_pos_of_pos_of_nonneg hk1 hkm1).le).trans_eq h16
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (r.u1_barrier_deriv_le hk0 hk1 hk2 hkm1 heT hcap hM hx3_pos
        (hu2_le.trans (min_le_left _ _)) hKM hw_abs hw_gt_M)
  have hB_nonpos : ∀ t ≤ T₁, w₂ t ^ 2 ≤ M ^ 2 * (u t).2 ^ 6 := fun t ht ↦ by
    have := nonpos_of_tendsto_zero_atBot hB_deriv hB_le0 hB_lim t ht
    dsimp [B] at this; linarith
  have hw2_cub : ∀ t ≤ T₁, |w₂ t| ≤ M * (u t).2 ^ 3 := fun t ht ↦ by
    have hsq : w₂ t ^ 2 ≤ (M * (u t).2 ^ 3) ^ 2 := by
      rw [mul_pow, show ((u t).2 ^ 3) ^ 2 = (u t).2 ^ 6 by ring]; exact hB_nonpos t ht
    have hab := sq_le_sq.mp hsq
    have hx3_pos : 0 < (u t).2 := by
      dsimp [u]; rw [projChartU1_snd]; exact div_pos (hγ2 t) (hT₀ t (hT₁_lt t ht).le).1
    rwa [abs_of_pos (mul_pos hM (pow_pos hx3_pos 3))] at hab
  have hs_ge_cut : ∀ t ≤ T₁, S_cut ≤ (centralProj (γ t)).1 := fun t ht ↦ by
    have hγ0_pos := (hT₀ t (hT₁_lt t ht).le).1
    have hu2_pos : 0 < (u t).2 := by
      dsimp [u]; rw [projChartU1_snd]; exact div_pos (hγ2 t) hγ0_pos
    have hseq : (centralProj (γ t)).1 = ((u t).2)⁻¹ := by
      dsimp [u]; rw [centralProj_fst, projChartU1_snd]; field_simp [hγ0_pos.ne', (hγ2 t).ne']
    rw [hseq, le_inv_comm₀ (zero_lt_one.trans_le hScut) hu2_pos]
    exact (hT₀ t (hT₁_lt t ht).le).2.1.trans (min_le_right _ _)
  have hc_lt_sNull : ∀ t ≤ T₁, (centralProj (γ t)).2 < r.sNullcline (centralProj (γ t)).1 :=
    fun t ht ↦ by
      have hγ0_pos := (hT₀ t (hT₁_lt t ht).le).1
      have hu2_pos : 0 < (u t).2 := by
        dsimp [u]; rw [projChartU1_snd]; exact div_pos (hγ2 t) hγ0_pos
      set s := (centralProj (γ t)).1; set c := (centralProj (γ t)).2
      have hs_cut : S_cut ≤ s := hs_ge_cut t ht
      have hs_pos : 0 < s := zero_lt_one.trans_le (hScut.trans hs_cut)
      have hs_inv : (u t).2 = s⁻¹ := by
        dsimp [u, s]; rw [projChartU1_snd, centralProj_fst]; field_simp [hγ0_pos.ne', (hγ2 t).ne']
      have hcs_eq : c = r.eT - α / s + w₂ t / (u t).2 := by
        dsimp [c, w₂, u]
        rw [centralProj_snd, projChartU1_fst, projChartU1_snd]
        rw [show (γ t 2 / γ t 0) = s⁻¹ from by simpa [u] using hs_inv]
        have hs0 : γ t 0 = s * γ t 2 := by
          dsimp [s]; rw [centralProj_fst, div_mul_cancel₀ _ (hγ2 t).ne']
        field_simp [hγ0_pos.ne', (hγ2 t).ne', hs_pos.ne']
        rw [hs0]; ring
      have hw_div_le : w₂ t / (u t).2 ≤ M / s ^ 2 := by
        calc w₂ t / (u t).2 ≤ |w₂ t| / (u t).2 :=
              div_le_div_of_nonneg_right (le_abs_self _) hu2_pos.le
          _ ≤ (M * (u t).2 ^ 3) / (u t).2 := div_le_div_of_nonneg_right (hw2_cub t ht) hu2_pos.le
          _ = M * (u t).2 ^ 2 := by field_simp [hu2_pos.ne']
          _ = M / s ^ 2 := by rw [hs_inv]; ring
      have hdiff_sNull : (r.k2 * r.eT - r.k0) / ((r.k1 + r.km1) * s) ≤
          r.sNullcline s - (r.eT - α / s) := by
        have hden : 0 < r.k1 * s + r.km1 := add_pos_of_pos_of_nonneg (mul_pos hk1 hs_pos) hkm1
        have heq : r.sNullcline s - (r.eT - α / s) =
            (r.k1 * (r.k2 * r.eT - r.k0) * s + r.eT * r.km1 * (r.km1 + r.k2)) /
              (r.k1 * s * (r.k1 * s + r.km1)) := by
          rw [sNullcline_apply]; dsimp [α]; field_simp [hk1.ne', hs_pos.ne', hden.ne']; ring
        rw [heq]
        have h1 : (r.k2 * r.eT - r.k0) / ((r.k1 + r.km1) * s) ≤
            (r.k2 * r.eT - r.k0) / (r.k1 * s + r.km1) :=
          div_le_div_of_nonneg_left (sub_pos.mpr hcap).le hden (by nlinarith)
        have h2 : (r.k2 * r.eT - r.k0) / (r.k1 * s + r.km1) ≤
            (r.k1 * (r.k2 * r.eT - r.k0) * s + r.eT * r.km1 * (r.km1 + r.k2)) /
              (r.k1 * s * (r.k1 * s + r.km1)) := by
          rw [div_le_div_iff₀ hden (mul_pos (mul_pos hk1 hs_pos) hden)]
          nlinarith [mul_pos (mul_pos hk1 hs_pos) hden,
            mul_nonneg heT.le (mul_nonneg hkm1 hsum.le)]
        exact h1.trans h2
      have hlt_cut : M / s ^ 2 < (r.k2 * r.eT - r.k0) / ((r.k1 + r.km1) * s) := by
        rw [div_lt_div_iff₀ (pow_pos hs_pos 2)
          (mul_pos (add_pos_of_pos_of_nonneg hk1 hkm1) hs_pos)]
        have hsm : M * (r.k1 + r.km1) / (r.k2 * r.eT - r.k0) < s := lt_of_lt_of_le (by linarith)
          ((le_max_right _ _).trans ((le_max_right _ _).trans hs_cut))
        rw [div_lt_iff₀ (sub_pos.mpr hcap)] at hsm; nlinarith [hs_pos]
      linarith
  have hs_bot : Tendsto (fun t ↦ (centralProj (γ t)).1) atBot atTop := by
    have hinv : Tendsto (fun t ↦ (γ t 2)⁻¹) atBot atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hγ2_lim (.of_forall hγ2))
    have h02 : Tendsto (fun t ↦ γ t 0 / γ t 2) atBot atTop := by
      simpa [div_eq_mul_inv] using hγ0_lim.pos_mul_atTop zero_lt_one hinv
    simpa [centralProj_fst] using h02
  have hc_bot : Tendsto (fun t ↦ (centralProj (γ t)).2) atBot (𝓝 r.eT) := by
    have hrem : Tendsto (fun t ↦ w₂ t / (u t).2) atBot (𝓝 0) := by
      have hbd : ∀ᶠ t in atBot, ‖w₂ t / (u t).2‖ ≤ M * (u t).2 ^ 2 :=
        eventually_atBot.mpr ⟨T₁, fun t ht ↦ by
          have hu2_pos : 0 < (u t).2 := by
            dsimp [u]; rw [projChartU1_snd]; exact div_pos (hγ2 t) (hT₀ t (hT₁_lt t ht).le).1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hu2_pos]
          calc |w₂ t| / (u t).2 ≤ (M * (u t).2 ^ 3) / (u t).2 :=
                div_le_div_of_nonneg_right (hw2_cub t ht) hu2_pos.le
            _ = M * (u t).2 ^ 2 := by field_simp [hu2_pos.ne']⟩
      exact squeeze_zero_norm' hbd (by simpa [mul_zero] using ((hu2_lim.pow 2).const_mul M))
    have halp : Tendsto (fun t ↦ α * (u t).2) atBot (𝓝 0) := by
      simpa [mul_zero] using hu2_lim.const_mul α
    have heq : ∀ᶠ t in atBot, (centralProj (γ t)).2 = r.eT - α * (u t).2 + w₂ t / (u t).2 :=
      eventually_atBot.mpr ⟨T₁, fun t ht ↦ by
        have hγ0_pos := (hT₀ t (hT₁_lt t ht).le).1
        rw [centralProj_snd]; dsimp [w₂, u]; rw [projChartU1_fst, projChartU1_snd]
        field_simp [hγ0_pos.ne', (hγ2 t).ne']; ring⟩
    refine ((tendsto_const_nhds.sub halp).add hrem).congr' (heq.mono fun _ h ↦ h.symm) |>.trans ?_
    simp
  have hcp_d := r.hasDerivAt_centralProj_of_sphere hγS hγ2 hγd
  have hs_anti : AntitoneOn (fun t ↦ (centralProj (γ t)).1) (Iic T₁) :=
    antitoneOn_of_deriv_nonpos (convex_Iic T₁)
      (fun t _ ↦ (hd_fst (hcp_d t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd_fst (hcp_d t)).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        have ht1 : t ≤ T₁ := interior_subset ht
        rw [(hd_fst (hcp_d t)).deriv]
        have hs_pos : 0 < (centralProj (γ t)).1 := by
          have := (le_max_left _ _).trans (hs_ge_cut t ht1); linarith
        have h1 : 0 < r.k1 * (centralProj (γ t)).1 + r.km1 :=
          add_pos_of_pos_of_nonneg (mul_pos hk1 hs_pos) hkm1
        have hsd : r.sDot (centralProj (γ t)).1 (centralProj (γ t)).2 < 0 := by
          rw [r.sDot_factorization h1.ne']
          exact mul_neg_of_pos_of_neg h1 (sub_neg.mpr (hc_lt_sNull t ht1))
        simpa [field_apply] using mul_nonpos_of_nonneg_of_nonpos (hγ2 t).le hsd.le
  have hc_ge_cNull : ∀ t ≤ T₁, r.cNullcline (centralProj (γ t)).1 ≤ (centralProj (γ t)).2 :=
    fun t₀ ht₀ ↦ by
      by_contra hlt; push Not at hlt
      let s₀ := (centralProj (γ t₀)).1; let c₀ := (centralProj (γ t₀)).2
      let m := (c₀ + r.cNullcline s₀) / 2
      have hm_gt : c₀ < m := by dsimp [m]; linarith
      have hm_lt : m < r.cNullcline s₀ := by dsimp [m]; linarith
      have hs₀_gt : r.stationaryPt.1 < s₀ := by
        have := (le_max_left _ _).trans (hs_ge_cut t₀ ht₀); linarith
      have hce_lt : r.cNullcline s₀ < r.eT :=
        (r.cNullcline_lt_sNullcline_of_gt_stationaryPt hr hgen hcap hs₀_gt).2.1.trans_le
          (r.cNullcline_lt_sNullcline_of_gt_stationaryPt hr hgen hcap hs₀_gt).2.2
      obtain ⟨Tm, hTm⟩ := eventually_atBot.mp
        ((hc_bot.eventually (Ioi_mem_nhds (hm_lt.trans hce_lt))).and (eventually_lt_atBot t₀))
      let T_m := Tm - 1
      have hTm_lt : T_m < t₀ := by have := (hTm T_m (by dsimp [T_m]; linarith)).2; linarith
      have hcTm : m < (centralProj (γ T_m)).2 := (hTm T_m (by dsimp [T_m]; linarith)).1
      let E := {u ∈ Icc T_m t₀ | m ≤ (centralProj (γ u)).2}
      have hEc : IsClosed E := isClosed_Icc.inter (isClosed_le continuous_const
        (continuous_iff_continuousAt.mpr fun u ↦ (hd_snd (hcp_d u)).continuousAt))
      have hEne : E.Nonempty := ⟨T_m, ⟨le_rfl, hTm_lt.le⟩, hcTm.le⟩
      set t₁ := sSup E
      have ht1_mem : t₁ ∈ E := hEc.csSup_mem hEne ⟨t₀, fun _ h ↦ h.1.2⟩
      have ht1_lt : t₁ < t₀ := lt_of_le_of_ne ht1_mem.1.2 fun heq ↦ by
        have := ht1_mem.2; rw [heq] at this; linarith
      have hmono : MonotoneOn (fun u ↦ (centralProj (γ u)).2) (Icc t₁ t₀) :=
        monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₀)
          (fun u _ ↦ (hd_snd (hcp_d u)).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hd_snd (hcp_d u)).differentiableAt.differentiableWithinAt)
          fun v hv ↦ by
            have hv_oo : v ∈ Ioo t₁ t₀ := by rwa [interior_Icc] at hv
            have hv_notE : v ∉ E :=
              fun h ↦ not_le_of_gt hv_oo.1 (le_csSup ⟨t₀, fun _ h' ↦ h'.1.2⟩ h)
            have hcv_lt : (centralProj (γ v)).2 < m :=
              not_le.mp fun hle ↦ hv_notE ⟨⟨(ht1_mem.1.1.trans hv_oo.1.le), hv_oo.2.le⟩, hle⟩
            have hv_le : v ≤ T₁ := hv_oo.2.le.trans ht₀
            have hs_ge : s₀ ≤ (centralProj (γ v)).1 := hs_anti hv_le ht₀ hv_oo.2.le
            have hs₀_pos : 0 < s₀ := hs_nn.trans_lt hs₀_gt
            have h2 : 0 < r.k1 * (centralProj (γ v)).1 + r.km1 + r.k2 :=
              add_pos (add_pos_of_pos_of_nonneg (mul_pos hk1 (hs₀_pos.trans_le hs_ge)) hkm1) hk2
            have hcN_le : r.cNullcline s₀ ≤ r.cNullcline (centralProj (γ v)).1 :=
              cNullcline_mono hr hs_ge (by nlinarith)
            have hcd_pos : 0 < r.cDot (centralProj (γ v)).1 (centralProj (γ v)).2 := by
              rw [r.cDot_factorization h2.ne']
              exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
            rw [(hd_snd (hcp_d v)).deriv]
            simpa [field_apply] using (mul_pos (hγ2 v) hcd_pos).le
      have h_t1_t0 : (centralProj (γ t₁)).2 ≤ (centralProj (γ t₀)).2 :=
        hmono ⟨le_rfl, ht1_lt.le⟩ ⟨ht1_lt.le, le_rfl⟩ ht1_lt.le
      have hc1_ge_m : m ≤ (centralProj (γ t₁)).2 := ht1_mem.2
      change c₀ < m at hm_gt
      linarith
  refine ⟨T₁, fun t ht ↦ ?_, hs_bot, hc_bot⟩
  have hs_ge : r.stationaryPt.1 + 1 ≤ (centralProj (γ t)).1 :=
    (le_max_left _ _).trans (hs_ge_cut t ht)
  exact ⟨hs_ge, hc_lt_sNull t ht, mem_rightAntifunnel_iff.mpr
    ⟨by linarith, hc_ge_cNull t ht, (hc_lt_sNull t ht).le⟩⟩


end ReactionRates

end Papers.arxiv_2101_05532
