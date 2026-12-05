module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13307.ExteriorDuhamel
public import Papers.arxiv_2106_13307.InteriorLimit
public import Papers.arxiv_2106_13307.LargeThetaAsymptotics

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2106_13307.DysonPDE
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Exterior Cone Asymptotics, Amplitude Regularity, and Uniform Lower Bounds (Theorem 1(b))

Formalizes the uniform exterior-domain Gaussian lower bound
`dysonKernel_ge_mul_p0_exterior_uniform` (`\label{apos}`), joint continuity of the exterior
amplitude `continuousOn_exteriorAmplitude` (`\label{taaa}`), Theorem 1(b)
`exteriorLimit_theorem` (`\label{tb}`), uniform positivity and boundedness
`exteriorAmplitude_pos_and_bounded`, Remark 3 exponential truncation
`exteriorAmplitude_truncation`, and `tsupport`-ball specializations
`exteriorAmplitude_largeTheta_ball_c{0,1,2}` (`\label{asa}`) from Sections 1–2 of Koralov and
Vainberg, *Global Limit Theorem for Parabolic Equations with a Potential* (`arXiv:2106.13307v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Measurability, Gaussian Normalization, and Uniform Exponential Slice Helpers -/

section ExteriorHelpers

variable {d : ℕ}

private def dysonKernelPos (v : Space d → ℝ) (s : ℝ) (z y : Space d) : ℝ :=
  if 0 < s then dysonKernel v s z y else 0

private lemma dysonKernelPos_eq_of_pos (v : Space d → ℝ) {s : ℝ} (hs : 0 < s)
    (z y : Space d) : dysonKernelPos v s z y = dysonKernel v s z y :=
  ite_eq_left_iff.mpr fun h ↦ (h hs).elim

private lemma measurable_dysonKernelPos {v : Space d → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    Measurable fun q : ℝ × Space d × Space d ↦ dysonKernelPos v q.1 q.2.1 q.2.2 := by
  classical
  have hpiece : Measurable ({q : ℝ × Space d × Space d | 0 < q.1}.piecewise
      (fun q ↦ dysonKernel v q.1 q.2.1 q.2.2) (fun _ ↦ 0)) :=
    (continuousOn_dysonKernel hv hM hvM).measurable_piecewise continuousOn_const
      (measurableSet_lt measurable_const measurable_fst)
  have heq : (fun q : ℝ × Space d × Space d ↦ dysonKernelPos v q.1 q.2.1 q.2.2) =
      {q : ℝ × Space d × Space d | 0 < q.1}.piecewise
        (fun q ↦ dysonKernel v q.1 q.2.1 q.2.2) (fun _ ↦ 0) := by
    ext ⟨s, z, y⟩
    simp only [Set.piecewise, Set.mem_ofPred_eq, dysonKernelPos]
  rw [heq]
  exact hpiece

private lemma p0_le_two_pi_rpow_of_one_le {t : ℝ} (ht : 1 ≤ t) (z : Space d) :
    p0 t z ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
  rw [p0_eq]
  have h1 : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
  have h2 : Real.exp (-‖z‖ ^ 2 / (2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith))
  exact (mul_le_of_le_one_right (by positivity) h2).trans h1

private lemma integrable_p0_shift {s : ℝ} (hs : 0 < s) (y : Space d) :
    Integrable fun z : Space d ↦ p0 s (z - y) :=
  (TauCeti.integrable_heatKernel (E := Space d) (half_pos hs)).comp_sub_right y

private lemma integral_p0_shift {s : ℝ} (hs : 0 < s) (y : Space d) :
    ∫ z : Space d, p0 s (z - y) = 1 := by
  rw [integral_sub_right_eq_self (f := p0 s) y, integral_p0 hs]

private lemma exp_mul_p0_eq_p0_shift {s θ : ℝ} (hs : 0 < s)
    {α : Space d} (hα : ‖α‖ = 1) (y z : Space d) :
    Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * p0 s (z - y) =
      p0 s (z - (y + (θ * s) • α)) := by
  rw [p0_eq, p0_eq, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  have hsq := shifted_gaussian_square_completion (θ := θ) hs.ne' hα y z
  have hn1 : ‖z - y‖ = ‖y - z‖ := norm_sub_rev z y
  have hn2 : ‖z - (y + (θ * s) • α)‖ = ‖(θ * s) • α + (y - z)‖ := by
    rw [← norm_neg]; congr 1; abel
  rw [hn1, hn2, neg_div]
  linarith only [hsq]

private lemma integral_Ioi_exp_neg_mul {a b : ℝ} (hb : 0 < b) :
    ∫ s in Ioi a, Real.exp (-b * s) = Real.exp (-b * a) / b := by
  have htend : Tendsto (fun s : ℝ ↦ -Real.exp (-b * s) / b) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ -b * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).neg.div_const b
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := a)
    (g := fun s ↦ -Real.exp (-b * s) / b) (g' := fun s ↦ Real.exp (-b * s))
    (fun s _ ↦ (((hasDerivAt_id s).const_mul (-b)).exp.neg).div_const b |>.congr_deriv
      (by dsimp only [id]; field_simp))
    (fun s _ ↦ (Real.exp_pos _).le) htend
  rw [hint]; ring

private lemma support_outside_ball_of_tsupport {v : Space d → ℝ} {R : ℝ}
    (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R) :
    ∀ z : Space d, R < ‖z‖ → v z = 0 := fun _ hz ↦
  image_eq_zero_of_notMem_tsupport fun hmem ↦
    hz.not_ge (mem_ball_zero_iff.mp (hv_supp hmem)).le

private lemma support_ray_vanish {v : Space d → ℝ} {R s : ℝ}
    (hv_supp : ∀ z : Space d, R < ‖z‖ → v z = 0)
    {α y : Space d} (hα : ‖α‖ = 1) (hy : ‖y‖ ≤ R) (hs : 2 * R < s) :
    v (y + s • α) = 0 := by
  apply hv_supp
  have hnorm : ‖s • α‖ = s := by
    rw [norm_smul, hα, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [norm_nonneg y])]
  have htri : ‖s • α‖ ≤ ‖y + s • α‖ + ‖y‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (y + s • α) y
  linarith

private lemma exterior_slice_uniform_exp_bound {v : Space d → ℝ} {R M C_K μ θ₀ : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hCK : 0 ≤ C_K) (hμ_pos : 0 < μ) (hθ₀ : 0 < θ₀) (hgap : 2 * μ < θ₀ ^ 2)
    (hK_bd : ∀ s > 0, ∀ z y : Space d, ‖y‖ ≤ R →
      |v z * dysonKernel v s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μ * s)) :
    let δ : ℝ := (θ₀ ^ 2 - 2 * μ) / 4
    let η : ℝ := (θ₀ ^ 2 - 2 * μ) / 2
    let γ : ℝ := min (1 / 4 : ℝ) (η / (2 * θ₀ ^ 2))
    let T₀ : ℝ := 4 * R / (γ * θ₀)
    let C_sl : ℝ := C_K * M * max (γ ^ (-(d : ℝ) / 2)) (Real.exp ((μ + δ) * T₀))
    ∀ {s θ : ℝ} {α y : Space d}, 0 < s → θ₀ ≤ θ → ‖α‖ = 1 → ‖y‖ ≤ R →
      ‖∫ z : Space d,
          Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y‖ ≤
        C_sl * Real.exp (-δ * s) := by
  intro δ η γ T₀ C_sl s θ α y hs hθ hα hy
  have hη : 0 < η := by dsimp [η]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hγ_pos : 0 < γ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hγ_le : γ ≤ 1 / 4 := min_le_left _ _
  have hγ_eta : γ * θ₀ ^ 2 ≤ η / 2 := by
    have h1 : γ ≤ η / (2 * θ₀ ^ 2) := min_le_right _ _
    have h2 : γ * (2 * θ₀ ^ 2) ≤ η := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; positivity
  have hθ_pos : 0 < θ := hθ₀.trans_le hθ
  let maxFac : ℝ := max (γ ^ (-(d : ℝ) / 2)) (Real.exp ((μ + δ) * T₀))
  have hmax_nn : 0 ≤ maxFac := le_max_of_le_right (Real.exp_pos _).le
  by_cases hs_le : s ≤ T₀
  · have hdom : ∀ z : Space d,
        ‖Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y‖ ≤
          (C_K * M * Real.exp (μ * s)) * p0 s (z - (y + (θ * s) • α)) := fun z ↦ by
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hk : |v z * dysonKernel v s z y| ≤ C_K * M * p0 s (z - y) * Real.exp (μ * s) :=
        (hK_bd s hs z y hy).trans <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvM z) hCK) (p0_pos hs _).le)
          (Real.exp_pos _).le
      calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * |v z * dysonKernel v s z y|
          ≤ Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) *
              (C_K * M * p0 s (z - y) * Real.exp (μ * s)) :=
            mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
        _ = (C_K * M * Real.exp (μ * s)) *
              (Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * p0 s (z - y)) := by ring
        _ = (C_K * M * Real.exp (μ * s)) * p0 s (z - (y + (θ * s) • α)) := by
            rw [exp_mul_p0_eq_p0_shift hs hα y z]
    have hle := norm_integral_le_of_norm_le ((integrable_p0_shift hs _).const_mul _)
      (ae_of_all _ hdom)
    rw [integral_const_mul, integral_p0_shift hs _, mul_one] at hle
    have hexp_le : Real.exp (μ * s) ≤ Real.exp ((μ + δ) * T₀) * Real.exp (-δ * s) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (μ + δ) * s ≤ (μ + δ) * T₀ := mul_le_mul_of_nonneg_left hs_le (by positivity)
      linarith
    calc ‖∫ z : Space d,
            Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y‖
        ≤ C_K * M * Real.exp (μ * s) := hle
      _ ≤ C_K * M * (Real.exp ((μ + δ) * T₀) * Real.exp (-δ * s)) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hCK hM)
      _ ≤ C_K * M * (maxFac * Real.exp (-δ * s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.exp_pos _).le) (mul_nonneg hCK hM)
      _ = C_sl * Real.exp (-δ * s) := by dsimp only [C_sl, maxFac]; ring
  · push Not at hs_le
    have hs_div : 0 < s / γ := div_pos hs hγ_pos
    let c0 : ℝ := C_K * M * γ ^ (-(d : ℝ) / 2) * Real.exp (-δ * s)
    have hdom : ∀ z : Space d,
        ‖Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y‖ ≤
          c0 * p0 (s / γ) (z - (y + (θ * s) • α)) := fun z ↦ by
      by_cases hz : ‖z‖ ≤ R
      · let w : Space d := z - (y + (θ * s) • α)
        have hθs_ge : 4 * R / γ ≤ θ * s := by
          have h1 : T₀ ≤ s := hs_le.le
          have h2 : θ₀ * T₀ = 4 * R / γ := by dsimp [T₀]; field_simp
          nlinarith [mul_le_mul hθ h1 hT₀_pos.le hθ_pos.le]
        have h16R : 16 * R ≤ θ * s := by
          have h1 : 4 * R / (1 / 4 : ℝ) ≤ 4 * R / γ :=
            div_le_div_of_nonneg_left (by positivity) hγ_pos hγ_le
          linarith
        have hw_lb : θ * s - 2 * R ≤ ‖w‖ := by
          have htri1 : ‖(θ * s) • α‖ ≤ ‖z - y‖ + ‖w‖ := by
            have h := norm_sub_le (z - y) w
            rwa [show (z - y) - w = (θ * s) • α by dsimp [w]; abel] at h
          have htri2 : ‖z - y‖ ≤ 2 * R := (norm_sub_le z y).trans (by linarith)
          have hnorm : ‖(θ * s) • α‖ = θ * s := by
            rw [norm_smul, hα, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hθ_pos hs)]
          linarith
        have hw_sq : θ ^ 2 * s ^ 2 - 4 * R * θ * s ≤ ‖w‖ ^ 2 := by
          have hsub_nn : 0 ≤ θ * s - 2 * R := by linarith
          have hsq := pow_le_pow_left₀ hsub_nn hw_lb 2
          nlinarith [sq_nonneg R]
        have hw_div : θ ^ 2 * s / 2 - 2 * R * θ ≤ ‖w‖ ^ 2 / (2 * s) := by
          rw [le_div_iff₀ (by positivity)]
          calc (θ ^ 2 * s / 2 - 2 * R * θ) * (2 * s)
              = θ ^ 2 * s ^ 2 - 4 * R * θ * s := by ring
            _ ≤ ‖w‖ ^ 2 := hw_sq
        have h2R_le : 2 * R * θ ≤ (γ / 2) * θ ^ 2 * s := by
          have h1 : 4 * R ≤ γ * (θ * s) := (div_le_iff₀' hγ_pos).mp hθs_ge
          nlinarith [hθ_pos.le]
        have h1g : 0 < 1 - γ := by linarith
        have h12g : 1 / 2 ≤ 1 - 2 * γ := by linarith
        have hθ_sq : θ₀ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hθ₀.le hθ 2
        have hexp_decay : -(1 - γ) * (‖w‖ ^ 2 / (2 * s)) + μ * s ≤ -δ * s := by
          have hA : -(1 - γ) * (‖w‖ ^ 2 / (2 * s)) ≤ -(1 - γ) * (θ ^ 2 * s / 2 - 2 * R * θ) :=
            mul_le_mul_of_nonpos_left hw_div (by linarith)
          have hB : (1 - γ) * (2 * R * θ) ≤ 2 * R * θ :=
            mul_le_of_le_one_left (by positivity) (by linarith)
          have hC : (1 - 2 * γ) * (θ₀ ^ 2 / 2) ≤ (1 - 2 * γ) * (θ ^ 2 / 2) := by gcongr
          have hD : (1 - 2 * γ) * (θ₀ ^ 2 / 2) * s ≤ (1 - 2 * γ) * (θ ^ 2 / 2) * s :=
            mul_le_mul_of_nonneg_right hC hs.le
          have hE : (1 - 2 * γ) * (θ₀ ^ 2 / 2) - μ = η - γ * θ₀ ^ 2 := by
            dsimp [η]; ring
          have hF : δ ≤ η - γ * θ₀ ^ 2 := by dsimp [δ]; linarith
          nlinarith
        have hp0_split : p0 s w * Real.exp (μ * s) ≤
            γ ^ (-(d : ℝ) / 2) * Real.exp (-δ * s) * p0 (s / γ) w := by
          have hrpow_eq : (2 * Real.pi * s) ^ (-(d : ℝ) / 2) =
              γ ^ (-(d : ℝ) / 2) * (2 * Real.pi * (s / γ)) ^ (-(d : ℝ) / 2) := by
            have h1 : 2 * Real.pi * s = γ * (2 * Real.pi * (s / γ)) := by field_simp
            rw [h1, Real.mul_rpow hγ_pos.le (by positivity)]
          have hexp_eq : Real.exp (-‖w‖ ^ 2 / (2 * s)) * Real.exp (μ * s) =
              Real.exp (-(1 - γ) * (‖w‖ ^ 2 / (2 * s)) + μ * s) *
                Real.exp (-‖w‖ ^ 2 / (2 * (s / γ))) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            field_simp
            ring
          rw [p0_eq, p0_eq, mul_assoc ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)), hexp_eq, hrpow_eq]
          calc γ ^ (-(d : ℝ) / 2) * (2 * Real.pi * (s / γ)) ^ (-(d : ℝ) / 2) *
                (Real.exp (-(1 - γ) * (‖w‖ ^ 2 / (2 * s)) + μ * s) *
                  Real.exp (-‖w‖ ^ 2 / (2 * (s / γ))))
              = γ ^ (-(d : ℝ) / 2) *
                  Real.exp (-(1 - γ) * (‖w‖ ^ 2 / (2 * s)) + μ * s) *
                  ((2 * Real.pi * (s / γ)) ^ (-(d : ℝ) / 2) *
                    Real.exp (-‖w‖ ^ 2 / (2 * (s / γ)))) := by ring
            _ ≤ γ ^ (-(d : ℝ) / 2) * Real.exp (-δ * s) *
                  ((2 * Real.pi * (s / γ)) ^ (-(d : ℝ) / 2) *
                    Real.exp (-‖w‖ ^ 2 / (2 * (s / γ)))) := by
                gcongr
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hk : |v z * dysonKernel v s z y| ≤ C_K * M * p0 s (z - y) * Real.exp (μ * s) :=
          (hK_bd s hs z y hy).trans <| mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hvM z) hCK |> fun h ↦
              mul_le_mul_of_nonneg_right h (p0_pos hs _).le)
            (Real.exp_pos _).le
        calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * |v z * dysonKernel v s z y|
            ≤ Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) *
                (C_K * M * p0 s (z - y) * Real.exp (μ * s)) :=
              mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
          _ = C_K * M * ((Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * p0 s (z - y)) *
                Real.exp (μ * s)) := by ring
          _ = C_K * M * (p0 s w * Real.exp (μ * s)) := by
              rw [exp_mul_p0_eq_p0_shift hs hα y z]
          _ ≤ C_K * M * (γ ^ (-(d : ℝ) / 2) * Real.exp (-δ * s) * p0 (s / γ) w) :=
              mul_le_mul_of_nonneg_left hp0_split (mul_nonneg hCK hM)
          _ = c0 * p0 (s / γ) (z - (y + (θ * s) • α)) := by dsimp only [c0, w]; ring
      · push Not at hz
        rw [hv_supp z hz, mul_zero, zero_mul, norm_zero]
        have hp : 0 ≤ p0 (s / γ) (z - (y + (θ * s) • α)) := (p0_pos hs_div _).le
        dsimp only [c0]
        positivity
    have hle := norm_integral_le_of_norm_le ((integrable_p0_shift hs_div _).const_mul c0)
      (ae_of_all _ hdom)
    rw [integral_const_mul, integral_p0_shift hs_div _, mul_one] at hle
    calc ‖∫ z : Space d,
            Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y‖
        ≤ C_K * M * γ ^ (-(d : ℝ) / 2) * Real.exp (-δ * s) := hle
      _ ≤ C_K * M * maxFac * Real.exp (-δ * s) := by gcongr; exact le_max_left _ _

private lemma duhamelAmplitude_dysonKernelPos (v : Space d → ℝ) (θ : ℝ) (α y : Space d) :
    duhamelAmplitude v (dysonKernel v) θ α y =
      duhamelAmplitude v (dysonKernelPos v) θ α y := by
  rw [duhamelAmplitude_def, duhamelAmplitude_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  congr 1 with z
  rw [dysonKernelPos_eq_of_pos v hs]

private lemma cone_threshold_sq_ineq {lam₀ eps : ℝ} (hlam₀ : 0 ≤ lam₀) (heps : 0 < eps) :
    lam₀ < lam₀ + eps ^ 2 / 4 ∧
      2 * (lam₀ + eps ^ 2 / 4) + eps ^ 2 / 2 ≤ (Real.sqrt (2 * lam₀) + eps) ^ 2 := by
  refine ⟨by linarith [sq_pos_of_pos heps], ?_⟩
  have hsq : Real.sqrt (2 * lam₀) ^ 2 = 2 * lam₀ := Real.sq_sqrt (by positivity)
  nlinarith [Real.sqrt_nonneg (2 * lam₀), hsq]

private lemma exists_exterior_kernel_data [NeZero d]
    {v : Space d → ℝ} {R μ : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (hlam_lt : principalEigenvalue hv_cont hv_supp < μ) :
    0 < R ∧ ∃ M ≥ 0, (∀ z, |v z| ≤ M) ∧ (∀ z, R < ‖z‖ → v z = 0) ∧
      Measurable (fun q : ℝ × Space d × Space d ↦ dysonKernelPos v q.1 q.2.1 q.2.2) ∧
      ∃ C_K > 0, (∀ s > 0, ∀ z y : Space d, ‖y‖ ≤ R →
        |v z * dysonKernel v s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μ * s)) ∧
      (∀ s > 0, ∀ z y : Space d, ‖y‖ ≤ R →
        |v z * dysonKernelPos v s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μ * s)) ∧
      (∀ s > 0, ∀ z : Space d, ‖z‖ ≤ R →
        ContinuousOn (fun y ↦ dysonKernelPos v s z y) (Metric.closedBall 0 R)) := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, hR₀R, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  have hv_suppR : ∀ z : Space d, R < ‖z‖ → v z = 0 := fun z hz ↦ hv_supp₀ z (hR₀R.trans hz)
  have hK_meas := measurable_dysonKernelPos hv_cont.measurable hM hvM
  obtain ⟨C_K, hC_K, hK_bd⟩ := abs_v_mul_dysonKernel_le hv_cont hv_supp hpos hlam_lt
  refine ⟨hR, M, hM, hvM, hv_suppR, hK_meas, C_K, hC_K, hK_bd, fun s hs z y hy ↦ ?_,
    fun s hs z _ ↦ ?_⟩
  · rw [dysonKernelPos_eq_of_pos v hs]
    exact hK_bd s hs z y hy
  · have heq : (fun y : Space d ↦ dysonKernelPos v s z y) = fun y ↦ dysonKernel v s z y :=
      funext fun y ↦ dysonKernelPos_eq_of_pos v hs z y
    rw [heq]
    exact ((continuousOn_dysonKernel hv_cont.measurable hM hvM).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      fun _ ↦ hs).continuousOn

end ExteriorHelpers

/-! ### 2. Main Exterior Results (Theorem 1(b), Remark 3, and Large-`θ` Asymptotics) -/

section MainExteriorResults

variable {d : ℕ}

/-- **Uniform Exterior Gaussian Lower Bound** (`\label{apos}`, `main.tex` lines 568–588): under
`hv_cont`, `hv_supp`, and `hpos`, there exists `c > 0` such that `c p₀(t, x - y) ≤ p(t, x, y)`
for all `t > 0`, all `x : ℝᵈ`, and all `y` with `‖y‖ ≤ R`. -/
theorem dysonKernel_ge_mul_p0_exterior_uniform [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ c > 0, ∀ {t : ℝ}, 0 < t → ∀ {x y : EuclideanSpace ℝ (Fin d)},
      ‖y‖ ≤ R → c * p0 t (x - y) ≤ dysonKernel v t x y := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨R₀, M, hR₀, hR₀R, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  let lam₀ : ℝ := principalEigenvalue hv_cont hv_supp
  let gap : ℝ := spectralGap hv_cont hv_supp
  let ψ : Space d → ℝ := groundState hv_cont hv_supp hpos
  have hlam₀ : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  have hgap : 0 < gap := spectralGap_pos hv_cont hv_supp hpos
  obtain ⟨x_m, _, hmin_R⟩ := (isCompact_closedBall (0 : Space d) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩ (continuous_groundState hv_cont hv_supp hpos).continuousOn
  let ψ_min : ℝ := ψ x_m
  have hψ_min : 0 < ψ_min := groundState_pos hv_cont hv_supp hpos x_m
  obtain ⟨C_β, hC_β, hbeta⟩ := abs_dysonBeta_le hv_cont hv_supp hpos
  let T₁ : ℝ := max 1 ((2 * C_β / ψ_min ^ 2) / gap)
  have hT₁_ge1 : 1 ≤ T₁ := le_max_left _ _
  have hT₁_gap : (2 * C_β / ψ_min ^ 2) / gap ≤ T₁ := le_max_right _ _
  let P₀ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hP₀_pos : 0 < P₀ := Real.rpow_pos_of_pos (by positivity) _
  let c₃ : ℝ := (ψ_min ^ 2 / 2) / P₀
  have hc₃_pos : 0 < c₃ := by positivity
  let K_box : Set (ℝ × Space d × Space d) :=
    Set.Icc (1 : ℝ) T₁ ×ˢ (Metric.closedBall (0 : Space d) R ×ˢ Metric.closedBall (0 : Space d) R)
  have hK_cpt : IsCompact K_box :=
    isCompact_Icc.prod ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R))
  have hK_ne : K_box.Nonempty :=
    ⟨(1, 0, 0), ⟨le_rfl, hT₁_ge1⟩, Metric.mem_closedBall_self hR.le,
      Metric.mem_closedBall_self hR.le⟩
  have hK_cont : ContinuousOn
      (fun q : ℝ × Space d × Space d ↦ dysonKernel v q.1 q.2.1 q.2.2) K_box :=
    (continuousOn_dysonKernel hv_cont.measurable hM hvM).mono fun q hq ↦
      lt_of_lt_of_le zero_lt_one hq.1.1
  obtain ⟨q_min, hq_min, hmin_K⟩ := hK_cpt.exists_isMinOn hK_ne hK_cont
  let d_min : ℝ := dysonKernel v q_min.1 q_min.2.1 q_min.2.2
  have hd_min : 0 < d_min :=
    dysonKernel_pos hv_cont.measurable hM hvM (lt_of_lt_of_le zero_lt_one hq_min.1.1)
      q_min.2.1 q_min.2.2
  let c₂ : ℝ := d_min / P₀
  have hc₂_pos : 0 < c₂ := div_pos hd_min hP₀_pos
  let c : ℝ := min (Real.exp (-M)) (min c₂ c₃)
  have hc_pos : 0 < c := lt_min (Real.exp_pos _) (lt_min hc₂_pos hc₃_pos)
  have hc_le_M : c ≤ Real.exp (-M) := min_le_left _ _
  have hc_ball : ∀ {t : ℝ}, 0 < t → ∀ {x y : Space d}, ‖x‖ ≤ R → ‖y‖ ≤ R →
      c * p0 t (x - y) ≤ dysonKernel v t x y := by
    intro t ht x y hx hy
    by_cases ht1 : t ≤ 1
    · have hc_M : c ≤ Real.exp (-M * t) := hc_le_M.trans (Real.exp_le_exp.mpr (by nlinarith))
      have hlow := exp_mul_p0_le_dysonKernel hv_cont.measurable hM hvM
        (fun z ↦ (abs_le.mp (hvM z)).1) ht x y
      exact (mul_le_mul_of_nonneg_right hc_M (p0_pos ht _).le).trans hlow
    · push Not at ht1
      have hp0_le : p0 t (x - y) ≤ P₀ := p0_le_two_pi_rpow_of_one_le ht1.le (x - y)
      by_cases htT : t ≤ T₁
      · have hq : (t, x, y) ∈ K_box := ⟨⟨ht1.le, htT⟩,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hy⟩
        have hc_c₂ : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
        calc c * p0 t (x - y)
            ≤ c₂ * p0 t (x - y) := mul_le_mul_of_nonneg_right hc_c₂ (p0_pos ht _).le
          _ ≤ c₂ * P₀ := mul_le_mul_of_nonneg_left hp0_le hc₂_pos.le
          _ = d_min := div_mul_cancel₀ d_min hP₀_pos.ne'
          _ ≤ dysonKernel v t x y := hmin_K hq
      · push Not at htT
        have hψx : ψ_min ≤ ψ x :=
          hmin_R (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
        have hψy : ψ_min ≤ ψ y :=
          hmin_R (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
        have hψ_prod : ψ_min ^ 2 ≤ ψ x * ψ y := by nlinarith [hψ_min.le]
        have hgap_t : 2 * C_β / ψ_min ^ 2 ≤ gap * t := by
          have h1 : 2 * C_β / ψ_min ^ 2 ≤ gap * T₁ := (div_le_iff₀' hgap).mp hT₁_gap
          nlinarith [hgap.le]
        have hexp_gap : C_β * Real.exp (-gap * t) ≤ ψ_min ^ 2 / 2 := by
          have hexp_ge : 2 * C_β / ψ_min ^ 2 ≤ Real.exp (gap * t) :=
            hgap_t.trans (by linarith [Real.add_one_le_exp (gap * t)])
          have hinv := inv_anti₀ (by positivity : 0 < 2 * C_β / ψ_min ^ 2) hexp_ge
          rw [← Real.exp_neg, ← neg_mul] at hinv
          calc C_β * Real.exp (-gap * t)
              ≤ C_β * (2 * C_β / ψ_min ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hC_β.le
            _ = ψ_min ^ 2 / 2 := by field_simp [hC_β.ne', hψ_min.ne']
        have hbeta_sub := (abs_le.mp (hbeta ht1.le x y)).1
        rw [dysonBeta_def] at hbeta_sub
        have hexp_split : Real.exp ((lam₀ - gap) * t) =
            Real.exp (lam₀ * t) * Real.exp (-gap * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have hdk_ge : ψ_min ^ 2 / 2 ≤ dysonKernel v t x y := by
          have hlam_ge1 : 1 ≤ Real.exp (lam₀ * t) := Real.one_le_exp (mul_pos hlam₀ ht).le
          have h1 : Real.exp (lam₀ * t) * (ψ_min ^ 2 / 2) ≤
              Real.exp (lam₀ * t) * (ψ x * ψ y - C_β * Real.exp (-gap * t)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          have h2 : Real.exp (lam₀ * t) * (ψ x * ψ y - C_β * Real.exp (-gap * t)) ≤
              dysonKernel v t x y := by
            have heq : Real.exp (lam₀ * t) * (ψ x * ψ y - C_β * Real.exp (-gap * t)) =
                Real.exp (lam₀ * t) * ψ x * ψ y - C_β * Real.exp ((lam₀ - gap) * t) := by
              rw [hexp_split]; ring
            have hbeta_sub' : -(C_β * Real.exp ((lam₀ - gap) * t)) ≤
                dysonKernel v t x y - Real.exp (lam₀ * t) * ψ x * ψ y := hbeta_sub
            linarith
          nlinarith
        have hc_c₃ : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
        calc c * p0 t (x - y)
            ≤ c₃ * p0 t (x - y) := mul_le_mul_of_nonneg_right hc_c₃ (p0_pos ht _).le
          _ ≤ c₃ * P₀ := mul_le_mul_of_nonneg_left hp0_le hc₃_pos.le
          _ = ψ_min ^ 2 / 2 := div_mul_cancel₀ _ hP₀_pos.ne'
          _ ≤ dysonKernel v t x y := hdk_ge
  refine ⟨c, hc_pos, fun {t} ht {x y} hy ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact hc_ball ht hx hy
  · push Not at hx
    exact dysonKernel_ge_mul_p0_exterior hv_cont.measurable hM hvM hR₀ hR₀R hv_supp₀
      hc_pos hc_le_M (fun s hs x' hx' ↦ hc_ball hs hx'.le hy) ht hx.le

/-- **Continuity of the Exterior Amplitude** (`\label{taaa}`, `main.tex` line 178):
`exteriorAmplitude` is jointly continuous on
`{Real.sqrt (2 * λ₀) < θ} × {‖α‖ = 1} × closedBall 0 R`. -/
theorem continuousOn_exteriorAmplitude [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        exteriorAmplitude v p.1 p.2.1 p.2.2)
      {p | Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) < p.1 ∧
        ‖p.2.1‖ = 1 ∧ p.2.2 ∈ Metric.closedBall 0 R} := by
  let lam₀ : ℝ := principalEigenvalue hv_cont hv_supp
  have hlam₀ : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  let S : Set (ℝ × Space d × Space d) :=
    {p | Real.sqrt (2 * lam₀) < p.1 ∧ ‖p.2.1‖ = 1 ∧ p.2.2 ∈ Metric.closedBall 0 R}
  intro p₀ ⟨hp₀_gt, hp₀_α, hp₀_y⟩
  have hp₀_pos : 0 < p₀.1 := lt_of_le_of_lt (Real.sqrt_nonneg _) hp₀_gt
  have h2lam_lt : 2 * lam₀ < p₀.1 ^ 2 := by
    have hsq := pow_lt_pow_left₀ hp₀_gt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let μ : ℝ := (lam₀ + p₀.1 ^ 2 / 2) / 2
  have hlam_lt_μ : lam₀ < μ := by dsimp [μ]; linarith
  have h2μ_lt : 2 * μ < p₀.1 ^ 2 := by dsimp [μ]; linarith
  obtain ⟨hR, M, hM, hvM, hv_suppR, hK_meas, C_K, hC_K, _, hKpos_bd, hKpos_cont⟩ :=
    exists_exterior_kernel_data hv_cont hv_supp hpos hlam_lt_μ
  let U : Set (ℝ × Space d × Space d) :=
    {q | 0 < q.1 ∧ 2 * μ < q.1 ^ 2 ∧ ‖q.2.1‖ = 1 ∧ ‖q.2.2‖ ≤ R}
  have hduh_cont : ContinuousOn (fun q : ℝ × Space d × Space d ↦
      duhamelAmplitude v (dysonKernelPos v) q.1 q.2.1 q.2.2) U :=
    continuousOn_duhamelAmplitude hR hM hv_cont.measurable hvM hv_suppR hK_meas hC_K.le
      hKpos_bd hKpos_cont
  have heq_ext : ∀ q : ℝ × Space d × Space d,
      exteriorAmplitude v q.1 q.2.1 q.2.2 =
        1 + duhamelAmplitude v (dysonKernelPos v) q.1 q.2.1 q.2.2 := fun q ↦ by
    rw [exteriorAmplitude_def, duhamelAmplitude_dysonKernelPos]
  have hU_mem : U ∈ 𝓝[S] p₀ := by
    have hsub : S ∩ {q : ℝ × Space d × Space d | 2 * μ < q.1 ^ 2} ⊆ U := fun q ⟨hqS, hqμ⟩ ↦
      ⟨lt_of_le_of_lt (Real.sqrt_nonneg _) hqS.1, hqμ, hqS.2.1,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hqS.2.2⟩
    refine Filter.mem_of_superset ?_ hsub
    exact inter_mem_nhdsWithin S
      ((isOpen_lt continuous_const (continuous_fst.pow 2)).mem_nhds h2μ_lt)
  have hp₀U : p₀ ∈ U := ⟨hp₀_pos, h2μ_lt, hp₀_α,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hp₀_y⟩
  have hcont_ext : ContinuousOn (fun q : ℝ × Space d × Space d ↦
      exteriorAmplitude v q.1 q.2.1 q.2.2) U := by
    rw [show (fun q : ℝ × Space d × Space d ↦ exteriorAmplitude v q.1 q.2.1 q.2.2) =
        fun q ↦ 1 + duhamelAmplitude v (dysonKernelPos v) q.1 q.2.1 q.2.2 from funext heq_ext]
    exact continuousOn_const.add hduh_cont
  exact (hcont_ext.continuousWithinAt hp₀U).mono_of_mem_nhdsWithin hU_mem

/-- **Theorem 1(b) (Exterior Cone Limit)** (`\label{tb}`, `main.tex` lines 173–177): for every
`ε > 0`, there exist `X₀ > 0` and `C > 0` such that for all `(t, x) ∈ exteriorCone λ₀ ε y` with
`X₀ ≤ ‖x‖` and `‖y‖ ≤ R`,
`|p(t, x, y) - p₀(t, x - y) a(θ, α, y)| ≤ C p₀(t, x - y) (t / ‖x - y‖²)`. -/
theorem exteriorLimit_theorem [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∀ {eps : ℝ}, 0 < eps → ∃ X₀ > 0, ∃ C > 0,
      ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
        (t, x) ∈ exteriorCone (principalEigenvalue hv_cont hv_supp) eps y →
        X₀ ≤ ‖x‖ →
        ‖y‖ ≤ R →
        |dysonKernel v t x y -
            p0 t (x - y) *
              exteriorAmplitude v (velocityParam t (x - y)) (unitDir (x - y)) y| ≤
          C * p0 t (x - y) * (t / ‖x - y‖ ^ 2) := by
  intro eps heps
  let lam₀ : ℝ := principalEigenvalue hv_cont hv_supp
  have hlam₀ : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  let θ_min : ℝ := Real.sqrt (2 * lam₀) + eps
  have hθ_min : 0 < θ_min := by positivity
  let μ : ℝ := lam₀ + eps ^ 2 / 4
  let η : ℝ := eps ^ 2 / 2
  have hη : 0 < η := by positivity
  obtain ⟨hlam_lt, hgap⟩ := cone_threshold_sq_ineq hlam₀.le heps
  obtain ⟨hR, M, hM, hvM, hv_suppR, hK_meas, C_K, hC_K, _, hKpos_bd, _⟩ :=
    exists_exterior_kernel_data hv_cont hv_supp hpos hlam_lt
  obtain ⟨X₀, hX₀, C_rem, hC_rem, hexp⟩ := duhamel_exterior_expansion hR hM hv_cont.measurable hvM
    hv_suppR hK_meas hC_K.le hKpos_bd hθ_min hη hgap
  refine ⟨X₀, hX₀, C_rem, hC_rem, fun {t x y} hcone hx hy ↦ ?_⟩
  have ht : 0 < t := hcone.1
  have hθ : θ_min ≤ velocityParam t (x - y) := hcone.2
  have hduh_pos : (∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * dysonKernelPos v s z y) =
      ∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * dysonKernel v s z y := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    congr 1 with z
    rw [dysonKernelPos_eq_of_pos v hs.1]
  have hdiff : dysonKernel v t x y -
      p0 t (x - y) * exteriorAmplitude v (velocityParam t (x - y)) (unitDir (x - y)) y =
      (∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * dysonKernelPos v s z y) -
        p0 t (x - y) * duhamelAmplitude v (dysonKernelPos v) (velocityParam t (x - y))
          (unitDir (x - y)) y := by
    rw [dysonKernel_eq_p0_add_duhamel hv_cont.measurable hM hvM ht x y, exteriorAmplitude_def,
      hduh_pos, duhamelAmplitude_dysonKernelPos]
    ring
  rw [hdiff]
  exact hexp ht hy hx hθ

/-- **Positivity and Boundedness of the Exterior Amplitude** (`\label{taaa}`, `main.tex` lines
178, 188): for each `ε > 0`, `a(θ, α, y)` is bounded both above and strictly away from zero
uniformly on `{√(2λ₀) + ε ≤ θ} × {‖α‖ = 1} × {‖y‖ ≤ R}`. -/
theorem exteriorAmplitude_pos_and_bounded [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∀ {eps : ℝ}, 0 < eps → ∃ c_min > 0, ∃ C_max > 0,
      ∀ {theta : ℝ} {alpha y : EuclideanSpace ℝ (Fin d)},
        Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) + eps ≤ theta →
        ‖alpha‖ = 1 →
        ‖y‖ ≤ R →
        c_min ≤ exteriorAmplitude v theta alpha y ∧
          exteriorAmplitude v theta alpha y ≤ C_max := by
  intro eps heps
  let lam₀ : ℝ := principalEigenvalue hv_cont hv_supp
  have hlam₀ : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  obtain ⟨c_min, hc_min, hkern_lb⟩ := dysonKernel_ge_mul_p0_exterior_uniform hv_cont hv_supp hpos
  obtain ⟨X₀, hX₀, C_ext, hC_ext, hext⟩ := exteriorLimit_theorem hv_cont hv_supp hpos heps
  let θ_min : ℝ := Real.sqrt (2 * lam₀) + eps
  have hθ_min : 0 < θ_min := by positivity
  let μ : ℝ := lam₀ + eps ^ 2 / 4
  obtain ⟨hlam_lt, hgap⟩ := cone_threshold_sq_ineq hlam₀.le heps
  have h2μ_lt : 2 * μ < θ_min ^ 2 := by dsimp [μ, θ_min]; linarith [sq_pos_of_pos heps]
  obtain ⟨hR, M, hM, hvM, hv_suppR, hK_meas, C_K, hC_K, _, hKpos_bd, _⟩ :=
    exists_exterior_kernel_data hv_cont hv_supp hpos hlam_lt
  obtain ⟨Θ₀, hΘ₀, hasymp⟩ :=
    exteriorAmplitude_largeTheta_c0 hR hv_cont hv_suppR 1 zero_lt_one
  let Θ : ℝ := max Θ₀ 1
  have hΘ_ge1 : 1 ≤ Θ := le_max_right _ _
  let δ : ℝ := (θ_min ^ 2 - 2 * μ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C_max : ℝ := max (2 + 2 * R * M) (1 + C_K * M * Real.exp (2 * R * Θ) / δ)
  have hC_max : 0 < C_max := lt_max_of_lt_left (by positivity)
  refine ⟨c_min, hc_min, C_max, hC_max, fun {theta alpha y} hθ hα hy ↦ ⟨?_, ?_⟩⟩
  · have hθ_pos : 0 < theta := lt_of_le_of_lt (Real.sqrt_nonneg _) (by linarith)
    by_contra! hlt
    let η : ℝ := (c_min - exteriorAmplitude v theta alpha y) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    let t : ℝ := max ((X₀ + R) / theta) (max 1 (C_ext / (theta ^ 2 * η)))
    have ht_ge1 : 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have ht : 0 < t := zero_lt_one.trans_le ht_ge1
    have ht_X₀ : (X₀ + R) / theta ≤ t := le_max_left _ _
    have ht_η : C_ext / (theta ^ 2 * η) ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    let x : Space d := y + (theta * t) • alpha
    have hx_sub : x - y = (theta * t) • alpha := add_sub_cancel_left y _
    have hx_norm_sub : ‖x - y‖ = theta * t := by
      rw [hx_sub, norm_smul, hα, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hθ_pos ht)]
    have hvel : velocityParam t (x - y) = theta :=
      mul_right_cancel₀ ht.ne' ((velocityParam_mul_self ht.ne' (x - y)).trans hx_norm_sub)
    have hudir : unitDir (x - y) = alpha := by
      have h : (theta * t) • unitDir (x - y) = (theta * t) • alpha := by
        calc (theta * t) • unitDir (x - y)
            = ‖x - y‖ • unitDir (x - y) := by rw [hx_norm_sub]
          _ = x - y := norm_smul_unitDir (x - y)
          _ = (theta * t) • alpha := hx_sub
      have h' := congr_arg ((theta * t)⁻¹ • ·) h
      rwa [inv_smul_smul₀ (mul_pos hθ_pos ht).ne',
        inv_smul_smul₀ (mul_pos hθ_pos ht).ne'] at h'
    have hx_ge : X₀ ≤ ‖x‖ := by
      have htri : ‖(theta * t) • alpha‖ ≤ ‖x‖ + ‖y‖ := by
        simpa [x, add_sub_cancel_left] using norm_sub_le x y
      have hnorm : ‖(theta * t) • alpha‖ = theta * t := by
        rw [norm_smul, hα, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hθ_pos ht)]
      have hθt : X₀ + R ≤ theta * t := by
        calc X₀ + R = theta * ((X₀ + R) / theta) := (mul_div_cancel₀ _ hθ_pos.ne').symm
          _ ≤ theta * t := mul_le_mul_of_nonneg_left ht_X₀ hθ_pos.le
      linarith
    have hcone : (t, x) ∈ exteriorCone lam₀ eps y := ⟨ht, hvel ▸ hθ⟩
    have hupper := (abs_le.mp (hext hcone hx_ge hy)).2
    have hlower := hkern_lb ht (x := x) hy
    rw [hvel, hudir] at hupper
    have hrem_le : t / ‖x - y‖ ^ 2 ≤ η / C_ext := by
      rw [hx_norm_sub]
      have h1 : C_ext / (theta ^ 2 * η) * (theta ^ 2 * η) ≤ t * (theta ^ 2 * η) :=
        mul_le_mul_of_nonneg_right ht_η (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h1
      have h2 : C_ext * t ≤ t * (theta ^ 2 * η) * t := by nlinarith [ht.le]
      rw [div_le_div_iff₀ (by positivity) hC_ext]
      nlinarith
    have hprod_le : C_ext * (t / ‖x - y‖ ^ 2) ≤ η := by
      calc C_ext * (t / ‖x - y‖ ^ 2)
          ≤ C_ext * (η / C_ext) := mul_le_mul_of_nonneg_left hrem_le hC_ext.le
        _ = η := mul_div_cancel₀ η hC_ext.ne'
    have hp0_pos : 0 < p0 t (x - y) := p0_pos ht (x - y)
    have hmult : p0 t (x - y) * c_min ≤ p0 t (x - y) * (exteriorAmplitude v theta alpha y + η) :=
      calc p0 t (x - y) * c_min
          = c_min * p0 t (x - y) := mul_comm _ _
        _ ≤ dysonKernel v t x y := hlower
        _ ≤ p0 t (x - y) * exteriorAmplitude v theta alpha y +
              C_ext * p0 t (x - y) * (t / ‖x - y‖ ^ 2) := by linarith
        _ = p0 t (x - y) * exteriorAmplitude v theta alpha y +
              p0 t (x - y) * (C_ext * (t / ‖x - y‖ ^ 2)) := by ring
        _ ≤ p0 t (x - y) * exteriorAmplitude v theta alpha y + p0 t (x - y) * η := by
            gcongr
        _ = p0 t (x - y) * (exteriorAmplitude v theta alpha y + η) := by ring
    have hc_le : c_min ≤ exteriorAmplitude v theta alpha y + η :=
      (mul_le_mul_iff_right₀ hp0_pos).mp hmult
    dsimp [η] at hc_le
    linarith
  · rcases le_or_gt theta Θ with hle | hgt
    · have htrunc := (duhamelAmplitude_truncation_bound hR hM hv_cont.measurable hvM hv_suppR
        hK_meas hC_K.le hKpos_bd hθ_min h2μ_lt hθ hα hy le_rfl).2
      rw [intervalIntegral.integral_same, sub_zero] at htrunc
      have hexp_le : Real.exp (2 * R * theta - δ * 0) ≤ Real.exp (2 * R * Θ) :=
        Real.exp_le_exp.mpr (by nlinarith [hR.le])
      calc exteriorAmplitude v theta alpha y
          = 1 + duhamelAmplitude v (dysonKernelPos v) theta alpha y := by
            rw [exteriorAmplitude_def, duhamelAmplitude_dysonKernelPos]
        _ ≤ 1 + |duhamelAmplitude v (dysonKernelPos v) theta alpha y| :=
            add_le_add le_rfl (le_abs_self _)
        _ ≤ 1 + C_K * M * Real.exp (2 * R * theta - δ * 0) / δ := add_le_add le_rfl htrunc
        _ ≤ 1 + C_K * M * Real.exp (2 * R * Θ) / δ := by gcongr
        _ ≤ C_max := le_max_right _ _
    · have hΘ_le : Θ₀ ≤ theta := (le_max_left Θ₀ 1).trans hgt.le
      have h1_le : 1 ≤ theta := hΘ_ge1.trans hgt.le
      have hθ_pos : 0 < theta := zero_lt_one.trans_le h1_le
      have has_ub := (abs_le.mp (hasymp hΘ_le hα hy)).2
      have hray_int : IntegrableOn (fun s ↦ v (y + s • alpha)) (Set.Ioc 0 (2 * R)) :=
        (hv_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).integrableOn_Ioc
      have hray_tail0 : (∫ s in Set.Ioi (2 * R), v (y + s • alpha)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ support_ray_vanish hv_suppR hα hy hs
      have hray_eq : (∫ s in Set.Ioi (0 : ℝ), v (y + s • alpha)) =
          ∫ s in Set.Ioc 0 (2 * R), v (y + s • alpha) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : 0 ≤ 2 * R),
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hray_int
            ((integrableOn_zero (s := Set.Ioi (2 * R))).congr_fun
              (fun s hs ↦ (support_ray_vanish hv_suppR hα hy hs).symm) measurableSet_Ioi),
          hray_tail0, add_zero]
      have hray_bd : |∫ s in Set.Ioi (0 : ℝ), v (y + s • alpha)| ≤ 2 * R * M := by
        rw [hray_eq]
        calc |∫ s in Set.Ioc 0 (2 * R), v (y + s • alpha)|
            = ‖∫ s in Set.Ioc 0 (2 * R), v (y + s • alpha)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ _ in Set.Ioc 0 (2 * R), M := norm_integral_le_of_norm_le
              (integrableOn_const (s := Set.Ioc 0 (2 * R)) (hs := measure_Ioc_lt_top.ne) (C := M))
              (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
                rw [Real.norm_eq_abs]; exact hvM _)
          _ = 2 * R * M := by
              rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity),
                smul_eq_mul, mul_comm]
      have hinv_le1 : theta⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
      have hterm1 : theta⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • alpha) ≤ 2 * R * M :=
        calc theta⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • alpha)
            ≤ theta⁻¹ * |∫ s in Set.Ioi (0 : ℝ), v (y + s • alpha)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hθ_pos.le)
          _ ≤ 1 * (2 * R * M) := mul_le_mul hinv_le1 hray_bd (abs_nonneg _) zero_le_one
          _ = 2 * R * M := one_mul _
      have hdiv_le1 : 1 / theta ≤ 1 := (div_le_one hθ_pos).mpr h1_le
      have hhas : exteriorAmplitude v theta alpha y ≤
          1 / theta + theta⁻¹ * (∫ s in Set.Ioi (0 : ℝ), v (y + s • alpha)) + 1 :=
        sub_le_iff_le_add.mp (sub_le_iff_le_add.mp has_ub)
      calc exteriorAmplitude v theta alpha y
          ≤ 1 / theta + theta⁻¹ * (∫ s in Set.Ioi (0 : ℝ), v (y + s • alpha)) + 1 := hhas
        _ ≤ 1 + 2 * R * M + 1 := add_le_add (add_le_add hdiv_le1 hterm1) le_rfl
        _ = 2 + 2 * R * M := by ring
        _ ≤ C_max := le_max_left _ _

/-- **Remark 3 (Exponential Truncation of `exteriorAmplitude`)** (`\label{taaa}`, `main.tex`
lines 253–257): for every `θ₀ > √(2λ₀)`, there exist `δ > 0` and `C > 0` such that truncating
the outer `s`-integral in `exteriorAmplitude v θ α y` at any `T ≥ 0` incurs error at most
`C exp(-δ T)` uniformly for all `θ₀ ≤ θ`, `‖α‖ = 1`, and `‖y‖ ≤ R`. -/
theorem exteriorAmplitude_truncation [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∀ {θ₀ : ℝ}, Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) < θ₀ →
      ∃ δ > 0, ∃ C > 0, ∀ {θ T : ℝ} {α y : EuclideanSpace ℝ (Fin d)},
        θ₀ ≤ θ → 0 ≤ T → ‖α‖ = 1 → ‖y‖ ≤ R →
        |exteriorAmplitude v θ α y -
            (1 + ∫ s in Set.Ioc 0 T, ∫ z,
              Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) *
                v z * dysonKernel v s z y)| ≤
          C * Real.exp (-δ * T) := by
  intro θ₀ hθ₀_gt
  let lam₀ : ℝ := principalEigenvalue hv_cont hv_supp
  have hlam₀ : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  have hθ₀_pos : 0 < θ₀ := lt_of_le_of_lt (Real.sqrt_nonneg _) hθ₀_gt
  have h2lam_lt : 2 * lam₀ < θ₀ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hθ₀_gt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let μ : ℝ := (lam₀ + θ₀ ^ 2 / 2) / 2
  have hlam_lt : lam₀ < μ := by dsimp [μ]; linarith
  have hμ_pos : 0 < μ := hlam₀.trans hlam_lt
  have h2μ_lt : 2 * μ < θ₀ ^ 2 := by dsimp [μ]; linarith
  obtain ⟨hR, M, hM, hvM, hv_suppR, hK_meas, C_K, hC_K, hK_bd, hKpos_bd, _⟩ :=
    exists_exterior_kernel_data hv_cont hv_supp hpos hlam_lt
  let δ : ℝ := (θ₀ ^ 2 - 2 * μ) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let η : ℝ := (θ₀ ^ 2 - 2 * μ) / 2
  let γ : ℝ := min (1 / 4 : ℝ) (η / (2 * θ₀ ^ 2))
  let T₀ : ℝ := 4 * R / (γ * θ₀)
  let C_sl : ℝ := C_K * M * max (γ ^ (-(d : ℝ) / 2)) (Real.exp ((μ + δ) * T₀))
  have hC_sl_nn : 0 ≤ C_sl := by
    have h1 : 0 ≤ max (γ ^ (-(d : ℝ) / 2)) (Real.exp ((μ + δ) * T₀)) :=
      le_max_of_le_right (Real.exp_pos _).le
    dsimp only [C_sl]
    positivity
  refine ⟨δ, hδ, (C_sl + 1) / δ, by positivity, fun {θ T α y} hθ hT hα hy ↦ ?_⟩
  let F : ℝ → ℝ := fun s ↦
    ∫ z : Space d, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernel v s z y
  let Fpos : ℝ → ℝ := fun s ↦
    ∫ z : Space d, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * dysonKernelPos v s z y
  obtain ⟨hFpos_Ioi, _⟩ := duhamelAmplitude_truncation_bound hR hM hv_cont.measurable hvM hv_suppR
    hK_meas hC_K.le hKpos_bd hθ₀_pos h2μ_lt hθ hα hy hT
  have hF_Ioi : IntegrableOn F (Set.Ioi 0) :=
    hFpos_Ioi.congr_fun (fun s hs ↦ by
      dsimp only [F, Fpos]
      congr 1 with z
      rw [dysonKernelPos_eq_of_pos v hs]) measurableSet_Ioi
  have hsplit : exteriorAmplitude v θ α y - (1 + ∫ s in Set.Ioc 0 T, F s) =
      ∫ s in Set.Ioi T, F s := by
    rw [exteriorAmplitude_def, duhamelAmplitude_def, ← Set.Ioc_union_Ioi_eq_Ioi hT,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hF_Ioi.mono_set Set.Ioc_subset_Ioi_self) (hF_Ioi.mono_set (Set.Ioi_subset_Ioi hT))]
    ring
  rw [hsplit]
  have hbd := norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi T hδ).const_mul C_sl)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      exterior_slice_uniform_exp_bound hR hM hvM hv_suppR hC_K.le hμ_pos
        hθ₀_pos h2μ_lt hK_bd (hT.trans_lt hs) hθ hα hy)
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_exp_neg_mul hδ] at hbd
  refine hbd.trans ?_
  rw [show C_sl * (Real.exp (-δ * T) / δ) = (C_sl / δ) * Real.exp (-δ * T) by ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hδ.le)
    (Real.exp_pos _).le

/-- **Large-`θ` Asymptotic Expansion (`C⁰` potential on `ball 0 R`)** (`\label{asa}`,
`main.tex` lines 183–186): specialization of `exteriorAmplitude_largeTheta_c0` to
`tsupport v ⊆ Metric.ball 0 R`. -/
theorem exteriorAmplitude_largeTheta_ball_c0 {R : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∀ ε > 0, ∃ Θ > 0, ∀ {θ : ℝ} {α y : EuclideanSpace ℝ (Fin d)},
      Θ ≤ θ → ‖α‖ = 1 → ‖y‖ ≤ R →
      |exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • α)| ≤
        ε / θ :=
  exteriorAmplitude_largeTheta_c0 hR hv_cont (support_outside_ball_of_tsupport hv_supp)

/-- **Large-`θ` Asymptotic Expansion (`C¹` potential on `ball 0 R`)** (`\label{asa}`,
`main.tex` lines 183–187): specialization of `exteriorAmplitude_largeTheta_c1` to
`tsupport v ⊆ Metric.ball 0 R`. -/
theorem exteriorAmplitude_largeTheta_ball_c1 {R : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hv_c1 : ContDiff ℝ 1 v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∀ ε > 0, ∃ Θ > 0, ∀ {θ : ℝ} {α y : EuclideanSpace ℝ (Fin d)},
      Θ ≤ θ → ‖α‖ = 1 → ‖y‖ ≤ R →
      |exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • α)| ≤
        ε / θ ^ (3 / 2 : ℝ) :=
  exteriorAmplitude_largeTheta_c1 hR hv_c1 (support_outside_ball_of_tsupport hv_supp)

/-- **Large-`θ` Asymptotic Expansion (`C²` potential on `ball 0 R`)** (`\label{asa}`,
`main.tex` lines 183–187): specialization of `exteriorAmplitude_largeTheta_c2` to
`tsupport v ⊆ Metric.ball 0 R`. -/
theorem exteriorAmplitude_largeTheta_ball_c2 {R : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hv_c2 : ContDiff ℝ 2 v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∃ Θ > 0, ∃ C > 0, ∀ {θ : ℝ} {α y : EuclideanSpace ℝ (Fin d)},
      Θ ≤ θ → ‖α‖ = 1 → ‖y‖ ≤ R →
      |exteriorAmplitude v θ α y - 1 - θ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), v (y + s • α)| ≤
        C / θ ^ 2 :=
  exteriorAmplitude_largeTheta_c2 hR hv_c2 (support_outside_ball_of_tsupport hv_supp)

end MainExteriorResults

end Papers.arxiv_2106_13307
