module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem YeŞiltaŞ, "Spin 1/2 Particle Dynamics
   Near Reissner-Nordstrom Black Holes: Extremal and Non-Extremal Cases", arXiv:2107.09503 (v1),
   https://arxiv.org/abs/2107.09503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre
public import Papers.arxiv_2107_09503.DiracRadialSystem
public import Papers.arxiv_2107_09503.ExtremalBesselAndHeun
public import Papers.arxiv_2107_09503.ExtremalLaguerre
public import Papers.arxiv_2107_09503.NonExtremalAiryAndKummer
public import Papers.arxiv_2107_09503.NonExtremalWhittaker
public import Papers.arxiv_2107_09503.ReissnerNordstromMetric

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Source Discrepancy Counterexamples for `arXiv:2107.09503v1`

Standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`) counterexamples under RN
standing hypotheses for every compiled source discrepancy in `main.tex`:
1: naked-singularity complex roots (`printed_naked_singularity_roots_counterexample`);
2–4: `(z111)` & l.186 (`PrintedZ111ODE`, `printed_z111_gauge_transform_counterexample`), `(z12)`
(`printed_z12_prefactor_counterexample`), `(z13)`–`(z14)` (`PrintedZ13ODE`,
`printed_z13_and_z14_counterexample`);
5–7: Case I `(z21)` (`printed_z21_caseOne_counterexample`), Case II `(z21)`–`(z22)`
(`kummerM_neg_one_three`, `PrintedCaseTwoLine300ODE`, `printed_z21_z22_caseTwo_counterexample`),
Case 3 `(z24)`–`(z29)` (`PrintedCaseThreeGaugeODE`, `printed_caseThree_whittaker_counterexamples`);
8–10: Extremal Case 1 (`PrintedZ33ODE`, `printed_extremal_caseOne_counterexamples`),
Case 2 (`PrintedHeunNumerator`, `PrintedZ44ODE`, `printed_extremal_caseTwo_counterexamples`),
Case 3 (`printed_extremal_caseThree_counterexamples`), `errata_standing_hypotheses_nonvacuous`.
-/

public section
noncomputable section

open Filter Polynomial Set Topology
open PaperLib
open scoped ContDiff

namespace Papers.arxiv_2107_09503

private lemma quad_derivs (c₀ c₁ c₂ r₀ : ℝ) :
    let f : ℝ → ℝ := fun s ↦ c₀ + c₁ * (s - r₀) + c₂ * (s - r₀) ^ 2
    ContDiff ℝ ∞ f ∧ ContDiffAt ℝ 2 f r₀ ∧ f r₀ = c₀ ∧ deriv f r₀ = c₁ ∧
      deriv (deriv f) r₀ = 2 * c₂ := by
  intro f
  have h1 (s : ℝ) : HasDerivAt f (c₁ + 2 * c₂ * (s - r₀)) s :=
    (((((hasDerivAt_id' s).sub_const r₀).const_mul c₁).const_add c₀).add
      ((((hasDerivAt_id' s).sub_const r₀).pow 2).const_mul c₂)).congr_deriv (by ring)
  have hc : ContDiff ℝ ∞ f := (contDiff_const.add (contDiff_const.mul (contDiff_id.sub
    contDiff_const))).add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  exact ⟨hc, (hc.of_le (by simp)).contDiffAt, by dsimp [f]; ring, (h1 r₀).deriv.trans (by ring),
    (show deriv f = _ from funext fun s ↦ (h1 s).deriv) ▸ (((((hasDerivAt_id' r₀).sub_const
      r₀).const_mul _).const_add c₁).congr_deriv (by ring)).deriv⟩

private lemma deriv_div_sq_at_one (c : ℝ) : deriv (fun s : ℝ ↦ c / s ^ 2) 1 = -2 * c :=
  (((hasDerivAt_const (1 : ℝ) c).div (hasDerivAt_pow 2 1) (by norm_num)).congr_deriv
    (by ring)).deriv

/-! ### 1. Section 3 Naked-Singularity Horizon Roots (`main.tex:193`) -/

/-- Discrepancy 1 (`main.tex:193`): in the naked-singularity regime `M² < Q²` (witnessed at
`M = 1, Q = 2`), `rnLambda 1 2 r > 0` for all `r ≠ 0` and the complex roots `1 ± i √3` of
`1 - 2 M / z + Q² / z² = 0` have nonzero real part `Re(z) = 1 ≠ 0` and `Im(z) ≠ 0`. -/
theorem printed_naked_singularity_roots_counterexample :
    (1 : ℝ) ^ 2 < 2 ^ 2 ∧ (∀ r : ℝ, r ≠ 0 → 0 < rnLambda 1 2 r) ∧
      (∀ z : ℂ, z ≠ 0 → (1 : ℂ) - 2 * (1 : ℂ) / z + (2 : ℂ) ^ 2 / z ^ 2 = 0 →
        z.re = 1 ∧ z.re ≠ 0 ∧ z.im ≠ 0) ∧
      (let z₀ : ℂ := (1 : ℂ) + Complex.I * ((Real.sqrt (2 ^ 2 - 1 ^ 2) : ℝ) : ℂ)
      z₀ ≠ 0 ∧ (1 : ℂ) - 2 * (1 : ℂ) / z₀ + (2 : ℂ) ^ 2 / z₀ ^ 2 = 0 ∧
        z₀.re ≠ 0 ∧ z₀.im ≠ 0) := by
  have hMQ : (1 : ℝ) ^ 2 < 2 ^ 2 := by norm_num
  let z₀ : ℂ := (1 : ℂ) + Complex.I * ((Real.sqrt (2 ^ 2 - 1 ^ 2) : ℝ) : ℂ)
  have hz₀_re : z₀.re = 1 := by
    simp [z₀, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re]
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [hz₀_re] at this
  have hz₀_root : (1 : ℂ) - 2 * (1 : ℂ) / z₀ + (2 : ℂ) ^ 2 / z₀ ^ 2 = 0 := by
    simpa using (rnLambda_complex_roots_iff hMQ hz₀_ne (z := z₀)).mpr (Or.inl rfl)
  refine ⟨hMQ, fun _ hr ↦ rnLambda_naked_pos hMQ hr,
    fun z hz hroot ↦ ⟨rnLambda_complex_root_re_eq hMQ hz hroot,
      rnLambda_complex_root_re_ne_zero hMQ one_ne_zero hz hroot,
      rnLambda_complex_root_im_ne_zero hMQ hz hroot⟩,
    hz₀_ne, hz₀_root, by rw [hz₀_re]; exact one_ne_zero,
    rnLambda_complex_root_im_ne_zero hMQ hz₀_ne hz₀_root⟩

/-! ### 2. Section 2 `(z111)` and Line-186 `m ↦ -m` Counterexample -/

/-- Printed second-component gauge ODE `(z111)` (`main.tex` lines 179–184), with `- k √λ / r²`. -/
def PrintedZ111ODE (lam U : ℝ → ℝ) (m k : ℝ) (φbar₂ : ℝ → ℝ) (r : ℝ) : Prop :=
  -lam r * deriv (deriv φbar₂) r - deriv lam r * deriv φbar₂ r + (k ^ 2 / r ^ 2 + 2 * m * U r -
    U r ^ 2 - k * Real.sqrt (lam r) / r ^ 2 + k * Real.sqrt (lam r) * deriv U r /
    (r * (U r - 2 * m)) + 3 * lam r * (deriv U r) ^ 2 / (4 * (U r - 2 * m) ^ 2) - deriv U r *
    deriv lam r / (4 * (U r - 2 * m)) + (deriv lam r) ^ 2 / (16 * lam r) -
    lam r * deriv (deriv U) r / (2 * (U r - 2 * m)) - deriv (deriv lam) r / 4) * φbar₂ r = 0
/-- Formula-level unfolding of `PrintedZ111ODE`. -/
theorem printedZ111ODE_def (lam U : ℝ → ℝ) (m k : ℝ) (φbar₂ : ℝ → ℝ) (r : ℝ) :
    PrintedZ111ODE lam U m k φbar₂ r = (-lam r * deriv (deriv φbar₂) r - deriv lam r *
      deriv φbar₂ r + (k ^ 2 / r ^ 2 + 2 * m * U r - U r ^ 2 - k * Real.sqrt (lam r) / r ^ 2 +
      k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m)) + 3 * lam r * (deriv U r) ^ 2 /
      (4 * (U r - 2 * m) ^ 2) - deriv U r * deriv lam r / (4 * (U r - 2 * m)) +
      (deriv lam r) ^ 2 / (16 * lam r) - lam r * deriv (deriv U) r / (2 * (U r - 2 * m)) -
      deriv (deriv lam) r / 4) * φbar₂ r = 0) := by rfl
/-- Pointwise equivalence for `PrintedZ111ODE`. -/
@[simp, grind =] theorem printedZ111ODE_iff (lam U : ℝ → ℝ) (m k : ℝ) (φbar₂ : ℝ → ℝ) (r : ℝ) :
    PrintedZ111ODE lam U m k φbar₂ r ↔ -lam r * deriv (deriv φbar₂) r - deriv lam r *
      deriv φbar₂ r + (k ^ 2 / r ^ 2 + 2 * m * U r - U r ^ 2 - k * Real.sqrt (lam r) / r ^ 2 +
      k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m)) + 3 * lam r * (deriv U r) ^ 2 /
      (4 * (U r - 2 * m) ^ 2) - deriv U r * deriv lam r / (4 * (U r - 2 * m)) +
      (deriv lam r) ^ 2 / (16 * lam r) - lam r * deriv (deriv U) r / (2 * (U r - 2 * m)) -
      deriv (deriv lam) r / 4) * φbar₂ r = 0 := by rfl

/-- Discrepancy between `PrintedZ111ODE` and `GaugePhi2ODERepaired`: `-2 k √λ / r² * φbar₂ r`. -/
theorem printedZ111ODE_iff_repaired_sub (lam U : ℝ → ℝ) (m k : ℝ) (φbar₂ : ℝ → ℝ) (r : ℝ) :
    PrintedZ111ODE lam U m k φbar₂ r ↔ (-lam r * deriv (deriv φbar₂) r - deriv lam r *
      deriv φbar₂ r + (k ^ 2 / r ^ 2 + 2 * m * U r - U r ^ 2 + k * Real.sqrt (lam r) / r ^ 2 +
      k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m)) + 3 * lam r * (deriv U r) ^ 2 /
      (4 * (U r - 2 * m) ^ 2) - deriv U r * deriv lam r / (4 * (U r - 2 * m)) +
      (deriv lam r) ^ 2 / (16 * lam r) - lam r * deriv (deriv U) r / (2 * (U r - 2 * m)) -
      deriv (deriv lam) r / 4) * φbar₂ r) - (2 * k * Real.sqrt (lam r) / r ^ 2) * φbar₂ r = 0 := by
  rw [printedZ111ODE_iff]; constructor <;> intro h <;> linear_combination h

/-- Discrepancy between naive line-186 `m ↦ -m` in `(z11)` and `GaugePhi2ODERepaired`. -/
theorem naive_m_neg_gaugePhi1ODE_iff_sub (lam U : ℝ → ℝ) (m k : ℝ) (φbar₂ : ℝ → ℝ) (r : ℝ)
    (hr : r ≠ 0) (hlam : 0 < lam r) (hU2 : U r - 2 * m ≠ 0) :
    GaugePhi1ODE lam (fun s ↦ U s - 2 * m) (-m) k φbar₂ r ↔
      (-lam r * deriv (deriv φbar₂) r - deriv lam r * deriv φbar₂ r +
        (k ^ 2 / r ^ 2 + 2 * m * U r - U r ^ 2 + k * Real.sqrt (lam r) / r ^ 2 +
        k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m)) + 3 * lam r * (deriv U r) ^ 2 /
        (4 * (U r - 2 * m) ^ 2) - deriv U r * deriv lam r / (4 * (U r - 2 * m)) +
        (deriv lam r) ^ 2 / (16 * lam r) - lam r * deriv (deriv U) r / (2 * (U r - 2 * m)) -
        deriv (deriv lam) r / 4) * φbar₂ r) - (2 * k * Real.sqrt (lam r) / r ^ 2 +
        2 * k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m))) * φbar₂ r = 0 := by
  rw [gaugePhi1ODE_def, show deriv (fun s ↦ U s - 2 * m) = deriv U from
    funext fun _ ↦ deriv_sub_const (2 * m)]
  simp only [hr, hlam, hU2, ne_eq, not_false_eq_true, true_and]
  constructor <;> intro h <;> linear_combination h

/-- Discrepancy 2 (`main.tex` lines 179–186): at `M = 3, Q = 2, r = 6, U = id, m = 1, k = 1`, smooth
`φbar₂` solves `GaugePhi2ODERepaired` and `RadialPhi2ODE` while failing `(z111)` and `m ↦ -m`. -/
theorem printed_z111_gauge_transform_counterexample :
    let lam := rnLambda 3 2; let U : ℝ → ℝ := id; let m : ℝ := 1; let k : ℝ := 1; let r : ℝ := 6
    let φbar₂ : ℝ → ℝ := fun s ↦ 1 + (-62035 / 576 : ℝ) * (s - 6) ^ 2
    |(2 : ℝ)| < 3 ∧ 0 < r ∧ 0 < lam r ∧ U r - 2 * m ≠ 0 ∧ k ≠ 0 ∧ 0 < m ∧
      ContDiff ℝ ∞ φbar₂ ∧ φbar₂ r ≠ 0 ∧ GaugePhi2ODERepaired lam U m k φbar₂ r ∧
      RadialPhi2ODE lam U m k (fun s ↦ gaugeFactor lam (fun t ↦ U t - 2 * m) s * φbar₂ s) r ∧
      ¬ PrintedZ111ODE lam U m k φbar₂ r ∧
      ¬ GaugePhi1ODE lam (fun s ↦ U s - 2 * m) (-m) k φbar₂ r := by
  intro lam U m k r φbar₂
  have hlam : lam 6 = 1 / 9 := by dsimp [lam]; rw [rnLambda_apply]; norm_num
  have hlam' : deriv lam 6 = 7 / 54 := by dsimp [lam]; rw [deriv_rnLambda (by norm_num)]; norm_num
  have hlam'' : deriv (deriv lam) 6 = -1 / 27 := by
    dsimp [lam]; rw [deriv_deriv_rnLambda (by norm_num)]; norm_num
  have ⟨hU', hU''⟩ : deriv U 6 = 1 ∧ deriv (deriv U) 6 = 0 := by simp [U]
  have hsq : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨hφ_cinf, hφ_c2, hφ0, hφ1, hφ2⟩ := (show φbar₂ = fun s ↦ 1 + 0 * (s - 6) + (-62035 / 576 :
    ℝ) * (s - 6) ^ 2 by ext s; dsimp [φbar₂]; ring) ▸ quad_derivs 1 0 (-62035 / 576) 6
  have hlam_pos : 0 < lam r := by dsimp only [r]; rw [hlam]; norm_num
  have hU2 : U r - 2 * m ≠ 0 := by dsimp [U, m, r]; norm_num
  have hrep : GaugePhi2ODERepaired lam U m k φbar₂ 6 := by
    rw [gaugePhi2ODERepaired_def]
    refine ⟨by norm_num, hlam_pos, hU2, ?_⟩
    rw [hlam, hlam', hlam'', hU', hU'', hsq, hφ0, hφ1, hφ2]; dsimp [U, m, k]; norm_num
  refine ⟨by norm_num, by norm_num, hlam_pos, hU2, one_ne_zero, one_pos,
    hφ_cinf, by rw [hφ0]; norm_num, hrep, (gaugePhi2ODERepaired_iff_radialPhi2ODE_factor
      (by norm_num) hlam_pos hU2 (contDiffAt_rnLambda (by norm_num))
      contDiffAt_id hφ_c2).mp hrep, ?_, ?_⟩
  · rw [printedZ111ODE_iff, hlam, hlam', hlam'', hU', hU'', hsq, hφ0, hφ1, hφ2]
    dsimp [U, m, k]; norm_num
  · rw [naive_m_neg_gaugePhi1ODE_iff_sub _ _ _ _ _ _ (by norm_num) hlam_pos hU2,
      hlam, hlam', hlam'', hU', hU'', hsq, hφ0, hφ1, hφ2]
    dsimp [U, m, k]; norm_num

/-! ### 3. Section 3.1 `(z12)` Prefactor Counterexample -/

/-- Discrepancy 3 (`main.tex` lines 196–199): at `M = 9 / 4, Q = 2, E = 1, m = 1, e = 1, c = 1`,
`r = 1`, repaired `r^(3/2) K₂` solves `AsymptoticK0PhiBarODE` while printed `(z12)` fails. -/
theorem printed_z12_prefactor_counterexample :
    |(2 : ℝ)| < 9 / 4 ∧ 0 < rnLambda (9 / 4) 2 1 ∧ 0 < nonExtremalNearOriginLambda 2 1 ∧
      AsymptoticK0PhiBarODE 1 1 1 1 2
        (fun s ↦ s ^ (3 / 2 : ℝ) * Real.besselK 2 (Real.sqrt (2 * 1 * s / (1 * 1 + 1 * 2)))) 1 ∧
      ¬ AsymptoticK0PhiBarODE 1 1 1 1 2 (fun s ↦ 1 * Real.sqrt (2 / ((1 * 1 + 1 * 2) * s)) *
        Real.besselK 2 (Real.sqrt (2 * 1 * s / (1 * 1 + 1 * 2)))) 1 := by
  refine ⟨by norm_num, by rw [rnLambda_apply]; norm_num, by norm_num,
    besselK_two_solves_asymptoticK0PhiBarODE one_pos (by norm_num), fun hgood ↦ ?_⟩
  have hev : (fun s : ℝ ↦ 1 * Real.sqrt (2 / ((1 * 1 + 1 * 2) * s)) *
      Real.besselK 2 (Real.sqrt (2 * 1 * s / (1 * 1 + 1 * 2)))) =ᶠ[𝓝 (1 : ℝ)]
      fun s ↦ Real.sqrt (2 / 3) * (s ^ (-1 / 2 : ℝ) *
        Real.besselK 2 (Real.sqrt (2 * 1 * s / (1 * 1 + 1 * 2)))) :=
    eventually_of_mem (isOpen_Ioi.mem_nhds one_pos) fun s (hs : 0 < s) ↦ by
      dsimp only; rw [one_mul, show (2 : ℝ) / ((1 * 1 + 1 * 2) * s) = (2 / 3) * s⁻¹ by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_inv, Real.sqrt_eq_rpow s, ← Real.rpow_neg hs.le,
        show -(1 / 2 : ℝ) = -1 / 2 by norm_num, mul_assoc]
  rw [asymptoticK0PhiBarODE_iff, hev.deriv.deriv_eq, hev.deriv.eq_of_nhds, hev.eq_of_nhds,
    deriv_const_mul_field', deriv_const_mul_field] at hgood
  dsimp only at hgood
  exact z12_printed_besselK_not_asymptoticK0PhiBarODE (E := 1) (e := 1) (m := 1) (c := 1) (Q := 2)
    (r := 1) one_pos (by norm_num) (by
      rw [asymptoticK0PhiBarODE_iff]
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 / 3)).ne'
        (by rw [mul_zero]; linear_combination hgood))

/-! ### 3. Section 3.1 `(z13)` and `(z14)` Counterexamples -/

/-- Printed zero-energy radial ODE `(z13)` (`main.tex` lines 200–202). -/
def PrintedZ13ODE (k Q m c e : ℝ) (χ : ℝ → ℝ) (r : ℝ) : Prop :=
  -deriv (deriv χ) r + (k ^ 2 / Q ^ 2 + 3 / (4 * r ^ 2) - k * Q / r +
    (2 * c * e * m * Q - c ^ 2 * e ^ 2) * r ^ 2 / Q ^ 4) * χ r = 0
/-- Formula-level unfolding of `PrintedZ13ODE`. -/
theorem printedZ13ODE_def (k Q m c e : ℝ) (χ : ℝ → ℝ) (r : ℝ) :
    PrintedZ13ODE k Q m c e χ r = (-deriv (deriv χ) r + (k ^ 2 / Q ^ 2 + 3 / (4 * r ^ 2) -
      k * Q / r + (2 * c * e * m * Q - c ^ 2 * e ^ 2) * r ^ 2 / Q ^ 4) * χ r = 0) := by rfl
/-- Pointwise equivalence for `PrintedZ13ODE`. -/
@[simp, grind =] theorem printedZ13ODE_iff (k Q m c e : ℝ) (χ : ℝ → ℝ) (r : ℝ) :
    PrintedZ13ODE k Q m c e χ r ↔ -deriv (deriv χ) r + (k ^ 2 / Q ^ 2 + 3 / (4 * r ^ 2) -
      k * Q / r + (2 * c * e * m * Q - c ^ 2 * e ^ 2) * r ^ 2 / Q ^ 4) * χ r = 0 := by rfl

/-- Strict positivity of `Real.whittakerM (1 / 2) 1 x` for all `x > 0` via `Real.kummerM_pos`. -/
theorem whittakerM_half_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.whittakerM (1 / 2) 1 x := by
  rw [Real.whittakerM_def, Complex.whittakerM_def, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num,
    Complex.ofReal_one, show (1 : ℂ) - 1 / 2 + 1 / 2 = ((1 : ℝ) : ℂ) by norm_num,
    show (1 : ℂ) + 2 * 1 = ((3 : ℝ) : ℂ) by norm_num, Real.complex_kummerM_ofReal,
    show -(x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    show (1 : ℂ) + 1 / 2 = ((3 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hx.le,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _))
    (Real.kummerM_pos one_pos (by norm_num) x)

/-- Discrepancy 3 (`main.tex` lines 200–206): `M_{1/2, 1}(s)` is positive, fails `(z13)` at
`c = 4, 2`, and fails `ChiZeroEnergyODE` / `GaugePhi1ODE` at `c = 4` while solving both at
`c = 2`. -/
theorem printed_z13_and_z14_counterexample :
    let χ : ℝ → ℝ := fun s ↦ Real.whittakerM (1 / 2) 1 (2 * 1 * s / 2)
    |(2 : ℝ)| < 9 / 4 ∧ 0 < rnLambda (9 / 4) 2 1 ∧ 0 < χ 1 ∧
      ¬ PrintedZ13ODE 1 2 1 4 1 χ 1 ∧ ¬ PrintedZ13ODE 1 2 1 2 1 χ 1 ∧
      ¬ ChiZeroEnergyODE 1 2 1 4 1 χ 1 ∧
      ¬ GaugePhi1ODE (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2)
          (diracU 0 1 1 (fun s ↦ 4 / s) (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2)) 1 1
          (fun s ↦ s * χ s) 1 ∧
      ChiZeroEnergyODE 1 2 1 2 1 χ 1 ∧
      GaugePhi1ODE (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2)
        (diracU 0 1 1 (fun s ↦ 2 / s) (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2)) 1 1 (fun s ↦ s * χ s) 1 := by
  intro χ
  have hχ_pos : 0 < χ 1 := whittakerM_half_one_pos (by norm_num)
  have hgood := whittakerM_solves_chiZeroEnergyODE (k := 1) (Q := 2) (m := 1) (c := 2) (e := 1)
    (r := 1) two_pos one_pos one_pos one_ne_zero (Or.inl (by norm_num))
  have hdd : deriv (deriv χ) 1 = 1 / 2 * χ 1 := by
    have hg := hgood; rw [chiZeroEnergyODE_iff] at hg; dsimp [χ] at hg ⊢; linarith
  have hμ : ∀ n : ℕ, 1 + 2 * (1 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
  have hW_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (Real.whittakerM (1 / 2) 1) x :=
    fun _ hx ↦ (Real.hasDerivAt_whittakerM (1 / 2) hμ hx).differentiableAt
  have hW'_diff : DifferentiableAt ℝ (deriv (Real.whittakerM (1 / 2) 1)) 1 :=
    (((((differentiableAt_const (1 / 2 : ℝ)).sub ((differentiableAt_const (1 / 2 : ℝ)).div
      differentiableAt_id one_ne_zero)).mul (hW_diff 1 one_pos)).add (((differentiableAt_const
      (2 : ℝ)).div differentiableAt_id one_ne_zero).mul (Real.hasDerivAt_whittakerM (1 / 2 + 1)
      hμ one_pos).differentiableAt))).congr_of_eventuallyEq (eventually_of_mem
      (isOpen_Ioi.mem_nhds one_pos) fun _ hy ↦ by dsimp; rw [Real.deriv_whittakerM _ hμ hy]; ring)
  have hχ_eq : χ = Real.whittakerM (1 / 2) 1 := funext fun s ↦ by dsimp [χ]; ring_nf
  have hbad4 := z14_printed_c_not_chiZeroEnergyODE (k := 1) (Q := 2) (m := 1) (c := 4) (e := 1)
    (r := 1) two_pos one_pos one_pos one_ne_zero one_ne_zero (by norm_num)
  refine ⟨by norm_num, by rw [rnLambda_apply]; norm_num, hχ_pos, ?_, ?_, hbad4, fun hg ↦ hbad4
    ((chi_gauge_ode_zero_energy (χ := χ) two_pos one_pos (by norm_num) (eventually_of_mem
      (isOpen_Ioi.mem_nhds one_pos) fun _ hs ↦ hχ_eq ▸ hW_diff _ hs) (hχ_eq ▸ hW'_diff)).mp hg),
    hgood, whittakerM_solves_gaugePhi1ODE_zero_energy two_pos one_pos one_pos one_ne_zero
      one_ne_zero (by norm_num)⟩
  all_goals rw [printedZ13ODE_iff, hdd]; intro h; nlinarith [hχ_pos]

/-! ### 4. Section 3.1 Case I `(z21)` Counterexample -/

/-- Discrepancy 4 (`main.tex` lines 240–264): `Ai(α r + ϵ²) ≠ 0` for `α, r ≥ 0, ϵ² > 0`, and `(z21)`
fails `caseOneEpsSq = 2.33810` and the true sextic quantization equation. -/
theorem printed_z21_caseOne_counterexample :
    (∀ {α epsSq r : ℝ}, 0 ≤ α → 0 ≤ r → 0 < epsSq → Real.airyAi (α * r + epsSq) ≠ 0) ∧
      (let epsSq : ℝ := 23381 / 10000; let E₁ : ℝ := 2 / Real.sqrt (1 + 9.3524 / 4)
      |(2 : ℝ)| < 9 / 4 ∧ 0 < rnLambda (9 / 4) 2 1 ∧ 0 < E₁ ∧ 0 < caseOneAlpha 1 1 E₁ 2 ∧
        (∀ r : ℝ, 0 ≤ r → Real.airyAi (caseOneAlpha 1 1 E₁ 2 * r + epsSq) ≠ 0) ∧
        caseOneEpsSq 1 2 1 E₁ (caseOneAlpha 1 1 E₁ 2) ≠ epsSq ∧
        (1 ^ 2 * 2 ^ 2 - 1 ^ 2 * E₁ ^ 2) ^ 3 ≠
          4 * epsSq ^ 3 * 1 ^ 2 * 1 ^ 2 * 2 ^ 6 * E₁ ^ 2) := by
  refine ⟨fun hα hr hϵ ↦ (caseOne_airyAi_pos_of_pos_epsSq hα hr hϵ).ne', ?_⟩
  intro epsSq E₁
  have hα : 0 < caseOneAlpha 1 1 E₁ 2 := caseOneAlpha_pos (by positivity) two_pos
  have hne : caseOneEpsSq 1 2 1 E₁ (caseOneAlpha 1 1 E₁ 2) ≠ epsSq :=
    (show (epsSq : ℝ) = 2.33810 by dsimp [epsSq]; norm_num) ▸ caseOne_printed_z21_counterexample
  exact ⟨by norm_num, by rw [rnLambda_apply]; norm_num, div_pos (by norm_num) (Real.sqrt_pos.mpr
    (by norm_num)), hα, fun r hr ↦ (caseOne_airyAi_pos_of_pos_epsSq hα.le hr (by norm_num)).ne',
    hne, mt (caseOne_energy_polynomial_iff two_pos (by positivity)).mpr hne⟩

/-! ### 5. Section 3.1 Case II `(z21)–(z22)` Counterexample -/

/-- Closed form of the degree-1 Kummer polynomial `Real.kummerM (-1) 3 s = 1 - s / 3`. -/
theorem kummerM_neg_one_three (s : ℝ) : Real.kummerM (-1) 3 s = 1 - s / 3 := by
  have h := Real.complex_kummerM_ofReal (-1) 3 s
  norm_num [Complex.kummerM_neg_one_left] at h; simpa using congrArg Complex.re h.symm

/-- Printed Case II line-300 ODE (`main.tex` line 300), missing `r` and with flipped sign. -/
def PrintedCaseTwoLine300ODE (b₁ b₂ k Q : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  deriv (deriv φ₁) r + (3 - r) * deriv φ₁ r + (b₁ * b₂ / 2 + k / Q) * φ₁ r = 0
/-- Formula-level unfolding of `PrintedCaseTwoLine300ODE`. -/
theorem printedCaseTwoLine300ODE_def (b₁ b₂ k Q : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) :
    PrintedCaseTwoLine300ODE b₁ b₂ k Q φ₁ r = (deriv (deriv φ₁) r + (3 - r) * deriv φ₁ r +
      (b₁ * b₂ / 2 + k / Q) * φ₁ r = 0) := by rfl
/-- Pointwise equivalence for `PrintedCaseTwoLine300ODE`. -/
@[simp, grind =] theorem printedCaseTwoLine300ODE_iff (b₁ b₂ k Q : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) :
    PrintedCaseTwoLine300ODE b₁ b₂ k Q φ₁ r ↔ deriv (deriv φ₁) r + (3 - r) * deriv φ₁ r +
      (b₁ * b₂ / 2 + k / Q) * φ₁ r = 0 := by rfl

/-- Discrepancy 5 (`main.tex` lines 295–305): `M(-1, 3, r)` fails `(z15)`, `RadialPhi1ODE`, and the
line-300 ODE for `C₁ = 4, 2`, negative branch `C₁ = -Q m / e` degenerates (`U = 0`), while
repaired `M(1, 3, r)` solves `(z15)` and `RadialPhi1ODE`. -/
theorem printed_z21_z22_caseTwo_counterexample :
    let φ_neg : ℝ → ℝ := fun s ↦ s ^ 2 * Real.exp (-s / 2) * Real.kummerM (-1) 3 s
    let φ_pos : ℝ → ℝ := fun s ↦ s ^ 2 * Real.exp (-s / 2) * Real.kummerM 1 3 s
    |(2 : ℝ)| < 9 / 4 ∧ 0 < rnLambda (9 / 4) 2 1 ∧
      ¬ NonExtremalPhi1ODE 1 1 1 1 2 (caseTwoPhi 4 1 1) φ_neg 1 ∧
      ¬ RadialPhi1ODE (nonExtremalNearOriginLambda 2)
          (diracU 1 1 1 (caseTwoPhi 4 1 1) (nonExtremalNearOriginLambda 2)) 1 1 φ_neg 1 ∧
      ¬ NonExtremalPhi1ODE 1 1 1 1 2 (caseTwoPhi 2 1 1) φ_neg 1 ∧
      ¬ PrintedCaseTwoLine300ODE 1 (-3) 1 2 (Real.kummerM (-1) 3) 1 ∧
      diracU 1 1 1 (caseTwoPhi (-(2 * 1 / 1)) 1 1) (nonExtremalNearOriginLambda 2) 1 = 0 ∧
      NonExtremalPhi1ODE 1 1 1 1 2 (caseTwoPhi 2 1 1) φ_pos 1 ∧
      RadialPhi1ODE (nonExtremalNearOriginLambda 2)
        (diracU 1 1 1 (caseTwoPhi 2 1 1) (nonExtremalNearOriginLambda 2)) 1 1 φ_pos 1 := by
  intro φ_neg φ_pos
  have hφ_neg_eq : φ_neg = fun s ↦ caseTwoY 1 (-3) (fun _ ↦ 0) s * Real.exp 0 * (1 - s / 3) :=
    funext fun s ↦ by dsimp only [φ_neg]; rw [caseTwoY_apply, kummerM_neg_one_three,
      show (1 - (-3 : ℝ)) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; simp only [Real.exp_zero,
      mul_one, add_zero]; ring_nf
  obtain ⟨_, hw_c2, _, hw1, hw2⟩ := (show (fun s : ℝ ↦ 1 - s / 3) = fun s ↦ 2 / 3 +
    (-1 / 3) * (s - 1) + 0 * (s - 1) ^ 2 by ext s; ring) ▸ quad_derivs (2 / 3) (-1 / 3) 0 1
  have hU4 : diracU 1 1 1 (caseTwoPhi 4 1 1) (nonExtremalNearOriginLambda 2) 1 ≠ 0 := by
    rw [diracU_apply, sqrt_nonExtremalNearOriginLambda two_pos.le one_pos, caseTwoPhi_apply]
    norm_num
  have hsol1 := caseTwo_kummerM_solves_nonExtremalPhi1ODE (E := 1) (e := 1) (m := 1) (k := 1)
    (Q := 2) (C₁ := 2) (sgn := 1) two_pos one_ne_zero (by norm_num) one_pos (Or.inl rfl)
    (by norm_num) (by norm_num)
  have hsol2 := caseTwo_kummerM_solves_radialPhi1ODE (E := 1) (e := 1) (m := 1) (k := 1) (Q := 2)
    (C₁ := 2) (sgn := 1) two_pos one_ne_zero (by norm_num) one_pos (Or.inl rfl)
    (by norm_num) (by norm_num)
  have hneg := (caseTwo_neg_branch_degenerate (E := 1) (e := 1) (m := 1) (Q := 2) (r := 1)
    two_pos one_ne_zero one_pos).2.2
  rw [show ((3 : ℝ) - 1) / 2 = 1 by norm_num] at hsol1 hsol2
  refine ⟨by norm_num, by rw [rnLambda_apply]; norm_num, caseTwo_printed_z21_counterexample,
    fun hr ↦ caseTwo_printed_z21_counterexample ((nonExtremalPhi1ODE_iff_radialPhi1ODE two_pos
      one_pos hU4 (contDiffAt_caseTwoPhi one_ne_zero).differentiableAt_one).mpr hr),
    ?_, ?_, hneg, hsol1, hsol2⟩
  · rw [hφ_neg_eq, nonExtremalPhi1ODE_caseTwoPhi_iff_transODE (by norm_num) one_ne_zero
      (by norm_num) one_ne_zero (caseTwoY_pos one_pos).ne' (contDiffAt_caseTwoY one_pos
      contDiffAt_const) contDiffAt_const hw_c2, caseTwoTransODE_caseTwoY_iff one_pos
      contDiffAt_const, caseTwoKummerPreODE_def, hw1, hw2]; norm_num
  · rw [printedCaseTwoLine300ODE_iff, show Real.kummerM (-1) 3 = fun s ↦ 1 - s / 3 from
      funext kummerM_neg_one_three, hw1, hw2]; norm_num

/-! ### 6. Section 3.1 Case 3 `(z24)–(z29)` Counterexamples -/

/-- Printed Case 3 gauge ODE `(z25)` (`main.tex` lines 318–320) without `1 / Q²`. -/
def PrintedCaseThreeGaugeODE (Q a C₁ m k : ℝ) (U μ χ₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  r * deriv (deriv χ₁) r + (-1 + 2 * a + 2 * C₁ * r * μ r - r * deriv U r / U r) * deriv χ₁ r +
    (k / Q + a * (a - 2) / r - k ^ 2 * r / Q ^ 2 + r ^ 3 * (U r ^ 2 - 2 * m * U r) +
    C₁ * μ r * (2 * a - 1) + C₁ ^ 2 * r * μ r ^ 2 - a * deriv U r / U r + k * r * deriv U r /
    (Q * U r) - C₁ * r * μ r * deriv U r / U r + C₁ * r * deriv μ r) * χ₁ r = 0
/-- Formula-level unfolding of `PrintedCaseThreeGaugeODE`. -/
theorem printedCaseThreeGaugeODE_def (Q a C₁ m k : ℝ) (U μ χ₁ : ℝ → ℝ) (r : ℝ) :
    PrintedCaseThreeGaugeODE Q a C₁ m k U μ χ₁ r = (r * deriv (deriv χ₁) r + (-1 + 2 * a +
      2 * C₁ * r * μ r - r * deriv U r / U r) * deriv χ₁ r + (k / Q + a * (a - 2) / r -
      k ^ 2 * r / Q ^ 2 + r ^ 3 * (U r ^ 2 - 2 * m * U r) + C₁ * μ r * (2 * a - 1) +
      C₁ ^ 2 * r * μ r ^ 2 - a * deriv U r / U r + k * r * deriv U r / (Q * U r) -
      C₁ * r * μ r * deriv U r / U r + C₁ * r * deriv μ r) * χ₁ r = 0) := by rfl
/-- Pointwise equivalence for `PrintedCaseThreeGaugeODE`. -/
@[simp, grind =] theorem printedCaseThreeGaugeODE_iff (Q a C₁ m k : ℝ) (U μ χ₁ : ℝ → ℝ) (r : ℝ) :
    PrintedCaseThreeGaugeODE Q a C₁ m k U μ χ₁ r ↔ r * deriv (deriv χ₁) r + (-1 + 2 * a +
      2 * C₁ * r * μ r - r * deriv U r / U r) * deriv χ₁ r + (k / Q + a * (a - 2) / r -
      k ^ 2 * r / Q ^ 2 + r ^ 3 * (U r ^ 2 - 2 * m * U r) + C₁ * μ r * (2 * a - 1) +
      C₁ ^ 2 * r * μ r ^ 2 - a * deriv U r / U r + k * r * deriv U r / (Q * U r) -
      C₁ * r * μ r * deriv U r / U r + C₁ * r * deriv μ r) * χ₁ r = 0 := by rfl

/-- Discrepancy 6 (`main.tex` lines 313–345): (a) `r^(-1/2) χ₁` solves `RadialPhi1ODE` while `(z24)`
and `(z25)` fail; (b) `(z28)` differs from `(z29)` and `(z29)` has no real energy `E`. -/
theorem printed_caseThree_whittaker_counterexamples :
    let χ₁ : ℝ → ℝ := fun s ↦ 1 + (s - 1) + (3 / 4 : ℝ) * (s - 1) ^ 2
    let U : ℝ → ℝ := fun s ↦ 2 / s ^ 2; let μ : ℝ → ℝ := fun s ↦ -1 / (2 * s)
    |(2 : ℝ)| < 9 / 4 ∧ 0 < rnLambda (9 / 4) 2 1 ∧ CaseThreeChiODE 2 2 2 1 χ₁ 1 ∧
      RadialPhi1ODE (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2) U 2 1 (fun s ↦ s ^ (-1 / 2 : ℝ) * χ₁ s) 1 ∧
      ¬ RadialPhi1ODE (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2) U 2 1 (fun s ↦ s ^ (-(2 : ℝ) / 2) * χ₁ s) 1 ∧
      ¬ PrintedCaseThreeGaugeODE 2 0 2 2 1 U μ χ₁ 1 ∧
      ¬ PrintedCaseThreeGaugeODE 2 0 1 2 1 U μ χ₁ 1 ∧
      (1 : ℂ) ^ 2 * (1 - 1 ^ 2) / (2 * 1 * 1 ^ 2) ≠ 1 ^ 2 * (1 - 4 * 1 ^ 2) / (8 * 1 * 1 ^ 2) ∧
      (∀ E : ℝ, (-1 : ℝ) ^ 2 / (4 * (1 ^ 2 + 2 * E ^ 2 * 1)) ≠ 1 ^ 2) ∧
      ¬ ∃ E : ℝ, E ^ 2 = (1 : ℝ) ^ 2 * (1 - 4 * 1 ^ 2) / (8 * 1 * 1 ^ 2) := by
  intro χ₁ U μ
  obtain ⟨hχ_cinf, hχ_c2, hχ0, hχ1, hχ2⟩ := (show χ₁ = fun s ↦ 1 + 1 * (s - 1) +
    (3 / 4 : ℝ) * (s - 1) ^ 2 by ext s; dsimp [χ₁]; ring) ▸ quad_derivs 1 1 (3 / 4) 1
  have hchi : CaseThreeChiODE 2 2 2 1 χ₁ 1 := by rw [caseThreeChiODE_iff, hχ2, hχ0]; norm_num
  have hUd1 : deriv U 1 = -4 := by dsimp [U]; rw [deriv_div_sq_at_one]; norm_num
  have hμd1 : deriv μ 1 = 1 / 2 := (((hasDerivAt_const (1 : ℝ) (-1 : ℝ)).div
    ((hasDerivAt_id' 1).const_mul 2) (by norm_num)).congr_deriv (by norm_num)).deriv
  have hξ : ¬ RadialPhi1ODE (fun s ↦ (2 : ℝ) ^ 2 / s ^ 2) U 2 1
      (fun s ↦ s ^ (-(2 : ℝ) / 2) * χ₁ s) 1 := by
    let g : ℝ → ℝ := fun s ↦ 3 / 4 * s - 1 / 2 + 3 / 4 * s⁻¹
    have heq : (fun s : ℝ ↦ s ^ (-(2 : ℝ) / 2) * χ₁ s) =ᶠ[𝓝 (1 : ℝ)] g :=
      eventually_of_mem (isOpen_Ioi.mem_nhds one_pos) fun s (hs : 0 < s) ↦ by
        dsimp only [χ₁, g]; rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hs.ne']; ring
    have hd1 : ∀ᶠ s in 𝓝 (1 : ℝ), HasDerivAt g (3 / 4 - 3 / 4 * (s ^ 2)⁻¹) s :=
      eventually_of_mem (isOpen_Ioi.mem_nhds one_pos) fun s (hs : 0 < s) ↦
        ((((hasDerivAt_id' s).const_mul (3 / 4 : ℝ)).sub_const _).add
          ((hasDerivAt_inv hs.ne').const_mul _)).congr_deriv (by ring)
    have hd2 : deriv (deriv g) 1 = 3 / 2 := by
      rw [Filter.EventuallyEq.deriv_eq (hd1.mono fun _ h ↦ h.deriv)]
      exact (((((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num)).const_mul _).const_sub
        _).congr_deriv (by norm_num)).deriv
    rw [radialPhi1ODE_def, heq.deriv.deriv_eq, heq.deriv.eq_of_nhds, heq.eq_of_nhds,
      hd1.self_of_nhds.deriv, hd2, deriv_div_sq_at_one ((2 : ℝ) ^ 2), hUd1,
      show Real.sqrt ((2 : ℝ) ^ 2 / 1 ^ 2) = 2 by simp]; dsimp only [U, g]; norm_num
  refine ⟨by norm_num, by rw [rnLambda_apply]; norm_num, hchi,
    (radialPhi1ODE_iff_caseThreeChiODE two_pos one_pos (by norm_num) (Eventually.of_forall fun _ ↦
      hχ_cinf.differentiable (by norm_num) _) hχ_c2.differentiableAt_deriv_two).mpr hchi, hξ, ?_,
    ?_, caseThree_z28_ne_z29 one_ne_zero one_ne_zero one_ne_zero,
    fun E ↦ caseThree_no_real_energy_of_pos le_rfl one_pos one_ne_zero,
    fun ⟨E, hE⟩ ↦ by nlinarith [sq_nonneg E]⟩
  all_goals rw [printedCaseThreeGaugeODE_iff, hUd1, hμd1, hχ0, hχ1, hχ2]; dsimp [U, μ]; norm_num

/-! ### 7. Section 3.2 Case 1 `(z33)–(z34)` Counterexamples -/

/-- Printed extremal Case 1 ODE `(z33)` (`main.tex` line 364). -/
def PrintedZ33ODE (M m k C₁ : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  -deriv (deriv φ₁) r + (-2 * C₁ * m + (C₁ ^ 2 - k ^ 2 - 2 * C₁ * m * M) / (r - M)) * φ₁ r = 0
/-- Formula-level unfolding of `PrintedZ33ODE`. -/
theorem printedZ33ODE_def (M m k C₁ : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) : PrintedZ33ODE M m k C₁ φ₁ r =
    (-deriv (deriv φ₁) r + (-2 * C₁ * m + (C₁ ^ 2 - k ^ 2 - 2 * C₁ * m * M) / (r - M)) *
      φ₁ r = 0) := by rfl
/-- Pointwise equivalence for `PrintedZ33ODE`. -/
@[simp, grind =] theorem printedZ33ODE_iff (M m k C₁ : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) :
    PrintedZ33ODE M m k C₁ φ₁ r ↔ -deriv (deriv φ₁) r + (-2 * C₁ * m +
      (C₁ ^ 2 - k ^ 2 - 2 * C₁ * m * M) / (r - M)) * φ₁ r = 0 := by rfl

/-- Discrepancy 7 (`main.tex` lines 363–383): (a) quadratic `φ₁` solves `ExtremalCaseOneODE` and
`RadialPhi1ODE` while failing `(z33)`; (b) `(z34)` is nonzero and fails `RadialPhi1ODE`,
`ExtremalCaseOneODE`, and `(z33)`. -/
theorem printed_extremal_caseOne_counterexamples :
    (let φ₁ : ℝ → ℝ := fun s ↦ 1 + (s - 2) + (3 / 2 : ℝ) * (s - 2) ^ 2
    |(1 : ℝ)| = 1 ∧ 0 < rnLambda 1 1 2 ∧ ExtremalCaseOneODE 1 1 1 1 φ₁ 2 ∧
      RadialPhi1ODE (extremalLambda 1) (fun s ↦ 1 / s) 1 1 φ₁ 2 ∧
      ¬ PrintedZ33ODE 1 1 1 1 φ₁ 2) ∧
    (let M : ℝ := 49 / 4; let m : ℝ := 1 / 16; let k : ℝ := 1; let C₁ : ℝ := 2
    let r : ℝ := 53 / 4; let ν := -2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)
    let φ_z34 : ℝ → ℝ := fun s ↦ 1 * Real.besselJ ν
      (2 * Real.sqrt (2 * C₁ * m) * (M ^ 2 - 2 * M * s + s ^ 2) ^ (1 / 4 : ℝ)) *
      Real.Gamma (1 + ν)
    M < r ∧ 0 < rnLambda M M r ∧ φ_z34 r ≠ 0 ∧
      ¬ RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k φ_z34 r ∧
      ¬ ExtremalCaseOneODE M m k C₁ φ_z34 r ∧ ¬ PrintedZ33ODE M m k C₁ φ_z34 r) := by
  refine ⟨?_, ?_⟩
  · intro φ₁
    obtain ⟨_, _, h0, h1, h2⟩ := (show φ₁ = fun s ↦ 1 + 1 * (s - 2) + (3 / 2 : ℝ) *
      (s - 2) ^ 2 by ext s; dsimp [φ₁]; ring) ▸ quad_derivs 1 1 (3 / 2) 2
    have he1 : ExtremalCaseOneODE 1 1 1 1 φ₁ 2 := by
      rw [extremalCaseOneODE_def, h0, h1, h2]; norm_num
    exact ⟨abs_one, by rw [rnLambda_apply]; norm_num, he1,
      (extremalCaseOneODE_iff_radialPhi1ODE_inv (by norm_num) (by norm_num) one_ne_zero).mp he1,
      by rw [printedZ33ODE_iff, h0, h2]; norm_num⟩
  · intro M m k C₁ r ν φ_z34
    have hν : ν = -1 / 2 := by
      dsimp only [ν, M, m, k, C₁]
      rw [show -(2 : ℝ) ^ 2 + 1 ^ 2 + 2 * 2 * (1 / 16) * (49 / 4) = (1 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    have hA : 2 * Real.sqrt (2 * C₁ * m) = 1 := by
      dsimp only [C₁, m]; rw [show (2 : ℝ) * 2 * (1 / 16) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    have ⟨hrM, hrs⟩ : M < r ∧ r - M = 1 := by dsimp [r, M]; norm_num
    let C : ℝ := Real.Gamma (1 / 2) * Real.sqrt (2 / Real.pi)
    let g : ℝ → ℝ := fun s ↦ (s - M) ^ (-1 / 4 : ℝ) * Real.cos (Real.sqrt (s - M))
    have h_ev : φ_z34 =ᶠ[𝓝 r] fun s ↦ C * g s :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hrM) fun s (hs : M < s) ↦ by
        have hsp := sub_pos.mpr hs
        have hrr : (Real.sqrt (Real.sqrt (s - M)))⁻¹ = (s - M) ^ (-1 / 4 : ℝ) := by
          simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hsp.le, ← Real.rpow_neg hsp.le]; norm_num
        dsimp only [φ_z34, C, g]; rw [hν, hA, show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num, one_mul,
          one_mul, show M ^ 2 - 2 * M * s + s ^ 2 = (s - M) ^ 2 by ring, ← Real.rpow_two (s - M),
          ← Real.rpow_mul hsp.le, show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow, Real.besselJ_neg_one_half (Real.sqrt_pos.mpr hsp),
          show 2 / (Real.pi * Real.sqrt (s - M)) = (2 / Real.pi) * (Real.sqrt (s - M))⁻¹ by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_inv, hrr]; ring
    have h_u (s : ℝ) (hs : M < s) :
        HasDerivAt (fun t ↦ Real.sqrt (t - M)) (1 / (2 * Real.sqrt (s - M))) s :=
      (((hasDerivAt_id' s).sub_const M).sqrt (sub_pos.mpr hs).ne').congr_deriv (by ring)
    have hg1 (s : ℝ) (hs : M < s) : HasDerivAt g ((-1 / 4 : ℝ) * (s - M) ^ (-5 / 4 : ℝ) *
        Real.cos (Real.sqrt (s - M)) - (s - M) ^ (-3 / 4 : ℝ) *
        Real.sin (Real.sqrt (s - M)) / 2) s := by
      refine ((((hasDerivAt_id' s).sub_const M).rpow_const (p := (-1 / 4 : ℝ))
        (Or.inl (sub_pos.mpr hs).ne')).mul (h_u s hs).cos).congr_deriv ?_
      have hsub : (s - M) ^ (-1 / 4 : ℝ) / Real.sqrt (s - M) = (s - M) ^ (-3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (sub_pos.mpr hs)]; norm_num
      rw [show (-1 / 4 : ℝ) - 1 = -5 / 4 by norm_num]
      linear_combination -Real.sin (Real.sqrt (s - M)) / 2 * hsub
    have hg2 : HasDerivAt (deriv g) (1 / 16 * Real.cos 1 + 1 / 2 * Real.sin 1) r :=
      (((((((hasDerivAt_id' r).sub_const M).rpow_const (p := (-5 / 4 : ℝ))
        (Or.inl (sub_pos.mpr hrM).ne')).const_mul (-1 / 4 : ℝ)).mul (h_u r hrM).cos).sub
        (((((hasDerivAt_id' r).sub_const M).rpow_const (p := (-3 / 4 : ℝ))
        (Or.inl (sub_pos.mpr hrM).ne')).mul (h_u r hrM).sin).div_const 2)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioi.mem_nhds hrM) fun _ hs ↦ (hg1 _ hs).deriv)).congr_deriv
        (by simp only [hrs, Real.sqrt_one, Real.one_rpow]; ring)
    have hπ := Real.pi_gt_three
    have hcos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith)
    have hC : 0 < C :=
      mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.sqrt_pos.mpr (by positivity))
    have hφ_val : φ_z34 r = C * Real.cos 1 := by rw [h_ev.self_of_nhds]; simp [g, hrs]
    have hφ_ne : φ_z34 r ≠ 0 := hφ_val ▸ (mul_pos hC hcos).ne'
    have hnot_rad : ¬ RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k φ_z34 r := by
      have hfn : φ_z34 = fun s ↦ 1 * Real.besselJ
          (-2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M))
          (2 * Real.sqrt (2 * C₁ * m) * (M ^ 2 - 2 * M * s + s ^ 2) ^ (1 / 4 : ℝ)) *
          Real.Gamma (1 - 2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)) :=
        funext fun s ↦ by dsimp only [φ_z34, ν]; congr 2; ring
      exact hfn ▸ extremalCaseOne_besselJ_fails_exterior (by dsimp [r]; norm_num) hrM
        (by dsimp [C₁, m]; norm_num) (by dsimp [M, m, k, C₁]; norm_num) (congrFun hfn r ▸ hφ_ne)
    refine ⟨hrM, by dsimp [M, r]; rw [rnLambda_apply]; norm_num, hφ_ne, hnot_rad,
      fun hc ↦ hnot_rad ((extremalCaseOneODE_iff_radialPhi1ODE_inv (by dsimp [r]; norm_num)
        hrM.ne' (by dsimp [C₁]; norm_num)).mp hc), ?_⟩
    have hev1 : deriv φ_z34 =ᶠ[𝓝 r] fun s ↦ C * deriv g s :=
      h_ev.eventuallyEq_nhds.mono fun s hs ↦ by rw [hs.deriv_eq, deriv_const_mul_field]
    rw [printedZ33ODE_iff, hφ_val, hev1.deriv_eq, deriv_const_mul_field, hg2.deriv,
      show -2 * C₁ * m + (C₁ ^ 2 - k ^ 2 - 2 * C₁ * m * M) / (r - M) = -5 / 16 by
        dsimp [M, m, k, C₁, r]; norm_num]; intro hbad; nlinarith [hC, hcos, hsin]

/-! ### 8. Section 3.2 Case 2 `(z40)/(z43)` and `(z44)` Counterexamples -/

/-- Printed `V`-independent numerator in `(z40)`/`(z43)` (`main.tex` lines 409–432). -/
def PrintedHeunNumerator (k ϵ δ γ a z : ℝ) : ℝ :=
  4 * a ^ 2 * k * (1 - k) + a ^ 2 * γ * (γ - 2) + z ^ 4 * (γ - 3 + δ + ϵ) * (1 + γ + δ + ϵ) +
    z * (-8 * a * k - 4 * a ^ 2 * k + 8 * a * k ^ 2 - 2 * a ^ 2 * (-2 + γ * (-2 + γ + δ)) -
    2 * a * γ * (-2 + γ + ϵ)) + ϵ * (2 * γ + δ) + z ^ 3 * (4 - 4 * k - 2 * (γ + ϵ) *
    (-2 + γ + δ + ϵ) - 2 * a * (-3 + γ ^ 2 + δ * (-2 + δ + ϵ) + γ * (-2 + 2 * δ + ϵ)))
/-- Formula-level unfolding of `PrintedHeunNumerator`. -/
theorem printedHeunNumerator_def (k ϵ δ γ a z : ℝ) : PrintedHeunNumerator k ϵ δ γ a z =
    4 * a ^ 2 * k * (1 - k) + a ^ 2 * γ * (γ - 2) + z ^ 4 * (γ - 3 + δ + ϵ) * (1 + γ + δ + ϵ) +
      z * (-8 * a * k - 4 * a ^ 2 * k + 8 * a * k ^ 2 - 2 * a ^ 2 * (-2 + γ * (-2 + γ + δ)) -
      2 * a * γ * (-2 + γ + ϵ)) + ϵ * (2 * γ + δ) + z ^ 3 * (4 - 4 * k - 2 * (γ + ϵ) *
      (-2 + γ + δ + ϵ) - 2 * a * (-3 + γ ^ 2 + δ * (-2 + δ + ϵ) + γ * (-2 + 2 * δ + ϵ))) := by
  rfl
/-- Pointwise evaluation of `PrintedHeunNumerator`. -/
@[simp, grind =] theorem printedHeunNumerator_apply (k ϵ δ γ a z : ℝ) :
    PrintedHeunNumerator k ϵ δ γ a z = 4 * a ^ 2 * k * (1 - k) + a ^ 2 * γ * (γ - 2) +
      z ^ 4 * (γ - 3 + δ + ϵ) * (1 + γ + δ + ϵ) + z * (-8 * a * k - 4 * a ^ 2 * k +
      8 * a * k ^ 2 - 2 * a ^ 2 * (-2 + γ * (-2 + γ + δ)) - 2 * a * γ * (-2 + γ + ϵ)) +
      ϵ * (2 * γ + δ) + z ^ 3 * (4 - 4 * k - 2 * (γ + ϵ) * (-2 + γ + δ + ϵ) -
      2 * a * (-3 + γ ^ 2 + δ * (-2 + δ + ϵ) + γ * (-2 + 2 * δ + ϵ))) := by rfl

/-- Printed Heun equation `(z44)` (`main.tex` line 445), with `- 2 (1 - k) / z`, misplaced
parenthesis `(3 + 4 k (k - 2) z)`, and `z - 1 + k` denominator. -/
def PrintedZ44ODE (k a : ℝ) (Y : ℝ → ℝ) (z : ℝ) : Prop :=
  deriv (deriv Y) z + ((1 - 2 * k) / (z - 1) - 2 * (1 - k) / z + 2 / (z - a)) * deriv Y z +
    (((3 + 4 * k * (k - 2) * z) - 2 + 2 * k + 4 * k * a - 4 * k ^ 2 * a) /
      (z * (z - 1) * (z - 1 + k))) * Y z = 0
/-- Formula-level unfolding of `PrintedZ44ODE`. -/
theorem printedZ44ODE_def (k a : ℝ) (Y : ℝ → ℝ) (z : ℝ) : PrintedZ44ODE k a Y z =
    (deriv (deriv Y) z + ((1 - 2 * k) / (z - 1) - 2 * (1 - k) / z + 2 / (z - a)) * deriv Y z +
      (((3 + 4 * k * (k - 2) * z) - 2 + 2 * k + 4 * k * a - 4 * k ^ 2 * a) /
        (z * (z - 1) * (z - 1 + k))) * Y z = 0) := by rfl
/-- Pointwise equivalence for `PrintedZ44ODE`. -/
@[simp, grind =] theorem printedZ44ODE_iff (k a : ℝ) (Y : ℝ → ℝ) (z : ℝ) :
    PrintedZ44ODE k a Y z ↔ deriv (deriv Y) z + ((1 - 2 * k) / (z - 1) - 2 * (1 - k) / z +
      2 / (z - a)) * deriv Y z + (((3 + 4 * k * (k - 2) * z) - 2 + 2 * k + 4 * k * a -
      4 * k ^ 2 * a) / (z * (z - 1) * (z - 1 + k))) * Y z = 0 := by rfl

private lemma printedZ44ODE_k1_fails {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hz_ne : 2 * z ^ 2 - 4 * z + 1 ≠ 0) :
    let Y₁ : ℝ → ℝ := fun s ↦ (s - 0)⁻¹ * (1 * (s - 2) * s + 1 * (s - 1) ^ 2)
    ¬ PrintedZ44ODE 1 0 Y₁ z := by
  intro Y₁
  let g : ℝ → ℝ := fun s ↦ 2 * s - 4 + s⁻¹
  have heq : Y₁ =ᶠ[𝓝 z] g := (eventually_ne_nhds hz0).mono fun s hs ↦ by
    dsimp only [Y₁, g]; field_simp [hs]; ring
  have hd1 : ∀ s ≠ 0, HasDerivAt g (2 - s⁻¹ ^ 2) s := fun s hs ↦
    ((((hasDerivAt_id' s).const_mul 2).sub_const 4).add (hasDerivAt_inv hs)).congr_deriv
      (by rw [inv_pow]; ring)
  have hd2 : HasDerivAt (deriv g) (2 / z ^ 3) z :=
    (((hasDerivAt_const z (2 : ℝ)).fun_sub
      ((hasDerivAt_pow 2 z).fun_inv (pow_ne_zero 2 hz0))).congr_deriv
      (by field_simp [hz0]; ring)).congr_of_eventuallyEq
      ((eventually_ne_nhds hz0).mono fun s hs ↦ (hd1 s hs).deriv.trans (by rw [inv_pow]))
  rw [printedZ44ODE_iff, heq.deriv.deriv_eq, heq.deriv.eq_of_nhds, heq.eq_of_nhds,
    hd2.deriv, (hd1 z hz0).deriv]
  dsimp only [g]
  have hid : (2 / z ^ 3 + ((1 - 2 * 1) / (z - 1) - 2 * (1 - 1) / z + 2 / (z - 0)) *
      (2 - z⁻¹ ^ 2) + ((3 + 4 * 1 * (1 - 2) * z - 2 + 2 * 1 + 4 * 1 * 0 - 4 * 1 ^ 2 * 0) /
      (z * (z - 1) * (z - 1 + 1))) * (2 * z - 4 + z⁻¹)) =
      -(3 * (2 * z ^ 2 - 4 * z + 1)) / z ^ 3 := by
    field_simp [hz0, sub_ne_zero.mpr hz1]; ring
  rw [hid]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hz_ne)) (pow_ne_zero 3 hz0)

private lemma printedZ44ODE_k0_fails {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ¬ PrintedZ44ODE 0 1 (fun s ↦ (s - 1)⁻¹ * (1 + 0)) z := by
  have hz1_0 := sub_ne_zero.mpr hz1
  have hd1 : ∀ s ≠ 1, HasDerivAt (fun t : ℝ ↦ (t - 1)⁻¹ * (1 + 0)) (-1 / (s - 1) ^ 2) s :=
    fun s hs ↦ ((((hasDerivAt_id' s).sub_const 1).inv (sub_ne_zero.mpr hs)).mul_const
      (1 + 0)).congr_deriv (by ring)
  have hd2 : HasDerivAt (deriv (fun t : ℝ ↦ (t - 1)⁻¹ * (1 + 0))) (2 / (z - 1) ^ 3) z :=
    (((hasDerivAt_const z (-1 : ℝ)).fun_div (((hasDerivAt_id' z).sub_const 1).fun_pow 2)
      (pow_ne_zero 2 hz1_0)).congr_deriv (by field_simp [hz1_0]; ring)).congr_of_eventuallyEq
      ((eventually_ne_nhds hz1).mono fun s hs ↦ (hd1 s hs).deriv)
  rw [printedZ44ODE_iff, hd2.deriv, (hd1 z hz1).deriv]
  have hid : 2 / (z - 1) ^ 3 + ((1 - 2 * 0) / (z - 1) - 2 * (1 - 0) / z + 2 / (z - 1)) *
      (-1 / (z - 1) ^ 2) + ((3 + 4 * 0 * (0 - 2) * z - 2 + 2 * 0 + 4 * 0 * 1 -
      4 * 0 ^ 2 * 1) / (z * (z - 1) * (z - 1 + 0))) * ((z - 1)⁻¹ * (1 + 0)) =
      1 / (z * (z - 1) ^ 2) := by
    field_simp [hz0, hz1_0]; ring
  rw [hid]
  exact one_div_ne_zero (mul_ne_zero hz0 (pow_ne_zero 2 hz1_0))

/-- Discrepancy 8 (`main.tex` lines 401–460): `PrintedHeunNumerator` gives `42 ≠ 8` and fails
`(z43)` at `z = 2, 1/2`; `(z46)–(pz)` solves repaired `ExtremalCaseTwoHeunZ44ODE` (and lifts
to `RadialPhi1ODE`) for both `k = 1` and `k = 0`, while failing printed `PrintedZ44ODE`. -/
theorem printed_extremal_caseTwo_counterexamples :
    let Y₁ : ℝ → ℝ := fun s ↦ (s - 0)⁻¹ * (1 * (s - 2) * s + 1 * (s - 1) ^ 2)
    let Y₀ : ℝ → ℝ := fun s ↦ (s - 1)⁻¹ * (1 + 0)
    |(1 : ℝ)| = 1 ∧ 0 < rnLambda 1 1 2 ∧
      PrintedHeunNumerator 0 2 1 0 1 2 = 42 ∧ heunPotentialNumerator 0 2 1 0 1 2 = 8 ∧
      PrintedHeunNumerator 0 2 1 0 1 2 ≠ heunPotentialNumerator 0 2 1 0 1 2 ∧
      PrintedHeunNumerator 0 2 1 2 1 2 / (4 * (1 - 2) ^ 2 * (2 - 1) ^ 2 * 2 ^ 2) -
        (3 * 1 * 2 - 2) / (2 * (2 - 1) * (2 - 1)) ≠ 0 ∧
      PrintedHeunNumerator 0 2 1 2 1 (1 / 2) / (4 * (1 - 1 / 2) ^ 2 * (1 / 2 - 1) ^ 2 *
        (1 / 2) ^ 2) - (3 * 1 * (1 / 2) - 2) / (1 / 2 * (1 / 2 - 1) * (1 / 2 - 1)) ≠ 0 ∧
      ExtremalCaseTwoHeunZ44ODE 1 0 Y₁ 2 ∧ ExtremalCaseTwoHeunZ44ODE 1 0 Y₁ (1 / 2) ∧
      RadialPhi1ODE (extremalLambda 1)
        (diracU 1 1 1 (fun s ↦ extremalCaseTwoPhi 1 1 1 (1 / s)) (extremalLambda 1)) 1 1
        (fun r ↦ (1 - 1 / r)⁻¹ * (1 / r)⁻¹ *
          (1 * (1 / r - 2) * (1 / r) + 1 * (1 / r - 1) ^ 2)) (1 / (1 / 2)) ∧
      ¬ PrintedZ44ODE 1 0 Y₁ 2 ∧ ¬ PrintedZ44ODE 1 0 Y₁ (1 / 2) ∧
      ExtremalCaseTwoHeunZ44ODE 0 1 Y₀ 2 ∧ ExtremalCaseTwoHeunZ44ODE 0 1 Y₀ (1 / 2) ∧
      RadialPhi1ODE (extremalLambda 1)
        (diracU 1 1 1 (fun s ↦ extremalCaseTwoPhi 1 1 1 (1 / s)) (extremalLambda 1)) 1 0
        (fun _ ↦ -(1 + 0)) (1 / (1 / 2)) ∧
      ¬ PrintedZ44ODE 0 1 Y₀ 2 ∧ ¬ PrintedZ44ODE 0 1 Y₀ (1 / 2) := by
  intro Y₁ Y₀
  have hk1 := extremalCaseTwo_heun_k_one_solves_radialPhi1ODE (M := 1) (m := 1) (E := 1) (e := 1)
    (a₁ := 1) (a₂ := 1) (z := 1 / 2) one_pos one_ne_zero one_ne_zero ⟨by norm_num, by norm_num⟩
  have hk0 := extremalCaseTwo_heun_k_zero_solves_radialPhi1ODE (M := 1) (m := 1) (E := 1) (e := 1)
    (a₁ := 1) (a₂ := 0) (z := 1 / 2) one_pos one_ne_zero one_ne_zero ⟨by norm_num, by norm_num⟩
  exact ⟨abs_one, by rw [rnLambda_apply]; norm_num, by rw [printedHeunNumerator_apply]; norm_num,
    by rw [heunPotentialNumerator_def]; norm_num,
    by rw [printedHeunNumerator_apply, heunPotentialNumerator_def]; norm_num,
    by rw [printedHeunNumerator_apply]; norm_num, by rw [printedHeunNumerator_apply]; norm_num,
    extremalCaseTwo_heun_k_one_sol two_ne_zero (by norm_num),
    extremalCaseTwo_heun_k_one_sol (by norm_num) (by norm_num), hk1.2,
    printedZ44ODE_k1_fails two_ne_zero (by norm_num) (by norm_num),
    printedZ44ODE_k1_fails (by norm_num) (by norm_num) (by norm_num),
    (extremalCaseTwo_heun_k_zero_sol (M := 1) (m := 1) two_ne_zero (by norm_num)).1,
    (extremalCaseTwo_heun_k_zero_sol (M := 1) (m := 1) (by norm_num) (by norm_num)).1,
    hk0.2.2.2, printedZ44ODE_k0_fails two_ne_zero (by norm_num),
    printedZ44ODE_k0_fails (by norm_num) (by norm_num)⟩

/-! ### 9. Section 3.2 Case 3 `(z50)–(ff)` Counterexamples -/

private lemma complex_rpow_exp_lin_deriv2 (p c β : ℂ) (r : ℝ) (hr : 0 < r) :
    let u : ℝ → ℂ := fun s ↦ (s : ℂ) ^ p * Complex.exp (c * (s : ℂ) / 2)
    let Y : ℝ → ℂ := fun s ↦ u s * (1 - β * (s : ℂ))
    deriv Y r = (p / (r : ℂ) + c / 2) * u r * (1 - β * (r : ℂ)) - β * u r ∧
      deriv (deriv Y) r = (-p / (r : ℂ) ^ 2 + (p / (r : ℂ) + c / 2) ^ 2) * u r *
        (1 - β * (r : ℂ)) - 2 * β * (p / (r : ℂ) + c / 2) * u r := by
  intro u Y
  have hu (s : ℝ) (hs : 0 < s) : HasDerivAt u ((p / (s : ℂ) + c / 2) * u s) s := by
    have hsC := Complex.ofReal_ne_zero.mpr hs.ne'
    refine ((((hasDerivAt_id' (s : ℂ)).cpow_const (Or.inl (by simp [hs]))).comp_ofReal).mul
      ((((hasDerivAt_id' (s : ℂ)).const_mul c).div_const 2).cexp).comp_ofReal).congr_deriv ?_
    dsimp only [u]; rw [Complex.cpow_sub _ _ hsC, Complex.cpow_one]; field_simp [hsC]
  have hv (s : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - β * (t : ℂ)) (-β) s :=
    ((hasDerivAt_const s (1 : ℂ)).sub
      ((hasDerivAt_id' s).ofReal_comp.const_mul β)).congr_deriv (by simp)
  have hY1 (s : ℝ) (hs : 0 < s) :
      HasDerivAt Y ((p / (s : ℂ) + c / 2) * u s * (1 - β * (s : ℂ)) - β * u s) s :=
    ((hu s hs).mul (hv s)).congr_deriv (by ring)
  have hc : HasDerivAt (fun s : ℝ ↦ p / (s : ℂ) + c / 2) (-p / (r : ℂ) ^ 2) r := by
    simpa using ((hasDerivAt_const r p).div (hasDerivAt_id' r).ofReal_comp
      (Complex.ofReal_ne_zero.mpr hr.ne')).add_const (c / 2)
  exact ⟨(hY1 r hr).deriv, (((((hc.mul (hu r hr)).mul (hv r)).sub ((hu r hr).const_mul
    β)).congr_deriv (by dsimp only [Pi.mul_apply]; ring)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ (hY1 _ hs).deriv)).deriv⟩

/-- Discrepancy 9 (`main.tex` lines 464–498): (a) `PrintedZ50ODE` disagrees with true/pole-free
solutions; (b) `(Y)–(s)` fails `PrintedZ50ODE_complex`; (c) `(C2)` fails; (d) `(exp)` oscillates;
(e) `(ff)` gives `U = 2 m ≠ C₂`. -/
theorem printed_extremal_caseThree_counterexamples :
    |(1 : ℝ)| = 1 ∧ 0 < rnLambda 1 1 2 ∧
    (let Y₁ : ℝ → ℝ := fun s ↦ 1 + (15 / 8 : ℝ) * (s - 2) ^ 2
    ExtremalCaseThreeTrueYODE 1 1 0 1 Y₁ 2 ∧
      GaugePhi1ODE (extremalLambda 1) (fun _ ↦ 1) 1 0 (caseThreeExtremalAnsatz 1 Y₁) 2 ∧
      ¬ PrintedZ50ODE 1 1 1 Y₁ 2) ∧
    (let Y_pf : ℝ → ℝ := fun s ↦
      s ^ (-1 : ℝ) * Real.exp ((1 - 1 / 1) * s / 2) * (genLaguerre ℝ (-2) 0).eval (s / 1)
    ExtremalCaseThreeTrueYODE 1 (5 / 8) 0 1 Y_pf 2 ∧
      GaugePhi1ODE (extremalLambda 1) (fun _ ↦ 1) (5 / 8) 0
        (fun s ↦ s ^ (1 / 2 : ℝ) * Real.exp (-s / 2) / (s - 1)) 2 ∧
      ¬ PrintedZ50ODE 1 (5 / 8) 1 Y_pf 2) ∧
    (let M : ℝ := 1; let C₂ : ℝ := 1; let m : ℝ := 11 / 8 + Real.sqrt 3 / 2
    let β_L : ℝ := -2 * Real.sqrt C₂ * Real.sqrt (2 * m - C₂)
    let n_true : ℂ := -(1 + (Real.sqrt 3 : ℂ)) / 2 +
      (2 * (C₂ : ℂ) ^ 2 * (m : ℂ) - 4 * (C₂ : ℂ) * (m : ℂ) * (M : ℂ)) / (β_L : ℂ)
    0 < C₂ ∧ C₂ < 2 * m ∧ (-1 - Real.sqrt 3 - β_L = 1) ∧
      ¬ PrintedZ50ODE_complex M m C₂ (fun s : ℝ ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
        Complex.exp ((1 - (β_L : ℂ)) * (s : ℂ) / 2) *
        ((Polynomial.laguerre 1).map (algebraMap ℚ ℂ)).eval ((β_L : ℂ) * (s : ℂ))) 2 ∧
      ¬ PrintedZ50ODE_complex M m C₂ (fun s : ℝ ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
        Complex.exp ((1 - (β_L : ℂ)) * (s : ℂ) / 2) *
        Complex.kummerM (-1) 1 ((β_L : ℂ) * (s : ℂ))) 2 ∧
      PrintedZ50ODE_complex M m C₂ (fun s : ℝ ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
        Complex.exp ((1 - (β_L : ℂ)) * (s : ℂ) / 2) *
        Complex.kummerM (-n_true) (1 + (Real.sqrt 3 : ℂ)) ((β_L : ℂ) * (s : ℂ))) 2) ∧
    (let C₂ := (2 * (1 : ℝ) + Real.sqrt ((1 / 2 : ℝ) ^ 2 + 4 * 1 ^ 2)) / 2
    C₂ * (C₂ - 2 * 1) ≠ -(1 / 2 : ℝ) ^ 2 ∧
      (Real.sqrt C₂ : ℂ) * (Real.sqrt (C₂ - 2 * 1) : ℂ) ≠ -Complex.I * (1 / 2 : ℂ)) ∧
    (∀ {m C₂ : ℝ}, 0 < m → 2 * m < C₂ →
      (∀ r : ℝ, ‖Complex.exp (-Complex.I * (Real.sqrt C₂ : ℂ) *
        (Real.sqrt (C₂ - 2 * m) : ℂ) * (r : ℂ))‖ = 1) ∧
      ¬ Tendsto (fun r : ℝ ↦ Complex.exp (-Complex.I * (Real.sqrt C₂ : ℂ) *
        (Real.sqrt (C₂ - 2 * m) : ℂ) * (r : ℂ))) atTop (𝓝 0)) ∧
    diracU 1 1 1 (fun s ↦ (1 * (1 - 1 / s) - 1) / 1) (extremalLambda 1) 2 ≠ 1 := by
  refine ⟨abs_one, by rw [rnLambda_apply]; norm_num, ?_, ?_, ?_, ?_, ?_,
    by rw [diracU_extremalCaseThreePhiPrinted (by norm_num) one_lt_two one_ne_zero]; norm_num⟩
  · intro Y₁
    obtain ⟨_, hY_c2, hY0, hY1, hY2⟩ := (show Y₁ = fun s ↦ 1 + 0 * (s - 2) + (15 / 8 : ℝ) *
      (s - 2) ^ 2 by ext s; dsimp [Y₁]; ring) ▸ quad_derivs 1 0 (15 / 8) 2
    have hY_ode : ExtremalCaseThreeTrueYODE 1 1 0 1 Y₁ 2 := by
      rw [extremalCaseThreeTrueYODE_iff, hY0, hY1, hY2]; norm_num
    exact ⟨hY_ode, (extremal_z11_caseThree_iff one_pos one_lt_two one_ne_zero hY_c2).mpr hY_ode,
      by rw [printedZ50ODE_iff, hY0, hY1, hY2]; norm_num⟩
  · intro Y_pf
    have hpf := extremalCaseThree_poleFree_decaying_sol (M := 1) (m := 5 / 8) (C₂ := 1) (r := 2)
      one_pos one_lt_two one_ne_zero (by norm_num)
    have heq : Y_pf = fun s : ℝ ↦ s⁻¹ :=
      funext fun s ↦ by dsimp only [Y_pf]; simp [genLaguerre_zero, Real.rpow_neg_one]
    have hd : deriv (fun s : ℝ ↦ s⁻¹) =ᶠ[𝓝 (2 : ℝ)] fun s ↦ -(s ^ 2)⁻¹ :=
      eventually_of_mem (isOpen_Ioi.mem_nhds two_pos) fun _ hs ↦ (hasDerivAt_inv hs.ne').deriv
    have hd2 : deriv (deriv (fun s : ℝ ↦ s⁻¹)) 2 = 1 / 4 := by
      rw [hd.deriv_eq]
      exact ((((hasDerivAt_pow 2 (2 : ℝ)).inv (by norm_num)).neg).congr_deriv (by norm_num)).deriv
    refine ⟨hpf.1, by simpa only [mul_one] using hpf.2.2, ?_⟩
    rw [printedZ50ODE_iff, heq, hd2, (hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)).deriv]; norm_num
  · intro M C₂ m β_L n_true
    have hrt : Real.sqrt (2 * m - C₂) = 1 + Real.sqrt 3 / 2 := by
      have hsq : 2 * m - C₂ = (1 + Real.sqrt 3 / 2) ^ 2 := by
        dsimp only [m, C₂]; rw [add_sq, div_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hβ : β_L = -(2 + Real.sqrt 3) := by dsimp only [β_L, C₂]; rw [Real.sqrt_one, hrt]; ring
    have hCm : C₂ < 2 * m := by dsimp [C₂, m]; linarith [Real.sqrt_nonneg 3]
    let Y_lin : ℝ → ℂ := fun s ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
      Complex.exp ((1 - (β_L : ℂ)) * (s : ℂ) / 2) * (1 - (β_L : ℂ) * (s : ℂ))
    have hY_not : ¬ PrintedZ50ODE_complex M m C₂ Y_lin 2 := by
      obtain ⟨h1, h2⟩ := complex_rpow_exp_lin_deriv2 (Real.sqrt 3 / 2 : ℂ) (1 - (β_L : ℂ))
        (β_L : ℂ) 2 two_pos
      dsimp only at h1 h2; rw [printedZ50ODE_complex_iff, h1, h2]; dsimp only [Y_lin]
      set u2 : ℂ := ((2 : ℝ) : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
        Complex.exp ((1 - (β_L : ℂ)) * ((2 : ℝ) : ℂ) / 2)
      have hu2 : u2 ≠ 0 :=
        mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))) (Complex.exp_ne_zero _)
      intro h0; dsimp only [M, C₂, m] at h0
      rw [show (β_L : ℂ) = -(2 + (Real.sqrt 3 : ℂ)) by rw [hβ]; push_cast; rfl] at h0
      push_cast at h0; ring_nf at h0
      have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      rw [show (Real.sqrt 3 : ℂ) ^ 3 = (Real.sqrt 3 : ℂ) ^ 2 * Real.sqrt 3 by ring, h3] at h0
      have hz := Complex.ofReal_inj.mp ((mul_eq_zero.mp (show u2 * (((83 / 4 : ℝ) +
        13 * Real.sqrt 3 : ℝ) : ℂ) = 0 by push_cast; linear_combination h0)).resolve_left hu2)
      linarith [Real.sqrt_nonneg 3]
    refine ⟨by dsimp [C₂]; norm_num, hCm, by rw [hβ]; ring, ?_, ?_,
      printedZ50ODE_complex_kummerM_sol_realParam two_pos (by dsimp [C₂]; norm_num) hCm⟩
    · have hmap : (Polynomial.laguerre 1).map (algebraMap ℚ ℂ) = 1 - X := by
        rw [← genLaguerre_zero_param (K := ℂ) 1, genLaguerre_one]
        simp
      simpa only [hmap, eval_sub, eval_one, eval_X] using hY_not
    · simpa only [Complex.kummerM_neg_one_left, div_one] using hY_not
  · refine ⟨extremal_printed_C2_fails (by norm_num) (Or.inl rfl), fun h ↦ ?_⟩
    have him := congrArg Complex.im h
    rw [← Complex.ofReal_mul, Complex.ofReal_im] at him; norm_num at him
  · intro m C₂ hm hCm
    have hnorm (r : ℝ) : ‖Complex.exp (-Complex.I * (Real.sqrt C₂ : ℂ) *
        (Real.sqrt (C₂ - 2 * m) : ℂ) * (r : ℂ))‖ = 1 := by
      rw [show -Complex.I * (Real.sqrt C₂ : ℂ) * (Real.sqrt (C₂ - 2 * m) : ℂ) * (r : ℂ) =
        ((-(Real.sqrt C₂ * Real.sqrt (C₂ - 2 * m) * r) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    exact ⟨hnorm, fun ht ↦ absurd (tendsto_nhds_unique ht.norm
      (tendsto_const_nhds.congr fun r ↦ (hnorm r).symm)) (by norm_num)⟩

/-! ### 10. Standing Hypotheses Non-Vacuity Witness -/

/-- Joint witness showing RN standing hypotheses hold across subextremal (`|Q| < M`) and
extremal (`|Q| = M`) regimes with `m > 0`, `e ≠ 0`, `k ≠ 0`, and `0 < λ(r)`. -/
theorem errata_standing_hypotheses_nonvacuous :
    ∃ (M_sub Q_sub r_in r_out M_ext r_ext_in r_ext_out m e k : ℝ),
      0 < M_sub ∧ |Q_sub| < M_sub ∧ 0 < r_in ∧ r_in < rnInnerHorizon M_sub Q_sub ∧
      0 < rnLambda M_sub Q_sub r_in ∧ 0 < nonExtremalNearOriginLambda Q_sub r_in ∧
      rnOuterHorizon M_sub Q_sub < r_out ∧ 0 < rnLambda M_sub Q_sub r_out ∧
      0 < M_ext ∧ |M_ext| = M_ext ∧ 0 < r_ext_in ∧ r_ext_in < M_ext ∧ M_ext < r_ext_out ∧
      0 < rnLambda M_ext M_ext r_ext_in ∧ 0 < rnLambda M_ext M_ext r_ext_out ∧
      0 < extremalLambda M_ext r_ext_in ∧ 0 < extremalLambda M_ext r_ext_out ∧
      0 < m ∧ e ≠ 0 ∧ k ≠ 0 := by
  have hsqrt : Real.sqrt ((9 / 4 : ℝ) ^ 2 - 2 ^ 2) < 5 / 4 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5 / 4)).mpr (by norm_num)
  refine ⟨9 / 4, 2, 1, 6, 49 / 4, 12, 53 / 4, 1, 1, 1, by norm_num, by norm_num, by norm_num,
    by rw [rnInnerHorizon_apply]; linarith, ?_, by norm_num, by rw [rnOuterHorizon_apply]; linarith,
    ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    one_pos, one_ne_zero, one_ne_zero⟩
  all_goals first | (rw [rnLambda_apply]; norm_num) | (rw [extremalLambda_apply]; norm_num)

end Papers.arxiv_2107_09503
end
