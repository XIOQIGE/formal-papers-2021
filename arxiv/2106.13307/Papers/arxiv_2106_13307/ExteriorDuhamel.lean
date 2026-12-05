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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2106_13307.Basic
public import Papers.arxiv_2106_13307.DuhamelKernel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Exterior and Transition Duhamel Amplitude Engine

Formalizes the Section 2 exterior and transition Duhamel parametric integral engine from Koralov
and Vainberg, *Global Limit Theorem for Parabolic Equations with a Potential* (`arXiv:2106.13307`,
`main.tex` lines 183–188, 253–257, 451–607, 633–671):

* `duhamelAmplitude`, `exteriorAmplitude`: parametric Duhamel amplitudes (`\label{taaa}`,
  `\label{abeta}`).
* `duhamelAmplitude_truncation_bound`: Remark 3 exponential `s`-decay and finite-interval
  truncation estimate for `duhamelAmplitude`.
* `continuousOn_duhamelAmplitude`: joint continuity of `duhamelAmplitude` on
  `{θ > 0, 2μ < θ², ‖α‖ = 1, ‖y‖ ≤ R}`.
* `duhamel_exterior_expansion`: general exterior Duhamel remainder theorem (`\label{tb}`,
  `\label{er1}`, `\label{tbb20}`) with uniform `O(t / ‖x - y‖²)` remainder for arbitrary kernels
  satisfying the exponential Gaussian bound `(\ref{estp})` / `(\ref{estpa})`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Part 1: Definitions and Gaussian / Exponential Helpers -/

/-- Parametric Duhamel amplitude
`∫₀^∞ ∫_{ℝᵈ} exp(-(θ² s / 2 + θ ⟪α, y - z⟫)) v(z) K(s, z, y) dz ds` (`\label{taaa}`,
`\label{abeta}`). -/
def duhamelAmplitude {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), ∫ z,
    Real.exp (-(theta ^ 2 * s / 2 + theta * ⟪alpha, y - z⟫_ℝ)) * v z * K s z y

/-- Defining integral formula for `duhamelAmplitude`. -/
theorem duhamelAmplitude_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) :
    duhamelAmplitude v K theta alpha y =
      ∫ s in Set.Ioi (0 : ℝ), ∫ z,
        Real.exp (-(theta ^ 2 * s / 2 + theta * ⟪alpha, y - z⟫_ℝ)) * v z * K s z y := by
  rfl

/-- Exterior asymptotic amplitude `a(θ, α, y) = 1 + duhamelAmplitude v (dysonKernel v) θ α y`
(`\label{taaa}`). -/
def exteriorAmplitude {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + duhamelAmplitude v (dysonKernel v) theta alpha y

/-- Defining formula for `exteriorAmplitude`. -/
theorem exteriorAmplitude_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) :
    exteriorAmplitude v theta alpha y =
      1 + duhamelAmplitude v (dysonKernel v) theta alpha y := by
  rfl

private lemma integral_Ioi_exp_neg_mul {a b : ℝ} (hb : 0 < b) :
    ∫ s in Ioi a, Real.exp (-b * s) = Real.exp (-b * a) / b := by
  have htend : Tendsto (fun s : ℝ => -Real.exp (-b * s) / b) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -b * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).neg.div_const b
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := a)
    (g := fun s => -Real.exp (-b * s) / b) (g' := fun s => Real.exp (-b * s))
    (fun s _ => by
      have hd := (((hasDerivAt_id s).const_mul (-b)).exp.neg).div_const b
      exact hd.congr_deriv (by dsimp only [id]; field_simp))
    (fun s _ => (Real.exp_pos _).le) htend
  rw [hint]; ring

private lemma p0_le_rpow_max {d : ℕ} {s : ℝ} (hs : 0 < s) (z : Space d) :
    p0 s z ≤ (2 * Real.pi * s) ^ (-(d : ℝ) / 2) := by
  rw [p0_eq]
  exact mul_le_of_le_one_right (rpow_nonneg (by positivity) _)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

private lemma measurable_p0_pair {d : ℕ} :
    Measurable fun q : ℝ × Space d => p0 q.1 q.2 := by
  have heq : (fun q : ℝ × Space d => p0 q.1 q.2) =
      fun q => (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2‖ ^ 2 / (2 * q.1)) :=
    funext fun q => p0_eq q.1 q.2
  rw [heq]; fun_prop

private lemma integrable_p0_shift {d : ℕ} {s : ℝ} (hs : 0 < s) (y : Space d) :
    Integrable fun z : Space d => p0 s (z - y) := by
  have h : Integrable (p0 s : Space d → ℝ) := TauCeti.integrable_heatKernel (half_pos hs)
  exact h.comp_sub_right y

private lemma integral_p0_shift {d : ℕ} {s : ℝ} (hs : 0 < s) (y : Space d) :
    ∫ z : Space d, p0 s (z - y) = 1 := by
  rw [integral_sub_right_eq_self (f := p0 s) y, integral_p0 hs]

private lemma exp_mul_p0_eq_p0_shift {d : ℕ} {s θ : ℝ} (hs : 0 < s)
    {α : Space d} (hα : ‖α‖ = 1) (y z : Space d) :
    Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * p0 s (z - y) =
      p0 s (z - (y + (θ * s) • α)) := by
  rw [p0_eq, p0_eq, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  have hsq := shifted_gaussian_square_completion (θ := θ) hs.ne' hα y z
  have hn1 : ‖z - y‖ = ‖y - z‖ := norm_sub_rev z y
  have hn2 : ‖z - (y + (θ * s) • α)‖ = ‖(θ * s) • α + (y - z)‖ := by
    rw [← norm_neg]; congr 1; abel
  rw [hn1, hn2, neg_div]; linarith only [hsq]

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable fun u : Space d => Real.exp (-c * ‖u‖ ^ 2) := by
  have ht : 0 < (2 * c)⁻¹ := by positivity
  have h := (TauCeti.integrable_heatKernel (E := Space d) (half_pos ht)).const_mul
    ((2 * Real.pi * (2 * c)⁻¹) ^ ((d : ℝ) / 2))
  refine h.congr (ae_of_all _ fun u => ?_)
  dsimp only
  have hp0 := p0_eq (d := d) (2 * c)⁻¹ u
  rw [p0_def] at hp0
  rw [hp0, ← mul_assoc, neg_div, Real.rpow_neg (by positivity),
    mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne', one_mul]
  congr 1; field_simp

private lemma integrable_norm_pow_mul_exp_neg_mul_sq {d : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable fun u : Space d => ‖u‖ ^ k * Real.exp (-c * ‖u‖ ^ 2) := by
  have ht : 0 < (4 * c)⁻¹ := by positivity
  have h := (TauCeti.integrable_norm_rpow_mul_heatKernel (E := Space d) ht (α := (k : ℝ))
    (Nat.cast_nonneg k)).const_mul ((4 * Real.pi * (4 * c)⁻¹) ^ ((d : ℝ) / 2))
  refine h.congr (ae_of_all _ fun u => ?_)
  dsimp only
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Real.rpow_natCast]
  have hmul : (4 * Real.pi * (4 * c)⁻¹) ^ ((d : ℝ) / 2) *
      (‖u‖ ^ k * ((4 * Real.pi * (4 * c)⁻¹) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖u‖ ^ 2 / (4 * (4 * c)⁻¹)))) =
      ((4 * Real.pi * (4 * c)⁻¹) ^ ((d : ℝ) / 2) *
        (4 * Real.pi * (4 * c)⁻¹) ^ (-(d : ℝ) / 2)) *
        (‖u‖ ^ k * Real.exp (-‖u‖ ^ 2 / (4 * (4 * c)⁻¹))) := by ring
  rw [hmul, neg_div, Real.rpow_neg (by positivity),
    mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne', one_mul]
  congr 2; field_simp

private lemma integrable_p0_one_mul_norm_pow {d : ℕ} (k : ℕ) :
    Integrable fun u : Space d => p0 1 u * ‖u‖ ^ k := by
  refine ((integrable_norm_pow_mul_exp_neg_mul_sq (d := d) (c := 1 / 2)
    (by norm_num) k).const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).congr (ae_of_all _ fun u => ?_)
  dsimp only; rw [p0_eq]; ring_nf

private lemma integral_change_of_vars_shift_sqrt {d : ℕ} {s : ℝ} (hs : 0 < s)
    (a : Space d) (f : Space d → ℝ) :
    ∫ z : Space d, f z = s ^ ((d : ℝ) / 2) * ∫ u : Space d, f (a + Real.sqrt s • u) := by
  have hsr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : ∫ z : Space d, f z = ∫ w : Space d, f (a + w) :=
    (integral_add_left_eq_self f a).symm
  let φ : Space d → ℝ := fun u => f (a + Real.sqrt s • u)
  have h2 : ∫ w : Space d, f (a + w) = ∫ w : Space d, φ ((Real.sqrt s)⁻¹ • w) := by
    congr 1 with w; simp [φ, smul_inv_smul₀ hsr.ne']
  have h3 := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Space d))) φ hsr.le
  rw [h1, h2, h3, finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; ring

private lemma abs_inner_bound_of_ball {d : ℕ} {R θ : ℝ} {α y z : Space d}
    (hθ : 0 ≤ θ) (hα : ‖α‖ = 1) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    -(θ * ⟪α, y - z⟫_ℝ) ≤ 2 * R * θ := by
  have h1 : |⟪α, y - z⟫_ℝ| ≤ 2 * R := calc
    |⟪α, y - z⟫_ℝ| ≤ ‖α‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
    _ = ‖y - z‖ := by rw [hα, one_mul]
    _ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
    _ ≤ 2 * R := by linarith
  have h2 : -⟪α, y - z⟫_ℝ ≤ 2 * R := by linarith [(abs_le.mp h1).1]
  have h3 := mul_le_mul_of_nonneg_left h2 hθ
  linarith

private lemma measurable_duhamel_integrand {d : ℕ} {v : Space d → ℝ}
    {K : ℝ → Space d → Space d → ℝ} (hv : Measurable v)
    (hK : Measurable fun q : ℝ × Space d × Space d => K q.1 q.2.1 q.2.2)
    (θ : ℝ) (α y : Space d) :
    Measurable fun p : ℝ × Space d =>
      Real.exp (-(θ ^ 2 * p.1 / 2 + θ * ⟪α, y - p.2⟫_ℝ)) * v p.2 * K p.1 p.2 y := by
  have h1 : Measurable fun p : ℝ × Space d =>
      Real.exp (-(θ ^ 2 * p.1 / 2 + θ * ⟪α, y - p.2⟫_ℝ)) := by fun_prop
  have h2 : Measurable fun p : ℝ × Space d => v p.2 := hv.comp measurable_snd
  have h3 : Measurable fun p : ℝ × Space d => K p.1 p.2 y :=
    hK.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact (h1.mul h2).mul h3

/-! ### Part 2: Remark 3 Truncation Bound and Continuity of `duhamelAmplitude` -/

private lemma duhamel_slice_bound {d : ℕ} {R M C_K μ θ : ℝ} {v : Space d → ℝ}
    {K : ℝ → Space d → Space d → ℝ}
    (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0) (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s > 0, ∀ z y, ‖y‖ ≤ R →
      |v z * K s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μ * s))
    (hθ : 0 ≤ θ) {α y : Space d} (hα : ‖α‖ = 1) (hy : ‖y‖ ≤ R) {s : ℝ} (hs : 0 < s) :
    ∀ z : Space d,
      ‖Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y‖ ≤
        (C_K * M * Real.exp (2 * R * θ + (μ - θ ^ 2 / 2) * s)) * p0 s (z - y) := by
  intro z
  by_cases hz : ‖z‖ ≤ R
  · rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) ≤
        Real.exp (2 * R * θ - θ ^ 2 / 2 * s) :=
      Real.exp_le_exp.mpr (by linarith [abs_inner_bound_of_ball hθ hα hy hz])
    have h2 : |v z * K s z y| ≤ C_K * M * p0 s (z - y) * Real.exp (μ * s) :=
      (hK_bd s hs z y hy).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvM z) hCK) (p0_pos hs _).le)
        (Real.exp_pos _).le
    calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * |v z * K s z y|
        ≤ Real.exp (2 * R * θ - θ ^ 2 / 2 * s) * (C_K * M * p0 s (z - y) * Real.exp (μ * s)) :=
          mul_le_mul hexp_le h2 (abs_nonneg _) (Real.exp_pos _).le
      _ = C_K * M * (Real.exp (2 * R * θ - θ ^ 2 / 2 * s) * Real.exp (μ * s)) * p0 s (z - y) := by
          ring
      _ = (C_K * M * Real.exp (2 * R * θ + (μ - θ ^ 2 / 2) * s)) * p0 s (z - y) := by
          rw [← Real.exp_add]; congr 3; ring
  · push Not at hz; rw [hv_supp z hz, mul_zero, zero_mul, norm_zero]
    have hp := (p0_pos hs (z - y)).le; positivity

/-- Remark 3 exponential `s`-decay and finite-interval truncation bound for `duhamelAmplitude`:
for `θ₀ > 0` with `2μ < θ₀²`, `δ = (θ₀² - 2μ) / 2 > 0`, and all `θ ≥ θ₀`, `‖α‖ = 1`, `‖y‖ ≤ R`,
and `T ≥ 0`, the outer `s`-integrand is integrable on `(0, ∞)` and truncating at `T` incurs error
at most `C_K * M * exp(2 R θ - δ T) / δ`. -/
theorem duhamelAmplitude_truncation_bound {d : ℕ} {R M C_K μ θ₀ : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (_hR : 0 < R) (hM : 0 ≤ M) (hv : Measurable v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hK : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      K q.1 q.2.1 q.2.2) (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s > 0, ∀ z y, ‖y‖ ≤ R →
      |v z * K s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μ * s))
    (hθ₀ : 0 < θ₀) (hμ : 2 * μ < θ₀ ^ 2) :
    let δ := (θ₀ ^ 2 - 2 * μ) / 2
    ∀ {θ T : ℝ} {α y : EuclideanSpace ℝ (Fin d)},
      θ₀ ≤ θ → ‖α‖ = 1 → ‖y‖ ≤ R → 0 ≤ T →
      IntegrableOn (fun s => ∫ z,
          Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y) (Set.Ioi 0) ∧
      |duhamelAmplitude v K θ α y -
          ∫ s in (0 : ℝ)..T, ∫ z,
            Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y| ≤
        C_K * M * Real.exp (2 * R * θ - δ * T) / δ := by
  intro δ θ T α y hθ hα hy hT
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hθ_pos : 0 < θ := hθ₀.trans_le hθ
  have hμ_le : μ - θ ^ 2 / 2 ≤ -δ := by
    have hsq : θ₀ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hθ₀.le hθ 2; dsimp [δ]; linarith
  let F : ℝ → Space d → ℝ := fun s z =>
    Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y
  have hinner_meas : Measurable fun s => ∫ z, F s z :=
    (measurable_duhamel_integrand hv hK θ α y).stronglyMeasurable.integral_prod_right.measurable
  have hslice_le : ∀ s > 0, ‖∫ z, F s z‖ ≤
      (C_K * M * Real.exp (2 * R * θ)) * Real.exp (-δ * s) := fun s hs => by
    have hle := norm_integral_le_of_norm_le ((integrable_p0_shift hs y).const_mul _)
      (ae_of_all _ (duhamel_slice_bound hM hvM hv_supp hCK hK_bd hθ_pos.le hα hy hs))
    rw [integral_const_mul, integral_p0_shift hs y, mul_one] at hle
    refine hle.trans ?_; rw [Real.exp_add, ← mul_assoc (C_K * M)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ_le hs.le)) (by positivity)
  have hint_Ioi : IntegrableOn (fun s => ∫ z, F s z) (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hδ).const_mul _).mono' hinner_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi hslice_le)
  refine ⟨hint_Ioi, ?_⟩
  rw [duhamelAmplitude_def, intervalIntegral.integral_of_le hT]
  have hsplit : (∫ s in Ioi (0 : ℝ), ∫ z, F s z) - (∫ s in Ioc 0 T, ∫ z, F s z) =
      ∫ s in Ioi T, ∫ z, F s z := by
    rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_Ioi.mono_set Ioc_subset_Ioi_self) (hint_Ioi.mono_set (Ioi_subset_Ioi hT))]; ring
  rw [hsplit]
  have hbd := norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi T hδ).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hslice_le s (hT.trans_lt hs))
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_exp_neg_mul hδ] at hbd
  refine hbd.trans_eq ?_
  rw [show C_K * M * Real.exp (2 * R * θ) * (Real.exp (-δ * T) / δ) =
    C_K * M * (Real.exp (2 * R * θ) * Real.exp (-δ * T)) / δ by ring, ← Real.exp_add]
  congr 3; ring

/-- Joint continuity of `duhamelAmplitude v K θ α y` on
`{θ > 0, 2μ < θ², ‖α‖ = 1, ‖y‖ ≤ R}` under the exponential Gaussian bound and continuity of `K` in
`y` on `closedBall 0 R`. -/
theorem continuousOn_duhamelAmplitude {d : ℕ} {R M C_K μ : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hv : Measurable v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hK : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      K q.1 q.2.1 q.2.2) (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s > 0, ∀ z y, ‖y‖ ≤ R →
      |v z * K s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μ * s))
    (hK_cont : ∀ s > 0, ∀ z, ‖z‖ ≤ R → ContinuousOn (fun y => K s z y) (Metric.closedBall 0 R)) :
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        duhamelAmplitude v K q.1 q.2.1 q.2.2)
      {q | 0 < q.1 ∧ 2 * μ < q.1 ^ 2 ∧ ‖q.2.1‖ = 1 ∧ ‖q.2.2‖ ≤ R} := by
  let S : Set (ℝ × Space d × Space d) :=
    {q | 0 < q.1 ∧ 2 * μ < q.1 ^ 2 ∧ ‖q.2.1‖ = 1 ∧ ‖q.2.2‖ ≤ R}
  intro q₀ ⟨hθ₀_pos, hμ₀, hα₀, hy₀⟩
  have hθ_min_ex : ∃ θ_min : ℝ, 0 < θ_min ∧ θ_min < q₀.1 ∧ 2 * μ < θ_min ^ 2 := by
    have hmem : {t : ℝ | 0 < t ∧ 2 * μ < t ^ 2} ∈ 𝓝 q₀.1 :=
      ((isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (continuous_pow 2))).mem_nhds ⟨hθ₀_pos, hμ₀⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem
    have hball : q₀.1 - r / 2 ∈ Metric.ball q₀.1 r := by
      rw [Metric.mem_ball, Real.dist_eq, show q₀.1 - r / 2 - q₀.1 = -(r / 2) by ring,
        abs_neg, abs_of_pos (half_pos hr_pos)]; linarith
    exact ⟨q₀.1 - r / 2, (hr_sub hball).1, by linarith, (hr_sub hball).2⟩
  obtain ⟨θ_min, hθ_min_pos, hθ_min_lt, hμ_min⟩ := hθ_min_ex
  set Θ_max : ℝ := q₀.1 + 1
  have hΘ_max_gt : q₀.1 < Θ_max := by dsimp [Θ_max]; linarith
  set δ : ℝ := (θ_min ^ 2 - 2 * μ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let U : Set (ℝ × Space d × Space d) := S ∩ {q | θ_min < q.1 ∧ q.1 < Θ_max}
  have hU_mem : U ∈ 𝓝[S] q₀ := inter_mem_nhdsWithin S
    (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨hθ_min_lt, hΘ_max_gt⟩)
  have hinner_cont : ∀ s > 0, ContinuousOn (fun q : ℝ × Space d × Space d =>
      ∫ z, Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) * v z * K s z q.2.2) U := by
    intro s hs
    let Bz : ℝ := C_K * M * Real.exp (2 * R * Θ_max + max μ 0 * s) *
      (2 * Real.pi * s) ^ (-(d : ℝ) / 2)
    refine MeasureTheory.continuousOn_of_dominated
      (bound := (Metric.closedBall (0 : Space d) R).indicator fun _ => Bz)
      (fun q _ => ((measurable_duhamel_integrand hv hK q.1 q.2.1 q.2.2).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall) ?_
    · intro q hq; refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ Metric.closedBall (0 : Space d) R
      · rw [indicator_of_mem hz]
        refine (duhamel_slice_bound hM hvM hv_supp hCK hK_bd hq.1.1.le hq.1.2.2.1
          hq.1.2.2.2 hs z).trans ?_
        have hexp_le : Real.exp (2 * R * q.1 + (μ - q.1 ^ 2 / 2) * s) ≤
            Real.exp (2 * R * Θ_max + max μ 0 * s) := Real.exp_le_exp.mpr <| by
          have h2 : (μ - q.1 ^ 2 / 2) * s ≤ max μ 0 * s :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_left μ 0, sq_nonneg q.1]) hs.le
          nlinarith [hq.2.2, hR]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hCK hM))
          (p0_le_rpow_max hs _) (p0_pos hs _).le (by positivity)
      · have hzR : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        rw [indicator_of_notMem hz, hv_supp z hzR, mul_zero, zero_mul, norm_zero]
    · refine ae_of_all _ fun z => ?_
      by_cases hz : ‖z‖ ≤ R
      · exact (by fun_prop : Continuous fun q : ℝ × Space d × Space d =>
            Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) * v z).continuousOn.mul <|
          (hK_cont s hs z hz).comp continuous_snd.snd.continuousOn fun q hq => by
            simpa [Metric.mem_closedBall, dist_zero_right] using hq.1.2.2.2
      · push Not at hz
        rw [show (fun q : ℝ × Space d × Space d =>
            Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) * v z * K s z q.2.2) =
            fun _ => 0 from funext fun _ => by rw [hv_supp z hz, mul_zero, zero_mul]]
        exact continuousOn_const
  have hcont_U : ContinuousOn (fun q : ℝ × Space d × Space d =>
      duhamelAmplitude v K q.1 q.2.1 q.2.2) U := by
    rw [show (fun q : ℝ × Space d × Space d => duhamelAmplitude v K q.1 q.2.1 q.2.2) =
        fun q => ∫ s in Ioi (0 : ℝ), ∫ z,
          Real.exp (-(q.1 ^ 2 * s / 2 + q.1 * ⟪q.2.1, q.2.2 - z⟫_ℝ)) * v z * K s z q.2.2 from
      funext fun q => duhamelAmplitude_def v K q.1 q.2.1 q.2.2]
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun s => (C_K * M * Real.exp (2 * R * Θ_max)) * Real.exp (-δ * s))
      (fun q _ => (measurable_duhamel_integrand hv hK q.1 q.2.1 q.2.2
        |>.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable) ?_
      ((exp_neg_integrableOn_Ioi 0 hδ).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hinner_cont s hs)
    intro q hq; refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
    have hle := norm_integral_le_of_norm_le ((integrable_p0_shift hs q.2.2).const_mul _)
      (ae_of_all _ (duhamel_slice_bound hM hvM hv_supp hCK hK_bd hq.1.1.le hq.1.2.2.1
        hq.1.2.2.2 hs))
    rw [integral_const_mul, integral_p0_shift hs q.2.2, mul_one] at hle
    refine hle.trans ?_; rw [Real.exp_add, ← mul_assoc (C_K * M)]
    have hsq : θ_min ^ 2 ≤ q.1 ^ 2 := pow_le_pow_left₀ hθ_min_pos.le hq.2.1.le 2
    have hμ_le : μ - q.1 ^ 2 / 2 ≤ -δ := by dsimp [δ]; linarith
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hq.2.2, hR]))
        (mul_nonneg hCK hM))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ_le hs.le))
      (Real.exp_pos _).le (by positivity)
  exact (hcont_U.continuousWithinAt ⟨⟨hθ₀_pos, hμ₀, hα₀, hy₀⟩, ⟨hθ_min_lt, hΘ_max_gt⟩⟩
    ).mono_of_mem_nhdsWithin hU_mem

/-! ### Part 3: General Exterior Duhamel Remainder Theorem (`\label{tb}`, `\label{er1}`) -/

private lemma hasDerivAt_exp_neg_div {A r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.exp (-A / x)) (Real.exp (-A / r) * (A / r ^ 2)) r := by
  have hinv : HasDerivAt (fun x : ℝ => -A * x⁻¹) (A / r ^ 2) r := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hr).const_mul (-A))
  rw [show (fun x : ℝ => Real.exp (-A / x)) = fun x => Real.exp (-A * x⁻¹) from
    funext fun x => congr_arg Real.exp (div_eq_mul_inv _ _), div_eq_mul_inv (-A)]
  exact hinv.exp

private lemma rpow_neg_mul_exp_neg_div_le {p A r : ℝ} (hp : 0 ≤ p) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hA : p ≤ A) : r ^ (-p) * Real.exp (-A / r) ≤ Real.exp (-A) := by
  let g : ℝ → ℝ := fun x => x ^ (-p) * Real.exp (-A / x)
  rw [show Real.exp (-A) = g 1 by simp [g]]
  have hderiv : ∀ x ∈ Icc r 1, HasDerivAt g
      (((A - p * x) / x ^ 2) * x ^ (-p) * Real.exp (-A / x)) x := fun x hx => by
    have hx_pos : 0 < x := hr0.trans_le hx.1
    have hd1 : HasDerivAt (fun z : ℝ => z ^ (-p)) ((-p) * x ^ (-p - 1)) x := by
      simpa using (hasDerivAt_id x).rpow_const (p := -p) (Or.inl hx_pos.ne')
    refine (hd1.mul (hasDerivAt_exp_neg_div hx_pos.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hx_pos.ne' (-p)]; field_simp; ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r 1)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
    ⟨le_rfl, hr1⟩ ⟨hr1, le_rfl⟩ hr1
  have hxIcc := interior_subset hx
  have hx_pos : 0 < x := hr0.trans_le hxIcc.1
  have hnum : 0 ≤ A - p * x := by nlinarith [hxIcc.2]
  have hrp : 0 ≤ x ^ (-p) := Real.rpow_nonneg hx_pos.le _
  positivity

/-- Derivative bound (`main.tex` lines 504–512, split at `A = ‖u‖² / 2 ≤ d + 4` vs `> d + 4`) for
`w(b) = b^{-d/2} exp(-A / b) - exp(-A)` with `A ≥ 0` and `b ∈ (0, 1]`. -/
private lemma abs_weight_sub_exp_le {d : ℕ} {A b : ℝ} (hA0 : 0 ≤ A) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hcase : (1 / 2 ≤ b ∧ A ≤ (d : ℝ) + 4) ∨ ((d : ℝ) + 4 < A)) :
    |b ^ (-(d : ℝ) / 2) * Real.exp (-A / b) - Real.exp (-A)| ≤
      (2 : ℝ) ^ ((d : ℝ) / 2 + 2) * (A + (d : ℝ) + 1) * Real.exp (-A) * (1 - b) := by
  let w : ℝ → ℝ := fun r => r ^ (-(d : ℝ) / 2) * Real.exp (-A / r)
  let B : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 + 2) * (A + (d : ℝ) + 1) * Real.exp (-A)
  have hw1 : w 1 = Real.exp (-A) := by simp [w]
  have hderiv : ∀ r ∈ Icc b 1, HasDerivAt w
      ((A * r ^ (-((d : ℝ) / 2 + 2)) - (d : ℝ) / 2 * r ^ (-((d : ℝ) / 2 + 1))) *
        Real.exp (-A / r)) r := fun r hr => by
    have hr_pos : 0 < r := hb0.trans_le hr.1
    have hd1 : HasDerivAt (fun x : ℝ => x ^ (-(d : ℝ) / 2))
        ((-(d : ℝ) / 2) * r ^ (-(d : ℝ) / 2 - 1)) r := by
      simpa using (hasDerivAt_id r).rpow_const (p := -(d : ℝ) / 2) (Or.inl hr_pos.ne')
    refine (hd1.mul (hasDerivAt_exp_neg_div hr_pos.ne')).congr_deriv ?_
    have hr1 : r ^ (-(d : ℝ) / 2 - 1) = r ^ (-((d : ℝ) / 2 + 1)) := by congr 1; ring
    have hr2 : r ^ (-(d : ℝ) / 2) / r ^ 2 = r ^ (-((d : ℝ) / 2 + 2)) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr_pos]; congr 1; push_cast; ring
    rw [hr1, show (-(d : ℝ) / 2) * r ^ (-((d : ℝ) / 2 + 1)) * Real.exp (-A / r) +
        r ^ (-(d : ℝ) / 2) * (Real.exp (-A / r) * (A / r ^ 2)) =
        (A * (r ^ (-(d : ℝ) / 2) / r ^ 2) - (d : ℝ) / 2 * r ^ (-((d : ℝ) / 2 + 1))) *
          Real.exp (-A / r) by ring, hr2]
  have hbd : ∀ r ∈ Icc b 1,
      ‖(A * r ^ (-((d : ℝ) / 2 + 2)) - (d : ℝ) / 2 * r ^ (-((d : ℝ) / 2 + 1))) *
        Real.exp (-A / r)‖ ≤ B := fun r hr => by
    have hr_pos : 0 < r := hb0.trans_le hr.1
    rw [Real.norm_eq_abs]
    rcases hcase with ⟨hb_half, _⟩ | hA_gt
    · have hexp_le : Real.exp (-A / r) ≤ Real.exp (-A) :=
        Real.exp_le_exp.mpr (by rw [neg_div]; linarith [le_div_self hA0 hr_pos hr.2])
      have hrp1 : r ^ (-((d : ℝ) / 2 + 2)) ≤ (2 : ℝ) ^ ((d : ℝ) / 2 + 2) := by
        rw [Real.rpow_neg hr_pos.le, ← show ((1 / 2 : ℝ) ^ ((d : ℝ) / 2 + 2))⁻¹ =
          (2 : ℝ) ^ ((d : ℝ) / 2 + 2) by rw [one_div, Real.inv_rpow zero_le_two, inv_inv]]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) (hb_half.trans hr.1) (by positivity))
      have hrp2 : r ^ (-((d : ℝ) / 2 + 1)) ≤ (2 : ℝ) ^ ((d : ℝ) / 2 + 2) := by
        have hle_exp : r ^ (-((d : ℝ) / 2 + 1)) ≤ r ^ (-((d : ℝ) / 2 + 2)) := by
          rw [Real.rpow_neg hr_pos.le, Real.rpow_neg hr_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos _)
            (Real.rpow_le_rpow_of_exponent_ge hr_pos hr.2 (by linarith))
        exact hle_exp.trans hrp1
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have habs : |A * r ^ (-((d : ℝ) / 2 + 2)) - (d : ℝ) / 2 * r ^ (-((d : ℝ) / 2 + 1))| ≤
          (2 : ℝ) ^ ((d : ℝ) / 2 + 2) * (A + (d : ℝ) + 1) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hrp1 hA0
        have h2 := mul_le_mul_of_nonneg_left hrp2 (show 0 ≤ (d : ℝ) / 2 by positivity)
        nlinarith [Real.rpow_pos_of_pos zero_lt_two ((d : ℝ) / 2 + 2)]
      exact mul_le_mul habs hexp_le (Real.exp_pos _).le (by positivity)
    · have hmono1 := rpow_neg_mul_exp_neg_div_le (by positivity : 0 ≤ (d : ℝ) / 2 + 2)
        hr_pos hr.2 (by linarith : (d : ℝ) / 2 + 2 ≤ A)
      have hpos_term : 0 ≤ A * r ^ (-((d : ℝ) / 2 + 2)) -
          (d : ℝ) / 2 * r ^ (-((d : ℝ) / 2 + 1)) := by
        have hrel : r ^ (-((d : ℝ) / 2 + 1)) = r ^ (-((d : ℝ) / 2 + 2)) * r := by
          rw [show -((d : ℝ) / 2 + 1) = -((d : ℝ) / 2 + 2) + 1 by ring,
            Real.rpow_add_one hr_pos.ne']
        have hdr : (d : ℝ) / 2 * r ≤ (d : ℝ) / 2 :=
          mul_le_of_le_one_right (by positivity) hr.2
        have hfac : 0 ≤ A - (d : ℝ) / 2 * r := by linarith
        rw [hrel]; nlinarith [Real.rpow_nonneg hr_pos.le (-((d : ℝ) / 2 + 2))]
      rw [abs_mul, abs_of_nonneg hpos_term, abs_of_pos (Real.exp_pos _)]
      have hle1 : (A * r ^ (-((d : ℝ) / 2 + 2)) - (d : ℝ) / 2 * r ^ (-((d : ℝ) / 2 + 1))) *
          Real.exp (-A / r) ≤ A * (r ^ (-((d : ℝ) / 2 + 2)) * Real.exp (-A / r)) := by
        have hnn : 0 ≤ (d : ℝ) / 2 * r ^ (-((d : ℝ) / 2 + 1)) * Real.exp (-A / r) := by positivity
        linarith
      calc (A * r ^ (-((d : ℝ) / 2 + 2)) - (d : ℝ) / 2 * r ^ (-((d : ℝ) / 2 + 1))) *
            Real.exp (-A / r)
          ≤ A * Real.exp (-A) := hle1.trans (mul_le_mul_of_nonneg_left hmono1 hA0)
        _ ≤ 1 * (A + (d : ℝ) + 1) * Real.exp (-A) := by
            nlinarith [(Real.exp_pos (-A)).le, Nat.cast_nonneg (α := ℝ) d]
        _ ≤ B := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.one_le_rpow one_le_two (by positivity))
              (by positivity)) (Real.exp_pos _).le
  have hmvt := (convex_Icc b 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hderiv r hr).hasDerivWithinAt) hbd ⟨le_rfl, hb1⟩ ⟨hb1, le_rfl⟩
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (w 1),
    abs_of_nonneg (sub_nonneg.mpr hb1), hw1] at hmvt

private lemma exp_cutoff_sub_one_le {μ₁ δ₁ R θ_min θ u_sq : ℝ}
    (hμ₁ : 0 < μ₁) (_hδ₁ : 0 < δ₁) (_hR : 0 < R) (hθ_min : 0 < θ_min)
    (hθ : θ_min ≤ θ) (hu : 0 ≤ u_sq) (hratio : μ₁ / θ ^ 2 ≤ 1 / 2 - δ₁) :
    Real.exp (μ₁ * ((u_sq + 4 * R * θ) / θ ^ 2)) - 1 ≤
      (μ₁ * (1 / θ_min + 4 * R) * Real.exp (4 * μ₁ * R / θ_min)) *
        ((1 + u_sq) / θ) * Real.exp ((1 / 2 - δ₁) * u_sq) := by
  have hθ_pos : 0 < θ := hθ_min.trans_le hθ
  set a := μ₁ * ((u_sq + 4 * R * θ) / θ ^ 2)
  have hexp_mvt : Real.exp a - 1 ≤ a * Real.exp a := by
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
  have ha_ub1 : a ≤ (1 / 2 - δ₁) * u_sq + 4 * μ₁ * R / θ_min := by
    have hsplit : a = (μ₁ / θ ^ 2) * u_sq + 4 * μ₁ * R / θ := by dsimp [a]; field_simp
    linarith [mul_le_mul_of_nonneg_right hratio hu,
      div_le_div_of_nonneg_left (show 0 ≤ 4 * μ₁ * R by positivity) hθ_min hθ]
  have ha_ub2 : a ≤ μ₁ * (1 / θ_min + 4 * R) * ((1 + u_sq) / θ) := by
    rw [show a = (μ₁ * (u_sq / θ + 4 * R)) / θ by dsimp [a]; field_simp,
      show μ₁ * (1 / θ_min + 4 * R) * ((1 + u_sq) / θ) =
        (μ₁ * ((1 / θ_min + 4 * R) * (1 + u_sq))) / θ by ring]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hμ₁.le) hθ_pos.le
    have h1 : u_sq / θ ≤ (1 / θ_min) * (1 + u_sq) :=
      (div_le_div_of_nonneg_left hu hθ_min hθ).trans <|
        (show u_sq / θ_min ≤ (1 + u_sq) / θ_min from
          div_le_div_of_nonneg_right (by linarith) hθ_min.le).trans_eq (by ring)
    linarith [show 4 * R ≤ 4 * R * (1 + u_sq) by nlinarith]
  calc Real.exp a - 1 ≤ a * Real.exp a := hexp_mvt
    _ ≤ (μ₁ * (1 / θ_min + 4 * R) * ((1 + u_sq) / θ)) *
          Real.exp ((1 / 2 - δ₁) * u_sq + 4 * μ₁ * R / θ_min) :=
        mul_le_mul ha_ub2 (Real.exp_le_exp.mpr ha_ub1) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

private lemma integrable_poly2_mul_exp_neg_sq {d : ℕ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    Integrable fun u : Space d =>
      (‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * (1 + ‖u‖ ^ 2) * Real.exp (-δ₁ * ‖u‖ ^ 2) := by
  have h0 := integrable_exp_neg_mul_norm_sq (d := d) hδ₁
  have h2 := integrable_norm_pow_mul_exp_neg_mul_sq (d := d) hδ₁ 2
  have h4 := integrable_norm_pow_mul_exp_neg_mul_sq (d := d) hδ₁ 4
  rw [show (fun u : Space d =>
      (‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * (1 + ‖u‖ ^ 2) * Real.exp (-δ₁ * ‖u‖ ^ 2)) =
      fun u => ((d : ℝ) + 1) * Real.exp (-δ₁ * ‖u‖ ^ 2) +
        ((d : ℝ) + 3 / 2) * (‖u‖ ^ 2 * Real.exp (-δ₁ * ‖u‖ ^ 2)) +
        (1 / 2 : ℝ) * (‖u‖ ^ 4 * Real.exp (-δ₁ * ‖u‖ ^ 2)) by ext u; ring]
  exact ((h0.const_mul _).add (h2.const_mul _)).add (h4.const_mul _)

private lemma integrable_poly3_mul_exp_neg_sq {d : ℕ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    Integrable fun u : Space d =>
      (‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * (1 + ‖u‖ ^ 2) ^ 2 * Real.exp (-δ₁ * ‖u‖ ^ 2) := by
  have h0 := integrable_exp_neg_mul_norm_sq (d := d) hδ₁
  have h2 := integrable_norm_pow_mul_exp_neg_mul_sq (d := d) hδ₁ 2
  have h4 := integrable_norm_pow_mul_exp_neg_mul_sq (d := d) hδ₁ 4
  have h6 := integrable_norm_pow_mul_exp_neg_mul_sq (d := d) hδ₁ 6
  rw [show (fun u : Space d =>
      (‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * (1 + ‖u‖ ^ 2) ^ 2 * Real.exp (-δ₁ * ‖u‖ ^ 2)) =
      fun u => ((d : ℝ) + 1) * Real.exp (-δ₁ * ‖u‖ ^ 2) +
        (2 * (d : ℝ) + 5 / 2) * (‖u‖ ^ 2 * Real.exp (-δ₁ * ‖u‖ ^ 2)) +
        ((d : ℝ) + 2) * (‖u‖ ^ 4 * Real.exp (-δ₁ * ‖u‖ ^ 2)) +
        (1 / 2 : ℝ) * (‖u‖ ^ 6 * Real.exp (-δ₁ * ‖u‖ ^ 2)) by ext u; ring]
  exact (((h0.const_mul _).add (h2.const_mul _)).add (h4.const_mul _)).add (h6.const_mul _)

private lemma p0_shift_sqrt_eq {d : ℕ} {s : ℝ} (hs : 0 < s) (a u : Space d) :
    p0 s (a + Real.sqrt s • u - a) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) := by
  rw [add_sub_cancel_left, p0_eq, Real.mul_rpow (by positivity) hs.le, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg s), mul_pow, Real.sq_sqrt hs.le]
  congr 2; field_simp

private lemma cutoff_ratio_le_norm {d : ℕ} {R θ_min t : ℝ} {x y : Space d}
    (hR : 0 < R) (hθ_min : 0 < θ_min) (ht : 0 < t) (hxy_pos : 0 < ‖x - y‖)
    (hθ : θ_min ≤ velocityParam t (x - y)) {u_sq : ℝ} (hu : 0 ≤ u_sq) :
    ((u_sq + 4 * R * velocityParam t (x - y)) / velocityParam t (x - y) ^ 2) / t ≤
      (1 / θ_min + 4 * R) * (1 + u_sq) / ‖x - y‖ := by
  set θ := velocityParam t (x - y)
  have hθ_pos : 0 < θ := hθ_min.trans_le hθ
  have hθt : θ * t = ‖x - y‖ := velocityParam_mul_self ht.ne' (x - y)
  rw [show ((u_sq + 4 * R * θ) / θ ^ 2) / t = (u_sq / θ + 4 * R) / ‖x - y‖ by
    rw [show ((u_sq + 4 * R * θ) / θ ^ 2) / t = (u_sq + 4 * R * θ) / (θ * (θ * t)) by ring, hθt]
    field_simp]
  refine div_le_div_of_nonneg_right ?_ hxy_pos.le
  have hu_div : u_sq / θ ≤ (1 / θ_min) * (1 + u_sq) :=
    (div_le_div_of_nonneg_left hu hθ_min hθ).trans <|
      (show u_sq / θ_min ≤ (1 + u_sq) / θ_min from
        div_le_div_of_nonneg_right (by linarith) hθ_min.le).trans_eq (by ring)
  linarith [show 4 * R ≤ 4 * R * (1 + u_sq) by nlinarith]

private lemma integrable_p0_sub_mul_kernel {d : ℕ} {R B_z t s : ℝ} {v : Space d → ℝ}
    {K : ℝ → Space d → Space d → ℝ} (hv : Measurable v) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hK : Measurable fun q : ℝ × Space d × Space d => K q.1 q.2.1 q.2.2)
    (hts : 0 < t - s) (_hB_nn : 0 ≤ B_z) {x y : Space d}
    (hbd : ∀ z, ‖z‖ ≤ R → |v z * K s z y| ≤ B_z) :
    Integrable fun z : Space d => p0 (t - s) (x - z) * v z * K s z y := by
  have hm : Measurable fun z : Space d => p0 (t - s) (x - z) * v z * K s z y :=
    ((measurable_p0_pair.comp (measurable_const.prodMk
      (measurable_const.sub measurable_id))).mul hv).mul
      (hK.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  have hdom : Integrable ((Metric.closedBall (0 : Space d) R).indicator fun _ =>
      (2 * Real.pi * (t - s)) ^ (-(d : ℝ) / 2) * B_z) :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ Metric.closedBall (0 : Space d) R
  · have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [indicator_of_mem hz, Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (p0_pos hts _)]
    exact mul_le_mul (p0_le_rpow_max hts (x - z)) (hbd z hzR) (abs_nonneg _)
      (Real.rpow_nonneg (by positivity) _)
  · have hzR : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [indicator_of_notMem hz, hv_supp z hzR, mul_zero, zero_mul, norm_zero]

private lemma duhamel_slice_diff_eq {d : ℕ} {t s : ℝ} {v : Space d → ℝ}
    {K : ℝ → Space d → Space d → ℝ} {x y : Space d}
    (ht : 0 < t) (hst : s < t) (hx_ne : x ≠ y)
    (hf1 : Integrable fun z => p0 (t - s) (x - z) * v z * K s z y)
    (hf2 : Integrable fun z => Real.exp (-(velocityParam t (x - y) ^ 2 * s / 2 +
        velocityParam t (x - y) * ⟪unitDir (x - y), y - z⟫_ℝ)) * v z * K s z y) :
    let θ := velocityParam t (x - y)
    let α := unitDir (x - y)
    (∫ z, p0 (t - s) (x - z) * v z * K s z y) -
        p0 t (x - y) * ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y =
      p0 t (x - y) * ∫ z,
        ((t / (t - s)) ^ ((d : ℝ) / 2) *
          Real.exp (-‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) - 1) *
          (Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y) := by
  intro θ α
  rw [← integral_const_mul, ← integral_sub hf1 (hf2.const_mul _), ← integral_const_mul]
  congr 1 with z
  have hp := p0_sub_eq_mul_exp ht hst hx_ne z; dsimp only at hp
  change p0 (t - s) (x - z) * v z * K s z y - _ = _
  rw [hp, show -(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ +
      ‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) =
      -(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ) + -‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s)) by ring,
    Real.exp_add]; ring

private lemma duhamel_shifted_slice_sqrt_le {d : ℕ} {R M C_K μp θ s : ℝ}
    {v : Space d → ℝ} {K : ℝ → Space d → Space d → ℝ}
    (hvM : ∀ z, |v z| ≤ M) (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s > 0, ∀ z y, ‖y‖ ≤ R →
      |v z * K s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μp * s))
    {α y u : Space d} (hα : ‖α‖ = 1) (hy : ‖y‖ ≤ R) (hs : 0 < s) :
    |Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - (y + (θ * s) • α + Real.sqrt s • u)⟫_ℝ)) *
        v (y + (θ * s) • α + Real.sqrt s • u) *
        K s (y + (θ * s) • α + Real.sqrt s • u) y| ≤
      C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
        Real.exp (μp * s) * Real.exp (-‖u‖ ^ 2 / 2) := by
  set z := y + (θ * s) • α + Real.sqrt s • u
  rw [mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hk : |v z * K s z y| ≤ C_K * M * p0 s (z - y) * Real.exp (μp * s) :=
    (hK_bd s hs z y hy).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvM z) hCK) (p0_pos hs _).le)
      (Real.exp_pos _).le
  calc Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * |v z * K s z y|
      ≤ Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) *
          (C_K * M * p0 s (z - y) * Real.exp (μp * s)) :=
        mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
    _ = C_K * M * Real.exp (μp * s) *
          (Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * p0 s (z - y)) := by ring
    _ = _ := by
        rw [exp_mul_p0_eq_p0_shift hs hα y z, p0_shift_sqrt_eq hs (y + (θ * s) • α) u]; ring

private def r1Const (d : ℕ) (C_K M : ℝ) : ℝ :=
  C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 + 2)

private lemma r1Const_nonneg {d : ℕ} {C_K M : ℝ} (hCK : 0 ≤ C_K) (hM : 0 ≤ M) :
    0 ≤ r1Const d C_K M := by dsimp [r1Const]; positivity

private lemma measurable_r1Cut_prod {d : ℕ} (R θ : ℝ) :
    Measurable fun p : ℝ × Space d =>
      (Iic ((‖p.2‖ ^ 2 + 4 * R * θ) / θ ^ 2)).indicator (fun _ => (1 : ℝ)) p.1 := by
  rw [show (fun p : ℝ × Space d =>
      (Iic ((‖p.2‖ ^ 2 + 4 * R * θ) / θ ^ 2)).indicator (fun _ => (1 : ℝ)) p.1) =
      ({p : ℝ × Space d | p.1 ≤ (‖p.2‖ ^ 2 + 4 * R * θ) / θ ^ 2}).indicator fun _ => (1 : ℝ) by
    ext p; simp [indicator_apply, mem_Iic]]
  exact measurable_const.indicator (measurableSet_le measurable_fst (by fun_prop))

private lemma duhamel_exterior_r1_slice_le {d : ℕ} {R M C_K μp θ_min t s : ℝ}
    {v : Space d → ℝ} {K : ℝ → Space d → Space d → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hv : Measurable v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hK : Measurable fun q : ℝ × Space d × Space d => K q.1 q.2.1 q.2.2) (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s > 0, ∀ z y, ‖y‖ ≤ R →
      |v z * K s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μp * s))
    (hθ_min : 0 < θ_min) {x y : Space d} (hy : ‖y‖ ≤ R)
    (hx_cut : 2 * ((1 / θ_min + 4 * R) * (1 + (2 * (d : ℝ) + 8))) ≤ ‖x - y‖)
    (hxy_pos : 0 < ‖x - y‖) (ht : 0 < t) (hs : 0 < s) (hst : s < t)
    (hθ : θ_min ≤ velocityParam t (x - y)) :
    let θ := velocityParam t (x - y)
    let α := unitDir (x - y)
    |((∫ z, p0 (t - s) (x - z) * v z * K s z y) -
        p0 t (x - y) * ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y)| ≤
      p0 t (x - y) * (r1Const d C_K M * (s / t) * Real.exp (μp * s)) *
        ∫ u : Space d,
          (Iic ((‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2)).indicator (fun _ => (1 : ℝ)) s *
            ((‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * Real.exp (-‖u‖ ^ 2 / 2)) := by
  intro θ α
  have hts : 0 < t - s := sub_pos.mpr hst
  have hx_ne : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hxy_pos)
  have hα : ‖α‖ = 1 := norm_unitDir (sub_ne_zero.mpr hx_ne)
  have hθ_pos : 0 < θ := hθ_min.trans_le hθ
  have hr1_nn : 0 ≤ r1Const d C_K M := r1Const_nonneg hCK hM
  set b : ℝ := (t - s) / t
  have hb_pos : 0 < b := div_pos hts ht
  have hb_le1 : b ≤ 1 := (div_le_one ht).mpr (by linarith)
  have h1_sub_b : 1 - b = s / t := by dsimp [b]; field_simp; ring
  have hb_inv : t / (t - s) = b⁻¹ := by dsimp [b]; rw [inv_div]
  let f2 : Space d → ℝ := fun z =>
    Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y
  have hf1_int : Integrable fun z => p0 (t - s) (x - z) * v z * K s z y :=
    integrable_p0_sub_mul_kernel hv hv_supp hK hts (by positivity) fun z _ =>
      (hK_bd s hs z y hy).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (hvM z) hCK) (p0_le_rpow_max hs (z - y))
          (p0_pos hs _).le (mul_nonneg hCK hM)) (Real.exp_pos _).le
  have hf2_int : Integrable f2 := ((integrable_p0_shift hs y).const_mul _).mono'
    ((measurable_duhamel_integrand hv hK θ α y).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (duhamel_slice_bound hM hvM hv_supp hCK hK_bd hθ_pos.le hα hy hs))
  rw [duhamel_slice_diff_eq ht hst hx_ne hf1_int hf2_int, abs_mul, abs_of_pos (p0_pos ht _)]
  set g_z : Space d → ℝ := fun z => ((t / (t - s)) ^ ((d : ℝ) / 2) *
    Real.exp (-‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) - 1) * f2 z
  rw [integral_change_of_vars_shift_sqrt hs (y + (θ * s) • α) g_z, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hs _)]
  let maj_u : Space d → ℝ := fun u => (r1Const d C_K M * (s / t) * Real.exp (μp * s)) *
    ((Iic ((‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2)).indicator (fun _ => (1 : ℝ)) s *
      ((‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * Real.exp (-‖u‖ ^ 2 / 2)))
  have hmaj_int : Integrable maj_u := by
    have hm : Measurable maj_u := measurable_const.mul
      (((measurable_r1Cut_prod R θ).comp (measurable_const.prodMk measurable_id)).mul (by fun_prop))
    refine ((integrable_poly2_mul_exp_neg_sq (d := d) (δ₁ := 1 / 2) (by norm_num)).const_mul
      (r1Const d C_K M * (s / t) * Real.exp (μp * s))).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    dsimp only [maj_u]
    have hind_nn : 0 ≤ (Iic ((‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2)).indicator (fun _ => (1 : ℝ)) s :=
      indicator_nonneg (fun _ _ => zero_le_one) s
    have hind_le : (Iic ((‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2)).indicator (fun _ => (1 : ℝ)) s ≤
        1 + ‖u‖ ^ 2 :=
      (indicator_le_self' (fun _ _ => zero_le_one) s).trans (by linarith [sq_nonneg ‖u‖])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show -‖u‖ ^ 2 / 2 = -(1 / 2 : ℝ) * ‖u‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hind_le (by positivity)).trans_eq (by ring)) (by positivity)
  have hpt_u : ∀ u : Space d,
      s ^ ((d : ℝ) / 2) * ‖g_z (y + (θ * s) • α + Real.sqrt s • u)‖ ≤ maj_u u := fun u => by
    set z := y + (θ * s) • α + Real.sqrt s • u
    by_cases hz : ‖z‖ ≤ R
    · obtain ⟨_, hs_cut⟩ := support_time_cutoff_le hz hy hR.le hα hθ_pos hs rfl
      have hnorm_shift : ‖(θ * s) • α + (y - z)‖ ^ 2 = s * ‖u‖ ^ 2 := by
        rw [show (θ * s) • α + (y - z) = -(Real.sqrt s • u) by dsimp [z]; abel, norm_neg,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s), mul_pow,
          Real.sq_sqrt hs.le]
      have hf2_le := duhamel_shifted_slice_sqrt_le hvM hCK hK_bd (θ := θ) hα hy hs (u := u)
      have hw_eq : |(t / (t - s)) ^ ((d : ℝ) / 2) *
            Real.exp (-‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) - 1| *
            Real.exp (-‖u‖ ^ 2 / 2) =
          |b ^ (-(d : ℝ) / 2) * Real.exp (-(‖u‖ ^ 2 / 2) / b) - Real.exp (-(‖u‖ ^ 2 / 2))| := by
        rw [← abs_of_pos (Real.exp_pos (-‖u‖ ^ 2 / 2)), ← abs_mul, sub_mul, one_mul,
          hb_inv, Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le, hnorm_shift,
          mul_assoc, ← Real.exp_add]
        have hts_ne : t - s ≠ 0 := hts.ne'
        have ht_ne : t ≠ 0 := ht.ne'
        congr 2
        · congr 1
          · congr 1; ring
          · congr 1; dsimp [b]; field_simp; ring
        · congr 1; ring
      have hcase : (1 / 2 ≤ b ∧ ‖u‖ ^ 2 / 2 ≤ (d : ℝ) + 4) ∨ ((d : ℝ) + 4 < ‖u‖ ^ 2 / 2) := by
        rcases le_or_gt (‖u‖ ^ 2 / 2) ((d : ℝ) + 4) with hA | hA
        · refine Or.inl ⟨?_, hA⟩
          have hnum : (1 / θ_min + 4 * R) * (1 + ‖u‖ ^ 2) ≤
              (1 / θ_min + 4 * R) * (1 + (2 * (d : ℝ) + 8)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hs_t : s / t ≤ 1 / 2 := (div_le_div_of_nonneg_right hs_cut ht.le).trans <|
            (cutoff_ratio_le_norm hR hθ_min ht hxy_pos hθ (sq_nonneg ‖u‖)).trans <|
            (div_le_div_of_nonneg_right hnum hxy_pos.le).trans
              ((div_le_iff₀ hxy_pos).mpr (by linarith))
          linarith [h1_sub_b]
        · exact Or.inr hA
      have hw_bd := abs_weight_sub_exp_le (d := d) (A := ‖u‖ ^ 2 / 2)
        (by positivity) hb_pos hb_le1 hcase
      rw [h1_sub_b] at hw_bd
      have hsr_cancel : s ^ ((d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) = 1 := by
        rw [neg_div, Real.rpow_neg hs.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs _).ne']
      dsimp only [g_z, maj_u]
      rw [indicator_of_mem (hs_cut : s ∈ Iic _), one_mul, Real.norm_eq_abs, abs_mul]
      calc s ^ ((d : ℝ) / 2) * (|(t / (t - s)) ^ ((d : ℝ) / 2) *
              Real.exp (-‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) - 1| * |f2 z|)
          ≤ s ^ ((d : ℝ) / 2) * (|(t / (t - s)) ^ ((d : ℝ) / 2) *
              Real.exp (-‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) - 1| *
              (C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
                Real.exp (μp * s) * Real.exp (-‖u‖ ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hf2_le (abs_nonneg _)) (Real.rpow_nonneg hs.le _)
        _ = (s ^ ((d : ℝ) / 2) * s ^ (-(d : ℝ) / 2)) *
              (C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (μp * s)) *
              (|(t / (t - s)) ^ ((d : ℝ) / 2) *
                Real.exp (-‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))) - 1| *
                Real.exp (-‖u‖ ^ 2 / 2)) := by ring
        _ ≤ 1 * (C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (μp * s)) *
              ((2 : ℝ) ^ ((d : ℝ) / 2 + 2) * (‖u‖ ^ 2 / 2 + (d : ℝ) + 1) *
                Real.exp (-(‖u‖ ^ 2 / 2)) * (s / t)) := by
            rw [hsr_cancel, hw_eq]; exact mul_le_mul_of_nonneg_left hw_bd (by positivity)
        _ = _ := by dsimp [r1Const]; rw [show -(‖u‖ ^ 2 / 2) = -‖u‖ ^ 2 / 2 by ring]; ring
    · push Not at hz; dsimp only [g_z, f2, maj_u]
      rw [hv_supp z hz, mul_zero, zero_mul, mul_zero, norm_zero, mul_zero]
      have := indicator_nonneg (s := Iic ((‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2))
        (fun _ _ => zero_le_one (α := ℝ)) s; positivity
  have hsr_pos : 0 < s ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hs _
  have hint_le := norm_integral_le_of_norm_le (hmaj_int.const_mul (s ^ ((d : ℝ) / 2))⁻¹)
    (ae_of_all _ fun u => (le_inv_mul_iff₀ hsr_pos).mpr (hpt_u u))
  rw [Real.norm_eq_abs, integral_const_mul] at hint_le
  have hm := mul_le_mul_of_nonneg_left hint_le hsr_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hsr_pos.ne', one_mul] at hm
  refine (mul_le_mul_of_nonneg_left hm (p0_pos ht (x - y)).le).trans_eq ?_
  dsimp only [maj_u]; rw [integral_const_mul]; ring

private lemma duhamel_exterior_r2_slice_le {d : ℕ} {R M C_K μp δ₂ θ_min s : ℝ}
    {v : Space d → ℝ} {K : ℝ → Space d → Space d → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s > 0, ∀ z y, ‖y‖ ≤ R →
      |v z * K s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μp * s))
    (hδ₂ : 0 < δ₂) (_hδ₂_lt : δ₂ ≤ 1 / 4) (hθ_min : 0 < θ_min)
    (hgap : ∀ θ ≥ θ_min, δ₂ * θ ^ 2 ≤ (1 / 2 - δ₂) * θ ^ 2 - μp)
    {θ : ℝ} {α y : Space d} (hθ : θ_min ≤ θ) (hα : ‖α‖ = 1) (hy : ‖y‖ ≤ R) (hs : 0 < s) :
    |∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y| ≤
      (C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * (∫ u : Space d, Real.exp (-δ₂ * ‖u‖ ^ 2)) *
        Real.exp (4 * (1 / 2 - δ₂) * R * θ)) * Real.exp (-(δ₂ * θ ^ 2) * s) := by
  have hθ_pos : 0 < θ := hθ_min.trans_le hθ
  set lam_star : ℝ := 1 / 2 - δ₂
  let f2 : Space d → ℝ := fun z =>
    Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y
  rw [integral_change_of_vars_shift_sqrt hs (y + (θ * s) • α) f2,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _)]
  have hsr_pos : 0 < s ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hs _
  let B_s : ℝ := C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (4 * lam_star * R * θ) *
    Real.exp (-(δ₂ * θ ^ 2) * s)
  have hpt : ∀ u : Space d,
      s ^ ((d : ℝ) / 2) * ‖f2 (y + (θ * s) • α + Real.sqrt s • u)‖ ≤
        B_s * Real.exp (-δ₂ * ‖u‖ ^ 2) := fun u => by
    set z := y + (θ * s) • α + Real.sqrt s • u
    by_cases hz : ‖z‖ ≤ R
    · obtain ⟨_, hs_cut⟩ := support_time_cutoff_le hz hy hR.le hα hθ_pos hs rfl
      have hu_lb : θ ^ 2 * s - 4 * R * θ ≤ ‖u‖ ^ 2 := by
        linarith [(le_div_iff₀ (sq_pos_of_pos hθ_pos)).mp hs_cut]
      have hsr_cancel : s ^ ((d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) = 1 := by
        rw [neg_div, Real.rpow_neg hs.le, mul_inv_cancel₀ hsr_pos.ne']
      have hexp_chernov : Real.exp (μp * s) * Real.exp (-‖u‖ ^ 2 / 2) ≤
          Real.exp (4 * lam_star * R * θ) * Real.exp (-(δ₂ * θ ^ 2) * s) *
            Real.exp (-δ₂ * ‖u‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : -lam_star * ‖u‖ ^ 2 ≤ -lam_star * (θ ^ 2 * s - 4 * R * θ) :=
          mul_le_mul_of_nonpos_left hu_lb (by dsimp [lam_star]; linarith)
        have h2 : (μp - lam_star * θ ^ 2) * s ≤ -(δ₂ * θ ^ 2) * s :=
          mul_le_mul_of_nonneg_right (by linarith [hgap θ hθ]) hs.le
        linarith [show -‖u‖ ^ 2 / 2 = -lam_star * ‖u‖ ^ 2 - δ₂ * ‖u‖ ^ 2 by dsimp [lam_star]; ring]
      have hf2_le := duhamel_shifted_slice_sqrt_le hvM hCK hK_bd (θ := θ) hα hy hs (u := u)
      rw [Real.norm_eq_abs]
      calc s ^ ((d : ℝ) / 2) * |f2 z|
          ≤ s ^ ((d : ℝ) / 2) * (C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
              s ^ (-(d : ℝ) / 2) * Real.exp (μp * s) * Real.exp (-‖u‖ ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hf2_le hsr_pos.le
        _ = (s ^ ((d : ℝ) / 2) * s ^ (-(d : ℝ) / 2)) *
              (C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
              (Real.exp (μp * s) * Real.exp (-‖u‖ ^ 2 / 2)) := by ring
        _ ≤ 1 * (C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
              (Real.exp (4 * lam_star * R * θ) * Real.exp (-(δ₂ * θ ^ 2) * s) *
                Real.exp (-δ₂ * ‖u‖ ^ 2)) := by
            rw [hsr_cancel]; exact mul_le_mul_of_nonneg_left hexp_chernov (by positivity)
        _ = B_s * Real.exp (-δ₂ * ‖u‖ ^ 2) := by dsimp [B_s]; ring
    · push Not at hz; dsimp only [f2, B_s]
      rw [hv_supp z hz, mul_zero, zero_mul, norm_zero, mul_zero]; positivity
  have hint_le := norm_integral_le_of_norm_le
    (((integrable_exp_neg_mul_norm_sq hδ₂).const_mul B_s).const_mul (s ^ ((d : ℝ) / 2))⁻¹)
    (ae_of_all _ fun u => (le_inv_mul_iff₀ hsr_pos).mpr (hpt u))
  rw [Real.norm_eq_abs, integral_const_mul] at hint_le
  have hm := mul_le_mul_of_nonneg_left hint_le hsr_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hsr_pos.ne', one_mul] at hm
  refine hm.trans_eq ?_; dsimp only [B_s]; rw [integral_const_mul]; ring

private lemma exp_neg_le_inv {w : ℝ} (hw : 0 < w) : Real.exp (-w) ≤ w⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ hw (by linarith only [Real.add_one_le_exp w])

private lemma integral_Ioc_exp_mul {μp s₀ : ℝ} (hμp : 0 < μp) (hs₀ : 0 < s₀) :
    ∫ s in Ioc 0 s₀, Real.exp (μp * s) = (Real.exp (μp * s₀) - 1) / μp := by
  rw [← intervalIntegral.integral_of_le hs₀.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Real.exp (μp * s) / μp) (f' := fun s => Real.exp (μp * s))
      (fun s _ => (((hasDerivAt_id s).const_mul μp).exp.div_const μp).congr_deriv
        (by dsimp only [id]; field_simp))
      ((by fun_prop : Continuous fun s => Real.exp (μp * s)).intervalIntegrable 0 s₀),
    mul_zero, Real.exp_zero, sub_div]

private lemma duhamel_exterior_r1_integral_le {d : ℕ} {R M C_K μp δ₁ θ_min t : ℝ}
    {v : Space d → ℝ} {K : ℝ → Space d → Space d → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hv : Measurable v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hK : Measurable fun q : ℝ × Space d × Space d => K q.1 q.2.1 q.2.2) (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s > 0, ∀ z y, ‖y‖ ≤ R →
      |v z * K s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μp * s))
    (hμp_pos : 0 < μp) (hδ₁_pos : 0 < δ₁) (hθ_min : 0 < θ_min)
    (hratio_δ₁ : ∀ θ ≥ θ_min, μp / θ ^ 2 ≤ 1 / 2 - δ₁)
    {x y : Space d} (hy : ‖y‖ ≤ R)
    (hx_cut : 2 * ((1 / θ_min + 4 * R) * (1 + (2 * (d : ℝ) + 8))) ≤ ‖x - y‖)
    (hxy_pos : 0 < ‖x - y‖) (ht : 0 < t) (hθ : θ_min ≤ velocityParam t (x - y)) :
    let θ := velocityParam t (x - y)
    let α := unitDir (x - y)
    let C_exp := μp * (1 / θ_min + 4 * R) * Real.exp (4 * μp * R / θ_min)
    let I_u1 := ∫ u : Space d,
      (‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * (1 + ‖u‖ ^ 2) ^ 2 * Real.exp (-δ₁ * ‖u‖ ^ 2)
    IntegrableOn (fun s => (∫ z, p0 (t - s) (x - z) * v z * K s z y) -
        p0 t (x - y) * ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y)
      (Ioc 0 t) ∧
    |∫ s in Ioc 0 t, ((∫ z, p0 (t - s) (x - z) * v z * K s z y) -
        p0 t (x - y) * ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y)| ≤
      (r1Const d C_K M * ((1 / θ_min + 4 * R) * (C_exp / μp)) * I_u1) *
        p0 t (x - y) * (t / ‖x - y‖ ^ 2) := by
  intro θ α C_exp I_u1
  have hθ_pos : 0 < θ := hθ_min.trans_le hθ
  have hθt : θ * t = ‖x - y‖ := velocityParam_mul_self ht.ne' (x - y)
  have hr1_nn : 0 ≤ r1Const d C_K M := r1Const_nonneg hCK hM
  have hp0_nn : 0 ≤ p0 t (x - y) := (p0_pos ht (x - y)).le
  let g1 : ℝ → ℝ := fun s => ∫ z, p0 (t - s) (x - z) * v z * K s z y
  let g2 : ℝ → ℝ := fun s => ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y
  have hg1_meas : Measurable g1 :=
    (((measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))).mul (hv.comp measurable_snd)).mul
      (hK.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      ).stronglyMeasurable.integral_prod_right.measurable
  have hg2_meas : Measurable g2 :=
    (measurable_duhamel_integrand hv hK θ α y).stronglyMeasurable.integral_prod_right.measurable
  let R1_maj : ℝ → Space d → ℝ := fun s u =>
    p0 t (x - y) * (r1Const d C_K M * (s / t) * Real.exp (μp * s)) *
      ((Iic ((‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2)).indicator (fun _ => (1 : ℝ)) s *
        ((‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * Real.exp (-‖u‖ ^ 2 / 2)))
  have hR1_prod_int : Integrable (Function.uncurry R1_maj)
      ((volume.restrict (Ioc 0 t)).prod volume) := by
    let B_s : ℝ := p0 t (x - y) * (r1Const d C_K M * 1 * Real.exp (μp * t))
    have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hR1_meas : Measurable (Function.uncurry R1_maj) :=
      (by fun_prop : Measurable fun p : ℝ × Space d =>
        p0 t (x - y) * (r1Const d C_K M * (p.1 / t) * Real.exp (μp * p.1))).mul
        ((measurable_r1Cut_prod R θ).mul (by fun_prop))
    refine (((integrable_poly2_mul_exp_neg_sq (d := d) (δ₁ := 1 / 2)
      (by norm_num)).const_mul B_s).comp_snd _).mono' hR1_meas.aestronglyMeasurable ?_
    have hm_set : MeasurableSet {p : ℝ × Space d | 0 < p.1 ∧ p.1 ≤ t} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    have hae_s : ∀ᵐ p ∂((volume.restrict (Ioc 0 t)).prod (volume : Measure (Space d))),
        0 < p.1 ∧ p.1 ≤ t := (Measure.ae_prod_iff_ae_ae hm_set).mpr <|
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ae_of_all _ fun _ => hs
    filter_upwards [hae_s] with p hp; dsimp only [Function.uncurry, R1_maj]
    have hind_nn : 0 ≤ (Iic ((‖p.2‖ ^ 2 + 4 * R * θ) / θ ^ 2)).indicator (fun _ => (1 : ℝ)) p.1 :=
      indicator_nonneg (fun _ _ => zero_le_one) p.1
    have hind_le : (Iic ((‖p.2‖ ^ 2 + 4 * R * θ) / θ ^ 2)).indicator (fun _ => (1 : ℝ)) p.1 ≤
        1 + ‖p.2‖ ^ 2 :=
      (indicator_le_self' (fun _ _ => zero_le_one) p.1).trans (by linarith [sq_nonneg ‖p.2‖])
    have hs_nn : 0 ≤ p.1 / t := div_nonneg hp.1.le ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show -‖p.2‖ ^ 2 / 2 = -(1 / 2 : ℝ) * ‖p.2‖ ^ 2 by ring]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_one ht).mpr hp.2) hr1_nn)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.2 hμp_pos.le))
          (Real.exp_pos _).le (by positivity)) hp0_nn)
      ((mul_le_mul_of_nonneg_right hind_le (by positivity)).trans_eq (by ring))
      (by positivity) (by dsimp [B_s]; positivity)
  have hae_Ioo : ∀ᵐ s ∂volume.restrict (Ioc 0 t), 0 < s ∧ s < t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hs hsIoc
    exact ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 (by simpa using hs)⟩
  have hdiff_ae_le : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      ‖g1 s - p0 t (x - y) * g2 s‖ ≤ ∫ u, R1_maj s u := by
    filter_upwards [hae_Ioo] with s hs; rw [Real.norm_eq_abs]
    refine (duhamel_exterior_r1_slice_le hR hM hv hvM hv_supp hK hCK hK_bd hθ_min hy
      hx_cut hxy_pos ht hs.1 hs.2 hθ).trans_eq ?_
    dsimp only [R1_maj]; rw [integral_const_mul]
  refine ⟨hR1_prod_int.integral_prod_left.mono'
    (hg1_meas.sub (hg2_meas.const_mul _)).aestronglyMeasurable hdiff_ae_le, ?_⟩
  have hle1 := norm_integral_le_of_norm_le hR1_prod_int.integral_prod_left hdiff_ae_le
  rw [Real.norm_eq_abs, ← integral_prod _ hR1_prod_int, integral_prod_symm _ hR1_prod_int] at hle1
  have hinner_s : ∀ u : Space d, ∫ s in Ioc 0 t, R1_maj s u ≤
      (r1Const d C_K M * ((1 / θ_min + 4 * R) * (C_exp / μp)) * p0 t (x - y) *
        (t / ‖x - y‖ ^ 2)) *
        ((‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * (1 + ‖u‖ ^ 2) ^ 2 * Real.exp (-δ₁ * ‖u‖ ^ 2)) := fun u => by
    set s₀ : ℝ := (‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2
    have hs₀_pos : 0 < s₀ := div_pos (by nlinarith [sq_nonneg ‖u‖]) (sq_pos_of_pos hθ_pos)
    have hs0_over_t := cutoff_ratio_le_norm hR hθ_min ht hxy_pos hθ (sq_nonneg ‖u‖)
    let c_u : ℝ := p0 t (x - y) * (r1Const d C_K M * (s₀ / t)) *
      ((‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * Real.exp (-‖u‖ ^ 2 / 2))
    have hc_u_nn : 0 ≤ c_u := by have := hs₀_pos.le; dsimp only [c_u]; positivity
    have hpt_s : ∀ s ∈ Ioc 0 t,
        R1_maj s u ≤ (Ioc 0 s₀).indicator (fun s => c_u * Real.exp (μp * s)) s := fun s hs => by
      by_cases hs_le : s ≤ s₀
      · dsimp only [R1_maj, c_u]
        rw [indicator_of_mem (hs_le : s ∈ Iic s₀), indicator_of_mem (⟨hs.1, hs_le⟩ : s ∈ Ioc 0 s₀),
          one_mul]
        have h1 : r1Const d C_K M * (s / t) ≤ r1Const d C_K M * (s₀ / t) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs_le ht.le) hr1_nn
        calc p0 t (x - y) * (r1Const d C_K M * (s / t) * Real.exp (μp * s)) *
              ((‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * Real.exp (-‖u‖ ^ 2 / 2))
            = p0 t (x - y) * (r1Const d C_K M * (s / t)) *
              ((‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * Real.exp (-‖u‖ ^ 2 / 2) * Real.exp (μp * s)) := by ring
          _ ≤ p0 t (x - y) * (r1Const d C_K M * (s₀ / t)) *
              ((‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * Real.exp (-‖u‖ ^ 2 / 2) * Real.exp (μp * s)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hp0_nn) (by positivity)
          _ = _ := by ring
      · dsimp only [R1_maj]
        rw [indicator_of_notMem (hs_le : s ∉ Iic s₀),
          indicator_of_notMem (fun h : s ∈ Ioc 0 s₀ => hs_le h.2), zero_mul, mul_zero]
    have hmaj_int_all : Integrable ((Ioc 0 s₀).indicator (fun s => c_u * Real.exp (μp * s))) :=
      ((by fun_prop : ContinuousOn (fun s => c_u * Real.exp (μp * s))
        (Icc 0 s₀)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc
    have hR1_u_int : IntegrableOn (fun s => R1_maj s u) (Ioc 0 t) := by
      refine hmaj_int_all.integrableOn.mono' ((by fun_prop : Measurable _).mul
        ((measurable_const.indicator measurableSet_Iic).mul measurable_const)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
      have hnn : 0 ≤ R1_maj s u := by
        dsimp only [R1_maj]
        have := indicator_nonneg (s := Iic s₀) (fun _ _ => zero_le_one (α := ℝ)) s
        have := div_nonneg hs.1.le ht.le; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hpt_s s hs
    have hmono_int : ∫ s in Ioc 0 t, R1_maj s u ≤ c_u * ((Real.exp (μp * s₀) - 1) / μp) :=
      (setIntegral_mono_on hR1_u_int hmaj_int_all.integrableOn measurableSet_Ioc hpt_s).trans <|
        (setIntegral_le_integral hmaj_int_all (ae_of_all _ fun s =>
          indicator_nonneg (fun _ _ => mul_nonneg hc_u_nn (Real.exp_pos _).le) s)).trans_eq <| by
            rw [integral_indicator measurableSet_Ioc, integral_const_mul,
              integral_Ioc_exp_mul hμp_pos hs₀_pos]
    have hexp_cut := exp_cutoff_sub_one_le hμp_pos hδ₁_pos hR hθ_min hθ (sq_nonneg ‖u‖)
      (hratio_δ₁ θ hθ)
    have hC_exp_nn : 0 ≤ C_exp := by
      change 0 ≤ μp * (1 / θ_min + 4 * R) * Real.exp (4 * μp * R / θ_min); positivity
    calc ∫ s in Ioc 0 t, R1_maj s u
        ≤ c_u * ((Real.exp (μp * s₀) - 1) / μp) := hmono_int
      _ ≤ (p0 t (x - y) * (r1Const d C_K M * ((1 / θ_min + 4 * R) * (1 + ‖u‖ ^ 2) / ‖x - y‖)) *
            ((‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * Real.exp (-‖u‖ ^ 2 / 2))) *
            ((C_exp * ((1 + ‖u‖ ^ 2) / θ) * Real.exp ((1 / 2 - δ₁) * ‖u‖ ^ 2)) / μp) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs0_over_t hr1_nn) hp0_nn)
            (by positivity)) (div_le_div_of_nonneg_right hexp_cut hμp_pos.le)
            (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hμp_pos.le hs₀_pos.le)))
              hμp_pos.le) (by positivity)
      _ = (r1Const d C_K M * ((1 / θ_min + 4 * R) * (C_exp / μp)) * p0 t (x - y) *
            ((1 / ‖x - y‖) * (1 / θ))) * ((‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * (1 + ‖u‖ ^ 2) ^ 2 *
            (Real.exp (-‖u‖ ^ 2 / 2) * Real.exp ((1 / 2 - δ₁) * ‖u‖ ^ 2))) := by ring
      _ = _ := by
          rw [show (1 / ‖x - y‖) * (1 / θ) = t / ‖x - y‖ ^ 2 by
            rw [show ‖x - y‖ = θ * t from hθt.symm]; field_simp,
            ← Real.exp_add, show -‖u‖ ^ 2 / 2 + (1 / 2 - δ₁) * ‖u‖ ^ 2 = -δ₁ * ‖u‖ ^ 2 by ring]
  have hle2 := integral_mono hR1_prod_int.swap.integral_prod_left
    ((integrable_poly3_mul_exp_neg_sq (d := d) hδ₁_pos).const_mul _) hinner_s
  rw [integral_const_mul] at hle2
  exact (hle1.trans hle2).trans_eq (by dsimp only [I_u1]; ring)

private lemma duhamel_exterior_r2_integral_le {d : ℕ} {R M C_K μp δ₂ θ_min t : ℝ}
    {v : Space d → ℝ} {K : ℝ → Space d → Space d → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s > 0, ∀ z y, ‖y‖ ≤ R →
      |v z * K s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μp * s))
    (hδ₂ : 0 < δ₂) (hδ₂_le : δ₂ ≤ 1 / 4) (hθ_min : 0 < θ_min)
    (hgap_δ₂ : ∀ θ ≥ θ_min, δ₂ * θ ^ 2 ≤ (1 / 2 - δ₂) * θ ^ 2 - μp)
    {x y : Space d} (hy : ‖y‖ ≤ R) (hx_cut2 : 8 * R / δ₂ ≤ ‖x - y‖)
    (hxy_pos : 0 < ‖x - y‖) (ht : 0 < t) (hθ : θ_min ≤ velocityParam t (x - y)) :
    let θ := velocityParam t (x - y)
    let α := unitDir (x - y)
    let I_u2 := ∫ u : Space d, Real.exp (-δ₂ * ‖u‖ ^ 2)
    p0 t (x - y) * |∫ s in Ioi t,
        ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y| ≤
      (C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * I_u2 * (2 / (δ₂ ^ 2 * θ_min ^ 2))) *
        p0 t (x - y) * (t / ‖x - y‖ ^ 2) := by
  intro θ α I_u2
  have hx_ne : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hxy_pos)
  have hα : ‖α‖ = 1 := norm_unitDir (sub_ne_zero.mpr hx_ne)
  have hθ_pos : 0 < θ := hθ_min.trans_le hθ
  have hθt : θ * t = ‖x - y‖ := velocityParam_mul_self ht.ne' (x - y)
  have hδ₂θ_pos : 0 < δ₂ * θ ^ 2 := mul_pos hδ₂ (sq_pos_of_pos hθ_pos)
  let Pre₂ : ℝ := C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * I_u2 *
    Real.exp (4 * (1 / 2 - δ₂) * R * θ)
  have hle_tail := norm_integral_le_of_norm_le
    ((exp_neg_integrableOn_Ioi t hδ₂θ_pos).const_mul Pre₂)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
      rw [Real.norm_eq_abs]
      exact duhamel_exterior_r2_slice_le hR hM hvM hv_supp hCK hK_bd hδ₂ hδ₂_le
        hθ_min hgap_δ₂ hθ hα hy (ht.trans hs))
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_exp_neg_mul hδ₂θ_pos] at hle_tail
  have hexp_decay : Real.exp (4 * (1 / 2 - δ₂) * R * θ) *
        (Real.exp (-(δ₂ * θ ^ 2) * t) / (δ₂ * θ ^ 2)) ≤
      (2 / (δ₂ ^ 2 * θ_min ^ 2)) * (t / ‖x - y‖ ^ 2) := by
    have hθ2t : θ ^ 2 * t = ‖x - y‖ ^ 2 / t := by
      rw [show ‖x - y‖ = θ * t from hθt.symm]; field_simp
    have h4R : 4 * (1 / 2 - δ₂) * R * θ ≤ 2 * R * θ := by
      have h1 : 4 * (1 / 2 - δ₂) * R * θ = 2 * (R * θ) - 4 * δ₂ * (R * θ) := by ring
      linarith [mul_nonneg hδ₂.le (mul_nonneg hR.le hθ_pos.le)]
    have h2R_le : 2 * R * θ ≤ (δ₂ / 2) * (θ ^ 2 * t) := by
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ₂).mp hx_cut2) hθ_pos.le
      have heq_mul : ‖x - y‖ * δ₂ * θ = δ₂ * (θ ^ 2 * t) := by rw [← hθt]; ring
      linarith only [hmul, heq_mul, mul_nonneg hδ₂.le (mul_nonneg (sq_nonneg θ) ht.le)]
    have hexp_arg : 4 * (1 / 2 - δ₂) * R * θ + -(δ₂ * θ ^ 2) * t ≤
        -((δ₂ / 2) * (‖x - y‖ ^ 2 / t)) := by
      rw [← hθ2t]
      linarith only [h4R, h2R_le, show -(δ₂ * θ ^ 2) * t = -(δ₂ * (θ ^ 2 * t)) by ring]
    have hθ2_inv : (δ₂ * θ ^ 2)⁻¹ ≤ (δ₂ * θ_min ^ 2)⁻¹ :=
      inv_anti₀ (mul_pos hδ₂ (sq_pos_of_pos hθ_min))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ_min.le hθ 2) hδ₂.le)
    calc Real.exp (4 * (1 / 2 - δ₂) * R * θ) * (Real.exp (-(δ₂ * θ ^ 2) * t) / (δ₂ * θ ^ 2))
        = Real.exp (4 * (1 / 2 - δ₂) * R * θ + -(δ₂ * θ ^ 2) * t) * (δ₂ * θ ^ 2)⁻¹ := by
          rw [Real.exp_add]; ring
      _ ≤ Real.exp (-((δ₂ / 2) * (‖x - y‖ ^ 2 / t))) * (δ₂ * θ_min ^ 2)⁻¹ :=
          mul_le_mul (Real.exp_le_exp.mpr hexp_arg) hθ2_inv
            (inv_nonneg.mpr hδ₂θ_pos.le) (Real.exp_pos _).le
      _ ≤ ((δ₂ / 2) * (‖x - y‖ ^ 2 / t))⁻¹ * (δ₂ * θ_min ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (exp_neg_le_inv (by positivity)) (by positivity)
      _ = (2 / (δ₂ ^ 2 * θ_min ^ 2)) * (t / ‖x - y‖ ^ 2) := by field_simp
  have hI_u2_nn : 0 ≤ I_u2 := integral_nonneg fun _ => (Real.exp_pos _).le
  calc p0 t (x - y) * |∫ s in Ioi t,
          ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y|
      ≤ p0 t (x - y) * (Pre₂ * (Real.exp (-(δ₂ * θ ^ 2) * t) / (δ₂ * θ ^ 2))) :=
        mul_le_mul_of_nonneg_left hle_tail (p0_pos ht _).le
    _ = p0 t (x - y) * (C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * I_u2) *
          (Real.exp (4 * (1 / 2 - δ₂) * R * θ) *
            (Real.exp (-(δ₂ * θ ^ 2) * t) / (δ₂ * θ ^ 2))) := by dsimp only [Pre₂]; ring
    _ ≤ p0 t (x - y) * (C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * I_u2) *
          ((2 / (δ₂ ^ 2 * θ_min ^ 2)) * (t / ‖x - y‖ ^ 2)) := by
        have hp_nn : 0 ≤ p0 t (x - y) := (p0_pos ht _).le
        exact mul_le_mul_of_nonneg_left hexp_decay (by positivity)
    _ = _ := by ring

/-- General exterior Duhamel remainder theorem (`\label{tb}`, `\label{er1}`, `\label{tbb20}`):
for any bounded measurable potential `v` supported in `closedBall 0 R`, measurable kernel `K`
satisfying the exponential Gaussian bound `|v(z) K(s, z, y)| ≤ C_K |v(z)| p₀(s, z - y) exp(μ s)`
for `‖y‖ ≤ R`, and `θ_min > 0`, `η > 0` with `2μ + η ≤ θ_min²`, the Duhamel integral on `[0, t]`
agrees with `p₀(t, x - y) * duhamelAmplitude v K θ α y` up to `O(p₀(t, x - y) * t / ‖x - y‖²)`
uniformly for `‖y‖ ≤ R`, `‖x‖ ≥ X₀`, and `velocityParam t (x - y) ≥ θ_min`. -/
theorem duhamel_exterior_expansion {d : ℕ} {R M C_K μ θ_min η : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hv : Measurable v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hK : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      K q.1 q.2.1 q.2.2) (hCK : 0 ≤ C_K)
    (hK_bd : ∀ s > 0, ∀ z y, ‖y‖ ≤ R →
      |v z * K s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μ * s))
    (hθ_min : 0 < θ_min) (hη : 0 < η) (hgap : 2 * μ + η ≤ θ_min ^ 2) :
    ∃ X₀ > 0, ∃ C_rem > 0, ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
      0 < t → ‖y‖ ≤ R → X₀ ≤ ‖x‖ → θ_min ≤ velocityParam t (x - y) →
      |(∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * K s z y) -
          p0 t (x - y) * duhamelAmplitude v K (velocityParam t (x - y)) (unitDir (x - y)) y| ≤
        C_rem * p0 t (x - y) * (t / ‖x - y‖ ^ 2) := by
  let η₀ : ℝ := min η (θ_min ^ 2)
  have hη₀_pos : 0 < η₀ := lt_min hη (sq_pos_of_pos hθ_min)
  have hη₀_le_sq : η₀ ≤ θ_min ^ 2 := min_le_right _ _
  have hgap₀ : 2 * μ + η₀ ≤ θ_min ^ 2 := by linarith only [hgap, min_le_left η (θ_min ^ 2)]
  let μp : ℝ := max μ (η₀ / 4)
  have hμp_pos : 0 < μp := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hgapp : 2 * μp + η₀ / 2 ≤ θ_min ^ 2 := by
    rcases le_total μ (η₀ / 4) with h | h
    · have hm : μp = η₀ / 4 := max_eq_right h; linarith only [hm, hη₀_le_sq]
    · have hm : μp = μ := max_eq_left h; linarith only [hm, hgap₀, hη₀_pos]
  have hK_bdp : ∀ s > 0, ∀ z y, ‖y‖ ≤ R →
      |v z * K s z y| ≤ C_K * |v z| * p0 s (z - y) * Real.exp (μp * s) := fun s hs z y hy =>
    (hK_bd s hs z y hy).trans <| mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le))
      (mul_nonneg (mul_nonneg hCK (abs_nonneg _)) (p0_pos hs _).le)
  let δ₁ : ℝ := η₀ / (4 * θ_min ^ 2)
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hratio_δ₁ : ∀ θ ≥ θ_min, μp / θ ^ 2 ≤ 1 / 2 - δ₁ := fun θ hθ =>
    (div_le_div_of_nonneg_left hμp_pos.le (sq_pos_of_pos hθ_min)
      (pow_le_pow_left₀ hθ_min.le hθ 2)).trans <|
      (show μp / θ_min ^ 2 ≤ (θ_min ^ 2 / 2 - η₀ / 4) / θ_min ^ 2 from
        div_le_div_of_nonneg_right (by linarith only [hgapp]) (sq_pos_of_pos hθ_min).le).trans_eq
      (by dsimp [δ₁]; field_simp)
  let δ₂ : ℝ := min (1 / 4) (η₀ / (8 * θ_min ^ 2))
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) (by positivity)
  have hδ₂_le : δ₂ ≤ 1 / 4 := min_le_left _ _
  have hgap_δ₂ : ∀ θ ≥ θ_min, δ₂ * θ ^ 2 ≤ (1 / 2 - δ₂) * θ ^ 2 - μp := fun θ hθ => by
    have h2δ₂ : 2 * δ₂ ≤ δ₁ := (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two).trans_eq
      (by dsimp [δ₁]; ring)
    have hmul := (div_le_iff₀ (sq_pos_of_pos (hθ_min.trans_le hθ))).mp <|
      (hratio_δ₁ θ hθ).trans (show 1 / 2 - δ₁ ≤ 1 / 2 - 2 * δ₂ by linarith only [h2δ₂])
    linarith [show (1 / 2 - 2 * δ₂) * θ ^ 2 = (1 / 2 - δ₂) * θ ^ 2 - δ₂ * θ ^ 2 by ring]
  let cut1 : ℝ := 2 * ((1 / θ_min + 4 * R) * (1 + (2 * (d : ℝ) + 8)))
  let cut2 : ℝ := 8 * R / δ₂
  let X₀ : ℝ := R + max cut1 cut2 + 1
  have hcut_nn : 0 ≤ max cut1 cut2 := le_max_of_le_right (by dsimp [cut2]; positivity)
  have hX₀_pos : 0 < X₀ := by dsimp [X₀]; linarith
  let C_exp : ℝ := μp * (1 / θ_min + 4 * R) * Real.exp (4 * μp * R / θ_min)
  let I_u1 : ℝ := ∫ u : Space d,
    (‖u‖ ^ 2 / 2 + (d : ℝ) + 1) * (1 + ‖u‖ ^ 2) ^ 2 * Real.exp (-δ₁ * ‖u‖ ^ 2)
  let I_u2 : ℝ := ∫ u : Space d, Real.exp (-δ₂ * ‖u‖ ^ 2)
  let C₁ : ℝ := r1Const d C_K M * ((1 / θ_min + 4 * R) * (C_exp / μp)) * I_u1
  let C₂ : ℝ := C_K * M * (2 * Real.pi) ^ (-(d : ℝ) / 2) * I_u2 * (2 / (δ₂ ^ 2 * θ_min ^ 2))
  let C_rem : ℝ := C₁ + C₂ + 1
  have hI_u1_nn : 0 ≤ I_u1 := integral_nonneg fun _ => by positivity
  have hI_u2_nn : 0 ≤ I_u2 := integral_nonneg fun _ => (Real.exp_pos _).le
  have hC_exp_nn : 0 ≤ C_exp := by dsimp [C_exp]; positivity
  have hr1_nn : 0 ≤ r1Const d C_K M := r1Const_nonneg hCK hM
  have hC_rem_pos : 0 < C_rem := by
    have h1 : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have h2 : 0 ≤ C₂ := by dsimp [C₂]; positivity
    dsimp [C_rem]; linarith
  refine ⟨X₀, hX₀_pos, C_rem, hC_rem_pos, fun {t x y} ht hy hx hθ => ?_⟩
  have hxy_lb : max cut1 cut2 + 1 ≤ ‖x - y‖ := by
    have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
    dsimp [X₀] at hx; linarith
  have hxy_pos : 0 < ‖x - y‖ := by linarith
  have hx_ne : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hxy_pos)
  set θ := velocityParam t (x - y); set α := unitDir (x - y)
  have hα : ‖α‖ = 1 := norm_unitDir (sub_ne_zero.mpr hx_ne)
  obtain ⟨hint_g2_Ioi, _⟩ := duhamelAmplitude_truncation_bound hR hM hv hvM hv_supp hK hCK hK_bdp
    hθ_min (by linarith only [hgapp, hη₀_pos]) hθ hα hy ht.le
  obtain ⟨hdiff_int, hr1_bd⟩ := duhamel_exterior_r1_integral_le hR hM hv hvM hv_supp hK hCK hK_bdp
    hμp_pos hδ₁_pos hθ_min hratio_δ₁ hy ((le_max_left cut1 cut2).trans (by linarith))
    hxy_pos ht hθ
  have hr2_bd := duhamel_exterior_r2_integral_le hR hM hvM hv_supp hCK hK_bdp hδ₂_pos hδ₂_le
    hθ_min hgap_δ₂ hy ((le_max_right cut1 cut2).trans (by linarith)) hxy_pos ht hθ
  let g1 : ℝ → ℝ := fun s => ∫ z, p0 (t - s) (x - z) * v z * K s z y
  let g2 : ℝ → ℝ := fun s => ∫ z, Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ)) * v z * K s z y
  have hg2_Ioc : IntegrableOn g2 (Ioc 0 t) := hint_g2_Ioi.mono_set Ioc_subset_Ioi_self
  have hg1_Ioc : IntegrableOn g1 (Ioc 0 t) :=
    (hdiff_int.add (hg2_Ioc.const_mul (p0 t (x - y)))).congr_fun
      (fun s _ => by simp only [Pi.add_apply]; dsimp only [g1, g2, θ, α]; ring) measurableSet_Ioc
  have hdecomp : (∫ s in (0 : ℝ)..t, g1 s) - p0 t (x - y) * duhamelAmplitude v K θ α y =
      (∫ s in Ioc 0 t, (g1 s - p0 t (x - y) * g2 s)) - p0 t (x - y) * ∫ s in Ioi t, g2 s := by
    rw [intervalIntegral.integral_of_le ht.le, duhamelAmplitude_def,
      show Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t from (Ioc_union_Ioi_eq_Ioi ht.le).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg2_Ioc
        (hint_g2_Ioi.mono_set (Ioi_subset_Ioi ht.le)),
      integral_sub hg1_Ioc (hg2_Ioc.const_mul _), integral_const_mul]; ring
  calc |(∫ s in (0 : ℝ)..t, g1 s) - p0 t (x - y) * duhamelAmplitude v K θ α y|
      ≤ |∫ s in Ioc 0 t, (g1 s - p0 t (x - y) * g2 s)| +
          p0 t (x - y) * |∫ s in Ioi t, g2 s| := by
        rw [hdecomp]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos (p0_pos ht _)]
    _ ≤ C₁ * p0 t (x - y) * (t / ‖x - y‖ ^ 2) + C₂ * p0 t (x - y) * (t / ‖x - y‖ ^ 2) :=
        add_le_add hr1_bd hr2_bd
    _ ≤ C_rem * p0 t (x - y) * (t / ‖x - y‖ ^ 2) := by
        have hp_nn : 0 ≤ p0 t (x - y) * (t / ‖x - y‖ ^ 2) := by
          have := (p0_pos ht (x - y)).le; positivity
        dsimp [C_rem]; nlinarith

end Papers.arxiv_2106_13307
