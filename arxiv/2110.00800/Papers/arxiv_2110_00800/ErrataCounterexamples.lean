module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Papers.arxiv_2110_00800.Defs
public import Papers.arxiv_2110_00800.NonConvexScore
public import Papers.arxiv_2110_00800.StepSize

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Source Discrepancies

Genuine canonical-carrier counterexamples for four mathematical errata in Qiang Li and Hoi-To
Wai, *"State Dependent Performative Prediction with Stochastic Approximation"*
(`arXiv:2110.00800v1`):

1. `erratum_off_diagonal_poisson_impossible` (`\label{ass:poisson}`,
   `main.tex:370-375`): Assumptions 1–6 and a bounded diagonal Poisson solution hold, yet no
   off-diagonal `IsFullPoissonSolution` exists.
2. `erratum_unbounded_poisson_solution` (`\label{eq:corr}`, `main.tex:403-406`): Assumptions 1–6
   (with `IsFullPoissonSolution`, `L_PH = 0`) hold, yet no Poisson solution satisfies
   `HasLocallyBoundedPoisson`.
3. `erratum_paper_barDelta_and_bdDelta_fail` (`\label{lem:bdd}`, `main.tex:558-566, 1146,
1152-1154`): an admissible constant step size
   and nonnegative `Δ k` satisfy `\label{eq:lem5}` for all `k ≥ 1`, yet exceed both verbatim
   `paperBarDelta` and `\label{eq:bdDelta}` for large `k`.
4. `erratum_cor_ncvx_counterexample_unbounded_below` and
   `erratum_cor_ncvx_counterexample_no_grad_bias_upper_bound` (`\label{cor:ncvx}`,
   `main.tex:482-488`): controlled Markov SA models satisfying all listed Corollary 1 hypotheses
   with `c₀ = 0` whose expected squared gradient norm stays `1` for all `K ≥ 1`, demonstrating
   the necessity of `BddBelow (Set.range V)` and `\label{eq:a2}` (`HasGradBiasUpperBound`).

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter Finset MeasureTheory ProbabilityTheory Performative Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Shared private helpers -/

section Helpers

private lemma isProbabilityMeasure_two_dirac {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x y : ℝ) :
    IsProbabilityMeasure
      (ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) :=
  ⟨by simp [← ENNReal.ofReal_add ha hb, hab]⟩

private lemma integral_two_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) (f : ℝ → E) :
    ∫ z, f z ∂(ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) =
      a • f x + b • f y := by
  have hix : Integrable f (ENNReal.ofReal a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hiy : Integrable f (ENNReal.ofReal b • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hix hiy, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private lemma integrable_two_dirac {E : Type*} [NormedAddCommGroup E]
    (a b x y : ℝ) (f : ℝ → E) :
    Integrable f (ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma isStronglyConvexLoss_quad_linear (c : ℝ → ℝ) :
    IsStronglyConvexLoss 1 (fun θ z ↦ θ ^ 2 / 2 + θ * c z) (fun θ z ↦ θ + c z) := by
  rw [isStronglyConvexLoss_iff]
  refine ⟨by norm_num, fun θ z ↦ ?_, fun z ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · have hsq : HasDerivAt (fun θ' : ℝ ↦ θ' ^ 2 / 2) θ θ := by
      have hmul : HasDerivAt (fun θ' : ℝ ↦ θ' * θ' / 2) ((1 * θ + θ * 1) / 2) θ :=
        ((hasDerivAt_id θ).mul (hasDerivAt_id θ)).div_const 2
      simpa only [show (fun θ' : ℝ ↦ θ' * θ' / 2) = fun θ' ↦ θ' ^ 2 / 2 by ext x; ring,
        show (1 * θ + θ * 1) / 2 = θ by ring] using hmul
    have h1 : HasDerivAt (fun θ' : ℝ ↦ θ' ^ 2 / 2 + θ' * c z) (θ + 1 * c z) θ :=
      hsq.add ((hasDerivAt_id θ).mul_const (c z))
    rw [one_mul] at h1
    exact h1.hasFDerivAt.congr_fderiv (by ext; simp)
  · simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hsub : a = 1 - b := by linarith
    subst hsub; nlinarith

private lemma measurable_two_dirac_kernel {α : Type*} [MeasurableSpace α]
    {w₁ w₂ f g : α → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a : α ↦
      ENNReal.ofReal (w₁ a) • Measure.dirac (f a) +
        ENNReal.ofReal (w₂ a) • Measure.dirac (g a) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hdir : ∀ {h : α → ℝ}, Measurable h → Measurable fun a : α ↦ Measure.dirac (h a) s :=
    fun {h} hh ↦ by
      rw [show (fun a : α ↦ Measure.dirac (h a) s) = (s.indicator 1) ∘ h from
        funext fun a ↦ Measure.dirac_apply' (h a) hs]
      exact (measurable_const.indicator hs).comp hh
  have heq : (fun a : α ↦ (ENNReal.ofReal (w₁ a) • Measure.dirac (f a) +
      ENNReal.ofReal (w₂ a) • Measure.dirac (g a)) s) =
      fun a ↦ ENNReal.ofReal (w₁ a) * Measure.dirac (f a) s +
        ENNReal.ofReal (w₂ a) * Measure.dirac (g a) s := by ext a; simp
  rw [heq]; exact (hw₁.ennreal_ofReal.mul (hdir hf)).add (hw₂.ennreal_ofReal.mul (hdir hg))

private lemma wassersteinEDist_two_dirac_zero_one {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    TauCeti.wassersteinEDist 1
      (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac 1)
      (ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ) + ENNReal.ofReal q • Measure.dirac 1) ≤
      ENNReal.ofReal |p - q| := by
  let a00 := min (1 - p) (1 - q); let a11 := min p q
  let a01 := max 0 (q - p); let a10 := max 0 (p - q)
  have ha00 : 0 ≤ a00 := le_min (by linarith) (by linarith)
  have ha11 : 0 ≤ a11 := le_min hp0 hq0
  have ha01 : 0 ≤ a01 := le_max_left _ _; have ha10 : 0 ≤ a10 := le_max_left _ _
  have hmm : ∀ u v : ℝ, min u v + max 0 (u - v) = u := fun u v ↦ by
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  let π : Measure (ℝ × ℝ) :=
    (ENNReal.ofReal a00 • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
      ENNReal.ofReal a11 • Measure.dirac ((1 : ℝ), (1 : ℝ))) +
    (ENNReal.ofReal a01 • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
      ENNReal.ofReal a10 • Measure.dirac ((1 : ℝ), (0 : ℝ)))
  have hcomb : ∀ (c1 c2 c3 c4 : ℝ), 0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 → 0 ≤ c4 →
      (ENNReal.ofReal c1 • Measure.dirac (0 : ℝ) + ENNReal.ofReal c2 • Measure.dirac 1) +
        (ENNReal.ofReal c3 • Measure.dirac 0 + ENNReal.ofReal c4 • Measure.dirac 1) =
      ENNReal.ofReal (c1 + c3) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (c2 + c4) • Measure.dirac 1 := fun c1 c2 c3 c4 h1 h2 h3 h4 ↦ by
    rw [ENNReal.ofReal_add h1 h3, ENNReal.ofReal_add h2 h4, add_smul, add_smul]; abel
  have hfst : π.map Prod.fst =
      ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac 1 := by
    simp only [π, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
    have h01 : a00 + a01 = 1 - p := by
      simpa only [show (1 - p) - (1 - q) = q - p by ring] using hmm (1 - p) (1 - q)
    rw [hcomb _ _ _ _ ha00 ha11 ha01 ha10, h01, hmm p q]
  have hsnd : π.map Prod.snd =
      ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ) + ENNReal.ofReal q • Measure.dirac 1 := by
    simp only [π, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd]
    have h10 : a00 + a10 = 1 - q := by
      simpa only [min_comm (1 - q) (1 - p), show (1 - q) - (1 - p) = p - q by ring] using
        hmm (1 - q) (1 - p)
    have h01' : a11 + a01 = q := by simpa only [min_comm q p] using hmm q p
    rw [add_comm (ENNReal.ofReal a01 • Measure.dirac (1 : ℝ)), hcomb _ _ _ _ ha00 ha11 ha10 ha01,
      h10, h01']
  have hd : Measurable fun r : ℝ × ℝ ↦ edist r.1 r.2 := continuous_edist.measurable
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral hd one_ne_zero ENNReal.one_ne_top
    ⟨hfst, hsnd⟩
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine hle.trans_eq ?_
  have hd01 : edist (0 : ℝ) 1 = 1 := by rw [edist_dist, Real.dist_eq]; norm_num
  have hd10 : edist (1 : ℝ) 0 = 1 := by rw [edist_dist, Real.dist_eq]; norm_num
  have habs : a01 + a10 = |p - q| := by
    dsimp only [a01, a10]; rcases le_total p q with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      ring
  simp only [π, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hd,
    edist_self, hd01, hd10, mul_zero, mul_one, zero_add, smul_eq_mul]
  rw [← ENNReal.ofReal_add ha01 ha10, habs]

end Helpers

/-! ### 1. Erratum 1: Off-diagonal Poisson equation over-constraint -/

section Erratum1

private def clamp01 (z : ℝ) : ℝ := max 0 (min 1 z)

private lemma abs_clamp01_sub_le (z z' : ℝ) : |clamp01 z - clamp01 z'| ≤ |z - z'| := by
  rw [clamp01, clamp01, max_comm 0 (min 1 z), max_comm 0 (min 1 z')]
  refine (abs_max_sub_max_le_abs (min 1 z) (min 1 z') 0).trans ?_
  rcases le_total 1 z with h1 | h1 <;> rcases le_total 1 z' with h2 | h2
  · simp [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp [min_eq_right h1, min_eq_right h2]

private def err1Beta (θ : ℝ) : ℝ := 1 / 2 + (1 / 8) / (1 + θ ^ 2)
private def err1Pi (θ : ℝ) : ℝ := 2 * (1 + θ ^ 2) / (6 * (1 + θ ^ 2) + 1)

private lemma err1Beta_bounds (θ : ℝ) : 0 ≤ err1Beta θ ∧ err1Beta θ ≤ 1 := by
  dsimp only [err1Beta]
  have hdiv : (1 / 8 : ℝ) / (1 + θ ^ 2) ≤ 1 / 8 := div_le_self (by norm_num) (by nlinarith)
  have hpos : (0 : ℝ) ≤ (1 / 8) / (1 + θ ^ 2) := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma err1Pi_bounds (θ : ℝ) : 0 ≤ err1Pi θ ∧ err1Pi θ ≤ 1 / 3 := by
  dsimp only [err1Pi]
  exact ⟨by positivity, (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * (1 + θ ^ 2) + 1)).mpr
    (by nlinarith)⟩

private lemma err1Pi_mul_beta_rel (θ : ℝ) : (1 + 4 * err1Beta θ) * err1Pi θ = 1 := by
  dsimp only [err1Beta, err1Pi]
  have h1 : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (6 * (1 + θ ^ 2) + 1 : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]; ring

private lemma abs_err1Pi_sub_le (θ θ' : ℝ) : |err1Pi θ - err1Pi θ'| ≤ (1 / 21) * |θ - θ'| := by
  dsimp only [err1Pi]
  have hd1 : (0 : ℝ) < 6 * (1 + θ ^ 2) + 1 := by positivity
  have hd2 : (0 : ℝ) < 6 * (1 + θ' ^ 2) + 1 := by positivity
  have hdiff :
      2 * (1 + θ ^ 2) / (6 * (1 + θ ^ 2) + 1) - 2 * (1 + θ' ^ 2) / (6 * (1 + θ' ^ 2) + 1) =
        2 * (θ - θ') * (θ + θ') / ((6 * (1 + θ ^ 2) + 1) * (6 * (1 + θ' ^ 2) + 1)) := by
    field_simp [hd1.ne', hd2.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (mul_pos hd1 hd2), div_le_iff₀ (mul_pos hd1 hd2)]
  have hsum : |θ + θ'| ≤ |θ| + |θ'| := abs_add_le θ θ'
  have hθ : 2 * |θ| ≤ 1 + θ ^ 2 := by nlinarith [sq_abs θ, sq_nonneg (|θ| - 1)]
  have hθ' : 2 * |θ'| ≤ 1 + θ' ^ 2 := by nlinarith [sq_abs θ', sq_nonneg (|θ'| - 1)]
  have hmul : 42 * |θ + θ'| ≤ (6 * (1 + θ ^ 2) + 1) * (6 * (1 + θ' ^ 2) + 1) := by
    nlinarith [sq_nonneg θ, sq_nonneg θ']
  nlinarith [abs_nonneg (θ - θ')]

/-- **Erratum 1 (`\label{ass:poisson}`, `main.tex:370-375`)**:
There exists a concrete controlled Markov model on `E = ℝ`, `Z = ℝ` satisfying all problem
assumptions (Assumptions 1–6, performative stability, locally bounded gradient noise, and a
uniformly bounded, `1/4`-smooth diagonal Poisson solution `IsPoissonSolution`), yet admitting
no off-diagonal two-argument Poisson solution (`IsFullPoissonSolution`). -/
theorem erratum_off_diagonal_poisson_impossible :
    ∃ (D : ℝ → Measure ℝ) (P : Kernel (ℝ × ℝ) ℝ) (ℓ gradL : ℝ → ℝ → ℝ),
      IsMarkovKernel P ∧ (∀ θ : ℝ, IsProbabilityMeasure (D θ)) ∧
      IsStronglyConvexLoss 1 ℓ gradL ∧ IsJointLipschitzGrad 1 gradL ∧
      Performative.IsEpsilonSensitive D (1 / 4) ∧
      (∃ θ_ps : ℝ, Performative.IsPerformativeStable D ℓ θ_ps ∧
        IsLocallyBoundedGradNoise 1 D gradL θ_ps) ∧
      (∃ hatGradL : ℝ → ℝ → ℝ, IsPoissonSolution D P gradL hatGradL ∧
        IsSmoothPoissonKernel (1 / 4) P hatGradL ∧ HasUniformlyBoundedPoisson 4 P hatGradL) ∧
      ¬ ∃ hatGradL : ℝ → ℝ → ℝ, IsFullPoissonSolution D P gradL hatGradL := by
  let D : ℝ → Measure ℝ := fun θ ↦
    ENNReal.ofReal (1 - err1Pi θ) • Measure.dirac 0 + ENNReal.ofReal (err1Pi θ) • Measure.dirac 1
  let w0 : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ 0 then 3 / 4 else err1Beta p.1
  let w1 : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ 0 then 1 / 4 else 1 - err1Beta p.1
  have hset_m : MeasurableSet {p : ℝ × ℝ | p.2 ≤ 0} :=
    measurableSet_le measurable_snd measurable_const
  have hbeta_m : Measurable (fun p : ℝ × ℝ ↦ err1Beta p.1) := by unfold err1Beta; fun_prop
  let P : Kernel (ℝ × ℝ) ℝ := Kernel.mk
    (fun p ↦ ENNReal.ofReal (w0 p) • Measure.dirac 0 + ENNReal.ofReal (w1 p) • Measure.dirac 1)
    (measurable_two_dirac_kernel (Measurable.ite hset_m measurable_const hbeta_m)
      (Measurable.ite hset_m measurable_const (measurable_const.sub hbeta_m))
      measurable_const measurable_const)
  let ℓ : ℝ → ℝ → ℝ := fun θ z ↦ θ ^ 2 / 2 + θ * clamp01 z
  let gradL : ℝ → ℝ → ℝ := fun θ z ↦ θ + clamp01 z
  have hD_prob : ∀ θ : ℝ, IsProbabilityMeasure (D θ) := fun θ ↦
    isProbabilityMeasure_two_dirac (by linarith [(err1Pi_bounds θ).2]) (err1Pi_bounds θ).1
      (by ring) 0 1
  have hP_markov : IsMarkovKernel P := ⟨fun ⟨θ, z⟩ ↦ by
    simp only [P, Kernel.coe_mk]; by_cases hz : z ≤ 0 <;> simp only [w0, w1, hz, ↓reduceIte]
    · exact isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num) 0 1
    · exact isProbabilityMeasure_two_dirac (err1Beta_bounds θ).1
        (by linarith [(err1Beta_bounds θ).2]) (by ring) 0 1⟩
  have hsc : IsStronglyConvexLoss 1 ℓ gradL := isStronglyConvexLoss_quad_linear clamp01
  have hlip : IsJointLipschitzGrad 1 gradL := by
    rw [isJointLipschitzGrad_iff]; refine ⟨by norm_num, fun θ θ' z z' ↦ ?_⟩
    simp only [gradL, Real.norm_eq_abs, Real.dist_eq, one_mul]
    calc
      |θ + clamp01 z - (θ' + clamp01 z')| = |(θ - θ') + (clamp01 z - clamp01 z')| := by ring_nf
      _ ≤ |θ - θ'| + |clamp01 z - clamp01 z'| := abs_add_le _ _
      _ ≤ |θ - θ'| + |z - z'| := by linarith [abs_clamp01_sub_le z z']
  have hsens : Performative.IsEpsilonSensitive D (1 / 4) := by
    rw [Performative.isEpsilonSensitive_iff]; refine ⟨by norm_num, fun θ θ' ↦ ?_⟩
    refine (wassersteinEDist_two_dirac_zero_one (err1Pi_bounds θ).1
      (by linarith [(err1Pi_bounds θ).2]) (err1Pi_bounds θ').1
      (by linarith [(err1Pi_bounds θ').2])).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.dist_eq]; exact (abs_err1Pi_sub_le θ θ').trans (by nlinarith [abs_nonneg (θ - θ')])
  have hdecGrad : ∀ θ θ' : ℝ, decoupledGrad D gradL θ θ' = θ + err1Pi θ' := fun θ θ' ↦ by
    rw [decoupledGrad_apply, integral_two_dirac (by linarith [(err1Pi_bounds θ').2])
      (err1Pi_bounds θ').1 0 1]
    simp only [gradL, clamp01, smul_eq_mul]; norm_num; ring
  have hps_ex : ∃ θ_ps : ℝ, Performative.IsPerformativeStable D ℓ θ_ps ∧
      IsLocallyBoundedGradNoise 1 D gradL θ_ps := by
    have : ∀ θ : ℝ, IsProbabilityMeasure (D θ) := hD_prob
    obtain ⟨θ_ps, hps, _⟩ := Performative.existsUnique_isPerformativeStable
      (D := D) (ε := 1 / 4) (μ := 1) (L := 1) (ℓ := ℓ) (g := gradL)
      (by norm_num) (by norm_num) hsens (by norm_num) (isStronglyConvexLoss_iff.mp hsc).2.2
      (hlip.hasLipschitzGrad hsc) (fun θ z₁ z₂ ↦ hlip.norm_sub_right_le θ z₁ z₂)
      continuous_edist.measurable (fun θ _ ↦ integrable_two_dirac _ _ 0 1 (ℓ θ))
      (fun θ _ ↦ integrable_two_dirac _ _ 0 1 (gradL θ))
    refine ⟨θ_ps, hps, isLocallyBoundedGradNoise_iff.mpr ⟨by norm_num, fun θ z ↦ ?_⟩⟩
    rw [hdecGrad θ θ_ps]; simp only [gradL, Real.norm_eq_abs, one_mul]
    have ⟨h0, h1⟩ := err1Pi_bounds θ_ps
    have hc0 : 0 ≤ clamp01 z := le_max_left _ _
    have hc1 : clamp01 z ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [show θ + clamp01 z - (θ + err1Pi θ_ps) = clamp01 z - err1Pi θ_ps by ring]
    linarith [abs_le.mpr (⟨by linarith, by linarith⟩ : -1 ≤ clamp01 z - err1Pi θ_ps ∧ _),
      abs_nonneg (θ - θ_ps)]
  let hatGradL : ℝ → ℝ → ℝ := fun θ z ↦ if z ≤ 0 then 0 else 4 * err1Pi θ + clamp01 z - 1
  have hKE_hat : ∀ θ z : ℝ, kernelExpect (sliceKernel P θ) (hatGradL θ) z =
      if z ≤ 0 then err1Pi θ else 5 * err1Pi θ - 1 := fun θ z ↦ by
    rw [kernelExpect_apply, sliceKernel_apply]; simp only [P, Kernel.coe_mk]
    have hh0 : hatGradL θ 0 = 0 := by simp [hatGradL]
    have hh1 : hatGradL θ 1 = 4 * err1Pi θ := by simp [hatGradL, clamp01]
    by_cases hz : z ≤ 0 <;> simp only [w0, w1, hz, ↓reduceIte]
    · rw [integral_two_dirac (by norm_num) (by norm_num) 0 1, hh0, hh1]
      simp only [smul_eq_mul]; ring
    · rw [integral_two_dirac (err1Beta_bounds θ).1 (by linarith [(err1Beta_bounds θ).2]) 0 1,
        hh0, hh1]
      simp only [smul_eq_mul]; linarith [err1Pi_mul_beta_rel θ]
  have hpoiss_diag : IsPoissonSolution D P gradL hatGradL := by
    rw [isPoissonSolution_iff]
    refine ⟨(Measurable.ite hset_m measurable_const
      (by unfold err1Pi clamp01; fun_prop)).stronglyMeasurable, fun θ z ↦ ?_⟩
    rw [hdecGrad θ θ, hKE_hat θ z]; by_cases hz : z ≤ 0
    · have hc0 : clamp01 z = 0 := by
        simp only [clamp01, min_eq_right (hz.trans zero_le_one), max_eq_left hz]
      simp only [gradL, hatGradL, hz, ↓reduceIte, hc0]; ring
    · simp only [gradL, hatGradL, hz, ↓reduceIte]; ring
  have hsmoothP : IsSmoothPoissonKernel (1 / 4) P hatGradL := by
    rw [isSmoothPoissonKernel_iff]; refine ⟨by norm_num, fun θ θ' z ↦ ?_⟩
    rw [hKE_hat θ z, hKE_hat θ' z]; simp only [Real.norm_eq_abs]
    have hlipPi := abs_err1Pi_sub_le θ θ'
    by_cases hz : z ≤ 0 <;> simp only [hz, ↓reduceIte]
    · exact hlipPi.trans (by nlinarith [abs_nonneg (θ - θ')])
    · rw [show 5 * err1Pi θ - 1 - (5 * err1Pi θ' - 1) = 5 * (err1Pi θ - err1Pi θ') by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      nlinarith [abs_nonneg (θ - θ')]
  have hbddP : HasUniformlyBoundedPoisson 4 P hatGradL := by
    rw [hasUniformlyBoundedPoisson_iff]; refine ⟨by norm_num, fun θ z ↦ ?_⟩
    rw [hKE_hat θ z]; simp only [Real.norm_eq_abs]
    have ⟨hp0, hp1⟩ := err1Pi_bounds θ
    have hc0 : 0 ≤ clamp01 z := le_max_left _ _
    have hc1 : clamp01 z ≤ 1 := max_le zero_le_one (min_le_left _ _)
    refine max_le ?_ ?_ <;> by_cases hz : z ≤ 0 <;>
      simp only [hatGradL, hz, ↓reduceIte] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hno_full : ¬ ∃ h : ℝ → ℝ → ℝ, IsFullPoissonSolution D P gradL h := by
    rintro ⟨h, hfull_p⟩
    have heval : ∀ θ : ℝ,
        -err1Pi θ = h 0 0 - ((3 / 4 : ℝ) * h 0 0 + (1 / 4 : ℝ) * h 0 1) := fun θ ↦ by
      have h0 := (isFullPoissonSolution_iff.mp hfull_p).2 θ 0 0
      rw [hdecGrad 0 θ, kernelExpect_apply, sliceKernel_apply] at h0
      simp only [P, Kernel.coe_mk, w0, w1, le_refl, ↓reduceIte, gradL, clamp01] at h0
      rw [integral_two_dirac (by norm_num) (by norm_num) 0 1] at h0
      simp only [smul_eq_mul] at h0; norm_num at h0; linarith
    have heq : err1Pi 0 = err1Pi 1 := by linarith [heval 0, heval 1]
    simp only [err1Pi] at heq; norm_num at heq
  exact ⟨D, P, ℓ, gradL, hP_markov, hD_prob, hsc, hlip, hsens, hps_ex,
    ⟨hatGradL, hpoiss_diag, hsmoothP, hbddP⟩, hno_full⟩

end Erratum1

/-! ### 2. Erratum 2: Unbounded Poisson solution under Assumptions 1–6 -/

section Erratum2

/-- **Erratum 2 (`\label{eq:corr}`, `main.tex:403-406`)**:
There exists a concrete controlled Markov model on `E = ℝ`, `Z = ℝ` satisfying all of
Assumptions 1–6 (including `IsFullPoissonSolution` with `L_PH = 0` and performative stability at
`θ_ps = 0`), for which no Poisson equation solution satisfies the local linear-growth bound
`HasLocallyBoundedPoisson`. -/
theorem erratum_unbounded_poisson_solution :
    ∃ (D : ℝ → Measure ℝ) (P : Kernel (ℝ × ℝ) ℝ) (ℓ gradL : ℝ → ℝ → ℝ),
      IsMarkovKernel P ∧ (∀ θ : ℝ, IsProbabilityMeasure (D θ)) ∧
      IsStronglyConvexLoss 1 ℓ gradL ∧ IsJointLipschitzGrad 1 gradL ∧
      IsLocallyBoundedGradNoise 1 D gradL 0 ∧ Performative.IsEpsilonSensitive D 0 ∧
      Performative.IsPerformativeStable D ℓ 0 ∧
      (∃ hatGradL : ℝ → ℝ → ℝ,
        IsFullPoissonSolution D P gradL hatGradL ∧ IsSmoothPoissonKernel 0 P hatGradL) ∧
      ∀ (hatGradL : ℝ → ℝ → ℝ) (L_hat : ℝ),
        IsPoissonSolution D P gradL hatGradL → ¬ HasLocallyBoundedPoisson L_hat P hatGradL 0 := by
  let D : ℝ → Measure ℝ := fun _ ↦ Measure.dirac 0
  let wKeep : ℝ × ℝ → ℝ := fun p ↦ 1 - (1 + p.2 ^ 2)⁻¹
  let wReset : ℝ × ℝ → ℝ := fun p ↦ (1 + p.2 ^ 2)⁻¹
  let P : Kernel (ℝ × ℝ) ℝ :=
    Kernel.mk
      (fun p ↦ ENNReal.ofReal (wKeep p) • Measure.dirac p.2 +
        ENNReal.ofReal (wReset p) • Measure.dirac 0)
      (measurable_two_dirac_kernel (by unfold wKeep; fun_prop) (by unfold wReset; fun_prop)
        measurable_snd measurable_const)
  let ℓ : ℝ → ℝ → ℝ := fun θ z ↦ θ ^ 2 / 2 - θ * Real.sin z
  let gradL : ℝ → ℝ → ℝ := fun θ z ↦ θ - Real.sin z
  have hw_nn : ∀ z : ℝ, 0 ≤ 1 - (1 + z ^ 2)⁻¹ ∧ 0 ≤ (1 + z ^ 2)⁻¹ := fun z ↦
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith)), by positivity⟩
  have hP_markov : IsMarkovKernel P := ⟨fun ⟨θ, z⟩ ↦ by
    simp only [P, Kernel.coe_mk, wKeep, wReset]
    exact isProbabilityMeasure_two_dirac (hw_nn z).1 (hw_nn z).2 (by ring) z 0⟩
  have hsc : IsStronglyConvexLoss 1 ℓ gradL := by
    have h0 := isStronglyConvexLoss_quad_linear (fun z ↦ -Real.sin z)
    rwa [show (fun θ z ↦ θ ^ 2 / 2 + θ * -Real.sin z) = ℓ by ext; simp [ℓ]; ring,
      show (fun θ z ↦ θ + -Real.sin z) = gradL by ext; simp [gradL]; ring] at h0
  have hlip : IsJointLipschitzGrad 1 gradL := by
    rw [isJointLipschitzGrad_iff]; refine ⟨by norm_num, fun θ θ' z z' ↦ ?_⟩
    simp only [gradL, Real.norm_eq_abs, Real.dist_eq, one_mul]
    calc
      |θ - Real.sin z - (θ' - Real.sin z')|
          = |(θ - θ') - (Real.sin z - Real.sin z')| := by ring_nf
      _ ≤ |θ - θ'| + |Real.sin z - Real.sin z'| := abs_sub _ _
      _ ≤ |θ - θ'| + |z - z'| := by linarith [Real.abs_sin_sub_sin_le z z']
  have hdecGrad : ∀ θ θ' : ℝ, decoupledGrad D gradL θ θ' = θ := fun θ θ' ↦ by
    simp [decoupledGrad_apply, D, gradL]
  have hnoise : IsLocallyBoundedGradNoise 1 D gradL 0 := by
    rw [isLocallyBoundedGradNoise_iff]; refine ⟨by norm_num, fun θ z ↦ ?_⟩
    rw [hdecGrad θ 0]; simp only [gradL, Real.norm_eq_abs, one_mul, sub_zero]
    rw [show θ - Real.sin z - θ = -Real.sin z by ring, abs_neg]
    exact (Real.abs_sin_le_one z).trans (by linarith [abs_nonneg θ])
  have hps : Performative.IsPerformativeStable D ℓ 0 := by
    rw [Performative.isPerformativeStable_iff]; intro θ _
    simp only [decoupledRisk_apply, D, ℓ, integral_dirac, Real.sin_zero, mul_zero, sub_zero]
    norm_num; positivity
  let hatGradL : ℝ → ℝ → ℝ := fun _ z ↦ -(1 + z ^ 2) * Real.sin z
  have hKE_any : ∀ (h : ℝ → ℝ) (θ z : ℝ),
      kernelExpect (sliceKernel P θ) h z =
        (1 - (1 + z ^ 2)⁻¹) * h z + (1 + z ^ 2)⁻¹ * h 0 := fun h θ z ↦ by
    rw [kernelExpect_apply, sliceKernel_apply]; simp only [P, Kernel.coe_mk, wKeep, wReset]
    rw [integral_two_dirac (hw_nn z).1 (hw_nn z).2 z 0]; simp only [smul_eq_mul]
  have hKE_hat : ∀ θ θ' z : ℝ,
      kernelExpect (sliceKernel P θ) (hatGradL θ') z = -(z ^ 2) * Real.sin z := fun θ θ' z ↦ by
    rw [hKE_any]; have hne : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [hatGradL, Real.sin_zero, mul_zero]; field_simp [hne]; ring
  have hfull : IsFullPoissonSolution D P gradL hatGradL := by
    rw [isFullPoissonSolution_iff]
    have hcont : Continuous (Function.uncurry hatGradL) := by unfold hatGradL; fun_prop
    refine ⟨hcont.stronglyMeasurable, fun θ θ' z ↦ ?_⟩
    rw [hdecGrad θ' θ, hKE_hat θ θ' z]; simp only [gradL, hatGradL]; ring
  have hsmooth : IsSmoothPoissonKernel 0 P hatGradL := by
    rw [isSmoothPoissonKernel_iff]
    exact ⟨le_rfl, fun θ θ' z ↦ by rw [hKE_hat θ θ z, hKE_hat θ' θ' z]; simp⟩
  have hno_bdd : ∀ (h : ℝ → ℝ → ℝ) (L_hat : ℝ),
      IsPoissonSolution D P gradL h → ¬ HasLocallyBoundedPoisson L_hat P h 0 := by
    intro h L_hat hpoiss hbdd
    have hformula : ∀ z : ℝ, h 0 z = h 0 0 - (1 + z ^ 2) * Real.sin z := fun z ↦ by
      have hp := (isPoissonSolution_iff.mp hpoiss).2 0 z
      rw [hdecGrad 0 0, hKE_any (h 0) 0 z] at hp; simp only [gradL, zero_sub, sub_zero] at hp
      have hne : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
      have hsimp : (1 + z ^ 2) *
          (h 0 z - ((1 - (1 + z ^ 2)⁻¹) * h 0 z + (1 + z ^ 2)⁻¹ * h 0 0)) = h 0 z - h 0 0 := by
        field_simp [hne]; ring
      linarith [congrArg ((1 + z ^ 2) * ·) hp]
    obtain ⟨n, hn⟩ := exists_nat_gt (L_hat + |h 0 0|)
    let z : ℝ := Real.pi / 2 + (n : ℝ) * (2 * Real.pi)
    have hsin : Real.sin z = 1 := by simp [z, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hle : |h 0 z| ≤ L_hat := by simpa [Real.norm_eq_abs] using hbdd.norm_hatGradL_le 0 z
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hz_ge : (n : ℝ) < z ∧ (1 : ℝ) ≤ z := by dsimp only [z]; constructor <;> nlinarith
    have habs_ge : 1 + z ^ 2 - |h 0 0| ≤ |h 0 z| := by
      rw [hformula z, hsin, mul_one]
      have htri := abs_sub_abs_le_abs_sub (1 + z ^ 2) (h 0 0)
      rw [abs_sub_comm, abs_of_pos (by positivity : (0 : ℝ) < 1 + z ^ 2)] at htri; exact htri
    nlinarith
  exact ⟨D, P, ℓ, gradL, hP_markov, fun _ ↦ inferInstance, hsc, hlip, hnoise,
    Performative.isEpsilonSensitive_const (Measure.dirac (0 : ℝ)), hps,
    ⟨hatGradL, hfull, hsmooth⟩, hno_bdd⟩

end Erratum2

/-! ### 3. Erratum 3: Verbatim Lemma 3 constants fail -/

section Erratum3

private lemma sum_geom_two_Icc {q r : ℝ} (hqr : r ≠ q) (m : ℕ) :
    ∑ s ∈ Finset.Icc 1 m, q ^ (m - s) * r ^ (s - 1) = (r ^ m - q ^ m) / (r - q) := by
  have hne : r - q ≠ 0 := sub_ne_zero.mpr hqr
  induction m with
  | zero => simp
  | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
      have hshift : ∑ s ∈ Finset.Icc 1 m, q ^ (m + 1 - s) * r ^ (s - 1) =
          q * ∑ s ∈ Finset.Icc 1 m, q ^ (m - s) * r ^ (s - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
        rw [show m + 1 - s = (m - s) + 1 by omega, pow_succ']; ring
      rw [hshift, ih]; field_simp [hne]; ring

/-- **Erratum 3 (`\label{lem:bdd}`,
`main.tex:558-566, 1146, 1152-1154`)**:
With `μ̃ = 1`, `L = 1`, `σ = 1`, `L_PH = 3650`, `L_bar = 1`, `L_hat = 100`, admissible constant
step size `γ k = 1 / 15000`, and `Δ k = 3 * (1 - (1499999 / 1500000) ^ k)`, the sequence `Δ`
is nonnegative and satisfies `\label{eq:lem5}` for every `k ≥ 1`, yet for large `k` strictly
exceeds both `paperBarDelta` and the verbatim `\label{eq:bdDelta}` bound.
-/
theorem erratum_paper_barDelta_and_bdDelta_fail :
    let μ_t : ℝ := 1; let L : ℝ := 1; let σ : ℝ := 1
    let L_PH : ℝ := 3650; let L_bar : ℝ := 1; let L_hat : ℝ := 100
    let γ : ℕ → ℝ := fun _ ↦ (1 : ℝ) / 15000
    let ς : ℝ := varsigma (γ 1) μ_t
    let C₁ : ℝ := constC1 ς L_PH L_bar L_hat μ_t
    let C₂ : ℝ := constC2 ς L_PH L_bar
    let C₃ : ℝ := constC3 ς L_PH L_bar L_hat μ_t
    let r : ℝ := (1499999 : ℝ) / 1500000
    let Δ : ℕ → ℝ := fun k ↦ 3 * (1 - r ^ k)
    IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ ∧ (∀ k : ℕ, 0 ≤ Δ k) ∧
    (∀ k : ℕ, 1 ≤ k →
      Δ k ≤ prodFactor γ μ_t 1 k * Δ 0 + ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) * γ k +
        ∑ s ∈ Finset.Icc 1 (k - 1),
          γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) k * (C₂ * Δ s + C₃ * Δ (s - 1)) +
        γ 1 * prodFactor γ μ_t 2 k * (L_hat * (1 + 3 * Δ 0) + γ 1 * (2 * σ ^ 2 + C₁)) +
        3 * γ k * L_hat * Δ (k - 1)) ∧
    ∃ k : ℕ, 1 ≤ k ∧ paperBarDelta (Δ 0) ς L_hat σ C₁ μ_t < Δ k ∧
      prodFactor γ (μ_t / 2) 1 k * Δ 0 +
        fluctuationConst ς L_hat σ C₁ C₃ μ_t (paperBarDelta (Δ 0) ς L_hat σ C₁ μ_t) * γ k <
          Δ k := by
  intro μ_t L σ L_PH L_bar L_hat γ ς C₁ C₂ C₃ r Δ
  let g : ℝ := (1 : ℝ) / 15000; let q : ℝ := 1 - g * μ_t
  have hς_val : ς = 60001 / 60000 := by simp only [ς, varsigma_apply, γ, μ_t]; norm_num
  have hC1_val : C₁ = 60001 / 60000 * 4250 := by
    simp only [C₁, constC1_apply, hς_val, L_PH, L_bar, L_hat, μ_t]; norm_num
  have hC2_val : C₂ = 60001 / 60000 * 7300 := by
    simp only [C₂, constC2_apply, hς_val, L_PH, L_bar]; norm_num
  have hC3_val : C₃ = 60001 / 60000 * 4650 := by
    simp only [C₃, constC3_apply, constC1_apply, hς_val, L_PH, L_bar, L_hat, μ_t]; norm_num
  have hadm : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ :=
    isAdmissibleStepSize_const (by norm_num) (by norm_num) (by simp only [μ_t, L]; norm_num)
      (by rw [hC2_val]; simp only [μ_t]; norm_num)
      (by rw [hC3_val]; simp only [μ_t, L_hat]; norm_num) (by simp only [L_hat]; norm_num)
  have hΔ_nn : ∀ k : ℕ, 0 ≤ Δ k := fun k ↦ by
    have hr1 : r ^ k ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ r) (by norm_num : r ≤ 1)
    dsimp only [Δ]; linarith
  have hΔ0 : Δ 0 = 0 := by simp [Δ]
  have hprod_const : ∀ m n : ℕ, prodFactor γ μ_t m n = q ^ (n + 1 - m) := fun m n ↦ by
    rw [prodFactor_apply]; simp only [γ, Finset.prod_const, Nat.card_Icc]; rfl
  have hrec : ∀ k : ℕ, 1 ≤ k →
      Δ k ≤ prodFactor γ μ_t 1 k * Δ 0 + ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) * γ k +
        ∑ s ∈ Finset.Icc 1 (k - 1),
          γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) k * (C₂ * Δ s + C₃ * Δ (s - 1)) +
        γ 1 * prodFactor γ μ_t 2 k * (L_hat * (1 + 3 * Δ 0) + γ 1 * (2 * σ ^ 2 + C₁)) +
        3 * γ k * L_hat * Δ (k - 1) := by
    intro k hk; let m : ℕ := k - 1
    have hsum_eval : ∑ s ∈ Finset.Icc 1 m, g ^ 2 * q ^ (m - s) * (C₂ * Δ s + C₃ * Δ (s - 1)) =
        3 * g ^ 2 * (C₂ + C₃) * ((1 - q ^ m) / (1 - q)) -
        3 * g ^ 2 * (C₂ * r + C₃) * ((r ^ m - q ^ m) / (r - q)) := by
      have hterm : ∀ s ∈ Finset.Icc 1 m,
          g ^ 2 * q ^ (m - s) * (C₂ * Δ s + C₃ * Δ (s - 1)) =
            3 * g ^ 2 * (C₂ + C₃) * q ^ (m - s) -
            3 * g ^ 2 * (C₂ * r + C₃) * (q ^ (m - s) * r ^ (s - 1)) := fun s hs ↦ by
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have hrs : r ^ s = r * r ^ (s - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hs1]; rw [pow_succ']
        dsimp only [Δ]; rw [hrs]; ring
      have hgeom1 : ∑ s ∈ Finset.Icc 1 m, q ^ (m - s) = (1 - q ^ m) / (1 - q) := by
        simpa using sum_geom_two_Icc (q := q) (r := 1) (by dsimp only [q, g, μ_t]; norm_num) m
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hgeom1, sum_geom_two_Icc (by dsimp only [r, q, g, μ_t]; norm_num) m]
    have hprod_sum :
        ∑ s ∈ Finset.Icc 1 (k - 1),
          γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) k * (C₂ * Δ s + C₃ * Δ (s - 1)) =
        ∑ s ∈ Finset.Icc 1 m, g ^ 2 * q ^ (m - s) * (C₂ * Δ s + C₃ * Δ (s - 1)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [hprod_const (s + 2) k, show k + 1 - (s + 2) = m - s by omega]
    rw [hprod_sum, hsum_eval, hΔ0, mul_zero, zero_add, hprod_const 2 k,
      show k + 1 - 2 = m by omega,
      show Δ k = 3 - 3 * r * r ^ m by
        dsimp only [Δ]; rw [show k = m + 1 by omega, pow_succ']; ring,
      show Δ (k - 1) = 3 - 3 * r ^ m by dsimp only [Δ, m]; ring]
    let c_const := ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) * g +
      3 * g ^ 2 * (C₂ + C₃) / (1 - q) + 9 * g * L_hat - 3
    let c_q := g * (L_hat + g * (2 * σ ^ 2 + C₁)) -
      3 * g ^ 2 * (C₂ + C₃) / (1 - q) + 3 * g ^ 2 * (C₂ * r + C₃) / (r - q)
    let c_r := 3 * r - 9 * g * L_hat - 3 * g ^ 2 * (C₂ * r + C₃) / (r - q)
    have h_const_nn : 0 ≤ c_const := by
      dsimp only [c_const, q, g, μ_t, σ, L_hat]; rw [hC1_val, hC2_val, hC3_val]; norm_num
    have h_q_nn : 0 ≤ c_q := by
      dsimp only [c_q, r, q, g, μ_t, σ, L_hat]; rw [hC1_val, hC2_val, hC3_val]; norm_num
    have h_r_nn : 0 ≤ c_r := by
      dsimp only [c_r, r, q, g, μ_t, L_hat]; rw [hC2_val, hC3_val]; norm_num
    have hqm : 0 ≤ q ^ m := pow_nonneg (by dsimp only [q, g, μ_t]; norm_num) m
    have hrm : 0 ≤ r ^ m := pow_nonneg (by dsimp only [r]; norm_num) m
    have hnn : 0 ≤ c_const + c_q * q ^ m + c_r * r ^ m := by positivity
    have halg :
        ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) * γ k +
          (3 * g ^ 2 * (C₂ + C₃) * ((1 - q ^ m) / (1 - q)) -
            3 * g ^ 2 * (C₂ * r + C₃) * ((r ^ m - q ^ m) / (r - q))) +
          γ 1 * q ^ m * (L_hat * (1 + 3 * 0) + γ 1 * (2 * σ ^ 2 + C₁)) +
          3 * γ k * L_hat * (3 - 3 * r ^ m) - (3 - 3 * r * r ^ m) =
        c_const + c_q * q ^ m + c_r * r ^ m := by dsimp only [c_const, c_q, c_r, γ, g]; ring
    exact sub_nonneg.mp (halg.symm ▸ hnn)
  have hbd1 : paperBarDelta (Δ 0) ς L_hat σ C₁ μ_t < 2.9 := by
    rw [hΔ0, paperBarDelta_apply, hς_val, hC1_val]; simp only [L_hat, σ, μ_t]; norm_num
  have hbd2 :
      fluctuationConst ς L_hat σ C₁ C₃ μ_t (paperBarDelta (Δ 0) ς L_hat σ C₁ μ_t) * g < 2.9 := by
    rw [hΔ0, fluctuationConst_apply, paperBarDelta_apply, hς_val, hC1_val, hC3_val]
    simp only [L_hat, σ, μ_t, g]; norm_num
  have htend : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ r) (by norm_num : r < 1)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 30)))
  let k : ℕ := max 1 k₀
  have hΔk_gt : (2.9 : ℝ) < Δ k := by
    have hrk : r ^ k < (1 : ℝ) / 30 := hk₀ k (le_max_right _ _); dsimp only [Δ]; linarith
  refine ⟨hadm, hΔ_nn, hrec, k, le_max_left _ _, hbd1.trans hΔk_gt, ?_⟩
  rw [show prodFactor γ (μ_t / 2) 1 k * Δ 0 = 0 by rw [hΔ0, mul_zero], zero_add]
  exact hbd2.trans hΔk_gt

end Erratum3

/-! ### 4. Erratum 4: Missing hypotheses in Corollary 1 -/

section Erratum4

private lemma exists_nat_mul_log_div_sqrt_lt_one (C : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ C * ((1 + Real.log K) / Real.sqrt K) < 1 := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 * max C 0)
  let m : ℕ := max 1 m₀; let K : ℕ := m ^ 4
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_gt : 4 * max C 0 < (m : ℝ) := hm₀.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have hK1 : 1 ≤ K := one_le_pow₀ (le_max_left _ _)
  have hK_cast : (K : ℝ) = (m : ℝ) ^ 4 := by simp [K]
  have hsqrt : Real.sqrt (K : ℝ) = (m : ℝ) ^ 2 := by
    rw [hK_cast, show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog_le : Real.log (K : ℝ) ≤ 4 * ((m : ℝ) - 1) := by
    rw [hK_cast, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hm_pos]
  have hfrac_le : (1 + Real.log (K : ℝ)) / Real.sqrt (K : ℝ) ≤ 4 / (m : ℝ) := by
    rw [hsqrt, div_le_div_iff₀ (by positivity) hm_pos]; nlinarith
  have hfrac_nn : 0 ≤ (1 + Real.log (K : ℝ)) / Real.sqrt (K : ℝ) :=
    div_nonneg (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hK1)]) (Real.sqrt_nonneg _)
  have hC_le : C * ((1 + Real.log (K : ℝ)) / Real.sqrt (K : ℝ)) ≤ max C 0 * (4 / (m : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hfrac_nn).trans
      (mul_le_mul_of_nonneg_left hfrac_le (le_max_right _ _))
  exact ⟨K, hK1, hC_le.trans_lt (by rw [mul_div_assoc', div_lt_one hm_pos]; linarith)⟩

private lemma const_grad_trivial_assumptions {D : ℝ → Measure ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    {P : Kernel (ℝ × ℝ) ℝ} (c : ℝ) :
    IsUniformlyBoundedGradNoise 0 D (fun _ _ ↦ c) ∧
    IsFullPoissonSolution D P (fun _ _ ↦ c) (fun _ _ ↦ 0) ∧
    IsSmoothPoissonKernel 0 P (fun _ _ ↦ 0) ∧
    HasUniformlyBoundedPoisson 0 P (fun _ _ ↦ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isUniformlyBoundedGradNoise_iff]; exact ⟨le_rfl, fun _ _ ↦ by simp⟩
  · rw [isFullPoissonSolution_iff]
    exact ⟨stronglyMeasurable_const, fun _ _ _ ↦ by simp [kernelExpect_apply]⟩
  · rw [isSmoothPoissonKernel_iff]; exact ⟨le_rfl, fun _ _ _ ↦ by simp [kernelExpect_apply]⟩
  · rw [hasUniformlyBoundedPoisson_iff]; exact ⟨le_rfl, fun _ _ ↦ by simp [kernelExpect_apply]⟩

private lemma integral_prod_stepWeighted_const_one {P_Ω : Measure (ℕ → ℝ)}
    [IsProbabilityMeasure P_Ω] {gradV : ℝ → ℝ} {θ : ℕ → (ℕ → ℝ) → ℝ}
    (h1 : ∀ k ω, ‖gradV (θ k ω)‖ ^ 2 = 1) {τ : ℕ → ℝ} {K : ℕ}
    (hτ_nn : ∀ i < K, 0 ≤ τ i) (hτ_sum : 0 < ∑ i ∈ Finset.range K, τ i) :
    ∫ p, ‖gradV (θ p.2.1 p.1)‖ ^ 2
      ∂(P_Ω.prod (ProbabilityTheory.stepWeightedMeasure τ K hτ_nn hτ_sum)) = 1 := by
  rw [show (fun p : (ℕ → ℝ) × Fin K ↦ ‖gradV (θ p.2.1 p.1)‖ ^ 2) = fun _ ↦ (1 : ℝ) from
    funext fun p ↦ h1 p.2.1 p.1, integral_const, probReal_univ, one_smul]

/-- **Erratum 4, Part A (`\label{cor:ncvx}`, `main.tex:482-488`)**:
Without assuming that `V` is bounded below (`BddBelow (Set.range V)`), every hypothesis listed
in Corollary 1 (Assumptions 2', 3', 4, 5, and `\label{eq:a2}` with `c₀ = 0`)
holds for `ℓ θ z = -θ`, `D θ = δ_0`, `P(θ, z) = δ_0`, and `γ k = 1 / √(k + 1)`, yet `V` is
unbounded below and the step-weighted expected squared gradient norm equals `1` for every `K ≥ 1`.
-/
theorem erratum_cor_ncvx_counterexample_unbounded_below :
    ∃ (D : ℝ → Measure ℝ) (P : Kernel (ℝ × ℝ) ℝ) (ℓ gradL : ℝ → ℝ → ℝ) (gradV : ℝ → ℝ)
      (P_Ω : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P_Ω) (θ z : ℕ → (ℕ → ℝ) → ℝ),
      let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)
      IsMarkovKernel P ∧ (∀ θ' : ℝ, IsProbabilityMeasure (D θ')) ∧
      (∀ θ' z' : ℝ, HasFDerivAt (fun x ↦ ℓ x z') (innerSL ℝ (gradL θ' z')) θ') ∧
      IsControlledMarkovSA P_Ω Filtration.piLE P gradL γ θ z ∧
      TauCeti.HasLipschitzGrad 0 (Performative.performativeRisk D ℓ) gradV ∧
      IsUniformlyBoundedGradNoise 0 D gradL ∧
      IsFullPoissonSolution D P gradL (fun _ _ ↦ 0) ∧
      IsSmoothPoissonKernel 0 P (fun _ _ ↦ 0) ∧
      HasUniformlyBoundedPoisson 0 P (fun _ _ ↦ 0) ∧
      IsBiasedDrift gradV (meanFieldGrad D gradL) 0 ∧
      HasGradBiasUpperBound gradV (meanFieldGrad D gradL) 0 ∧
      ¬ BddBelow (Set.range (Performative.performativeRisk D ℓ)) ∧
      (∀ (K : ℕ) (hK : 1 ≤ K),
        let hτ_nn : ∀ i < K, 0 ≤ γ i := fun _ _ ↦ by positivity
        let hτ_sum : 0 < ∑ i ∈ Finset.range K, γ i :=
          Finset.sum_pos (fun i _ ↦ by dsimp only [γ]; positivity) ⟨0, Finset.mem_range.mpr hK⟩
        ∫ p, ‖gradV (θ p.2.1 p.1)‖ ^ 2
          ∂(P_Ω.prod (ProbabilityTheory.stepWeightedMeasure γ K hτ_nn hτ_sum)) = 1) ∧
      (∀ C : ℝ, ∃ (K : ℕ) (hK : 1 ≤ K),
        let hτ_nn : ∀ i < K, 0 ≤ γ i := fun _ _ ↦ by positivity
        let hτ_sum : 0 < ∑ i ∈ Finset.range K, γ i :=
          Finset.sum_pos (fun i _ ↦ by dsimp only [γ]; positivity) ⟨0, Finset.mem_range.mpr hK⟩
        C * ((1 + Real.log K) / Real.sqrt K) + C * 0 <
          ∫ p, ‖gradV (θ p.2.1 p.1)‖ ^ 2
            ∂(P_Ω.prod (ProbabilityTheory.stepWeightedMeasure γ K hτ_nn hτ_sum))) := by
  let D : ℝ → Measure ℝ := fun _ ↦ Measure.dirac 0
  let P : Kernel (ℝ × ℝ) ℝ := Kernel.const (ℝ × ℝ) (Measure.dirac 0)
  let ℓ : ℝ → ℝ → ℝ := fun θ _ ↦ -θ; let gradL : ℝ → ℝ → ℝ := fun _ _ ↦ -1
  let gradV : ℝ → ℝ := fun _ ↦ -1; let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)
  have hgrad_sm : StronglyMeasurable (Function.uncurry gradL) := stronglyMeasurable_const
  obtain ⟨P_Ω, hP_Ω, θ, z, _, _, hSA⟩ := exists_isControlledMarkovSA P hgrad_sm γ (0 : ℝ) (0 : ℝ)
  have hV_eq : Performative.performativeRisk D ℓ = fun θ' ↦ -θ' := by
    ext θ'; simp [Performative.performativeRisk_apply, D, ℓ]
  have hderiv_neg : ∀ θ' : ℝ, HasFDerivAt (fun x : ℝ ↦ -x) (innerSL ℝ (-1 : ℝ)) θ' := fun θ' ↦
    (hasDerivAt_id θ').neg.hasFDerivAt.congr_fderiv (by ext; simp)
  have hmf : ∀ θ' : ℝ, meanFieldGrad D gradL θ' = -1 := fun θ' ↦ by
    simp [meanFieldGrad_apply, decoupledGrad_apply, D, gradL]
  have hnorm1 : ∀ k ω, ‖gradV (θ k ω)‖ ^ 2 = 1 := fun _ _ ↦ by simp [gradV]
  obtain ⟨hnoise, hpoiss, hsmoothP, hbddP⟩ :=
    const_grad_trivial_assumptions (D := D) (P := P) (-1)
  refine ⟨D, P, ℓ, gradL, gradV, P_Ω, hP_Ω, θ, z, inferInstance, fun _ ↦ inferInstance,
    fun θ' _ ↦ hderiv_neg θ', hSA, ?_, hnoise, hpoiss, hsmoothP, hbddP, ?_, ?_, ?_,
    fun K hK ↦ integral_prod_stepWeighted_const_one hnorm1 _ _, fun C ↦ ?_⟩
  · rw [hV_eq]; exact ⟨le_rfl, hderiv_neg, fun _ _ ↦ by simp [gradV]⟩
  · rw [isBiasedDrift_iff]; refine ⟨le_rfl, fun θ' ↦ ?_⟩
    rw [hmf θ']; simp only [gradV, Real.norm_eq_abs, abs_neg, abs_one, real_inner_self_eq_norm_sq]
    norm_num
  · rw [hasGradBiasUpperBound_iff]; intro θ'; rw [hmf θ']; simp [gradV]
  · rw [hV_eq]; rintro ⟨B, hB⟩; linarith [hB ⟨1 - B, rfl⟩]
  · obtain ⟨K, hK, hlt⟩ := exists_nat_mul_log_div_sqrt_lt_one C
    exact ⟨K, hK, by
      dsimp only; rw [integral_prod_stepWeighted_const_one hnorm1, mul_zero, add_zero]; exact hlt⟩

/-- **Erratum 4, Part B (`\label{cor:ncvx}`, `main.tex:482-488`)**:
Without assuming the gradient-bias upper bound `\label{eq:a2}` (`HasGradBiasUpperBound`), the
bounded non-convex performative risk `V(θ) = 1 - cos θ ∈ [0, 2]` induced by `ℓ θ z = 1 - cos z`,
`D θ = δ_θ`, `P(θ, z) = δ_θ`, `θ₀ = π / 2`, and `γ k = 1 / √(k + 1)` satisfies Assumptions 2',
3', 4, 5, and `\label{eq:biased}` with `c₀ = 0`, yet `θ k ω = π / 2` for all `k, ω` and the
step-weighted expected squared gradient norm equals `1` for every `K ≥ 1`. -/
theorem erratum_cor_ncvx_counterexample_no_grad_bias_upper_bound :
    ∃ (D : ℝ → Measure ℝ) (P : Kernel (ℝ × ℝ) ℝ) (ℓ gradL : ℝ → ℝ → ℝ) (gradV : ℝ → ℝ)
      (P_Ω : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P_Ω) (θ z : ℕ → (ℕ → ℝ) → ℝ),
      let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)
      IsMarkovKernel P ∧ (∀ θ' : ℝ, IsProbabilityMeasure (D θ')) ∧
      (∀ θ' z' : ℝ, HasFDerivAt (fun x ↦ ℓ x z') (innerSL ℝ (gradL θ' z')) θ') ∧
      IsControlledMarkovSA P_Ω Filtration.piLE P gradL γ θ z ∧
      (∀ θ' : ℝ, 0 ≤ Performative.performativeRisk D ℓ θ' ∧
        Performative.performativeRisk D ℓ θ' ≤ 2) ∧
      TauCeti.HasLipschitzGrad 1 (Performative.performativeRisk D ℓ) gradV ∧
      IsUniformlyBoundedGradNoise 0 D gradL ∧
      IsFullPoissonSolution D P gradL (fun _ _ ↦ 0) ∧
      IsSmoothPoissonKernel 0 P (fun _ _ ↦ 0) ∧
      HasUniformlyBoundedPoisson 0 P (fun _ _ ↦ 0) ∧
      IsBiasedDrift gradV (meanFieldGrad D gradL) 0 ∧
      ¬ HasGradBiasUpperBound gradV (meanFieldGrad D gradL) 0 ∧
      (∀ (k : ℕ) (ω : ℕ → ℝ), θ k ω = Real.pi / 2) ∧
      (∀ (K : ℕ) (hK : 1 ≤ K),
        let hτ_nn : ∀ i < K, 0 ≤ γ i := fun _ _ ↦ by positivity
        let hτ_sum : 0 < ∑ i ∈ Finset.range K, γ i :=
          Finset.sum_pos (fun i _ ↦ by dsimp only [γ]; positivity) ⟨0, Finset.mem_range.mpr hK⟩
        ∫ p, ‖gradV (θ p.2.1 p.1)‖ ^ 2
          ∂(P_Ω.prod (ProbabilityTheory.stepWeightedMeasure γ K hτ_nn hτ_sum)) = 1) ∧
      (∀ C : ℝ, ∃ (K : ℕ) (hK : 1 ≤ K),
        let hτ_nn : ∀ i < K, 0 ≤ γ i := fun _ _ ↦ by positivity
        let hτ_sum : 0 < ∑ i ∈ Finset.range K, γ i :=
          Finset.sum_pos (fun i _ ↦ by dsimp only [γ]; positivity) ⟨0, Finset.mem_range.mpr hK⟩
        C * ((1 + Real.log K) / Real.sqrt K) + C * 0 <
          ∫ p, ‖gradV (θ p.2.1 p.1)‖ ^ 2
            ∂(P_Ω.prod (ProbabilityTheory.stepWeightedMeasure γ K hτ_nn hτ_sum))) := by
  let D : ℝ → Measure ℝ := Measure.dirac
  let P : Kernel (ℝ × ℝ) ℝ := Kernel.deterministic Prod.fst measurable_fst
  let ℓ : ℝ → ℝ → ℝ := fun _ z ↦ 1 - Real.cos z; let gradL : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let gradV : ℝ → ℝ := Real.sin; let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)
  have hgrad_sm : StronglyMeasurable (Function.uncurry gradL) := stronglyMeasurable_const
  obtain ⟨P_Ω, hP_Ω, θ, z, hθ0, _, hSA⟩ :=
    exists_isControlledMarkovSA P hgrad_sm γ (Real.pi / 2) (Real.pi / 2)
  have hV_eq : Performative.performativeRisk D ℓ = fun θ' ↦ 1 - Real.cos θ' := by
    ext θ'; simp [Performative.performativeRisk_apply, D, ℓ]
  have hmf : ∀ θ' : ℝ, meanFieldGrad D gradL θ' = 0 := fun θ' ↦ by
    simp [meanFieldGrad_apply, decoupledGrad_apply, D, gradL]
  have hθ_const : ∀ (k : ℕ) (ω : ℕ → ℝ), θ k ω = Real.pi / 2 := fun k ω ↦ by
    induction k with
    | zero => exact hθ0 ω
    | succ k ih => rw [hSA.theta_succ k ω, saStep_apply]; simp [gradL, ih]
  have hnorm1 : ∀ k ω, ‖gradV (θ k ω)‖ ^ 2 = 1 := fun k ω ↦ by
    rw [hθ_const k ω]; simp [gradV, Real.sin_pi_div_two]
  obtain ⟨hnoise, hpoiss, hsmoothP, hbddP⟩ := const_grad_trivial_assumptions (D := D) (P := P) 0
  refine ⟨D, P, ℓ, gradL, gradV, P_Ω, hP_Ω, θ, z, inferInstance, fun _ ↦ inferInstance,
    ?_, hSA, ?_, ?_, hnoise, hpoiss, hsmoothP, hbddP, ?_, ?_, hθ_const,
    fun K hK ↦ integral_prod_stepWeighted_const_one hnorm1 _ _, fun C ↦ ?_⟩
  · intro θ' z'
    rw [show innerSL ℝ (gradL θ' z') = (0 : ℝ →L[ℝ] ℝ) by ext; simp [gradL]]
    exact hasFDerivAt_const (1 - Real.cos z') θ'
  · intro θ'; rw [hV_eq]
    exact ⟨by linarith [Real.cos_le_one θ'], by linarith [Real.neg_one_le_cos θ']⟩
  · rw [hV_eq]
    refine ⟨by norm_num, fun θ' ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.cos x) (0 - (-Real.sin θ')) θ' :=
        (hasDerivAt_const θ' (1 : ℝ)).sub (Real.hasDerivAt_cos θ')
      rw [zero_sub, neg_neg] at hd
      exact hd.hasFDerivAt.congr_fderiv (by ext; simp [gradV])
    · simp only [gradV, Real.norm_eq_abs, one_mul]; exact Real.abs_sin_sub_sin_le θ₁ θ₂
  · rw [isBiasedDrift_iff]; refine ⟨le_rfl, fun θ' ↦ ?_⟩; rw [hmf θ']; simp
  · rw [hasGradBiasUpperBound_iff]; intro hgb
    have h1 := hgb (Real.pi / 2); rw [hmf (Real.pi / 2)] at h1
    simp only [gradV, Real.sin_pi_div_two, Real.norm_eq_abs, abs_one, abs_zero, mul_zero,
      Real.sqrt_zero, add_zero] at h1
    norm_num at h1
  · obtain ⟨K, hK, hlt⟩ := exists_nat_mul_log_div_sqrt_lt_one C
    exact ⟨K, hK, by
      dsimp only; rw [integral_prod_stepWeighted_const_one hnorm1, mul_zero, add_zero]; exact hlt⟩

end Erratum4

end Papers.arxiv_2110_00800
end
