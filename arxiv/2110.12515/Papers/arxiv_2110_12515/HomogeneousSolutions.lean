module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail T. Huseynov, Nazim I. Mahmudov,
   "Perturbation theory and linear partial differential equations with delay", arXiv:2110.12515,
   https://arxiv.org/abs/2110.12515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12515.Defs
public import Papers.arxiv_2110_12515.ResolventAndConvolution
public import Papers.arxiv_2110_12515.FundamentalSolution
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Invariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.PSeries

/-!
# Homogeneous Delay Evolution Solutions (Theorems 11 & 12 and Erratum 2)

This module formalizes the homogeneous representation theory of Section 3 of Huseynov and
Mahmudov (`arXiv:2110.12515`) under standard Lean axioms:
- **Solution formulas**: `generatorOn`, `homSolFormula2` (`\eqref{sol-2}`), and
  `homSolFormula1` (`\eqref{sol-1}`).
- **Mild and classical uniqueness**: `isClassicalHomSolution_toMild`,
  `isMildHomSolution_unique`, and `isClassicalHomSolution_unique`.
- **Theorem 12 (sharp repair)**: `theorem12_mild_solution` (for merely continuous
  $\varphi \in C([-\tau, 0], X)$, `homSolFormula2` is the unique mild solution) and
  `theorem12_classical_solution` (for $\varphi \in C^1([-\tau, 0], X)$ with
  $\varphi(0) \in \mathcal{D}(A_0)$, `homSolFormula2` is the unique classical solution).
- **Theorem 11 (``)**: `theorem11_cauchy_formula_eq_formula2` (proving the
  integration-by-parts identity `\eqref{s}` and equality of `\eqref{sol-1}` and `\eqref{sol-2}` on
  $[-\tau, \infty)$) and `theorem11_classical_representation`.
- **Erratum 2 counterexample**: `erratum_theorem12_15_no_classical_solution` constructs an
  explicit unitary $C_0$-semigroup on $\ell^2(\mathbb{N}, \mathbb{C})$ (viewed as a real Banach
  space) and a continuous initial history $\varphi \in C([-1, 0], X)$ with
  $\varphi(0) = 0 \in \mathcal{D}(A_0)$ admitting no classical homogeneous or non-homogeneous
  (with $g \equiv 0$) solution.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2110_12515

/-! ## Section 1: Solution Formulas and Basic Properties -/

section Formulas

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise evaluation of the infinitesimal generator $A_0$ along a curve $\varphi : \mathbb{R}
\to X$, defaulting to `0` outside $\mathcal{D}(A_0)$. -/
def generatorOn (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (φ : ℝ → X) (s : ℝ) : X :=
  @dite X (φ s ∈ T.domain) (Classical.propDecidable _)
    (fun h => T.generator ⟨φ s, by rw [T.generator_domain]; exact h⟩) (fun _ => 0)

/-- Unfolding lemma for `generatorOn`. -/
theorem generatorOn_def (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (φ : ℝ → X) (s : ℝ) :
    generatorOn T φ s =
      @dite X (φ s ∈ T.domain) (Classical.propDecidable _)
        (fun h => T.generator ⟨φ s, by rw [T.generator_domain]; exact h⟩) (fun _ => 0) := by
  rfl

/-- Evaluation of `generatorOn T φ s` when `φ s ∈ T.domain`. -/
@[simp]
theorem generatorOn_of_mem (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (φ : ℝ → X) {s : ℝ} (h : φ s ∈ T.domain) :
    generatorOn T φ s = T.generator ⟨φ s, by rw [T.generator_domain]; exact h⟩ := by
  rw [generatorOn_def, dite_eq_left_of_eq_true (eq_true h)]

variable [CompleteSpace X]

/-- The second homogeneous solution representation extended by $\varphi$ on $(-\infty, 0)$:
$u_0(t) = \mathcal{S}(t; \tau)\varphi(0) + \int_{-\tau}^0 \mathcal{S}(t - \tau - s; \tau) A_1
\varphi(s)\,\mathrm{d}s$ for $t \ge 0$, and $u_0(t) = \varphi(t)$ for $t < 0$. -/
def homSolFormula2 (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ : ℝ → X) (t : ℝ) : X :=
  if t < 0 then φ t
  else dysonSeries T A₁ τ t (φ 0) +
    ∫ s in (-τ)..(0 : ℝ), dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s))

/-- Unfolding lemma for `homSolFormula2`. -/
theorem homSolFormula2_def (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ : ℝ → X) (t : ℝ) :
    homSolFormula2 T A₁ τ φ t =
      if t < 0 then φ t
      else dysonSeries T A₁ τ t (φ 0) +
        ∫ s in (-τ)..(0 : ℝ), dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)) := by
  rfl

/-- For `t < 0`, `homSolFormula2 T A₁ τ φ t = φ t`. -/
@[simp]
theorem homSolFormula2_of_neg (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ : ℝ → X) {t : ℝ} (ht : t < 0) :
    homSolFormula2 T A₁ τ φ t = φ t := by
  rw [homSolFormula2_def, ite_eq_left_iff]
  intro hnot; exact absurd ht hnot

/-- For `0 ≤ t`, `homSolFormula2 T A₁ τ φ t` equals the integral formula. -/
theorem homSolFormula2_of_nonneg (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ : ℝ → X) {t : ℝ} (ht : 0 ≤ t) :
    homSolFormula2 T A₁ τ φ t =
      dysonSeries T A₁ τ t (φ 0) +
        ∫ s in (-τ)..(0 : ℝ), dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)) := by
  rw [homSolFormula2_def, ite_eq_right_iff]
  intro hlt; exact absurd ht (not_le.mpr hlt)

/-- A function vanishing on `(a, b)` (for `a ≤ b`) is interval-integrable with integral `0`. -/
private theorem intervalIntegrable_zero_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b : ℝ} (hab : a ≤ b) (h0 : ∀ s, a < s → s < b → f s = 0) :
    IntervalIntegrable f volume a b ∧ ∫ s in a..b, f s = 0 := by
  have hne : ∀ᵐ s ∂volume, s ≠ b := by rw [ae_iff]; simp
  have hae : (fun _ : ℝ => (0 : E)) =ᵐ[volume.restrict (Set.uIoc a b)] f := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
    filter_upwards [hne] with s hne hs using (h0 s hs.1 (lt_of_le_of_ne hs.2 hne)).symm
  refine ⟨(intervalIntegrable_const (c := (0 : E))).congr_ae hae, ?_⟩
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_congr_ae measurableSet_Ioc
      (by filter_upwards [hne] with s hne hs using h0 s hs.1 (lt_of_le_of_ne hs.2 hne))]
  simp

/-- At `t = 0` (for `0 < τ`), `homSolFormula2 T A₁ τ φ 0 = φ 0`. -/
@[simp]
theorem homSolFormula2_zero
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → X) :
    homSolFormula2 T A₁ τ φ 0 = φ 0 := by
  rw [homSolFormula2_of_nonneg T A₁ τ φ le_rfl, dysonSeries_zero T A₁ hτ,
    ContinuousLinearMap.id_apply]
  have hzero := (intervalIntegrable_zero_Ioo
    (fun s => dysonSeries T A₁ τ (0 - τ - s) (A₁ (φ s))) (by linarith : -τ ≤ 0)
    fun s hs1 _ => by rw [dysonSeries_of_neg T A₁ τ (by linarith)]; rfl).2
  rw [hzero, add_zero]

/-- On `(-∞, 0]` (for `0 < τ`), `homSolFormula2 T A₁ τ φ` agrees with `φ`. -/
theorem homSolFormula2_eq_init
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → X) {t : ℝ} (ht0 : t ≤ 0) :
    homSolFormula2 T A₁ τ φ t = φ t := by
  rcases eq_or_lt_of_le ht0 with rfl | hlt
  · exact homSolFormula2_zero T A₁ hτ φ
  · exact homSolFormula2_of_neg T A₁ τ φ hlt

/-- The first homogeneous Cauchy representation formula: $u_0(t) = \mathcal{S}(t + \tau;
\tau)\varphi(-\tau) + \int_{-\tau}^0 \mathcal{S}(t - s; \tau) [\varphi'(s) - A_0
\varphi(s)]\,\mathrm{d}s$. -/
def homSolFormula1 (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ φ' : ℝ → X) (t : ℝ) : X :=
  dysonSeries T A₁ τ (t + τ) (φ (-τ)) +
    ∫ s in (-τ)..(0 : ℝ), dysonSeries T A₁ τ (t - s) (φ' s - generatorOn T φ s)

/-- Unfolding lemma for `homSolFormula1`. -/
theorem homSolFormula1_def (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ φ' : ℝ → X) (t : ℝ) :
    homSolFormula1 T A₁ τ φ φ' t =
      dysonSeries T A₁ τ (t + τ) (φ (-τ)) +
        ∫ s in (-τ)..(0 : ℝ), dysonSeries T A₁ τ (t - s) (φ' s - generatorOn T φ s) := by
  rfl

end Formulas

/-! ## Section 2: Mild and Classical Uniqueness -/

section Uniqueness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Product rule for `r ↦ T.realOperator (t - r) (u r)` along a classical non-homogeneous
solution `u`. -/
private theorem hasDerivAt_realOperator_sub_classical
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} {φ g u : ℝ → X} (hu : IsClassicalNonHomSolution T A₁ τ φ g u)
    {t s : ℝ} (hs0 : 0 < s) (hst : s < t) :
    HasDerivAt (fun r => T.realOperator (t - r) (u r))
      (T.realOperator (t - s) (A₁ (u (s - τ)) + g s)) s := by
  have hmem : u s ∈ T.domain := hu.mem_domain s hs0.le
  set D : X :=
    T.generator ⟨u s, by rw [T.generator_domain]; exact hmem⟩ + A₁ (u (s - τ)) + g s
  have hud : HasDerivAt u D s := (hu.hasDeriv s hs0.le).hasDerivAt (Ici_mem_nhds hs0)
  have hTd : HasDerivAt (fun r => T.realOperator (t - r) (u s))
      (-(T.realOperator (t - s)
        (T.generator ⟨u s, by rw [T.generator_domain]; exact hmem⟩))) s := by
    have h0 := (T.realOperator_hasDerivWithinAt_Ici ⟨u s, hmem⟩ (sub_nonneg.mpr hst.le)).hasDerivAt
      (Ici_mem_nhds (sub_pos.mpr hst))
    rw [T.realOperator_generator_map ⟨u s, hmem⟩] at h0
    simpa [Function.comp_def] using h0.scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  rw [hasDerivAt_iff_tendsto_slope]
  have hsub_t : Tendsto (fun r : ℝ => t - r) (𝓝[≠] s) (𝓝 (t - s)) :=
    ((continuous_const (y := t)).sub continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hadd := (T.tendsto_realOperator_apply hsub_t (hasDerivAt_iff_tendsto_slope.mp hud)).add
    (hasDerivAt_iff_tendsto_slope.mp hTd)
  rw [show T.realOperator (t - s) D +
      -(T.realOperator (t - s) (T.generator ⟨u s, by rw [T.generator_domain]; exact hmem⟩)) =
      T.realOperator (t - s) (A₁ (u (s - τ)) + g s) by simp only [D, map_add]; abel] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp only [slope_def_module, map_smul, map_sub, smul_sub]; abel

/-- Every classical homogeneous solution is a mild homogeneous solution. -/
theorem isClassicalHomSolution_toMild
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ u : ℝ → X}
    (hu : IsClassicalNonHomSolution T A₁ τ φ (fun _ => 0) u) :
    IsMildNonHomSolution T A₁ τ φ (fun _ => 0) u := by
  refine ⟨hu.cont, hu.init, fun t ht => ?_⟩
  set F : ℝ → X := fun s => T.realOperator (t - s) (u s)
  set f : ℝ → X := fun s => T.realOperator (t - s) (A₁ (u (s - τ)) + 0)
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_id').continuousOn
      (hu.cont.mono fun s hs => by simp only [Set.mem_Ici]; linarith [hs.1, hτ])
  have hf_int : IntervalIntegrable f volume 0 t :=
    (T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_id').continuousOn
      ((A₁.continuous.comp_continuousOn
        (hu.cont.comp (continuous_id'.fun_sub continuous_const).continuousOn
          fun s (hs : s ∈ Set.Icc 0 t) => by simp only [Set.mem_Ici]; linarith [hs.1])).add
        continuousOn_const)).intervalIntegrable_of_Icc ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont
    (fun s hs => hasDerivAt_realOperator_sub_classical T A₁ hu hs.1 hs.2) hf_int
  simp only [F, sub_self, sub_zero, T.realOperator_zero_apply,
    hu.init 0 (by linarith) le_rfl] at hFTC
  exact eq_add_of_sub_eq' hFTC.symm

omit [CompleteSpace X] in
/-- Uniqueness of mild homogeneous solutions on `[-τ, ∞)` for `0 < τ`. -/
theorem isMildHomSolution_unique
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ u v : ℝ → X}
    (hu : IsMildNonHomSolution T A₁ τ φ (fun _ => 0) u)
    (hv : IsMildNonHomSolution T A₁ τ φ (fun _ => 0) v) :
    ∀ t ≥ -τ, u t = v t := by
  have hstep : ∀ (n : ℕ) (t : ℝ), -τ ≤ t → t ≤ (n : ℝ) * τ → u t = v t := by
    intro n
    induction n with
    | zero =>
      intro t ht hle
      simp only [Nat.cast_zero, zero_mul] at hle
      rw [hu.init t ht hle, hv.init t ht hle]
    | succ n ih =>
      intro t ht hle
      by_cases ht0 : t ≤ 0
      · rw [hu.init t ht ht0, hv.init t ht ht0]
      · push Not at ht0
        rw [hu.volterra t ht0.le, hv.volterra t ht0.le]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht0.le] at hs
        rw [ih (s - τ) (by linarith [hs.1]) (by push_cast at hle; linarith [hs.2])]
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
  exact hstep n t ht ((div_lt_iff₀ hτ).mp hn).le

/-- Uniqueness of classical homogeneous solutions on `[-τ, ∞)` for `0 < τ`. -/
theorem isClassicalHomSolution_unique
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ u v : ℝ → X}
    (hu : IsClassicalNonHomSolution T A₁ τ φ (fun _ => 0) u)
    (hv : IsClassicalNonHomSolution T A₁ τ φ (fun _ => 0) v) :
    ∀ t ≥ -τ, u t = v t :=
  isMildHomSolution_unique T A₁ hτ
    (isClassicalHomSolution_toMild T A₁ hτ hu)
    (isClassicalHomSolution_toMild T A₁ hτ hv)

end Uniqueness

/-! ## Section 3: Theorem 12 — Sharp Repair (Mild and Classical Solutions) -/

section Theorem12

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Uniform operator-norm bound for `dysonSeries T A₁ τ` on `[0, R]`. -/
private theorem exists_norm_dysonSeries_bound
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Icc 0 R, ‖dysonSeries T A₁ τ r‖ ≤ C := by
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hb.one_le
  set β : ℝ := max (ω + M * ‖A₁‖ * Real.exp (-ω * τ)) 0
  refine ⟨M * Real.exp (β * max R 0), by positivity, fun r hr => ?_⟩
  have h1 := norm_dysonSeries_le_exp T A₁ hτ hb hr.1
  have h2 : (ω + M * ‖A₁‖ * Real.exp (-ω * τ)) * r ≤ β * max R 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1).trans
      (mul_le_mul_of_nonneg_left (hr.2.trans (le_max_left _ _)) (le_max_right _ _))
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hM.le)

/-- Joint continuity of `(r, y) ↦ dysonSeries T A₁ τ r y` on `[0, ∞) × X`. -/
private theorem continuousOn_dysonSeries_apply_prod
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun p : ℝ × X => dysonSeries T A₁ τ p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨r₀, y₀⟩ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_dysonSeries_bound T A₁ hτ (r₀ + 1)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (continuousOn_dysonSeries_apply T A₁ hτ y₀ r₀ hp₀.1)
      (ε / 2) (half_pos hε)
  set δ₂ : ℝ := ε / (2 * C)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁_pos (div_pos hε (by positivity))) zero_lt_one,
    fun ⟨r, y⟩ hp hdist => ?_⟩
  have hdr : dist r r₀ < min (min δ₁ δ₂) 1 := lt_of_le_of_lt (le_max_left _ _) hdist
  have hdy : dist y y₀ < min (min δ₁ δ₂) 1 := lt_of_le_of_lt (le_max_right _ _) hdist
  have hr_le : r ≤ r₀ + 1 := by
    have h1 : |r - r₀| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hdr (min_le_right _ _)
    linarith [(abs_lt.mp h1).2]
  have h1 : ‖dysonSeries T A₁ τ r (y - y₀)‖ < ε / 2 := by
    have hy_lt : ‖y - y₀‖ < δ₂ := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hdy (le_trans (min_le_left _ _) (min_le_right _ _))
    calc ‖dysonSeries T A₁ τ r (y - y₀)‖
        ≤ ‖dysonSeries T A₁ τ r‖ * ‖y - y₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖y - y₀‖ := mul_le_mul_of_nonneg_right (hC r ⟨hp.1, hr_le⟩) (norm_nonneg _)
      _ < C * δ₂ := mul_lt_mul_of_pos_left hy_lt hC_pos
      _ = ε / 2 := by simp only [δ₂]; field_simp [hC_pos.ne']
  have h2 : ‖dysonSeries T A₁ τ r y₀ - dysonSeries T A₁ τ r₀ y₀‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hδ₁ hp.1 (lt_of_lt_of_le hdr (le_trans (min_le_left _ _) (min_le_left _ _)))
  rw [dist_eq_norm, show dysonSeries T A₁ τ r y - dysonSeries T A₁ τ r₀ y₀ =
      dysonSeries T A₁ τ r (y - y₀) + (dysonSeries T A₁ τ r y₀ - dysonSeries T A₁ τ r₀ y₀) by
    rw [map_sub]; abel]
  exact ((norm_add_le _ _).trans_lt (add_lt_add h1 h2)).trans_eq (add_halves ε)

/-- Composition of `dysonSeries` with continuous time and state curves is continuous. -/
private theorem continuousOn_dysonSeries_comp
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {α : Type*} [TopologicalSpace α] {s : Set α}
    {r : α → ℝ} {y : α → X} (hr : ContinuousOn r s) (hy : ContinuousOn y s)
    (hr_nonneg : ∀ a ∈ s, 0 ≤ r a) :
    ContinuousOn (fun a => dysonSeries T A₁ τ (r a) (y a)) s :=
  (continuousOn_dysonSeries_apply_prod T A₁ hτ).comp (hr.prodMk hy)
    fun a ha => ⟨hr_nonneg a ha, Set.mem_univ _⟩

/-- For `t ≥ 0` and continuous `φ` on `[-τ, 0]`, `s ↦ S(t - τ - s) (A₁ (φ s))` is
interval-integrable on `(-τ)..0`. -/
private theorem intervalIntegrable_homSolFormula2_integrand
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) {φ : ℝ → X} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    IntervalIntegrable (fun s => dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s))) volume (-τ) 0 := by
  by_cases htle : t ≤ τ
  · have h1 : IntervalIntegrable (fun s => dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)))
        volume (-τ) (t - τ) :=
      (continuousOn_dysonSeries_comp T A₁ hτ (continuous_const.fun_sub continuous_id').continuousOn
        (A₁.continuous.comp_continuousOn (hφ.mono (Set.Icc_subset_Icc_right (by linarith))))
        fun s hs => by linarith [hs.2]).intervalIntegrable_of_Icc (by linarith)
    have h2 := (intervalIntegrable_zero_Ioo
      (fun s => dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s))) (by linarith : t - τ ≤ 0)
      fun s hs1 _ => by rw [dysonSeries_of_neg T A₁ τ (by linarith)]; rfl).1
    exact h1.trans h2
  · push Not at htle
    exact (continuousOn_dysonSeries_comp T A₁ hτ
      (continuous_const.fun_sub continuous_id').continuousOn
      (A₁.continuous.comp_continuousOn hφ)
      fun s hs => by linarith [hs.2]).intervalIntegrable_of_Icc (by linarith)

/-- On `[0, τ]`, the integral term of `homSolFormula2` reduces to the semigroup convolution
`∫ r in 0..t, T(t - r) (A₁ (φ (r - τ)))`. -/
private theorem homSolFormula2_integral_eq_conv_of_le
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (ht0 : 0 ≤ t) (htτ : t ≤ τ)
    {φ : ℝ → X} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    ∫ s in (-τ)..(0 : ℝ), dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)) =
      ∫ r in (0 : ℝ)..t, T.realOperator (t - r) (A₁ (φ (r - τ))) := by
  have hint1 : IntervalIntegrable (fun s => dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)))
      volume (-τ) (t - τ) :=
    (continuousOn_dysonSeries_comp T A₁ hτ (continuous_const.fun_sub continuous_id').continuousOn
      (A₁.continuous.comp_continuousOn (hφ.mono (Set.Icc_subset_Icc_right (by linarith))))
      fun s hs => by linarith [hs.2]).intervalIntegrable_of_Icc (by linarith)
  obtain ⟨hint2, hI2⟩ := intervalIntegrable_zero_Ioo
    (fun s => dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s))) (by linarith : t - τ ≤ 0)
    fun s hs1 _ => by rw [dysonSeries_of_neg T A₁ τ (by linarith)]; rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI2, add_zero]
  have hcongr : ∫ s in (-τ)..(t - τ), dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)) =
      ∫ s in (-τ)..(t - τ), T.realOperator (t - τ - s) (A₁ (φ s)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith : -τ ≤ t - τ)] at hs
    rw [dysonSeries_eq_realOperator_of_Icc T A₁ hτ (by linarith [hs.2]) (by linarith [hs.1])]
  rw [hcongr]
  have hsub := intervalIntegral.integral_comp_sub_right
    (f := fun s => T.realOperator (t - τ - s) (A₁ (φ s))) (a := (0 : ℝ)) (b := t) τ
  simp only [zero_sub] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun r _ => ?_
  congr 2; ring

/-- Continuity of `t ↦ ∫ s in (-τ)..0, S(t - τ - s) (A₁ (φ s))` on `[0, ∞)`. -/
private theorem continuousOn_homSolFormula2_integral
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → X} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    ContinuousOn
      (fun t => ∫ s in (-τ)..(0 : ℝ), dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)))
      (Set.Ici 0) := by
  have hunion : Set.Icc (0 : ℝ) τ ∪ Set.Ici τ = Set.Ici 0 := by
    ext t; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun h => h.elim And.left (fun h1 => le_trans hτ.le h1),
      fun h0 => (le_total t τ).elim (fun h1 => Or.inl ⟨h0, h1⟩) Or.inr⟩
  rw [← hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
  · let f : ℝ → X := fun r => if r ≤ τ then A₁ (φ (r - τ)) else A₁ (φ 0)
    have hf_cont : ContinuousOn f (Set.Ici 0) := by
      rw [← hunion]
      have hsub_cont : ContinuousOn (fun r : ℝ => r - τ) (Set.Icc 0 τ) :=
        (continuous_id.fun_sub continuous_const).continuousOn
      refine ((A₁.continuous.comp_continuousOn
        (hφ.comp hsub_cont fun r (hr : r ∈ Set.Icc 0 τ) =>
          ⟨by linarith [hr.1], by linarith [hr.2]⟩)).congr
        fun r hr => by simp [f, hr.2]).union_of_isClosed
        ((continuousOn_const (c := A₁ (φ 0))).congr fun r hr => ?_) isClosed_Icc isClosed_Ici
      rcases eq_or_lt_of_le hr with rfl | hlt
      · simp [f]
      · simp [f, not_le.mpr hlt]
    refine ((continuousOn_semigroupConv T hf_cont).mono
      (fun r (hr : r ∈ Set.Icc 0 τ) => hr.1)).congr fun t ht => ?_
    rw [homSolFormula2_integral_eq_conv_of_le T A₁ hτ ht.1 ht.2 hφ, semigroupConv_def]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le ht.1] at hr
    simp [f, le_trans hr.2 ht.2]
  · intro t₀ ht₀
    have hK_unif : UniformContinuousOn (fun p : ℝ × ℝ =>
        dysonSeries T A₁ τ (p.1 - τ - p.2) (A₁ (φ p.2)))
        (Set.Icc τ (t₀ + 1) ×ˢ Set.Icc (-τ) 0) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous <|
        continuousOn_dysonSeries_comp T A₁ hτ
          ((continuous_fst.fun_sub continuous_const).fun_sub continuous_snd).continuousOn
          (A₁.continuous.comp_continuousOn (hφ.comp continuousOn_snd fun _ hp => hp.2))
          fun p hp => by linarith [hp.1.1, hp.2.2]
    have hcont_Icc : ContinuousOn
        (fun t => ∫ s in (-τ)..(0 : ℝ), dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)))
        (Set.Icc τ (t₀ + 1)) := by
      intro t ht
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hK_unif (ε / (2 * τ))
        (div_pos hε (by positivity))
      refine ⟨δ, hδ_pos, fun t' ht' hdt => ?_⟩
      have hint_t := intervalIntegrable_homSolFormula2_integrand T A₁ hτ (le_trans hτ.le ht.1) hφ
      have hint_t' := intervalIntegrable_homSolFormula2_integrand T A₁ hτ (le_trans hτ.le ht'.1) hφ
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_t' hint_t]
      have hnorm : ‖∫ s in (-τ)..(0 : ℝ),
            (dysonSeries T A₁ τ (t' - τ - s) (A₁ (φ s)) -
              dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)))‖ ≤
          ε / (2 * τ) * |0 - (-τ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
          rw [Set.uIoc_of_le (by linarith : -τ ≤ 0)] at hs
          rw [← dist_eq_norm]
          refine (hδ (t', s) ⟨ht', ⟨hs.1.le, hs.2⟩⟩ (t, s) ⟨ht, ⟨hs.1.le, hs.2⟩⟩ ?_).le
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdt
      calc ‖∫ s in (-τ)..(0 : ℝ),
              (dysonSeries T A₁ τ (t' - τ - s) (A₁ (φ s)) -
                dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)))‖
          ≤ ε / (2 * τ) * |0 - (-τ)| := hnorm
        _ = ε / 2 := by rw [sub_neg_eq_add, zero_add, abs_of_pos hτ]; field_simp [hτ.ne']
        _ < ε := half_lt_self hε
    refine (hcont_Icc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t₀ < t₀ + 1)),
      self_mem_nhdsWithin] with t ht1 ht2
    exact ⟨ht2, ht1.le⟩

/-- Fubini swap for `G(r, s) = T(t - r) A₁ S(r - 2τ - s) A₁ φ(s)` on `[τ, t] × [-τ, 0]`. -/
private theorem homSolFormula2_fubini_swap
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (htle : τ < t) {φ : ℝ → X} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    ∫ r in τ..t, ∫ s in (-τ)..(0 : ℝ),
        T.realOperator (t - r) (A₁ (dysonSeries T A₁ τ (r - τ - τ - s) (A₁ (φ s)))) =
      ∫ s in (-τ)..(0 : ℝ), ∫ r in τ..t,
        T.realOperator (t - r) (A₁ (dysonSeries T A₁ τ (r - τ - τ - s) (A₁ (φ s)))) := by
  set G : ℝ × ℝ → X := fun p =>
    T.realOperator (t - p.1) (A₁ (dysonSeries T A₁ τ (p.1 - τ - τ - p.2) (A₁ (φ p.2))))
  rw [intervalIntegral.integral_of_le htle.le,
    intervalIntegral.integral_of_le (by linarith : -τ ≤ 0)]
  simp_rw [intervalIntegral.integral_of_le (by linarith : -τ ≤ 0),
    intervalIntegral.integral_of_le htle.le]
  set K : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 + 2 * τ ≤ p.1}
  set K2 : Set (ℝ × ℝ) := K ∩ (Set.Icc τ t ×ˢ Set.Icc (-τ) 0)
  have hK2 : MeasurableSet K2 :=
    ((isClosed_le (continuous_snd.add continuous_const) continuous_fst).measurableSet).inter
      (measurableSet_Icc.prod measurableSet_Icc)
  have hG_cont_K : ContinuousOn G K2 :=
    T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_fst).continuousOn
      (A₁.continuous.comp_continuousOn <|
        continuousOn_dysonSeries_comp T A₁ hτ
          (((continuous_fst.fun_sub continuous_const).fun_sub continuous_const).fun_sub
            continuous_snd).continuousOn
          (A₁.continuous.comp_continuousOn (hφ.comp continuousOn_snd fun _ hp => hp.2.2))
          fun p hp => by have h1 : p.2 + 2 * τ ≤ p.1 := hp.1; linarith)
  have hG_ae : AEStronglyMeasurable G
      ((volume.restrict (Set.Ioc τ t)).prod (volume.restrict (Set.Ioc (-τ) 0))) := by
    rw [Measure.prod_restrict]
    have hind : AEStronglyMeasurable (K2.indicator G) (volume.prod volume) :=
      (aestronglyMeasurable_indicator_iff hK2).mpr (hG_cont_K.aestronglyMeasurable hK2)
    refine (hind.mono_measure Measure.restrict_le_self).congr ?_
    rw [Filter.EventuallyEq,
      MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun p hp => ?_
    have hpcc : p ∈ Set.Icc τ t ×ˢ Set.Icc (-τ) 0 :=
      ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
    by_cases hpk : p ∈ K
    · rw [Set.indicator_of_mem (show p ∈ K2 from ⟨hpk, hpcc⟩)]
    · simp only [Set.indicator_of_notMem (show p ∉ K2 from fun h => hpk h.1)]
      have hlt : p.1 - τ - τ - p.2 < 0 := by
        simp only [K, Set.mem_ofPred_eq, not_le] at hpk; linarith
      simp [G, dysonSeries_of_neg T A₁ τ hlt]
  obtain ⟨ω, M_T, hbT⟩ := T.existsGrowthBound
  obtain ⟨C_S, hCS_pos, hCS⟩ := exists_norm_dysonSeries_bound T A₁ hτ t
  obtain ⟨C_φ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  set M_op : ℝ := M_T * Real.exp (max ω 0 * t)
  have hM_op_pos : 0 ≤ M_op := by have := le_trans zero_le_one hbT.one_le; positivity
  refine MeasureTheory.integral_integral_swap (Integrable.of_bound hG_ae
    (M_op * ‖A₁‖ * C_S * ‖A₁‖ * max C_φ 0) ?_)
  rw [Measure.prod_restrict,
    MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
  refine Filter.Eventually.of_forall fun p hp => ?_
  have hTbd : ‖T.realOperator (t - p.1)‖ ≤ M_op :=
    hbT.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hp.1.2) (by linarith [hp.1.1])
  have hSbd : ‖dysonSeries T A₁ τ (p.1 - τ - τ - p.2)‖ ≤ C_S := by
    by_cases hnn : 0 ≤ p.1 - τ - τ - p.2
    · exact hCS _ ⟨hnn, by linarith [hp.1.2, hp.2.1]⟩
    · push Not at hnn; rw [dysonSeries_of_neg T A₁ τ hnn, norm_zero]; exact hCS_pos.le
  have hφbd : ‖φ p.2‖ ≤ max C_φ 0 := (hCφ p.2 ⟨hp.2.1.le, hp.2.2⟩).trans (le_max_left _ _)
  calc ‖G p‖
      ≤ ‖T.realOperator (t - p.1)‖ * ‖A₁ (dysonSeries T A₁ τ (p.1 - τ - τ - p.2)
          (A₁ (φ p.2)))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M_op * (‖A₁‖ * (C_S * (‖A₁‖ * max C_φ 0))) :=
        mul_le_mul hTbd ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hSbd ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left hφbd (norm_nonneg _))) (norm_nonneg _) hCS_pos.le))
            (norm_nonneg _))) (norm_nonneg _) hM_op_pos
    _ = M_op * ‖A₁‖ * C_S * ‖A₁‖ * max C_φ 0 := by ring

/-- For `0 < τ` and continuous `φ` on `[-τ, 0]`, `homSolFormula2 T A₁ τ φ` is a mild solution of
the homogeneous delay evolution equation (and hence the unique mild solution). -/
theorem theorem12_mild_solution
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → X} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    IsMildNonHomSolution T A₁ τ φ (fun _ => 0) (homSolFormula2 T A₁ τ φ) := by
  have hinit : ∀ t, -τ ≤ t → t ≤ 0 → homSolFormula2 T A₁ τ φ t = φ t :=
    fun t _ ht0 => homSolFormula2_eq_init T A₁ hτ φ ht0
  have hcont : ContinuousOn (homSolFormula2 T A₁ τ φ) (Set.Ici (-τ)) := by
    have hunion : Set.Icc (-τ) 0 ∪ Set.Ici 0 = Set.Ici (-τ) := by
      ext t; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun h => h.elim And.left (fun h0 => by linarith),
        fun h => (le_total t 0).elim (fun h0 => Or.inl ⟨h, h0⟩) Or.inr⟩
    rw [← hunion]
    refine (hφ.congr fun t ht => hinit t ht.1 ht.2).union_of_isClosed ?_ isClosed_Icc isClosed_Ici
    exact ((continuousOn_dysonSeries_apply T A₁ hτ (φ 0)).add
      (continuousOn_homSolFormula2_integral T A₁ hτ hφ)).congr
        fun t ht => homSolFormula2_of_nonneg T A₁ τ φ ht
  refine ⟨hcont, hinit, fun t ht => ?_⟩
  simp only [add_zero]
  by_cases htle : t ≤ τ
  · rw [homSolFormula2_of_nonneg T A₁ τ φ ht,
      dysonSeries_eq_realOperator_of_Icc T A₁ hτ ht htle,
      homSolFormula2_integral_eq_conv_of_le T A₁ hτ ht htle hφ]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le ht] at hr
    rw [hinit (r - τ) (by linarith [hr.1]) (by linarith [hr.2])]
  · push Not at htle
    have hint_u : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable
        (fun r => T.realOperator (t - r) (A₁ (homSolFormula2 T A₁ τ φ (r - τ)))) volume a b :=
      fun a b ha hab =>
        (T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_id').continuousOn
          (A₁.continuous.comp_continuousOn
            (hcont.comp (continuous_id'.fun_sub continuous_const).continuousOn
              fun r (hr : r ∈ Set.Icc a b) => by simp only [Set.mem_Ici]; linarith [hr.1])))
          |>.intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_u 0 τ le_rfl hτ.le) (hint_u τ t hτ.le htle.le)]
    have hP1 : ∫ r in (0 : ℝ)..τ, T.realOperator (t - r) (A₁ (homSolFormula2 T A₁ τ φ (r - τ))) =
        ∫ s in (-τ)..(0 : ℝ), T.realOperator (t - τ - s) (A₁ (φ s)) := by
      have hc1 : ∫ r in (0 : ℝ)..τ, T.realOperator (t - r) (A₁ (homSolFormula2 T A₁ τ φ (r - τ))) =
          ∫ r in (0 : ℝ)..τ, T.realOperator (t - r) (A₁ (φ (r - τ))) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le hτ.le] at hr
        rw [hinit (r - τ) (by linarith [hr.1]) (by linarith [hr.2])]
      rw [hc1]
      have hsub := intervalIntegral.integral_comp_sub_right
        (f := fun s => T.realOperator (t - τ - s) (A₁ (φ s))) (a := (0 : ℝ)) (b := τ) τ
      simp only [zero_sub, sub_self] at hsub
      rw [← hsub]; refine intervalIntegral.integral_congr fun r _ => ?_; congr 2; ring
    have hint2a : IntervalIntegrable
        (fun r => T.realOperator (t - r) (A₁ (dysonSeries T A₁ τ (r - τ) (φ 0)))) volume τ t :=
      (T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_id').continuousOn
        (A₁.continuous.comp_continuousOn
          ((continuousOn_dysonSeries_apply T A₁ hτ (φ 0)).comp
            (continuous_id'.fun_sub continuous_const).continuousOn
            fun r (hr : r ∈ Set.Icc τ t) => sub_nonneg.mpr hr.1))).intervalIntegrable_of_Icc
              htle.le
    have hint2b : IntervalIntegrable
        (fun r => T.realOperator (t - r) (A₁ (∫ s in (-τ)..(0 : ℝ),
          dysonSeries T A₁ τ (r - τ - τ - s) (A₁ (φ s))))) volume τ t :=
      (T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_id').continuousOn
        (A₁.continuous.comp_continuousOn
          ((continuousOn_homSolFormula2_integral T A₁ hτ hφ).comp
            (continuous_id'.fun_sub continuous_const).continuousOn
            fun r (hr : r ∈ Set.Icc τ t) => sub_nonneg.mpr hr.1))).intervalIntegrable_of_Icc
              htle.le
    have hP2_split : ∫ r in τ..t, T.realOperator (t - r) (A₁ (homSolFormula2 T A₁ τ φ (r - τ))) =
        (∫ r in τ..t, T.realOperator (t - r) (A₁ (dysonSeries T A₁ τ (r - τ) (φ 0)))) +
        ∫ r in τ..t, T.realOperator (t - r) (A₁ (∫ s in (-τ)..(0 : ℝ),
          dysonSeries T A₁ τ (r - τ - τ - s) (A₁ (φ s)))) := by
      rw [← intervalIntegral.integral_add hint2a hint2b]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le htle.le] at hr
      rw [homSolFormula2_of_nonneg T A₁ τ φ (sub_nonneg.mpr hr.1), map_add, map_add]
    have hP2a : ∫ r in τ..t, T.realOperator (t - r) (A₁ (dysonSeries T A₁ τ (r - τ) (φ 0))) =
        dysonSeries T A₁ τ t (φ 0) - T.realOperator t (φ 0) := by
      obtain ⟨hint0, hI0⟩ := intervalIntegrable_zero_Ioo
        (fun r => T.realOperator (t - r) (A₁ (dysonSeries T A₁ τ (r - τ) (φ 0)))) hτ.le
        fun r _ hr => by rw [dysonSeries_of_neg T A₁ τ (sub_neg.mpr hr)]; simp
      have hvol := dysonSeries_volterra T A₁ hτ ht (φ 0)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint2a, hI0, zero_add] at hvol
      exact eq_sub_of_add_eq' hvol.symm
    have hP2b_pull : ∫ r in τ..t, T.realOperator (t - r) (A₁ (∫ s in (-τ)..(0 : ℝ),
          dysonSeries T A₁ τ (r - τ - τ - s) (A₁ (φ s)))) =
        ∫ r in τ..t, ∫ s in (-τ)..(0 : ℝ),
          T.realOperator (t - r) (A₁ (dysonSeries T A₁ τ (r - τ - τ - s) (A₁ (φ s)))) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le htle.le] at hr
      exact (((T.realOperator (t - r)).comp A₁).intervalIntegral_comp_comm
        (intervalIntegrable_homSolFormula2_integrand T A₁ hτ (sub_nonneg.mpr hr.1) hφ)).symm
    have hP2b_eval : ∫ s in (-τ)..(0 : ℝ), ∫ r in τ..t,
          T.realOperator (t - r) (A₁ (dysonSeries T A₁ τ (r - τ - τ - s) (A₁ (φ s)))) =
        ∫ s in (-τ)..(0 : ℝ),
          (dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)) - T.realOperator (t - τ - s) (A₁ (φ s))) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith : -τ ≤ 0)] at hs
      have hts_nn : 0 ≤ t - τ - s := by linarith [hs.2]
      have hsub := intervalIntegral.integral_comp_add_right
        (f := fun r => T.realOperator (t - r)
          (A₁ (dysonSeries T A₁ τ (r - τ - τ - s) (A₁ (φ s)))))
        (a := -s) (b := t - τ - s) (s + τ)
      rw [show -s + (s + τ) = τ by ring, show t - τ - s + (s + τ) = t by ring] at hsub
      rw [← hsub]
      have hrew : ∫ u in (-s)..(t - τ - s),
            T.realOperator (t - (u + (s + τ)))
              (A₁ (dysonSeries T A₁ τ (u + (s + τ) - τ - τ - s) (A₁ (φ s)))) =
          ∫ u in (-s)..(t - τ - s),
            T.realOperator ((t - τ - s) - u) (A₁ (dysonSeries T A₁ τ (u - τ) (A₁ (φ s)))) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        congr 2; · ring
        · congr 2; ring
      rw [hrew]
      obtain ⟨hint0, hI0⟩ := intervalIntegrable_zero_Ioo
        (fun u => T.realOperator ((t - τ - s) - u) (A₁ (dysonSeries T A₁ τ (u - τ) (A₁ (φ s)))))
        (by linarith [hs.2] : (0 : ℝ) ≤ -s) fun u _ hu => by
          rw [dysonSeries_of_neg T A₁ τ (by linarith [hs.1])]; simp
      have hint_rest : IntervalIntegrable
          (fun u => T.realOperator ((t - τ - s) - u)
            (A₁ (dysonSeries T A₁ τ (u - τ) (A₁ (φ s))))) volume (-s) (t - τ - s) := by
        by_cases hle : t - τ - s ≤ τ
        · exact (intervalIntegrable_zero_Ioo _ (by linarith : -s ≤ t - τ - s) fun u _ hu => by
            rw [dysonSeries_of_neg T A₁ τ (by linarith)]; simp).1
        · push Not at hle
          have h1 := (intervalIntegrable_zero_Ioo
            (fun u => T.realOperator ((t - τ - s) - u)
              (A₁ (dysonSeries T A₁ τ (u - τ) (A₁ (φ s)))))
            (by linarith [hs.1] : -s ≤ τ) fun u _ hu => by
              rw [dysonSeries_of_neg T A₁ τ (sub_neg.mpr hu)]; simp).1
          have h2 : IntervalIntegrable
              (fun u => T.realOperator ((t - τ - s) - u)
                (A₁ (dysonSeries T A₁ τ (u - τ) (A₁ (φ s))))) volume τ (t - τ - s) :=
            (T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_id).continuousOn
              (A₁.continuous.comp_continuousOn
                ((continuousOn_dysonSeries_apply T A₁ hτ (A₁ (φ s))).comp
                  (continuous_id.fun_sub continuous_const).continuousOn
                  fun u (hu : u ∈ Set.Icc τ (t - τ - s)) => sub_nonneg.mpr hu.1)))
              |>.intervalIntegrable_of_Icc hle.le
          exact h1.trans h2
      have hvol := dysonSeries_volterra T A₁ hτ hts_nn (A₁ (φ s))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint_rest, hI0, zero_add] at hvol
      exact eq_sub_of_add_eq' hvol.symm
    have hint_S := intervalIntegrable_homSolFormula2_integrand T A₁ hτ ht hφ
    have hint_T : IntervalIntegrable (fun s => T.realOperator (t - τ - s) (A₁ (φ s)))
        volume (-τ) 0 :=
      (T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_id).continuousOn
        (A₁.continuous.comp_continuousOn hφ)).intervalIntegrable_of_Icc (by linarith)
    rw [hP1, hP2_split, hP2a, hP2b_pull, homSolFormula2_fubini_swap T A₁ hτ htle hφ, hP2b_eval,
      intervalIntegral.integral_sub hint_S hint_T, homSolFormula2_of_nonneg T A₁ τ φ ht]
    abel

/-- Semigroup flow identity for a mild homogeneous solution: for `a ≥ 0` and `r ≥ 0`,
`u (a + r) = T(r) (u a) + semigroupConv T (fun s => A₁ (u (s + a - τ))) r`. -/
private theorem isMildHomSolution_shift_volterra
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} {φ u : ℝ → X} (hu : IsMildNonHomSolution T A₁ τ φ (fun _ => 0) u)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    u (a + r) = T.realOperator r (u a) +
      semigroupConv T (fun s => A₁ (u (s + a - τ))) r := by
  have hcont_u : ContinuousOn (fun s => A₁ (u (s - τ))) (Set.Ici 0) :=
    A₁.continuous.comp_continuousOn
      (hu.cont.comp (continuous_id.fun_sub continuous_const).continuousOn
        fun s (hs : s ∈ Set.Ici (0 : ℝ)) => by simp only [Set.mem_Ici] at hs ⊢; linarith)
  have hint_0a : IntervalIntegrable (fun s => T.realOperator (a - s) (A₁ (u (s - τ))))
      volume 0 a :=
    (T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_id).continuousOn
      (hcont_u.mono fun _ (hs : _ ∈ Set.Icc 0 a) => hs.1)).intervalIntegrable_of_Icc ha
  have hint_0a' : IntervalIntegrable (fun s => T.realOperator (a + r - s) (A₁ (u (s - τ))))
      volume 0 a :=
    (T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_id).continuousOn
      (hcont_u.mono fun _ (hs : _ ∈ Set.Icc 0 a) => hs.1)).intervalIntegrable_of_Icc ha
  have hint_aar : IntervalIntegrable (fun s => T.realOperator (a + r - s) (A₁ (u (s - τ))))
      volume a (a + r) :=
    (T.continuousOn_realOperator_apply (continuous_const.fun_sub continuous_id).continuousOn
      (hcont_u.mono fun _ (hs : _ ∈ Set.Icc a (a + r)) =>
        le_trans ha hs.1)).intervalIntegrable_of_Icc
        (by linarith)
  have h1 := hu.volterra (a + r) (by linarith)
  have h2 := hu.volterra a ha
  simp only [add_zero] at h1 h2
  rw [h1, h2, map_add, add_comm a r, T.realOperator_add_apply r a hr ha, add_comm r a,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0a' hint_aar,
    ← (T.realOperator r).intervalIntegral_comp_comm hint_0a, semigroupConv_def]
  have hleft : ∫ s in (0 : ℝ)..a, T.realOperator (a + r - s) (A₁ (u (s - τ))) =
      ∫ s in (0 : ℝ)..a, T.realOperator r (T.realOperator (a - s) (A₁ (u (s - τ)))) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ha] at hs
    rw [← T.realOperator_add_apply r (a - s) hr (sub_nonneg.mpr hs.2)]
    congr 2; ring
  have hright : ∫ s in a..(a + r), T.realOperator (a + r - s) (A₁ (u (s - τ))) =
      ∫ s in (0 : ℝ)..r, T.realOperator (r - s) (A₁ (u (s + a - τ))) := by
    have hsub := intervalIntegral.integral_comp_add_right
      (f := fun s => T.realOperator (a + r - s) (A₁ (u (s - τ)))) (a := (0 : ℝ)) (b := r) a
    simp only [zero_add] at hsub
    rw [add_comm r a] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 2; ring
  rw [hleft, hright]; abel

/-- Single-step classical regularity on `[0, b]` (`0 < b`): if `x ∈ T.domain` and `f` is `C¹` on
`[0, b]`, then `v r = T(r) x + semigroupConv T f r` lies in `T.domain`, is `C¹` on `[0, b]`, and
satisfies `v'(r) = A₀ (v r) + f r`. -/
private theorem classical_step_Icc
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) {b : ℝ} (hb : 0 < b)
    {x : X} (hx : x ∈ T.domain) {f f' : ℝ → X}
    (hf : ∀ r ∈ Set.Icc 0 b, HasDerivWithinAt f (f' r) (Set.Icc 0 b) r)
    (hf' : ContinuousOn f' (Set.Icc 0 b)) :
    let v : ℝ → X := fun r => T.realOperator r x + semigroupConv T f r
    (∀ r ∈ Set.Icc 0 b, v r ∈ T.domain) ∧
    (∀ r ∈ Set.Icc 0 b,
      HasDerivWithinAt v (generatorOn T v r + f r) (Set.Icc 0 b) r) ∧
    ContinuousOn (fun r => generatorOn T v r + f r) (Set.Icc 0 b) := by
  intro v
  obtain ⟨hconv_dom, hconv_deriv, hconv_eq⟩ := lemma14_semigroupConv_deriv_Icc T hb hf hf'
  have hTx_dom : ∀ r ∈ Set.Icc 0 b, T.realOperator r x ∈ T.domain := fun _ _ =>
    T.realOperator_mem_domain hx
  have hv_dom : ∀ r ∈ Set.Icc 0 b, v r ∈ T.domain := fun r hr =>
    T.domain.add_mem (hTx_dom r hr) (hconv_dom r hr)
  have hgen_v : ∀ r (hr : r ∈ Set.Icc 0 b),
      generatorOn T v r + f r =
        T.realOperator r (T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩) +
          (f r + T.generator ⟨semigroupConv T f r,
            by rw [T.generator_domain]; exact hconv_dom r hr⟩) := by
    intro r hr
    rw [generatorOn_of_mem T v (hv_dom r hr)]
    have hadd : (⟨v r, by rw [T.generator_domain]; exact hv_dom r hr⟩ : T.generator.domain) =
        ⟨T.realOperator r x, by rw [T.generator_domain]; exact hTx_dom r hr⟩ +
        ⟨semigroupConv T f r, by rw [T.generator_domain]; exact hconv_dom r hr⟩ := rfl
    rw [hadd, T.generator.map_add]
    have hcomm := T.realOperator_generator_map (s := r) ⟨x, hx⟩
    rw [hcomm]; abel
  have hv_deriv : ∀ r ∈ Set.Icc 0 b,
      HasDerivWithinAt v (generatorOn T v r + f r) (Set.Icc 0 b) r := by
    intro r hr
    rw [hgen_v r hr]
    have hd1 := (T.realOperator_hasDerivWithinAt_Ici ⟨x, hx⟩ hr.1).mono
      (fun _ (hs : _ ∈ Set.Icc 0 b) => hs.1)
    rw [T.realOperator_generator_map (s := r) ⟨x, hx⟩] at hd1
    exact hd1.add (hconv_deriv r hr (hconv_dom r hr))
  let f'Ext : ℝ → X := fun r => if r ≤ b then f' r else f' b
  have hf'Ext_cont : ContinuousOn f'Ext (Set.Ici 0) := by
    have hunion : Set.Icc (0 : ℝ) b ∪ Set.Ici b = Set.Ici 0 := by
      ext r; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun h => h.elim And.left (fun h1 => le_trans hb.le h1),
        fun h0 => (le_total r b).elim (fun h1 => Or.inl ⟨h0, h1⟩) Or.inr⟩
    rw [← hunion]
    refine (hf'.congr fun r hr => by simp [f'Ext, hr.2]).union_of_isClosed
      ((continuousOn_const (c := f' b)).congr fun r hr => ?_) isClosed_Icc isClosed_Ici
    rcases eq_or_lt_of_le hr with rfl | hlt
    · simp [f'Ext]
    · simp [f'Ext, not_le.mpr hlt]
  have hv'_cont : ContinuousOn (fun r => generatorOn T v r + f r) (Set.Icc 0 b) := by
    refine (((T.realOperator_continuousOn_Ici
        (T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩)).add
      ((T.realOperator_continuousOn_Ici (f 0)).add
        (continuousOn_semigroupConv T hf'Ext_cont))).mono
      (fun _ (hr : _ ∈ Set.Icc 0 b) => hr.1)).congr fun r hr => ?_
    rw [hgen_v r hr, hconv_eq r hr (hconv_dom r hr)]
    simp only [Pi.add_apply, semigroupConv_def]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hr.1] at hs
    simp [f'Ext, le_trans hs.2 hr.2]
  exact ⟨hv_dom, hv_deriv, hv'_cont⟩

/-- For `0 < τ`, if `φ` is `C¹` on `[-τ, 0]` and `φ 0 ∈ T.domain`, then `homSolFormula2 T A₁ τ
φ` is a classical solution of the delay evolution equation (and hence the unique classical
solution). -/
theorem theorem12_classical_solution
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ φ' : ℝ → X}
    (hφ_deriv : ∀ s ∈ Set.Icc (-τ) 0, HasDerivWithinAt φ (φ' s) (Set.Icc (-τ) 0) s)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-τ) 0))
    (hφ0_dom : φ 0 ∈ T.domain) :
    IsClassicalNonHomSolution T A₁ τ φ (fun _ => 0) (homSolFormula2 T A₁ τ φ) := by
  have hφ_cont : ContinuousOn φ (Set.Icc (-τ) 0) :=
    fun s hs => (hφ_deriv s hs).continuousWithinAt
  have hmild := theorem12_mild_solution T A₁ hτ hφ_cont
  set u : ℝ → X := homSolFormula2 T A₁ τ φ
  set u' : ℝ → X := fun t => generatorOn T u t + A₁ (u (t - τ))
  have hstep : ∀ n : ℕ,
      let b : ℝ := ((n + 1 : ℕ) : ℝ) * τ
      (∀ t ∈ Set.Icc 0 b, u t ∈ T.domain) ∧
      (∀ t ∈ Set.Icc 0 b, HasDerivWithinAt u (u' t) (Set.Icc 0 b) t) ∧
      ContinuousOn u' (Set.Icc 0 b) := by
    intro n
    induction n with
    | zero =>
      have hb : ((0 + 1 : ℕ) : ℝ) * τ = τ := by norm_num
      simp only [hb]
      let f : ℝ → X := fun s => A₁ (φ (s - τ))
      let f' : ℝ → X := fun s => A₁ (φ' (s - τ))
      have hmap0 : Set.MapsTo (fun s : ℝ => s - τ) (Set.Icc 0 τ) (Set.Icc (-τ) 0) :=
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hf_deriv : ∀ r ∈ Set.Icc 0 τ, HasDerivWithinAt f (f' r) (Set.Icc 0 τ) r := by
        intro r hr
        have hsub : HasDerivWithinAt (fun s : ℝ => s - τ) 1 (Set.Icc 0 τ) r :=
          (hasDerivWithinAt_id r (Set.Icc 0 τ)).sub_const τ
        have h1 : HasDerivWithinAt (fun s => φ (s - τ)) (φ' (r - τ)) (Set.Icc 0 τ) r := by
          simpa [Function.comp_def, one_smul] using
            (hφ_deriv (r - τ) (hmap0 hr)).scomp r hsub hmap0
        exact A₁.hasFDerivAt.comp_hasDerivWithinAt r h1
      have hf'_cont : ContinuousOn f' (Set.Icc 0 τ) :=
        A₁.continuous.comp_continuousOn
          (hφ'_cont.comp (continuous_id.fun_sub continuous_const).continuousOn hmap0)
      set v : ℝ → X := fun r => T.realOperator r (φ 0) + semigroupConv T f r
      obtain ⟨hv_dom, hv_deriv, hv'_cont⟩ := classical_step_Icc T hτ hφ0_dom hf_deriv hf'_cont
      have huv : ∀ r ∈ Set.Icc 0 τ, u r = v r := by
        intro r hr
        have h0 := hmild.volterra r hr.1
        simp only [add_zero] at h0
        rw [h0]; change _ = T.realOperator r (φ 0) + semigroupConv T f r
        rw [semigroupConv_def]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hr.1] at hs
        rw [hmild.init (s - τ) (by linarith [hs.1]) (by linarith [hs.2, hr.2])]
      have hu'_eq : ∀ r ∈ Set.Icc 0 τ, u' r = generatorOn T v r + f r := by
        intro r hr
        have hdom_u : u r ∈ T.domain := by rw [huv r hr]; exact hv_dom r hr
        simp only [u', f, generatorOn_of_mem T u hdom_u, generatorOn_of_mem T v (hv_dom r hr),
          hmild.init (r - τ) (by linarith [hr.1]) (by linarith [hr.2])]
        congr 1; exact congrArg T.generator (Subtype.ext (huv r hr))
      refine ⟨fun r hr => by rw [huv r hr]; exact hv_dom r hr,
        fun r hr => by rw [hu'_eq r hr]; exact (hv_deriv r hr).congr huv (huv r hr),
        hv'_cont.congr hu'_eq⟩
    | succ n ih =>
      set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
      set b : ℝ := ((n + 2 : ℕ) : ℝ) * τ
      have ha_pos : 0 < a := by positivity
      have hab : a + τ = b := by simp only [a, b, Nat.cast_add, Nat.cast_one]; ring
      obtain ⟨ih_dom, ih_deriv, ih_cont⟩ := ih
      have hua_dom : u a ∈ T.domain := ih_dom a ⟨ha_pos.le, le_rfl⟩
      let f : ℝ → X := fun s => A₁ (u (s + a - τ))
      let f' : ℝ → X := fun s => A₁ (u' (s + a - τ))
      have hmap : Set.MapsTo (fun s : ℝ => s + a - τ) (Set.Icc 0 τ) (Set.Icc 0 a) :=
        fun s hs => by
          refine ⟨?_, by linarith [hs.2]⟩
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith [hs.1]
      have hf_deriv : ∀ r ∈ Set.Icc 0 τ, HasDerivWithinAt f (f' r) (Set.Icc 0 τ) r := by
        intro r hr
        have hshift : HasDerivWithinAt (fun s : ℝ => s + a - τ) 1 (Set.Icc 0 τ) r :=
          ((hasDerivWithinAt_id r (Set.Icc 0 τ)).add_const a).sub_const τ
        have h1 : HasDerivWithinAt (fun s => u (s + a - τ)) (u' (r + a - τ)) (Set.Icc 0 τ) r := by
          simpa [Function.comp_def, one_smul] using
            (ih_deriv (r + a - τ) (hmap hr)).scomp r hshift hmap
        exact A₁.hasFDerivAt.comp_hasDerivWithinAt r h1
      have hf'_cont : ContinuousOn f' (Set.Icc 0 τ) :=
        A₁.continuous.comp_continuousOn
          (ih_cont.comp ((continuous_id.fun_add continuous_const).fun_sub
            continuous_const).continuousOn hmap)
      set v : ℝ → X := fun r => T.realOperator r (u a) + semigroupConv T f r
      obtain ⟨hv_dom, hv_deriv, hv'_cont⟩ := classical_step_Icc T hτ hua_dom hf_deriv hf'_cont
      have hmap_ab : Set.MapsTo (fun s : ℝ => s - a) (Set.Icc a b) (Set.Icc 0 τ) :=
        fun s hs => ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
      have hshift_u : ∀ t ∈ Set.Icc a b, u t = v (t - a) := by
        intro t ht
        have h0 := isMildHomSolution_shift_volterra T A₁ hmild ha_pos.le (sub_nonneg.mpr ht.1)
        simpa [add_sub_cancel, v, f] using h0
      have hdom_ab : ∀ t ∈ Set.Icc a b, u t ∈ T.domain := fun t ht => by
        rw [hshift_u t ht]; exact hv_dom (t - a) (hmap_ab ht)
      have hu'_ab : ∀ t ∈ Set.Icc a b, u' t = generatorOn T v (t - a) + f (t - a) := by
        intro t ht
        simp only [u', f, generatorOn_of_mem T u (hdom_ab t ht),
          generatorOn_of_mem T v (hv_dom (t - a) (hmap_ab ht)), sub_add_cancel]
        congr 1; exact congrArg T.generator (Subtype.ext (hshift_u t ht))
      have hderiv_ab : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u (u' t) (Set.Icc a b) t := by
        intro t ht
        have hsub : HasDerivWithinAt (fun s : ℝ => s - a) 1 (Set.Icc a b) t :=
          (hasDerivWithinAt_id t (Set.Icc a b)).sub_const a
        have hcomp := (hv_deriv (t - a) (hmap_ab ht)).scomp t hsub hmap_ab
        rw [one_smul, ← hu'_ab t ht] at hcomp
        exact hcomp.congr hshift_u (hshift_u t ht)
      have hcont_ab : ContinuousOn u' (Set.Icc a b) :=
        (hv'_cont.comp (continuous_id.fun_sub continuous_const).continuousOn hmap_ab).congr hu'_ab
      have hunion : Set.Icc 0 a ∪ Set.Icc a b = Set.Icc 0 b := by
        ext t; simp only [Set.mem_union, Set.mem_Icc]
        exact ⟨fun h => h.elim (fun h1 => ⟨h1.1, by linarith [h1.2]⟩)
          (fun h2 => ⟨le_trans ha_pos.le h2.1, h2.2⟩),
          fun h => (le_total t a).elim (fun h1 => Or.inl ⟨h.1, h1⟩) (fun h2 => Or.inr ⟨h2, h.2⟩)⟩
      refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
      · rw [← hunion] at ht; exact ht.elim (ih_dom t) (hdom_ab t)
      · rcases lt_trichotomy t a with hlt | rfl | hgt
        · refine (ih_deriv t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with s hs1 hs2
          exact ⟨hs2.1, hs1.le⟩
        · rw [← hunion]
          exact (ih_deriv a ⟨ha_pos.le, le_rfl⟩).union (hderiv_ab a ⟨le_rfl, by linarith⟩)
        · refine (hderiv_ab t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with s hs1 hs2
          exact ⟨hs1.le, hs2.2⟩
      · rw [← hunion]; exact ih_cont.union_of_isClosed hcont_ab isClosed_Icc isClosed_Icc
  have hex : ∀ t : ℝ, ∃ n : ℕ, t < ((n + 1 : ℕ) : ℝ) * τ := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
    have h1 : t < (n : ℝ) * τ := (div_lt_iff₀ hτ).mp hn
    have h2 : (n : ℝ) * τ ≤ ((n + 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hτ.le
    exact ⟨n, by linarith⟩
  have hmem_all : ∀ t, 0 ≤ t → u t ∈ T.domain := fun t ht => by
    obtain ⟨n, hlt⟩ := hex t; exact (hstep n).1 t ⟨ht, hlt.le⟩
  have hderiv_all : ∀ (t : ℝ) (ht : 0 ≤ t),
      HasDerivWithinAt u
        (T.generator ⟨u t, by rw [T.generator_domain]; exact hmem_all t ht⟩ +
          A₁ (u (t - τ)) + 0)
        (Set.Ici 0) t := by
    intro t ht
    obtain ⟨n, hlt⟩ := hex t
    have hd := ((hstep n).2.1 t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin (s := Set.Ici 0) (by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with s hs1 hs2
      exact ⟨hs2, hs1.le⟩)
    simpa only [u', add_zero, generatorOn_of_mem T u (hmem_all t ht)] using hd
  refine ⟨hmild.cont, hmild.init, hmem_all, hderiv_all, ?_⟩
  intro t ht
  obtain ⟨n, hlt⟩ := hex t
  have hcont_u' : ContinuousWithinAt u' (Set.Ici 0) t :=
    ((hstep n).2.2 t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin (by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with s hs1 hs2
      exact ⟨hs2, hs1.le⟩)
  refine hcont_u'.congr (fun s hs => ?_) ?_
  · rw [(hderiv_all s hs).derivWithin (uniqueDiffOn_Ici 0 s hs)]
    simp only [u', add_zero, generatorOn_of_mem T u (hmem_all s hs)]
  · rw [(hderiv_all t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    simp only [u', add_zero, generatorOn_of_mem T u (hmem_all t ht)]

end Theorem12

/-! ## Section 4: Theorem 11 — Cauchy Formula Representation (``) -/

section Theorem11

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Product rule for `r ↦ dysonSeries T A₁ τ (t - r) (φ r)` when `r ∈ (-τ, 0)`, `0 < t - r`, and
`t - r ≠ τ`. -/
private theorem hasDerivAt_dysonSeries_sub_phi
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t s : ℝ} (hτ : 0 < τ) {φ φ' : ℝ → X}
    (hφ_deriv : ∀ r ∈ Set.Icc (-τ) 0, HasDerivWithinAt φ (φ' r) (Set.Icc (-τ) 0) r)
    (hφ_dom : ∀ r ∈ Set.Icc (-τ) 0, φ r ∈ T.domain)
    (hs : s ∈ Set.Ioo (-τ) 0) (hts : 0 < t - s) (htsne : t - s ≠ τ) :
    HasDerivAt (fun r => dysonSeries T A₁ τ (t - r) (φ r))
      (dysonSeries T A₁ τ (t - s) (φ' s - generatorOn T φ s) -
        dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s))) s := by
  have hs_cc : s ∈ Set.Icc (-τ) 0 := ⟨hs.1.le, hs.2.le⟩
  have hmem : φ s ∈ T.domain := hφ_dom s hs_cc
  have hφd : HasDerivAt φ (φ' s) s :=
    (hφ_deriv s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hSd : HasDerivAt (fun r => dysonSeries T A₁ τ (t - r) (φ s))
      (-(dysonSeries T A₁ τ (t - s) (generatorOn T φ s) +
        dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)))) s := by
    have h0 := (remark2_right_dde T A₁ hτ (φ s) hmem).2 (t - s) hts htsne
    rw [← generatorOn_of_mem T φ hmem, show t - s - τ = t - τ - s by ring] at h0
    have h1 := h0.scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    simp only [Function.comp_def, zero_sub, neg_smul, one_smul] at h1
    exact h1
  rw [hasDerivAt_iff_tendsto_slope]
  have hsub_t : Tendsto (fun r : ℝ => t - r) (𝓝[≠] s) (𝓝[Set.Ici 0] (t - s)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const (y := t)).sub continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : s < t))] with r hr
      exact sub_nonneg.mpr (le_of_lt hr)
  have hprod : Tendsto (fun r : ℝ => (t - r, slope φ s r)) (𝓝[≠] s)
      (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] (t - s, φ' s)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact hsub_t.prodMk (hasDerivAt_iff_tendsto_slope.mp hφd)
  have hterm1 : Tendsto (fun r : ℝ => dysonSeries T A₁ τ (t - r) (slope φ s r))
      (𝓝[≠] s) (𝓝 (dysonSeries T A₁ τ (t - s) (φ' s))) :=
    ((continuousOn_dysonSeries_apply_prod T A₁ hτ (t - s, φ' s)
      ⟨hts.le, Set.mem_univ _⟩).tendsto).comp hprod
  have hadd := hterm1.add (hasDerivAt_iff_tendsto_slope.mp hSd)
  rw [show dysonSeries T A₁ τ (t - s) (φ' s) +
      -(dysonSeries T A₁ τ (t - s) (generatorOn T φ s) +
        dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s))) =
      dysonSeries T A₁ τ (t - s) (φ' s - generatorOn T φ s) -
        dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s)) by rw [map_sub]; abel] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp only [slope_def_module, map_smul, map_sub, smul_sub]; abel

/-- For `0 < τ`, `φ ∈ C¹([-τ, 0], X)` with `φ(s) ∈ D(A₀)` and `s ↦ A₀ φ(s)` continuous on `[-τ,
0]`, `homSolFormula1` and `homSolFormula2` coincide for every `t ≥ -τ`. -/
theorem theorem11_cauchy_formula_eq_formula2
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ φ' : ℝ → X}
    (hφ_deriv : ∀ s ∈ Set.Icc (-τ) 0, HasDerivWithinAt φ (φ' s) (Set.Icc (-τ) 0) s)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-τ) 0))
    (hφ_dom : ∀ s ∈ Set.Icc (-τ) 0, φ s ∈ T.domain)
    (hA₀φ_cont : ContinuousOn (generatorOn T φ) (Set.Icc (-τ) 0)) :
    ∀ t ≥ -τ, homSolFormula1 T A₁ τ φ φ' t = homSolFormula2 T A₁ τ φ t := by
  have hφ_cont : ContinuousOn φ (Set.Icc (-τ) 0) :=
    fun s hs => (hφ_deriv s hs).continuousWithinAt
  have hdiff_cont : ContinuousOn (fun s => φ' s - generatorOn T φ s) (Set.Icc (-τ) 0) :=
    hφ'_cont.sub hA₀φ_cont
  intro t ht
  set F : ℝ → X := fun s => dysonSeries T A₁ τ (t - s) (φ s)
  set g1 : ℝ → X := fun s => dysonSeries T A₁ τ (t - s) (φ' s - generatorOn T φ s)
  set g2 : ℝ → X := fun s => dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s))
  by_cases ht0 : t ≤ 0
  · rw [homSolFormula2_eq_init T A₁ hτ φ ht0, homSolFormula1_def]
    have hint1 : IntervalIntegrable g1 volume (-τ) t :=
      (continuousOn_dysonSeries_comp T A₁ hτ (continuous_const.fun_sub continuous_id).continuousOn
        (hdiff_cont.mono (Set.Icc_subset_Icc_right ht0))
        fun s hs => sub_nonneg.mpr hs.2).intervalIntegrable_of_Icc ht
    obtain ⟨hint2, hI2⟩ := intervalIntegrable_zero_Ioo g1 ht0 fun s hs1 _ => by
      simp only [g1]; rw [dysonSeries_of_neg T A₁ τ (sub_neg.mpr hs1)]; rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI2, add_zero]
    have hF_cont : ContinuousOn F (Set.Icc (-τ) t) :=
      continuousOn_dysonSeries_comp T A₁ hτ (continuous_const.fun_sub continuous_id).continuousOn
        (hφ_cont.mono (Set.Icc_subset_Icc_right ht0)) fun s hs => sub_nonneg.mpr hs.2
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont (fun s hs => by
      have hd := hasDerivAt_dysonSeries_sub_phi T A₁ hτ hφ_deriv hφ_dom
        ⟨hs.1, lt_of_lt_of_le hs.2 ht0⟩ (sub_pos.mpr hs.2) (by linarith [hs.1])
      have hneg : t - τ - s < 0 := by linarith [hs.1]
      rw [dysonSeries_of_neg T A₁ τ hneg] at hd
      simpa only [zero_apply, sub_zero] using hd) hint1
    simp only [F, sub_self, sub_neg_eq_add, dysonSeries_zero T A₁ hτ,
      ContinuousLinearMap.id_apply] at hFTC
    rw [hFTC]; abel
  · push Not at ht0
    rw [homSolFormula1_def, homSolFormula2_of_nonneg T A₁ τ φ ht0.le]
    have hF_cont : ContinuousOn F (Set.Icc (-τ) 0) :=
      continuousOn_dysonSeries_comp T A₁ hτ (continuous_const.fun_sub continuous_id).continuousOn
        hφ_cont fun s hs => by linarith [hs.2]
    have hg1_cont : ContinuousOn g1 (Set.Icc (-τ) 0) :=
      continuousOn_dysonSeries_comp T A₁ hτ (continuous_const.fun_sub continuous_id).continuousOn
        hdiff_cont fun s hs => by linarith [hs.2]
    have hint_g1 : IntervalIntegrable g1 volume (-τ) 0 :=
      hg1_cont.intervalIntegrable_of_Icc (by linarith)
    have hint_g2 : IntervalIntegrable g2 volume (-τ) 0 :=
      intervalIntegrable_homSolFormula2_integrand T A₁ hτ ht0.le hφ_cont
    have hIBP : ∫ s in (-τ)..(0 : ℝ), (g1 s - g2 s) = F 0 - F (-τ) := by
      by_cases htτ : t < τ
      · have hint_1L : IntervalIntegrable (fun s => g1 s - g2 s) volume (-τ) (t - τ) :=
          (hg1_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
            (by linarith) |>.sub
            ((continuousOn_dysonSeries_comp T A₁ hτ
              (continuous_const.fun_sub continuous_id').continuousOn
              (A₁.continuous.comp_continuousOn
                (hφ_cont.mono (Set.Icc_subset_Icc_right (by linarith))))
              fun s hs => by linarith [hs.2]).intervalIntegrable_of_Icc (by linarith))
        have hint_1R : IntervalIntegrable (fun s => g1 s - g2 s) volume (t - τ) 0 :=
          (hg1_cont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
            (by linarith) |>.sub
            (intervalIntegrable_zero_Ioo g2 (by linarith : t - τ ≤ 0) fun s hs1 _ => by
              simp only [g2]; rw [dysonSeries_of_neg T A₁ τ (by linarith)]; rfl).1
        have hI1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -τ ≤ t - τ)
          (hF_cont.mono (Set.Icc_subset_Icc_right (by linarith)))
          (fun s hs => hasDerivAt_dysonSeries_sub_phi T A₁ hτ hφ_deriv hφ_dom
            ⟨hs.1, by linarith [hs.2]⟩ (by linarith [hs.2]) (by linarith [hs.2])) hint_1L
        have hI2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : t - τ ≤ 0)
          (hF_cont.mono (Set.Icc_subset_Icc_left (by linarith)))
          (fun s hs => hasDerivAt_dysonSeries_sub_phi T A₁ hτ hφ_deriv hφ_dom
            ⟨by linarith [hs.1], hs.2⟩ (by linarith [hs.2]) (by linarith [hs.1])) hint_1R
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_1L hint_1R, hI1, hI2]; abel
      · push Not at htτ
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -τ ≤ 0)
          hF_cont (fun s hs => hasDerivAt_dysonSeries_sub_phi T A₁ hτ hφ_deriv hφ_dom
            hs (by linarith [hs.2]) (by linarith [hs.2])) (hint_g1.sub hint_g2)
    rw [intervalIntegral.integral_sub hint_g1 hint_g2] at hIBP
    simp only [F, sub_zero, sub_neg_eq_add] at hIBP
    calc dysonSeries T A₁ τ (t + τ) (φ (-τ)) + ∫ s in (-τ)..(0 : ℝ), g1 s
        = dysonSeries T A₁ τ (t + τ) (φ (-τ)) +
            ((∫ s in (-τ)..(0 : ℝ), g1 s) - (∫ s in (-τ)..(0 : ℝ), g2 s)) +
            ∫ s in (-τ)..(0 : ℝ), g2 s := by abel
      _ = dysonSeries T A₁ τ t (φ 0) + ∫ s in (-τ)..(0 : ℝ), g2 s := by rw [hIBP]; abel

omit [CompleteSpace X] in
/-- Congruence of classical homogeneous solutions under agreement on `[-τ, ∞)`. -/
private theorem isClassicalHomSolution_congr
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ u v : ℝ → X}
    (hu : IsClassicalNonHomSolution T A₁ τ φ (fun _ => 0) u) (huv : ∀ t ≥ -τ, v t = u t) :
    IsClassicalNonHomSolution T A₁ τ φ (fun _ => 0) v := by
  have hmem : ∀ t, 0 ≤ t → v t ∈ T.domain := fun t ht => by
    rw [huv t (by linarith)]; exact hu.mem_domain t ht
  have hderiv : ∀ (t : ℝ) (ht : 0 ≤ t),
      HasDerivWithinAt v
        (T.generator ⟨v t, by rw [T.generator_domain]; exact hmem t ht⟩ +
          A₁ (v (t - τ)) + 0)
        (Set.Ici 0) t := by
    intro t ht
    have h0 := (hu.hasDeriv t ht).congr (fun s hs => huv s (by linarith [Set.mem_Ici.mp hs]))
      (huv t (by linarith))
    have hgen : T.generator ⟨u t, by rw [T.generator_domain]; exact hu.mem_domain t ht⟩ =
        T.generator ⟨v t, by rw [T.generator_domain]; exact hmem t ht⟩ :=
      congrArg T.generator (Subtype.ext (huv t (by linarith)).symm)
    rwa [hgen, ← huv (t - τ) (by linarith)] at h0
  refine ⟨hu.cont.congr fun t ht => huv t ht,
    fun t ht1 ht2 => (huv t ht1).trans (hu.init t ht1 ht2),
    hmem, hderiv, ?_⟩
  refine hu.contDeriv.congr fun t ht => ?_
  have ht0 : 0 ≤ t := ht
  dsimp only
  rw [(hderiv t ht0).derivWithin (uniqueDiffOn_Ici 0 t ht),
    (hu.hasDeriv t ht0).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hgen : T.generator ⟨v t, by rw [T.generator_domain]; exact hmem t ht0⟩ =
      T.generator ⟨u t, by rw [T.generator_domain]; exact hu.mem_domain t ht0⟩ :=
    congrArg T.generator (Subtype.ext (huv t (by linarith)))
  rw [hgen, huv (t - τ) (by linarith)]

/-- Under `0 < τ`, `φ ∈ C¹([-τ, 0], X)`, `φ(s) ∈ D(A₀)` on `[-τ, 0]`, and `s ↦ A₀ φ(s)`
continuous on `[-τ, 0]`, `homSolFormula1 T A₁ τ φ φ'` is the unique classical solution of the
homogeneous delay evolution equation. -/
theorem theorem11_classical_representation
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ φ' : ℝ → X}
    (hφ_deriv : ∀ s ∈ Set.Icc (-τ) 0, HasDerivWithinAt φ (φ' s) (Set.Icc (-τ) 0) s)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-τ) 0))
    (hφ_dom : ∀ s ∈ Set.Icc (-τ) 0, φ s ∈ T.domain)
    (hA₀φ_cont : ContinuousOn (generatorOn T φ) (Set.Icc (-τ) 0)) :
    IsClassicalNonHomSolution T A₁ τ φ (fun _ => 0) (homSolFormula1 T A₁ τ φ φ') ∧
    ∀ u, IsClassicalNonHomSolution T A₁ τ φ (fun _ => 0) u →
      ∀ t ≥ -τ, u t = homSolFormula1 T A₁ τ φ φ' t := by
  have hcl2 := theorem12_classical_solution T A₁ hτ hφ_deriv hφ'_cont
    (hφ_dom 0 ⟨by linarith, le_rfl⟩)
  have heq := theorem11_cauchy_formula_eq_formula2 T A₁ hτ hφ_deriv hφ'_cont hφ_dom hA₀φ_cont
  have hcl1 := isClassicalHomSolution_congr T A₁ hτ hcl2 heq
  exact ⟨hcl1, fun u hu => isClassicalHomSolution_unique T A₁ hτ hu hcl1⟩

end Theorem11

/-! ## Section 5: Erratum 2 — Counterexample to Theorems 12 and 15 -/

section Erratum2

private abbrev erratumL2 : Type := lp (fun _ : ℕ => ℂ) 2

private theorem erratumL2_norm_sq (x : erratumL2) : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal) x
  rw [h2] at h; simpa only [Real.rpow_two] using h

private theorem erratumL2_mem_iff (f : ℕ → ℂ) :
    Memℓp f 2 ↔ Summable (fun n : ℕ => ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

/-- Dominated convergence to `0` for `tsum` of nonnegative terms. -/
private theorem erratum_tendsto_tsum_zero {α : Type*} {l : Filter α}
    {f : α → ℕ → ℝ} {b : ℕ → ℝ} (hb : Summable b) (hb_nonneg : ∀ n, 0 ≤ b n)
    (hf_nonneg : ∀ a n, 0 ≤ f a n)
    (hf_le : ∀ᶠ a in l, ∀ n, f a n ≤ b n)
    (hf_tendsto : ∀ n, Tendsto (fun a => f a n) l (𝓝 0)) :
    Tendsto (fun a => ∑' n : ℕ, f a n) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add b) (ε / 2) (half_pos hε)
  have htail_lt : ∑' n : ℕ, b (n + N) < ε / 2 := by
    have h0 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => hb_nonneg (n + N))] at h0
  have hfin : Tendsto (fun a => ∑ n ∈ Finset.range N, f a n) l (𝓝 0) := by
    clear hN htail_lt
    induction N with
    | zero => simpa using tendsto_const_nhds
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      simpa only [add_zero] using ih.add (hf_tendsto k)
  filter_upwards [hf_le, Metric.tendsto_nhds.mp hfin (ε / 2) (half_pos hε)] with a ha_le ha_fin
  have hsumm : Summable (f a) := Summable.of_nonneg_of_le (hf_nonneg a) ha_le hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (hf_nonneg a)),
    ← hsumm.sum_add_tsum_nat_add N]
  have h1 : ∑ n ∈ Finset.range N, f a n < ε / 2 := by
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun n _ => hf_nonneg a n)] at ha_fin
  have h2 : ∑' n : ℕ, f a (n + N) ≤ ∑' n : ℕ, b (n + N) :=
    Summable.tsum_le_tsum (fun n => ha_le (n + N))
      (hsumm.comp_injective (add_left_injective N)) (hb.comp_injective (add_left_injective N))
  linarith

private def erratumPhase (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ))

private theorem norm_erratumPhase (n : ℕ) (t : ℝ) : ‖erratumPhase n t‖ = 1 := by
  simp only [erratumPhase]
  rw [show Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ) =
      ((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem erratumUnitary_mem (t : ℝ) (x : erratumL2) :
    Memℓp (fun n => erratumPhase n t * x n) 2 := by
  rw [erratumL2_mem_iff]
  simpa only [norm_mul, norm_erratumPhase, one_mul] using (erratumL2_mem_iff x).mp (lp.memℓp x)

/-- Unitary diagonal operator $U(t) x = (e^{i(n+1)t} x_n)_n$ on `erratumL2`. -/
private def erratumUnitaryOp (t : ℝ) : erratumL2 →L[ℝ] erratumL2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => erratumPhase n t * x n, erratumUnitary_mem t x⟩
      map_add' := fun x y => by
        ext n; simp only [lp.coeFn_add, Pi.add_apply]
        change erratumPhase n t * (x n + y n) = _; ring
      map_smul' := fun r x => by
        ext n; simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul]
        change erratumPhase n t * ((r : ℂ) * x n) = _; ring }
    1 (fun x => by
      rw [one_mul]
      have hsq : ‖(⟨fun n => erratumPhase n t * x n,
          erratumUnitary_mem t x⟩ : erratumL2)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [erratumL2_norm_sq, erratumL2_norm_sq]
        refine tsum_congr fun n => ?_
        change ‖erratumPhase n t * x n‖ ^ 2 = ‖x n‖ ^ 2; rw [norm_mul, norm_erratumPhase, one_mul]
      exact le_of_sq_le_sq hsq.le (norm_nonneg x))

private theorem erratumUnitaryOp_apply (t : ℝ) (x : erratumL2) (n : ℕ) :
    erratumUnitaryOp t x n = erratumPhase n t * x n := rfl

/-- The unitary $C_0$-semigroup $T(t) x = (e^{i(n+1)t} x_n)_n$ on `erratumL2`. -/
private def erratumUnitarySemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup erratumL2 where
  toFun t := erratumUnitaryOp (t : ℝ)
  map_zero' := ContinuousLinearMap.ext fun x => by
    ext n; simp [erratumUnitaryOp_apply, erratumPhase]
  map_add' s t := ContinuousLinearMap.ext fun x => by
    ext n; simp only [ContinuousLinearMap.comp_apply, erratumUnitaryOp_apply, erratumPhase,
      NNReal.coe_add, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  continuousAt_zero' x := by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : erratumUnitaryOp (0 : ℝ) x = x := by
      ext n; simp [erratumUnitaryOp_apply, erratumPhase]
    simp only [NNReal.coe_zero, h0]
    have hsq : Tendsto (fun t : ℝ≥0 => ‖erratumUnitaryOp (t : ℝ) x - x‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have heq : (fun t : ℝ≥0 => ‖erratumUnitaryOp (t : ℝ) x - x‖ ^ 2) =
          fun t : ℝ≥0 => ∑' n : ℕ, ‖(erratumPhase n (t : ℝ) - 1) * x n‖ ^ 2 := by
        ext t; rw [erratumL2_norm_sq]
        exact tsum_congr fun n => by
          rw [lp.coeFn_sub, Pi.sub_apply, erratumUnitaryOp_apply, sub_mul, one_mul]
      rw [heq]
      refine erratum_tendsto_tsum_zero (((erratumL2_mem_iff x).mp (lp.memℓp x)).mul_left 4)
        (fun _ => by positivity) (fun _ _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun t n => ?_) (fun n => ?_)
      · rw [norm_mul, mul_pow]
        have h1 : ‖erratumPhase n (t : ℝ) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [norm_erratumPhase, norm_one]; norm_num)
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [norm_nonneg (erratumPhase n (t : ℝ) - 1)]) (sq_nonneg _)
      · have hcont : Continuous (fun t : ℝ≥0 => ‖(erratumPhase n (t : ℝ) - 1) * x n‖ ^ 2) := by
          unfold erratumPhase; continuity
        simpa [erratumPhase] using hcont.tendsto 0
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq

private theorem erratumUnitarySemigroup_realOperator_apply {t : ℝ} (ht : 0 ≤ t)
    (x : erratumL2) (n : ℕ) :
    erratumUnitarySemigroup.realOperator t x n = erratumPhase n t * x n := by
  rw [erratumUnitarySemigroup.realOperator_def]
  change erratumUnitaryOp (t.toNNReal : ℝ) x n = erratumPhase n t * x n
  rw [Real.coe_toNNReal t ht, erratumUnitaryOp_apply]

/-- Coordinate projection `x ↦ x n` as a real continuous linear map `erratumL2 →L[ℝ] ℂ`. -/
private def erratumCoordProj (n : ℕ) : erratumL2 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x n)

private theorem erratumCoordProj_apply (n : ℕ) (x : erratumL2) :
    erratumCoordProj n x = x n := rfl

private theorem summable_inv_nat_succ_sq :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
  (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))

private theorem erratumPhi_mem (s : ℝ) :
    Memℓp (fun n => ((-s / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * erratumPhase n s) 2 := by
  rw [erratumL2_mem_iff]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (summable_inv_nat_succ_sq.mul_left (s ^ 2))
  rw [norm_mul, norm_erratumPhase, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_pow, neg_sq, mul_one_div]

/-- The continuous initial history $\varphi(s)_n = \frac{-s}{n+1} e^{i(n+1)s}$ in `erratumL2`. -/
private def erratumPhi (s : ℝ) : erratumL2 :=
  ⟨fun n => ((-s / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * erratumPhase n s, erratumPhi_mem s⟩

private theorem erratumPhi_apply (s : ℝ) (n : ℕ) :
    erratumPhi s n = ((-s / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * erratumPhase n s := rfl

private theorem erratumPhi_zero : erratumPhi 0 = 0 := by ext n; simp [erratumPhi_apply]

private theorem continuousOn_erratumPhi : ContinuousOn erratumPhi (Set.Icc (-1) 0) := by
  intro s₀ hs₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun s : ℝ => ‖erratumPhi s - erratumPhi s₀‖ ^ 2)
      (𝓝[Set.Icc (-1) 0] s₀) (𝓝 0) := by
    have heq : (fun s : ℝ => ‖erratumPhi s - erratumPhi s₀‖ ^ 2) =
        fun s : ℝ => ∑' n : ℕ, ‖erratumPhi s n - erratumPhi s₀ n‖ ^ 2 := by
      ext s; rw [erratumL2_norm_sq]; rfl
    rw [heq]
    refine erratum_tendsto_tsum_zero (summable_inv_nat_succ_sq.mul_left 4)
      (fun _ => by positivity) (fun _ _ => sq_nonneg _) ?_ (fun n => ?_)
    · filter_upwards [self_mem_nhdsWithin] with s hs n
      have hbd : ∀ r ∈ Set.Icc (-1 : ℝ) 0, ‖erratumPhi r n‖ ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
        intro r hr
        rw [erratumPhi_apply, norm_mul, norm_erratumPhase, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [abs_of_nonpos hr.2]; linarith [hr.1]
      have hsum : ‖erratumPhi s n - erratumPhi s₀ n‖ ≤ 2 / ((n + 1 : ℕ) : ℝ) :=
        (norm_sub_le _ _).trans ((add_le_add (hbd s hs) (hbd s₀ hs₀)).trans_eq (by ring))
      calc ‖erratumPhi s n - erratumPhi s₀ n‖ ^ 2
          ≤ (2 / ((n + 1 : ℕ) : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (erratumPhi s n - erratumPhi s₀ n)]) hsum
        _ = 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
    · have hcont : Continuous (fun s : ℝ => ‖erratumPhi s n - erratumPhi s₀ n‖ ^ 2) := by
        simp only [erratumPhi_apply, erratumPhase]; continuity
      simpa using (hcont.tendsto s₀).mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq

/-- On the genuine Banach space $X = \ell^2(\mathbb{N}, \mathbb{C})$ (viewed over $\mathbb{R}$),
there exist a $C_0$-semigroup $T$, bounded operator $A_1 = I$, delay $\tau = 1 > 0$, and
continuous initial history $\varphi \in C([-1, 0], X)$ with $\varphi(0) \in \mathcal{D}(A_0)$
for which no classical solution (homogeneous or non-homogeneous with $g \equiv 0$) exists. -/
theorem erratum_theorem12_15_no_classical_solution :
    ∃ (T : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ => ℂ) 2))
      (A₁ : lp (fun _ : ℕ => ℂ) 2 →L[ℝ] lp (fun _ : ℕ => ℂ) 2)
      (τ : ℝ) (φ : ℝ → lp (fun _ : ℕ => ℂ) 2),
      0 < τ ∧
      ContinuousOn φ (Set.Icc (-τ) 0) ∧
      φ 0 ∈ T.domain ∧
      (¬ ∃ u, IsClassicalNonHomSolution T A₁ τ φ (fun _ => 0) u) := by
  refine ⟨erratumUnitarySemigroup, ContinuousLinearMap.id ℝ _, 1, erratumPhi, zero_lt_one,
    continuousOn_erratumPhi, by rw [erratumPhi_zero]; exact erratumUnitarySemigroup.domain.zero_mem,
    ?_⟩
  rintro ⟨u, hu⟩
  have hmild := isClassicalHomSolution_toMild erratumUnitarySemigroup
    (ContinuousLinearMap.id ℝ erratumL2) zero_lt_one hu
  have hu1_coord : ∀ n : ℕ, u 1 n = (1 / (2 * ((n + 1 : ℕ) : ℝ)) : ℝ) := by
    intro n
    have hvol := hmild.volterra 1 zero_le_one
    simp only [ContinuousLinearMap.id_apply, add_zero, erratumPhi_zero, map_zero, zero_add] at hvol
    have hint : IntervalIntegrable
        (fun s => erratumUnitarySemigroup.realOperator (1 - s) (u (s - 1))) volume 0 1 :=
      (erratumUnitarySemigroup.continuousOn_realOperator_apply
        (continuous_const.fun_sub continuous_id').continuousOn
        (hmild.cont.comp (continuous_id'.fun_sub continuous_const).continuousOn
          fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) => by simp only [Set.mem_Ici]; linarith [hs.1]))
        |>.intervalIntegrable_of_Icc zero_le_one
    have hproj := congrArg (erratumCoordProj n) hvol
    rw [← (erratumCoordProj n).intervalIntegral_comp_comm hint] at hproj
    simp only [erratumCoordProj_apply] at hproj
    have hcongr : ∫ s in (0 : ℝ)..1,
          erratumUnitarySemigroup.realOperator (1 - s) (u (s - 1)) n =
        ∫ s in (0 : ℝ)..1, (((1 - s) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [hmild.init (s - 1) (by linarith [hs.1]) (by linarith [hs.2]),
        erratumUnitarySemigroup_realOperator_apply (sub_nonneg.mpr hs.2),
        erratumPhi_apply, ← mul_assoc, mul_comm (erratumPhase n (1 - s)), mul_assoc]
      have hphase : erratumPhase n (1 - s) * erratumPhase n (s - 1) = 1 := by
        simp only [erratumPhase, ← Complex.exp_add]
        rw [show Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * ((1 - s : ℝ) : ℂ) +
            Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * ((s - 1 : ℝ) : ℂ) = 0 by push_cast; ring,
          Complex.exp_zero]
      rw [hphase, mul_one]; congr 1; ring
    rw [hcongr, intervalIntegral.integral_ofReal] at hproj
    have hreal : ∫ s in (0 : ℝ)..1, (1 - s) / ((n + 1 : ℕ) : ℝ) =
        1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_div]
      have h1 : ∫ s in (0 : ℝ)..1, (1 - s) = (1 : ℝ) / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
        norm_num
      rw [h1]; ring
    rw [hreal] at hproj; exact hproj
  have hdom : u 1 ∈ erratumUnitarySemigroup.domain := hu.mem_domain 1 zero_le_one
  obtain ⟨y, hy⟩ := (erratumUnitarySemigroup.mem_domain_iff_tendsto (u 1)).mp hdom
  have hy_coord : ∀ n : ℕ, y n = Complex.I / 2 := by
    intro n
    have h1 : Tendsto (fun h : ℝ =>
          erratumCoordProj n ((1 / h) • (erratumUnitarySemigroup.realOperator h (u 1) - u 1)))
        (𝓝[>] 0) (𝓝 (y n)) := by
      simpa only [Function.comp_def, erratumCoordProj_apply] using
        ((erratumCoordProj n).continuous.tendsto y).comp hy
    have h2 : Tendsto (fun h : ℝ => ((h⁻¹ : ℝ) : ℂ) * (erratumPhase n h - 1) * u 1 n)
        (𝓝[>] 0) (𝓝 (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * u 1 n)) := by
      have hd : HasDerivAt (fun h : ℝ => erratumPhase n h)
          (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ)) 0 := by
        have hlin : HasDerivAt
            (fun h : ℝ => Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * (h : ℂ))
            (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ)) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
            (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ))
        simpa [erratumPhase] using hlin.cexp
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx => ne_of_gt hx
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
      refine (hslope.mul_const (u 1 n)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp only [slope_def_module, sub_zero, erratumPhase, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, Complex.real_smul, Complex.ofReal_inv]
    have h1_eq : (fun h : ℝ =>
          erratumCoordProj n ((1 / h) • (erratumUnitarySemigroup.realOperator h (u 1) - u 1)))
        =ᶠ[𝓝[>] 0]
        (fun h : ℝ => ((h⁻¹ : ℝ) : ℂ) * (erratumPhase n h - 1) * u 1 n) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [erratumCoordProj_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply,
        Complex.real_smul, one_div, erratumUnitarySemigroup_realOperator_apply (le_of_lt hh)]
      ring
    have hlim := tendsto_nhds_unique (h1.congr' h1_eq) h2
    rw [hlim, hu1_coord n]
    have hne : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast; field_simp [hne]
  have ht0 : Tendsto (fun n : ℕ => ‖y n‖ ^ 2) atTop (𝓝 0) :=
    ((erratumL2_mem_iff y).mp (lp.memℓp y)).tendsto_atTop_zero
  have hconst : (fun n : ℕ => ‖y n‖ ^ 2) = fun _ => (1 / 4 : ℝ) := by
    ext n; rw [hy_coord n, norm_div, Complex.norm_I]; norm_num
  rw [hconst] at ht0
  have h01 : (1 / 4 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht0
  norm_num at h01

end Erratum2

end Papers.arxiv_2110_12515

end
