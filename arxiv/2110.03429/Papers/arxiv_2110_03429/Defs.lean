module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Non-asymptotic tails estimations for sums of random vectors having moderate decreasing
   tails", arXiv:2110.03429, https://arxiv.org/abs/2110.03429. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.Moments.SubPhiSpace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Moderate Decreasing Tails and Grand Lebesgue Spaces

This module defines the basic probabilistic, asymptotic, and metric-entropy objects used
throughout the formalization of M. R. Formica, E. Ostrovsky, and L. Sirota,
*Non-asymptotic tails estimations for sums of random vectors having moderate decreasing tails*
(`arXiv:2110.03429v1`).

## Main declarations

- `Papers.arxiv_2110_03429.normedSum`: classical $n^{-1/2}$-normalized partial sum $S_n$.
- `Papers.arxiv_2110_03429.tailProb`: tail probability $T[\xi](u) = \mathbf{P}(\|\xi\| > u)$.
- `Papers.arxiv_2110_03429.uniformTail`: uniform tail
  $Q[\xi](u) = \sup_{n \ge 1} T[S_n](u)$.
- `Papers.arxiv_2110_03429.IsWeaklyCentered`,
  `Papers.arxiv_2110_03429.HasFiniteWeakSecondMoment`: weak centering and weak second-moment
  conditions in a Banach space.
- `Papers.arxiv_2110_03429.HasMDT`: moderate decreasing tail class
  $\mathrm{MDT}(\beta, \gamma, V)$.
- `Papers.arxiv_2110_03429.grandLebesgueIntervalENorm`: Grand Lebesgue Space extended seminorm on
  $[2, b)$ for $b \in (2, \infty]$.
- `Papers.arxiv_2110_03429.naturalFunction`: natural generating function
  $\psi[\xi](p) = \|\xi\|_p$.
- `Papers.arxiv_2110_03429.regionalYoungFenchel`: regional Young-Fenchel transform on $[2, b)$.
- `Papers.arxiv_2110_03429.thetaProfile`, `Papers.arxiv_2110_03429.thetaProfileCorrected`,
  `Papers.arxiv_2110_03429.naturalGenFun`: moment growth profiles $\theta[\gamma]_{\beta, V}(p)$
  and generating function $\psi_\gamma(p) = \theta[\gamma]_{\beta, V}(p)^{1/p}$.
- `Papers.arxiv_2110_03429.naturalPseudoDist`: natural $G\psi_\gamma$ pseudo-metric on an index
  set $Z$.
- `Papers.arxiv_2110_03429.metricEntropyExpIntegral`,
  `Papers.arxiv_2110_03429.repairedEntropyIntegral`: entropic integrals of covering numbers.

## Source correspondence

- `main.tex` (`arXiv:2110.03429v1`): Eq. (1),
  Eq. (2), Definition 1.1 (Eq. (3)), Eq. (4), Section 2 Grand
  Lebesgue Space norm, Eq. (5), regional Young-Fenchel transform, Eq. (8)–(10),
  Section 3 Eq. (18), Eq. (20), and Eq. (21).

## Formalization notes

- For $\gamma \le -1$ and slowly varying functions vanishing at infinity such as
  $V(y) = (\ln(y + e))^{-1}$, the raw profile `thetaProfile` underestimates moments as
  $p \to \beta^-$; `thetaProfileCorrected` records the sharp corrected profile.
- For $-1 < \gamma < 0$, the entropic integrand $N^{(\gamma+1)/\beta}$ is too weak to control
  suprema of random fields; `repairedEntropyIntegral` records the sharp logarithmic factor.
-/

@[expose] public section

namespace Papers.arxiv_2110_03429

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section ProblemSetup

variable {Ω E : Type*}

/-- Classical $n^{-1/2}$-normalized partial sum $S_n = n^{-1/2} \sum_{i=0}^{n-1} \xi_i$. -/
noncomputable def normedSum [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) • ∑ i ∈ Finset.range n, ξ i ω

lemma normedSum_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    normedSum ξ n ω = (n : ℝ) ^ (-(1 / 2 : ℝ)) • ∑ i ∈ Finset.range n, ξ i ω := rfl

@[simp]
lemma normedSum_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    normedSum ξ n ω = (n : ℝ) ^ (-(1 / 2 : ℝ)) • ∑ i ∈ Finset.range n, ξ i ω := rfl

theorem normedSum_one [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : ℕ → Ω → E) (ω : Ω) :
    normedSum ξ 1 ω = ξ 0 ω := by
  simp

/-- Tail probability function $T[\xi](u) = \mathbf{P}(\|\xi\| > u)$. -/
noncomputable def tailProb [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (ξ : Ω → E) (u : ℝ) : ℝ :=
  μ.real {ω | u < ‖ξ ω‖}

lemma tailProb_def [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (ξ : Ω → E) (u : ℝ) :
    tailProb μ ξ u = μ.real {ω | u < ‖ξ ω‖} := rfl

theorem tailProb_nonneg [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (ξ : Ω → E) (u : ℝ) :
    0 ≤ tailProb μ ξ u :=
  measureReal_nonneg

theorem tailProb_le_one [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → E) (u : ℝ) :
    tailProb μ ξ u ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

theorem tailProb_anti [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ξ : Ω → E) :
    Antitone (tailProb μ ξ) := by
  intro u v huv
  exact measureReal_mono (fun _ hω ↦ lt_of_le_of_lt huv hω)

theorem tailProb_const_smul [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ξ : Ω → E) {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    tailProb μ (fun ω ↦ c • ξ ω) u = tailProb μ ξ (u / |c|) := by
  simp only [tailProb_def, norm_smul, Real.norm_eq_abs]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [div_lt_iff₀ (abs_pos.mpr hc), mul_comm]

/-- Uniform tail function $Q[\xi](u) = \sup_{n \ge 1} T[S_n](u)$ for normed partial sums. -/
noncomputable def uniformTail [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ξ : ℕ → Ω → E) (u : ℝ) : ℝ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n), tailProb μ (normedSum ξ n) u

lemma uniformTail_def [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ξ : ℕ → Ω → E) (u : ℝ) :
    uniformTail μ ξ u = ⨆ (n : ℕ) (_ : 1 ≤ n), tailProb μ (normedSum ξ n) u := rfl

theorem tailProb_normedSum_le_uniformTail [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    tailProb μ (normedSum ξ n) u ≤ uniformTail μ ξ u := by
  rw [uniformTail_def]
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ ⨆ (_ : 1 ≤ m), tailProb μ (normedSum ξ m) u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : 1 ≤ m
    · simp [hm, tailProb_le_one]
    · simp [hm]
  have hinner : tailProb μ (normedSum ξ n) u ≤
      ⨆ (_ : 1 ≤ n), tailProb μ (normedSum ξ n) u := by
    simp [hn]
  exact hinner.trans (le_ciSup hbdd n)

theorem tailProb_zero_le_uniformTail [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → E) (u : ℝ) :
    tailProb μ (ξ 0) u ≤ uniformTail μ ξ u := by
  have h1 := tailProb_normedSum_le_uniformTail μ ξ le_rfl u
  have heq : normedSum ξ 1 = ξ 0 := funext (normedSum_one ξ)
  rwa [heq] at h1

theorem uniformTail_nonneg [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → E) (u : ℝ) :
    0 ≤ uniformTail μ ξ u :=
  (tailProb_nonneg μ (ξ 0) u).trans (tailProb_zero_le_uniformTail μ ξ u)

theorem uniformTail_le_one [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → E) (u : ℝ) :
    uniformTail μ ξ u ≤ 1 := by
  rw [uniformTail_def]
  refine ciSup_le fun n ↦ ?_
  by_cases hn : 1 ≤ n
  · simp [hn, tailProb_le_one]
  · simp [hn]

/-- Weak centering condition $\forall y \in B^*, \mathbf{E}[y(\xi)] = 0$. -/
def IsWeaklyCentered [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ξ : Ω → E) : Prop :=
  ∀ y : StrongDual ℝ E, Integrable (fun ω ↦ y (ξ ω)) μ ∧ ∫ ω, y (ξ ω) ∂μ = 0

lemma isWeaklyCentered_def [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ξ : Ω → E) :
    IsWeaklyCentered μ ξ =
      (∀ y : StrongDual ℝ E, Integrable (fun ω ↦ y (ξ ω)) μ ∧ ∫ ω, y (ξ ω) ∂μ = 0) := rfl

@[simp]
theorem isWeaklyCentered_iff [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ξ : Ω → E) :
    IsWeaklyCentered μ ξ ↔
      ∀ y : StrongDual ℝ E, Integrable (fun ω ↦ y (ξ ω)) μ ∧ ∫ ω, y (ξ ω) ∂μ = 0 := Iff.rfl

theorem isWeaklyCentered_real_iff [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → ℝ) :
    IsWeaklyCentered μ ξ ↔ Integrable ξ μ ∧ ∫ ω, ξ ω ∂μ = 0 := by
  constructor
  · intro h
    simpa using h (ContinuousLinearMap.id ℝ ℝ)
  · rintro ⟨hint, hzero⟩ y
    have hy : (fun ω ↦ y (ξ ω)) = fun ω ↦ y 1 * ξ ω := funext fun ω ↦ by
      simpa [smul_eq_mul, mul_comm] using y.map_smul (ξ ω) (1 : ℝ)
    rw [hy]
    exact ⟨hint.const_mul (y 1), by simp [integral_const_mul, hzero]⟩

/-- Finite weak second-moment condition $\forall y \in B^*, y(\xi) \in L^2(\mathbf{P})$. -/
def HasFiniteWeakSecondMoment [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ξ : Ω → E) : Prop :=
  ∀ y : StrongDual ℝ E, MemLp (fun ω ↦ y (ξ ω)) 2 μ

lemma hasFiniteWeakSecondMoment_def [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ξ : Ω → E) :
    HasFiniteWeakSecondMoment μ ξ =
      (∀ y : StrongDual ℝ E, MemLp (fun ω ↦ y (ξ ω)) 2 μ) := rfl

@[simp]
theorem hasFiniteWeakSecondMoment_iff [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ξ : Ω → E) :
    HasFiniteWeakSecondMoment μ ξ ↔
      ∀ y : StrongDual ℝ E, MemLp (fun ω ↦ y (ξ ω)) 2 μ := Iff.rfl

/-- Moderate decreasing tail class $\mathrm{MDT}(\beta, \gamma, V)$: $\beta > 2$, $V$ is positive,
continuous on $(0, \infty)$, and slowly varying at infinity, and
$T[\xi](u) \le u^{-\beta} (\ln u)^\gamma V(\ln u)$ for all $u \ge e$. -/
def HasMDT [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (ξ : Ω → E) (β γ : ℝ) (V : ℝ → ℝ) : Prop :=
  2 < β ∧ Asymptotics.IsSlowlyVarying V ∧ ContinuousOn V (Set.Ioi 0) ∧
    (∀ y > 0, 0 < V y) ∧
    ∀ u ≥ Real.exp 1, tailProb μ ξ u ≤ u ^ (-β) * (Real.log u) ^ γ * V (Real.log u)

lemma hasMDT_def [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (ξ : Ω → E) (β γ : ℝ) (V : ℝ → ℝ) :
    HasMDT μ ξ β γ V =
      (2 < β ∧ Asymptotics.IsSlowlyVarying V ∧ ContinuousOn V (Set.Ioi 0) ∧
        (∀ y > 0, 0 < V y) ∧
        ∀ u ≥ Real.exp 1, tailProb μ ξ u ≤ u ^ (-β) * (Real.log u) ^ γ * V (Real.log u)) := rfl

@[simp]
theorem hasMDT_iff [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (ξ : Ω → E) (β γ : ℝ) (V : ℝ → ℝ) :
    HasMDT μ ξ β γ V ↔
      2 < β ∧ Asymptotics.IsSlowlyVarying V ∧ ContinuousOn V (Set.Ioi 0) ∧
        (∀ y > 0, 0 < V y) ∧
        ∀ u ≥ Real.exp 1, tailProb μ ξ u ≤ u ^ (-β) * (Real.log u) ^ γ * V (Real.log u) :=
  Iff.rfl

theorem HasMDT.two_lt_beta [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {ξ : Ω → E} {β γ : ℝ} {V : ℝ → ℝ} (h : HasMDT μ ξ β γ V) :
    2 < β := h.1

theorem HasMDT.isSlowlyVarying [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {ξ : Ω → E} {β γ : ℝ} {V : ℝ → ℝ} (h : HasMDT μ ξ β γ V) :
    Asymptotics.IsSlowlyVarying V := h.2.1

theorem HasMDT.continuousOn [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {ξ : Ω → E} {β γ : ℝ} {V : ℝ → ℝ} (h : HasMDT μ ξ β γ V) :
    ContinuousOn V (Set.Ioi 0) := h.2.2.1

theorem HasMDT.pos [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {ξ : Ω → E} {β γ : ℝ} {V : ℝ → ℝ} (h : HasMDT μ ξ β γ V)
    {y : ℝ} (hy : 0 < y) : 0 < V y := h.2.2.2.1 y hy

theorem HasMDT.tailProb_le [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {ξ : Ω → E} {β γ : ℝ} {V : ℝ → ℝ} (h : HasMDT μ ξ β γ V)
    {u : ℝ} (hu : Real.exp 1 ≤ u) :
    tailProb μ ξ u ≤ u ^ (-β) * (Real.log u) ^ γ * V (Real.log u) :=
  h.2.2.2.2 u hu

end ProblemSetup

section GrandLebesgueInterval

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Grand Lebesgue Space extended seminorm on $[2, b)$ for $b \in (2, \infty]$:
$\|X\|_{G\psi(b)} = \sup_{2 \le p < b} \|X\|_p / \psi(p)$. -/
noncomputable def grandLebesgueIntervalENorm (b : EReal) (ψ : ℝ → ℝ)
    (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (p : ℝ) (_ : 2 ≤ p) (_ : (p : EReal) < b),
    eLpNorm X (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p)

lemma grandLebesgueIntervalENorm_def (b : EReal) (ψ : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    grandLebesgueIntervalENorm b ψ X μ =
      ⨆ (p : ℝ) (_ : 2 ≤ p) (_ : (p : EReal) < b),
        eLpNorm X (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p) := rfl

theorem grandLebesgueIntervalENorm_top_eq (ψ : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    grandLebesgueIntervalENorm ⊤ ψ X μ = ProbabilityTheory.grandLebesgueENorm ψ X μ := by
  simp [grandLebesgueIntervalENorm_def, ProbabilityTheory.grandLebesgueENorm_def]

@[simp]
lemma grandLebesgueIntervalENorm_zero (b : EReal) (ψ : ℝ → ℝ) (μ : Measure Ω) :
    grandLebesgueIntervalENorm b ψ (0 : Ω → ℝ) μ = 0 := by
  simp [grandLebesgueIntervalENorm_def]

@[simp]
lemma grandLebesgueIntervalENorm_neg (b : EReal) (ψ : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    grandLebesgueIntervalENorm b ψ (-X) μ = grandLebesgueIntervalENorm b ψ X μ := by
  simp [grandLebesgueIntervalENorm_def]

theorem grandLebesgueIntervalENorm_const_mul (b : EReal) (ψ : ℝ → ℝ)
    (X : Ω → ℝ) (μ : Measure Ω) (c : ℝ) :
    grandLebesgueIntervalENorm b ψ (fun ω ↦ c * X ω) μ =
      ENNReal.ofReal |c| * grandLebesgueIntervalENorm b ψ X μ := by
  rw [grandLebesgueIntervalENorm_def, grandLebesgueIntervalENorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [show (fun ω ↦ c * X ω) = c • X from rfl, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]

theorem grandLebesgueIntervalENorm_add_le (b : EReal) (ψ : ℝ → ℝ)
    (X Y : Ω → ℝ) (μ : Measure Ω) :
    grandLebesgueIntervalENorm b ψ (fun ω ↦ X ω + Y ω) μ ≤
      grandLebesgueIntervalENorm b ψ X μ + grandLebesgueIntervalENorm b ψ Y μ := by
  rw [grandLebesgueIntervalENorm_def]
  refine iSup₂_le fun p hp ↦ iSup_le fun hpb ↦ ?_
  have hadd : eLpNorm (X + Y) (ENNReal.ofReal p) μ ≤
      eLpNorm X (ENNReal.ofReal p) μ + eLpNorm Y (ENNReal.ofReal p) μ :=
    eLpNorm_add_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  refine ((ENNReal.div_le_div_right hadd _).trans_eq ENNReal.add_div).trans ?_
  exact add_le_add
    (le_iSup₂_of_le p hp (le_iSup (f := fun _ : (p : EReal) < b ↦
      eLpNorm X (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p)) hpb))
    (le_iSup₂_of_le p hp (le_iSup (f := fun _ : (p : EReal) < b ↦
      eLpNorm Y (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p)) hpb))

theorem eLpNorm_le_mul_grandLebesgueIntervalENorm {b : EReal} {ψ : ℝ → ℝ}
    {X : Ω → ℝ} {μ : Measure Ω} {p : ℝ} (hp : 2 ≤ p) (hpb : (p : EReal) < b) (hψ : 0 < ψ p) :
    eLpNorm X (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (ψ p) * grandLebesgueIntervalENorm b ψ X μ := by
  have hle : eLpNorm X (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p) ≤
      grandLebesgueIntervalENorm b ψ X μ :=
    le_iSup₂_of_le p hp (le_iSup (f := fun _ : (p : EReal) < b ↦
      eLpNorm X (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p)) hpb)
  rwa [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hψ).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm] at hle

theorem grandLebesgueIntervalENorm_le_iff {b : EReal} {ψ : ℝ → ℝ}
    {X : Ω → ℝ} {μ : Measure Ω} {C : ℝ≥0∞}
    (hψ : ∀ p : ℝ, 2 ≤ p → (p : EReal) < b → 0 < ψ p) :
    grandLebesgueIntervalENorm b ψ X μ ≤ C ↔
      ∀ p : ℝ, 2 ≤ p → (p : EReal) < b →
        eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ψ p) * C := by
  rw [grandLebesgueIntervalENorm_def]
  simp only [iSup_le_iff]
  exact forall_congr' fun p ↦ imp_congr_right fun hp ↦ imp_congr_right fun hpb ↦ by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr (hψ p hp hpb)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]

theorem grandLebesgueIntervalENorm_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {b : EReal} {ψ : ℝ → ℝ}
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hXY : IdentDistrib X Y μ μ') :
    grandLebesgueIntervalENorm b ψ X μ = grandLebesgueIntervalENorm b ψ Y μ' := by
  rw [grandLebesgueIntervalENorm_def, grandLebesgueIntervalENorm_def]
  refine iSup_congr fun p ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  have hX : eLpNorm id (ENNReal.ofReal p) (μ.map X) = eLpNorm X (ENNReal.ofReal p) μ := by
    simpa using eLpNorm_map_measure (p := ENNReal.ofReal p) aestronglyMeasurable_id
      hXY.aemeasurable_fst
  have hY : eLpNorm id (ENNReal.ofReal p) (μ'.map Y) = eLpNorm Y (ENNReal.ofReal p) μ' := by
    simpa using eLpNorm_map_measure (p := ENNReal.ofReal p) aestronglyMeasurable_id
      hXY.aemeasurable_snd
  rw [← hX, ← hY, hXY.map_eq]

/-- Natural generating function $\psi[\xi](p) = \|\xi\|_p$ of a random variable $\xi$. -/
noncomputable def naturalFunction (μ : Measure Ω) (ξ : Ω → ℝ) (p : ℝ) : ℝ :=
  (eLpNorm ξ (ENNReal.ofReal p) μ).toReal

lemma naturalFunction_def (μ : Measure Ω) (ξ : Ω → ℝ) (p : ℝ) :
    naturalFunction μ ξ p = (eLpNorm ξ (ENNReal.ofReal p) μ).toReal := rfl

theorem naturalFunction_nonneg (μ : Measure Ω) (ξ : Ω → ℝ) (p : ℝ) :
    0 ≤ naturalFunction μ ξ p :=
  ENNReal.toReal_nonneg

end GrandLebesgueInterval

section YoungFenchelAndProfiles

/-- Regional Young-Fenchel transform $\nu^*(y) = \sup_{p \in [2, b)} (p y - \nu(p))$. -/
noncomputable def regionalYoungFenchel (b : EReal) (ν : ℝ → ℝ) (y : ℝ) : EReal :=
  ⨆ (p : ℝ) (_ : 2 ≤ p) (_ : (p : EReal) < b), ((p * y - ν p : ℝ) : EReal)

lemma regionalYoungFenchel_def (b : EReal) (ν : ℝ → ℝ) (y : ℝ) :
    regionalYoungFenchel b ν y =
      ⨆ (p : ℝ) (_ : 2 ≤ p) (_ : (p : EReal) < b), ((p * y - ν p : ℝ) : EReal) := rfl

theorem le_regionalYoungFenchel {b : EReal} {ν : ℝ → ℝ} {y p : ℝ}
    (hp : 2 ≤ p) (hpb : (p : EReal) < b) :
    ((p * y - ν p : ℝ) : EReal) ≤ regionalYoungFenchel b ν y := by
  rw [regionalYoungFenchel_def]
  exact le_iSup₂_of_le p hp
    (le_iSup (f := fun _ : (p : EReal) < b ↦ ((p * y - ν p : ℝ) : EReal)) hpb)

/-- Moment growth profile $\theta[\gamma]_{\beta, V}(p)$ as stated in Section 2 of the paper. -/
noncomputable def thetaProfile (β γ : ℝ) (V : ℝ → ℝ) (p : ℝ) : ℝ :=
  if -1 < γ then
    (β - p) ^ (-γ - 1) * V (1 / (β - p))
  else if γ = -1 then
    |Real.log (β - p)| * V (1 / (β - p))
  else
    V (1 / (β - p))

lemma thetaProfile_def (β γ : ℝ) (V : ℝ → ℝ) (p : ℝ) :
    thetaProfile β γ V p =
      if -1 < γ then (β - p) ^ (-γ - 1) * V (1 / (β - p))
      else if γ = -1 then |Real.log (β - p)| * V (1 / (β - p))
      else V (1 / (β - p)) := rfl

theorem thetaProfile_of_gt_neg_one {β γ : ℝ} (hγ : -1 < γ) (V : ℝ → ℝ) (p : ℝ) :
    thetaProfile β γ V p = (β - p) ^ (-γ - 1) * V (1 / (β - p)) := by
  simp only [thetaProfile_def, hγ, ite_true]

theorem thetaProfile_of_eq_neg_one (β : ℝ) (V : ℝ → ℝ) (p : ℝ) :
    thetaProfile β (-1) V p = |Real.log (β - p)| * V (1 / (β - p)) := by
  simp [thetaProfile_def]

theorem thetaProfile_of_lt_neg_one {β γ : ℝ} (hγ : γ < -1) (V : ℝ → ℝ) (p : ℝ) :
    thetaProfile β γ V p = V (1 / (β - p)) := by
  simp only [thetaProfile_def, not_lt.mpr hγ.le, hγ.ne, ite_false]

theorem thetaProfile_pos_of_gt_neg_one {β γ : ℝ} (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV : ∀ y > 0, 0 < V y) {p : ℝ} (hpβ : p < β) :
    0 < thetaProfile β γ V p := by
  rw [thetaProfile_of_gt_neg_one hγ]
  have hbp : 0 < β - p := sub_pos.mpr hpβ
  exact mul_pos (Real.rpow_pos_of_pos hbp _) (hV _ (one_div_pos.mpr hbp))

/-- Corrected moment growth profile handling vanishing slowly varying functions $V$ for
$\gamma \le -1$. -/
noncomputable def thetaProfileCorrected (β γ : ℝ) (V : ℝ → ℝ) (p : ℝ) : ℝ :=
  if -1 < γ then
    (β - p) ^ (-γ - 1) * V (1 / (β - p))
  else if γ = -1 then
    1 + ∫ y in Set.Ioo 1 (1 / (β - p)), y⁻¹ * V y
  else
    1

lemma thetaProfileCorrected_def (β γ : ℝ) (V : ℝ → ℝ) (p : ℝ) :
    thetaProfileCorrected β γ V p =
      if -1 < γ then (β - p) ^ (-γ - 1) * V (1 / (β - p))
      else if γ = -1 then 1 + ∫ y in Set.Ioo 1 (1 / (β - p)), y⁻¹ * V y
      else 1 := rfl

theorem thetaProfileCorrected_of_gt_neg_one {β γ : ℝ} (hγ : -1 < γ) (V : ℝ → ℝ) (p : ℝ) :
    thetaProfileCorrected β γ V p = (β - p) ^ (-γ - 1) * V (1 / (β - p)) := by
  simp only [thetaProfileCorrected_def, hγ, ite_true]

theorem thetaProfileCorrected_of_eq_neg_one (β : ℝ) (V : ℝ → ℝ) (p : ℝ) :
    thetaProfileCorrected β (-1) V p = 1 + ∫ y in Set.Ioo 1 (1 / (β - p)), y⁻¹ * V y := by
  simp [thetaProfileCorrected_def]

theorem thetaProfileCorrected_of_lt_neg_one {β γ : ℝ} (hγ : γ < -1) (V : ℝ → ℝ) (p : ℝ) :
    thetaProfileCorrected β γ V p = 1 := by
  simp only [thetaProfileCorrected_def, not_lt.mpr hγ.le, hγ.ne, ite_false]

theorem thetaProfileCorrected_pos {β γ : ℝ}
    {V : ℝ → ℝ} (hV : ∀ y > 0, 0 < V y) {p : ℝ} (hpβ : p < β) :
    0 < thetaProfileCorrected β γ V p := by
  by_cases hγ : -1 < γ
  · rw [thetaProfileCorrected_of_gt_neg_one hγ, ← thetaProfile_of_gt_neg_one hγ]
    exact thetaProfile_pos_of_gt_neg_one hγ hV hpβ
  · by_cases hγ1 : γ = -1
    · subst hγ1
      rw [thetaProfileCorrected_of_eq_neg_one]
      have hnn : 0 ≤ ∫ y in Set.Ioo 1 (1 / (β - p)), y⁻¹ * V y := by
        refine setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_
        have hy_pos : 0 < y := zero_lt_one.trans hy.1
        exact mul_nonneg (inv_nonneg.mpr hy_pos.le) (hV y hy_pos).le
      linarith
    · rw [thetaProfileCorrected_of_lt_neg_one (lt_of_le_of_ne (not_lt.mp hγ) hγ1)]
      exact zero_lt_one

/-- Natural generating function $\psi_\gamma(p) = \theta[\gamma]_{\beta, V}(p)^{1/p}$. -/
noncomputable def naturalGenFun (β γ : ℝ) (V : ℝ → ℝ) (p : ℝ) : ℝ :=
  (thetaProfile β γ V p) ^ (1 / p)

lemma naturalGenFun_def (β γ : ℝ) (V : ℝ → ℝ) (p : ℝ) :
    naturalGenFun β γ V p = (thetaProfile β γ V p) ^ (1 / p) := rfl

theorem naturalGenFun_pos_of_gt_neg_one {β γ : ℝ} (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV : ∀ y > 0, 0 < V y) {p : ℝ} (hpβ : p < β) :
    0 < naturalGenFun β γ V p :=
  Real.rpow_pos_of_pos (thetaProfile_pos_of_gt_neg_one hγ hV hpβ) _

theorem naturalGenFun_rpow_self_of_gt_neg_one {β γ : ℝ} (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV : ∀ y > 0, 0 < V y) {p : ℝ} (hp : 0 < p) (hpβ : p < β) :
    (naturalGenFun β γ V p) ^ p = thetaProfile β γ V p := by
  rw [naturalGenFun_def, ← Real.rpow_mul (thetaProfile_pos_of_gt_neg_one hγ hV hpβ).le,
    one_div_mul_cancel hp.ne', Real.rpow_one]

end YoungFenchelAndProfiles

section RandomFieldEntropy

variable {Z Ω : Type*}

/-- Natural $G\psi_\gamma$ pseudo-metric $\rho(z_1, z_2) = \|\eta(z_1) - \eta(z_2)\|_{G\psi_\gamma}$
on an index set $Z$. -/
noncomputable def naturalPseudoDist [MeasurableSpace Ω] (μ : Measure Ω)
    (η : Z → Ω → ℝ) (β γ : ℝ) (V : ℝ → ℝ) (z₁ z₂ : Z) : ℝ :=
  (grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
    (fun ω ↦ η z₁ ω - η z₂ ω) μ).toReal

lemma naturalPseudoDist_def [MeasurableSpace Ω] (μ : Measure Ω)
    (η : Z → Ω → ℝ) (β γ : ℝ) (V : ℝ → ℝ) (z₁ z₂ : Z) :
    naturalPseudoDist μ η β γ V z₁ z₂ =
      (grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ η z₁ ω - η z₂ ω) μ).toReal := rfl

theorem naturalPseudoDist_nonneg [MeasurableSpace Ω] (μ : Measure Ω)
    (η : Z → Ω → ℝ) (β γ : ℝ) (V : ℝ → ℝ) (z₁ z₂ : Z) :
    0 ≤ naturalPseudoDist μ η β γ V z₁ z₂ :=
  ENNReal.toReal_nonneg

@[simp]
theorem naturalPseudoDist_self [MeasurableSpace Ω] (μ : Measure Ω)
    (η : Z → Ω → ℝ) (β γ : ℝ) (V : ℝ → ℝ) (z : Z) :
    naturalPseudoDist μ η β γ V z z = 0 := by
  have h0 : (fun ω ↦ η z ω - η z ω) = (0 : Ω → ℝ) := by ext ω; exact sub_self _
  rw [naturalPseudoDist_def, h0, grandLebesgueIntervalENorm_zero, ENNReal.toReal_zero]

theorem naturalPseudoDist_symm [MeasurableSpace Ω] (μ : Measure Ω)
    (η : Z → Ω → ℝ) (β γ : ℝ) (V : ℝ → ℝ) (z₁ z₂ : Z) :
    naturalPseudoDist μ η β γ V z₁ z₂ = naturalPseudoDist μ η β γ V z₂ z₁ := by
  rw [naturalPseudoDist_def, naturalPseudoDist_def,
    ← grandLebesgueIntervalENorm_neg (β : EReal) (naturalGenFun β γ V)
      (fun ω ↦ η z₁ ω - η z₂ ω) μ]
  congr 2; ext ω; simp

theorem naturalPseudoDist_triangle [MeasurableSpace Ω] (μ : Measure Ω)
    (η : Z → Ω → ℝ) (β γ : ℝ) (V : ℝ → ℝ)
    (hbdd : ∀ z : Z,
      grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ < ⊤)
    (z₁ z₂ z₃ : Z) :
    naturalPseudoDist μ η β γ V z₁ z₃ ≤
      naturalPseudoDist μ η β γ V z₁ z₂ + naturalPseudoDist μ η β γ V z₂ z₃ := by
  have hfin : ∀ a b : Z,
      grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ η a ω - η b ω) μ ≠ ⊤ := by
    intro a b
    have hsub : (fun ω ↦ η a ω - η b ω) = (fun ω ↦ η a ω + (-η b) ω) := by
      ext ω; exact sub_eq_add_neg (η a ω) (η b ω)
    rw [hsub]
    exact ((grandLebesgueIntervalENorm_add_le (β : EReal) (naturalGenFun β γ V)
      (η a) (-η b) μ).trans_lt
      (by rw [grandLebesgueIntervalENorm_neg]; exact ENNReal.add_lt_top.mpr ⟨hbdd a, hbdd b⟩)).ne
  rw [naturalPseudoDist_def, naturalPseudoDist_def, naturalPseudoDist_def,
    ← ENNReal.toReal_add (hfin z₁ z₂) (hfin z₂ z₃)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin z₁ z₂, hfin z₂ z₃⟩) ?_
  have hsplit : (fun ω ↦ η z₁ ω - η z₃ ω) =
      (fun ω ↦ (η z₁ ω - η z₂ ω) + (η z₂ ω - η z₃ ω)) := by ext ω; ring
  rw [hsplit]
  exact grandLebesgueIntervalENorm_add_le (β : EReal) (naturalGenFun β γ V) _ _ μ

/-- Power entropic integral $\int_0^{C_5} N(S, \rho, \varepsilon)^\alpha \, d\varepsilon$. -/
noncomputable def metricEntropyExpIntegral [PseudoMetricSpace Z]
    (S : Set Z) (C₅ α : ℝ) : ℝ≥0∞ :=
  ∫⁻ ε in Set.Ioc 0 C₅, (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ α

lemma metricEntropyExpIntegral_def [PseudoMetricSpace Z]
    (S : Set Z) (C₅ α : ℝ) :
    metricEntropyExpIntegral S C₅ α =
      ∫⁻ ε in Set.Ioc 0 C₅, (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ α := rfl

/-- Repaired entropic integral
$\int_0^{C_5} N(S, \rho, \varepsilon)^{1/\beta} (1 + \ln N)^{(\gamma+2)/\beta} \, d\varepsilon$
valid for all $\gamma > -1$. -/
noncomputable def repairedEntropyIntegral [PseudoMetricSpace Z]
    (S : Set Z) (C₅ β γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ε in Set.Ioc 0 C₅,
    (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ (1 / β) *
      (1 + ENNReal.ofReal (Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) ^
        ((γ + 2) / β)

lemma repairedEntropyIntegral_def [PseudoMetricSpace Z]
    (S : Set Z) (C₅ β γ : ℝ) :
    repairedEntropyIntegral S C₅ β γ =
      ∫⁻ ε in Set.Ioc 0 C₅,
        (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ (1 / β) *
          (1 + ENNReal.ofReal (Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) ^
            ((γ + 2) / β) := rfl

end RandomFieldEntropy

end Papers.arxiv_2110_03429
