module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silun Zhang, Thomas Ohlson Timoudas,
and Munther Dahleh, "Network Consensus with Privacy: A Secret Sharing Method",
arXiv:2103.03432 (v1), https://arxiv.org/abs/2103.03432.
Original paper copyright (c) 2021 Silun Zhang, Thomas Ohlson Timoudas, Munther Dahleh,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03432.StochasticInvariance
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.Independence.InfinitePi

/-!
# Counterexamples for the Discrete-Time Stochastic Invariance Principle

This module formalizes three genuine-carrier counterexamples on $\mathbb{R}^1$ over complete
probability spaces showing why uniform lower dominance in $t$, continuity on $\mathcal{S}$, and
mutual independence of $(w_t)_{t \in \mathbb{N}}$ are necessary in Lemma 1
(`\label{lem:invariance_sto_system}`, Section II.A, lines 331–368) and Appendix A
(`\label{sec:appendix_proof}`, lines 1450–1473) of Silun Zhang, Thomas Ohlson Timoudas, and
Munther Dahleh, *"Network Consensus with Privacy: A Secret Sharing Method"* (`arXiv:2103.03432v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2103.03432».decayLyapunov`, `Papers.«arxiv-2103.03432».idStep`,
  `Papers.«arxiv-2103.03432».lemma1_counterexample_time_varying_decay`: counterexample on
  $\mathcal{S} = \mathbb{R}^1$ with complete Dirac measure $\delta_{()}$ showing that radial
  unboundedness at each fixed $t \in \mathbb{N}$ without uniform lower dominance in $t$ is
  insufficient for convergence to `lyapunovTargetSet`.
* `Papers.«arxiv-2103.03432».discStep`, `Papers.«arxiv-2103.03432».discLyapunov`,
  `Papers.«arxiv-2103.03432».lemma1_counterexample_discontinuous_borel`: counterexample on
  $\mathcal{S} = \mathbb{R}^1$ with complete Dirac measure $\delta_{()}$ showing that Borel
  measurability without continuity on $\mathcal{S}$ is insufficient even for a time-invariant
  radially unbounded Lyapunov function.
* `Papers.«arxiv-2103.03432».pairBitPMF`, `Papers.«arxiv-2103.03432».PairwiseSampleBase`,
  `Papers.«arxiv-2103.03432».pairwiseBaseMeasure`, `Papers.«arxiv-2103.03432».PairwiseSampleSpace`,
  `Papers.«arxiv-2103.03432».pairwiseSampleMeasure`, `Papers.«arxiv-2103.03432».blockBitSelector`,
  `Papers.«arxiv-2103.03432».pairwiseNoise`, `Papers.«arxiv-2103.03432».pairwiseStep`,
  `Papers.«arxiv-2103.03432».lemma1_counterexample_pairwise_indep`: counterexample on
  $\mathcal{S} = \mathbb{R}^1$ over the completed infinite-product probability space
  `pairwiseSampleMeasure` showing that pairwise independence of $(w_t)_{t \in \mathbb{N}}$ is
  insufficient even for a smooth time-invariant radially unbounded Lyapunov function.
-/

public section

namespace Papers.arxiv_2103_03432

open Filter Finset MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### Counterexamples for Lemma 1 without uniform lower dominance, continuity,
  or mutual independence -/

section Lemma1Counterexamples

/-- Time-decaying smooth quadratic function $V_t(x) = (1/2)^t x_0^2$ on $\mathbb{R}^1$. -/
noncomputable def decayLyapunov (t : ℕ) (x : Fin 1 → ℝ) : ℝ := (1 / 2 : ℝ) ^ t * (x 0) ^ 2

theorem decayLyapunov_def :
    decayLyapunov = fun (t : ℕ) (x : Fin 1 → ℝ) ↦ (1 / 2 : ℝ) ^ t * (x 0) ^ 2 := by rfl

@[simp, grind =]
theorem decayLyapunov_apply (t : ℕ) (x : Fin 1 → ℝ) :
    decayLyapunov t x = (1 / 2 : ℝ) ^ t * (x 0) ^ 2 := by rfl

/-- Stationary transition map $F(x, u) = x$ on $\mathbb{R}^1 \times \mathrm{Unit}$. -/
def idStep (x : Fin 1 → ℝ) (_ : Unit) : Fin 1 → ℝ := x

theorem idStep_def : idStep = fun (x : Fin 1 → ℝ) (_ : Unit) ↦ x := by rfl

@[simp, grind =]
theorem idStep_apply (x : Fin 1 → ℝ) (u : Unit) : idStep x u = x := by rfl

private lemma stochTrajectory_idStep (x₀ : Fin 1 → ℝ) (w : ℕ → Unit → Unit) (t : ℕ) (ω : Unit) :
    stochTrajectory idStep x₀ w t ω = x₀ := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

/-- Counterexample showing that radial unboundedness at each fixed $t \in \mathbb{N}$ without
uniform lower dominance in $t$ is insufficient for convergence to `lyapunovTargetSet` on
$\mathcal{S} = \mathbb{R}^1$ over the complete Dirac probability space $\mu = \delta_{()}$. -/
theorem lemma1_counterexample_time_varying_decay :
    (Measure.dirac () : Measure Unit).IsComplete ∧
    Measurable (fun p : (Fin 1 → ℝ) × Unit ↦ idStep p.1 p.2) ∧
    (∀ t, Measurable (decayLyapunov t)) ∧
    (∀ t x, 0 ≤ decayLyapunov t x) ∧
    IsRadiallyUnbounded (Set.univ : Set (Fin 1 → ℝ)) decayLyapunov ∧
    ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ t, ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)),
        ∫ u, decayLyapunov (t + 1) (idStep x u) ∂((Measure.dirac ()).map (fun _ : Unit ↦ ())) ≤
          (1 / 2 : ℝ) * decayLyapunov t x) ∧
    lyapunovTargetSet Set.univ decayLyapunov = {0} ∧
    ¬ ∀ᵐ ω ∂(Measure.dirac ()), Tendsto
      (fun t ↦ infDist (stochTrajectory idStep (fun _ ↦ 1) (fun _ _ ↦ ()) t ω)
        (lyapunovTargetSet Set.univ decayLyapunov)) atTop (𝓝 0) := by
  have hM : lyapunovTargetSet Set.univ decayLyapunov = {0} := by
    ext x
    simp only [mem_lyapunovTargetSet_iff, mem_univ, true_and, decayLyapunov_apply, mul_eq_zero,
      mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · have hx0 : (x 0) ^ 2 = 0 := (hi i le_rfl).resolve_left (pow_ne_zero i (by norm_num))
      ext k
      exact Subsingleton.elim k 0 ▸ sq_eq_zero_iff.mp hx0
    · rintro rfl
      exact ⟨0, fun _ _ ↦ Or.inr (by norm_num)⟩
  refine ⟨⟨fun _ _ ↦ MeasurableSet.of_discrete⟩, measurable_fst,
    fun t ↦ (continuous_const.mul ((continuous_apply 0).pow 2)).measurable,
    fun t x ↦ mul_nonneg (pow_nonneg (by norm_num) t) (sq_nonneg (x 0)), ?_, ?_, hM, ?_⟩
  · rw [isRadiallyUnbounded_iff]
    intro t B
    refine ⟨max ((2 : ℝ) ^ t * B) 1, fun x _ hx ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ ‖x‖ := (le_max_right _ _).trans hx
    have hsq : ‖x‖ ^ 2 ≤ (x 0) ^ 2 := by simpa only [Fin.sum_univ_one] using norm_sq_le_sum_sq x
    have hle : (2 : ℝ) ^ t * B ≤ (x 0) ^ 2 := ((le_max_left _ _).trans hx).trans (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t)
    have hcancel : (1 / 2 : ℝ) ^ t * ((2 : ℝ) ^ t * B) = B := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    simpa only [decayLyapunov_apply, hcancel] using hmul
  · refine ⟨by norm_num, fun t x _ ↦ ?_⟩
    rw [Measure.map_dirac (), integral_dirac]
    simp only [idStep_apply, decayLyapunov_apply, pow_succ', mul_assoc, le_refl]
  · rw [ae_dirac_eq, eventually_pure, hM]
    intro h_tend
    have h_ge : ∀ t : ℕ, (1 : ℝ) ≤
        infDist (stochTrajectory idStep (fun _ ↦ 1) (fun _ _ ↦ ()) t ()) {0} := fun t ↦ by
      rw [stochTrajectory_idStep, infDist_singleton, dist_zero_right]
      simp
    obtain ⟨t, ht⟩ := (h_tend.eventually (gt_mem_nhds zero_lt_one)).exists
    linarith [h_ge t]

/-- Piecewise-affine Borel transition map $F(x, u)_0 = (x_0 + 1)/2$ for $x_0 < 1$ and $2$ for
$x_0 \ge 1$. -/
noncomputable def discStep (x : Fin 1 → ℝ) (_ : Unit) : Fin 1 → ℝ :=
  fun _ ↦ if x 0 < 1 then (x 0 + 1) / 2 else 2

theorem discStep_def : discStep = fun (x : Fin 1 → ℝ) (_ : Unit) (_ : Fin 1) ↦
    if x 0 < 1 then (x 0 + 1) / 2 else 2 := by rfl

@[simp, grind =]
theorem discStep_apply (x : Fin 1 → ℝ) (u : Unit) (i : Fin 1) :
    discStep x u i = if x 0 < 1 then (x 0 + 1) / 2 else 2 := by rfl

/-- Time-invariant Borel-measurable discontinuous Lyapunov function $V(x) = (1 - x_0)^2$ for
$x_0 < 1$ and $(x_0 - 2)^2$ for $x_0 \ge 1$. -/
noncomputable def discLyapunov (_ : ℕ) (x : Fin 1 → ℝ) : ℝ :=
  if x 0 < 1 then (1 - x 0) ^ 2 else (x 0 - 2) ^ 2

theorem discLyapunov_def : discLyapunov = fun (_ : ℕ) (x : Fin 1 → ℝ) ↦
    if x 0 < 1 then (1 - x 0) ^ 2 else (x 0 - 2) ^ 2 := by rfl

@[simp, grind =]
theorem discLyapunov_apply (t : ℕ) (x : Fin 1 → ℝ) :
    discLyapunov t x = if x 0 < 1 then (1 - x 0) ^ 2 else (x 0 - 2) ^ 2 := by rfl

private lemma stochTrajectory_discStep_lt_one (t : ℕ) :
    stochTrajectory discStep 0 (fun _ _ ↦ ()) t () 0 < 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [stochTrajectory_succ, discStep_apply, ite_eq_left_iff.mpr fun h ↦ (h ih).elim]
    linarith

/-- Counterexample showing that Borel measurability without continuity on $\mathcal{S}$ is
insufficient for convergence to `lyapunovTargetSet`, even for a time-invariant radially unbounded
Lyapunov function on $\mathcal{S} = \mathbb{R}^1$ over the complete Dirac probability space
$\mu = \delta_{()}$. -/
theorem lemma1_counterexample_discontinuous_borel :
    (Measure.dirac () : Measure Unit).IsComplete ∧
    Measurable (fun p : (Fin 1 → ℝ) × Unit ↦ discStep p.1 p.2) ∧
    (∀ t, Measurable (discLyapunov t)) ∧
    (∀ t x, 0 ≤ discLyapunov t x) ∧
    IsRadiallyUnbounded (Set.univ : Set (Fin 1 → ℝ)) discLyapunov ∧
    ((1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ t, ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)),
        ∫ u, discLyapunov (t + 1) (discStep x u) ∂((Measure.dirac ()).map (fun _ : Unit ↦ ())) ≤
          (1 / 4 : ℝ) * discLyapunov t x) ∧
    lyapunovTargetSet Set.univ discLyapunov = {fun _ ↦ 2} ∧
    ¬ ∀ᵐ ω ∂(Measure.dirac ()), Tendsto
      (fun t ↦ infDist (stochTrajectory discStep 0 (fun _ _ ↦ ()) t ω)
        (lyapunovTargetSet Set.univ discLyapunov)) atTop (𝓝 0) := by
  have hM : lyapunovTargetSet Set.univ discLyapunov = {fun _ ↦ 2} := by
    ext x
    simp only [mem_lyapunovTargetSet_iff, mem_univ, true_and, discLyapunov_apply,
      mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · have h0 := hi i le_rfl
      split_ifs at h0 with hlt
      · linarith [sq_eq_zero_iff.mp h0]
      · ext k
        exact Subsingleton.elim k 0 ▸ sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · rintro rfl
      exact ⟨0, fun _ _ ↦ by norm_num⟩
  refine ⟨⟨fun _ _ ↦ MeasurableSet.of_discrete⟩,
    Measurable.of_eval fun _ ↦ Measurable.ite
      (measurableSet_lt ((measurable_pi_apply 0).comp measurable_fst) measurable_const)
      ((((measurable_pi_apply 0).comp measurable_fst).add measurable_const).div_const 2)
      measurable_const,
    fun _ ↦ Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
      ((continuous_const.sub (continuous_apply 0)).pow 2).measurable
      (((continuous_apply 0).sub continuous_const).pow 2).measurable,
    fun _ x ↦ by simp only [discLyapunov_apply]; split_ifs <;> positivity, ?_, ?_, hM, ?_⟩
  · rw [isRadiallyUnbounded_iff]
    intro _ B
    refine ⟨max B 0 + 3, fun x _ hx ↦ ?_⟩
    have hB0 : 0 ≤ max B 0 := le_max_right B 0
    have hBM : B ≤ max B 0 := le_max_left B 0
    have hsq : ‖x‖ ^ 2 ≤ (x 0) ^ 2 := by simpa only [Fin.sum_univ_one] using norm_sq_le_sum_sq x
    have hRsq : (max B 0 + 3) ^ 2 ≤ (x 0) ^ 2 :=
      (sq_le_sq' (by linarith [norm_nonneg x]) hx).trans hsq
    simp only [discLyapunov_apply]
    split_ifs with hlt
    · have hxneg : x 0 ≤ -(max B 0 + 3) := by nlinarith
      nlinarith
    · push Not at hlt
      have hxpos : max B 0 + 3 ≤ x 0 := by nlinarith
      nlinarith
  · refine ⟨by norm_num, fun t x _ ↦ ?_⟩
    rw [Measure.map_dirac (), integral_dirac]
    simp only [discLyapunov_apply, discStep_apply]
    split_ifs <;> nlinarith
  · rw [ae_dirac_eq, eventually_pure, hM]
    intro h_tend
    have h_ge : ∀ t : ℕ, (1 : ℝ) ≤
        infDist (stochTrajectory discStep 0 (fun _ _ ↦ ()) t ()) {fun _ ↦ 2} := fun t ↦ by
      have hlt := stochTrajectory_discStep_lt_one t
      rw [infDist_singleton, dist_eq_norm]
      have hcoord := norm_le_pi_norm
        (stochTrajectory discStep 0 (fun _ _ ↦ ()) t () - fun _ : Fin 1 ↦ (2 : ℝ)) 0
      simp only [Pi.sub_apply, Real.norm_eq_abs] at hcoord
      linarith [le_abs_self (2 - stochTrajectory discStep 0 (fun _ _ ↦ ()) t () 0),
        abs_sub_comm (stochTrajectory discStep 0 (fun _ _ ↦ ()) t () 0) 2]
    obtain ⟨t, ht⟩ := (h_tend.eventually (gt_mem_nhds zero_lt_one)).exists
    linarith [h_ge t]

/-- The four outcomes of `Bool × Bool` with mass $1 / 4$ sum to $1$ in `ℝ≥0∞`. -/
theorem sum_pairBit_quarter : ∑ _a : Bool × Bool, (1 / 4 : ℝ≥0∞) = 1 := by
  have hq : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul,
    hq, show ((2 * 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by positivity)]
  norm_num

/-- Uniform probability mass function on pairs of bits `Bool × Bool`, assigning mass $1 / 4$ to
each of the four outcomes. -/
noncomputable def pairBitPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun _ ↦ (1 / 4 : ℝ≥0∞)) sum_pairBit_quarter

theorem pairBitPMF_def :
    pairBitPMF = PMF.ofFintype (fun _ ↦ (1 / 4 : ℝ≥0∞)) sum_pairBit_quarter := by rfl

@[simp, grind =]
theorem pairBitPMF_apply (p : Bool × Bool) : pairBitPMF p = 1 / 4 := by rfl

/-- Product sample space $\mathbb{N} \to \mathrm{Bool} \times \mathrm{Bool}$ of independent
uniform bit pairs across $3$-step blocks. -/
abbrev PairwiseSampleBase : Type := ℕ → Bool × Bool

/-- Infinite-product probability measure on `PairwiseSampleBase` with i.i.d. `pairBitPMF`
coordinates. -/
noncomputable def pairwiseBaseMeasure : Measure PairwiseSampleBase :=
  Measure.infinitePi (fun _ : ℕ ↦ pairBitPMF.toMeasure)

theorem pairwiseBaseMeasure_def :
    pairwiseBaseMeasure = Measure.infinitePi (fun _ : ℕ ↦ pairBitPMF.toMeasure) := by rfl

/-- `pairwiseBaseMeasure` is a probability measure on `PairwiseSampleBase`. -/
instance instIsProbabilityMeasurePairwiseBaseMeasure :
    IsProbabilityMeasure pairwiseBaseMeasure := by
  rw [pairwiseBaseMeasure_def]; infer_instance

/-- Complete sample space `NullMeasurableSpace PairwiseSampleBase pairwiseBaseMeasure` for the
pairwise-independent stochastic invariance counterexample. -/
abbrev PairwiseSampleSpace : Type :=
  NullMeasurableSpace PairwiseSampleBase pairwiseBaseMeasure

/-- Complete probability measure `pairwiseBaseMeasure.completion` on `PairwiseSampleSpace`. -/
noncomputable def pairwiseSampleMeasure : Measure PairwiseSampleSpace :=
  pairwiseBaseMeasure.completion

theorem pairwiseSampleMeasure_def :
    pairwiseSampleMeasure = pairwiseBaseMeasure.completion := by rfl

/-- `pairwiseSampleMeasure` is a complete measure on `PairwiseSampleSpace`. -/
instance instIsCompletePairwiseSampleMeasure : pairwiseSampleMeasure.IsComplete := by
  rw [pairwiseSampleMeasure_def]; infer_instance

/-- `pairwiseSampleMeasure` is a probability measure on `PairwiseSampleSpace`. -/
instance instIsProbabilityMeasurePairwiseSampleMeasure :
    IsProbabilityMeasure pairwiseSampleMeasure :=
  ⟨(pairwiseBaseMeasure.completion_apply Set.univ).trans measure_univ⟩

/-- Selector extracting $A$, $B$, or $A \oplus B$ from a uniform bit pair $(A, B)$ according to
residue mod $3$. -/
def blockBitSelector : Fin 3 → Bool × Bool → Bool
  | 0, p => p.1
  | 1, p => p.2
  | 2, p => xor p.1 p.2

private def pairwiseRawNoise (t : ℕ) (ω : PairwiseSampleBase) : Bool :=
  blockBitSelector ⟨t % 3, Nat.mod_lt t (by decide)⟩ (ω (t / 3))

/-- Pairwise-independent (but $3$-wise dependent) Bernoulli sequence on `PairwiseSampleSpace` with
blocks $(A_k, B_k, A_k \oplus B_k)$ for $k \in \mathbb{N}$. -/
def pairwiseNoise (t : ℕ) (ω : PairwiseSampleSpace) : Bool :=
  pairwiseRawNoise t (id ω)

theorem pairwiseNoise_def (t : ℕ) (ω : PairwiseSampleSpace) :
    pairwiseNoise t ω =
      blockBitSelector ⟨t % 3, Nat.mod_lt t (by decide)⟩ ((id ω : PairwiseSampleBase) (t / 3)) :=
  by rfl

/-- Autonomous Borel-measurable 3-cycle transition map on $\mathbb{R}^1 \times \mathrm{Bool}$ that
returns every realization from $x_0 = 1$ to $x(3k) = 1$ under $(A_k, B_k, A_k \oplus B_k)$ while
contracting $V(x) = x_0^2$ in marginal expectation by $c \le 9 / 10$. -/
noncomputable def pairwiseStep (x : Fin 1 → ℝ) (u : Bool) : Fin 1 → ℝ :=
  fun _ ↦
    if x 0 = 1 then (if u then 9 / 10 else -9 / 10)
    else if x 0 = 9 / 10 then (if u then 4 / 5 else 5 / 6)
    else if x 0 = -9 / 10 then (if u then -4 / 5 else -5 / 6)
    else if u then (if x 0 = -4 / 5 ∨ x 0 = 5 / 6 then 1 else 0)
    else (if x 0 = 4 / 5 ∨ x 0 = -5 / 6 then 1 else 0)

theorem pairwiseStep_def (x : Fin 1 → ℝ) (u : Bool) :
    pairwiseStep x u = fun _ ↦
      if x 0 = 1 then (if u then 9 / 10 else -9 / 10)
      else if x 0 = 9 / 10 then (if u then 4 / 5 else 5 / 6)
      else if x 0 = -9 / 10 then (if u then -4 / 5 else -5 / 6)
      else if u then (if x 0 = -4 / 5 ∨ x 0 = 5 / 6 then 1 else 0)
      else (if x 0 = 4 / 5 ∨ x 0 = -5 / 6 then 1 else 0) := by rfl

private lemma pairBitPMF_toMeasure_apply (s : Set (Bool × Bool)) :
    pairBitPMF.toMeasure s = ∑ x : Bool × Bool, s.indicator (fun _ ↦ (1 / 4 : ℝ≥0∞)) x := by
  rw [PMF.toMeasure_apply_fintype]
  rfl

private lemma quarter_eq_ofReal : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma half_eq_ofReal : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma pairBitPMF_blockBitSelector_preimage (r : Fin 3) (S : Set Bool) :
    pairBitPMF.toMeasure (blockBitSelector r ⁻¹' S) =
      S.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) true + S.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) false := by
  classical
  rw [pairBitPMF_toMeasure_apply, quarter_eq_ofReal, half_eq_ofReal]
  fin_cases r <;>
    by_cases ht : true ∈ S <;> by_cases hf : false ∈ S <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, blockBitSelector, Set.mem_preimage,
      Set.indicator_apply, ht, hf, ↓reduceIte, Bool.not_false, Bool.xor_self,
      Bool.true_xor, Bool.false_xor, add_zero, zero_add] <;>
    (repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]) <;>
    (congr 1; norm_num)

private lemma pairBitPMF_blockBitSelector_inter {r₁ r₂ : Fin 3} (hr : r₁ ≠ r₂)
    (S₁ S₂ : Set Bool) :
    pairBitPMF.toMeasure (blockBitSelector r₁ ⁻¹' S₁ ∩ blockBitSelector r₂ ⁻¹' S₂) =
      pairBitPMF.toMeasure (blockBitSelector r₁ ⁻¹' S₁) *
        pairBitPMF.toMeasure (blockBitSelector r₂ ⁻¹' S₂) := by
  classical
  rw [pairBitPMF_blockBitSelector_preimage, pairBitPMF_blockBitSelector_preimage,
    pairBitPMF_toMeasure_apply, quarter_eq_ofReal, half_eq_ofReal]
  fin_cases r₁ <;> fin_cases r₂
  all_goals try exact (hr rfl).elim
  all_goals
    by_cases ht₁ : true ∈ S₁ <;> by_cases hf₁ : false ∈ S₁ <;>
    by_cases ht₂ : true ∈ S₂ <;> by_cases hf₂ : false ∈ S₂ <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, blockBitSelector, Set.mem_inter_iff,
      Set.mem_preimage, Set.indicator_apply, ht₁, hf₁, ht₂, hf₂, and_self, and_true, true_and,
      and_false, false_and, ↓reduceIte, Bool.not_false, Bool.xor_self,
      Bool.true_xor, Bool.false_xor, add_zero, zero_add, mul_zero, zero_mul] <;>
    (repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]) <;>
    (rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; norm_num)

private lemma measurable_pairwiseRawNoise (t : ℕ) : Measurable (pairwiseRawNoise t) :=
  Measurable.of_discrete.comp (measurable_pi_apply (t / 3))

private lemma measurable_pairwiseNoise (t : ℕ) : Measurable (pairwiseNoise t) :=
  (measurable_pairwiseRawNoise t).nullMeasurable.measurable'

private lemma pairwiseBaseMeasure_map_eval (k : ℕ) :
    pairwiseBaseMeasure.map (fun ω : PairwiseSampleBase ↦ ω k) = pairBitPMF.toMeasure := by
  rw [pairwiseBaseMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ pairBitPMF.toMeasure) k

private lemma pairwiseBaseMeasure_map_pairwiseRawNoise (t : ℕ) :
    pairwiseBaseMeasure.map (pairwiseRawNoise t) =
      pairBitPMF.toMeasure.map (blockBitSelector ⟨t % 3, Nat.mod_lt t (by decide)⟩) := by
  rw [← pairwiseBaseMeasure_map_eval (t / 3),
    Measure.map_map (Measurable.of_discrete : Measurable (blockBitSelector _))
      (measurable_pi_apply (t / 3))]
  rfl

private lemma indepFun_pairwiseRawNoise {i j : ℕ} (hij : i ≠ j) :
    pairwiseRawNoise i ⟂ᵢ[pairwiseBaseMeasure] pairwiseRawNoise j := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro S₁ S₂ _ _
  let r₁ : Fin 3 := ⟨i % 3, Nat.mod_lt i (by decide)⟩
  let r₂ : Fin 3 := ⟨j % 3, Nat.mod_lt j (by decide)⟩
  by_cases hdiv : i / 3 = j / 3
  · have hr : r₁ ≠ r₂ := by
      intro hreq
      have hmod : i % 3 = j % 3 := congrArg Fin.val hreq
      omega
    have hp₁ : pairwiseRawNoise i ⁻¹' S₁ =
        (fun ω : PairwiseSampleBase ↦ ω (i / 3)) ⁻¹' (blockBitSelector r₁ ⁻¹' S₁) := rfl
    have hp₂ : pairwiseRawNoise j ⁻¹' S₂ =
        (fun ω : PairwiseSampleBase ↦ ω (i / 3)) ⁻¹' (blockBitSelector r₂ ⁻¹' S₂) := by
      ext ω; simp [pairwiseRawNoise, r₂, hdiv]
    rw [hp₁, hp₂, ← Set.preimage_inter,
      ← Measure.map_apply (measurable_pi_apply (i / 3)) MeasurableSet.of_discrete,
      ← Measure.map_apply (measurable_pi_apply (i / 3)) MeasurableSet.of_discrete,
      ← Measure.map_apply (measurable_pi_apply (i / 3)) MeasurableSet.of_discrete,
      pairwiseBaseMeasure_map_eval (i / 3)]
    exact pairBitPMF_blockBitSelector_inter hr S₁ S₂
  · have hiid : ProbabilityTheory.iIndepFun
        (fun (k : ℕ) (ω : PairwiseSampleBase) ↦ ω k) pairwiseBaseMeasure := by
      rw [pairwiseBaseMeasure_def]
      exact ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ pairBitPMF.toMeasure) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have hcoord := hiid.indepFun hdiv
    exact (hcoord.comp (Measurable.of_discrete : Measurable (blockBitSelector r₁))
      (Measurable.of_discrete : Measurable (blockBitSelector r₂))).measure_inter_preimage_eq_mul
      S₁ S₂ MeasurableSet.of_discrete MeasurableSet.of_discrete

private lemma indepFun_pairwiseNoise {i j : ℕ} (hij : i ≠ j) :
    pairwiseNoise i ⟂ᵢ[pairwiseSampleMeasure] pairwiseNoise j := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro S₁ S₂ hS₁ hS₂
  exact (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp
    (indepFun_pairwiseRawNoise hij)) S₁ S₂ hS₁ hS₂

private lemma measurable_pairwiseStep :
    Measurable fun p : (Fin 1 → ℝ) × Bool ↦ pairwiseStep p.1 p.2 := by
  classical
  have hdecomp : (fun p : (Fin 1 → ℝ) × Bool ↦ pairwiseStep p.1 p.2) =
      fun p ↦ if p.2 then pairwiseStep p.1 true else pairwiseStep p.1 false := by
    ext ⟨x, u⟩; cases u <;> rfl
  rw [hdecomp]
  have hbranch : ∀ b : Bool, Measurable (fun x : Fin 1 → ℝ ↦ pairwiseStep x b) := fun b ↦ by
    refine Measurable.of_eval fun _ ↦ ?_
    have hx : Measurable (fun x : Fin 1 → ℝ ↦ x 0) := measurable_pi_apply 0
    have heq : ∀ r : ℝ, MeasurableSet {x : Fin 1 → ℝ | x 0 = r} := fun r ↦
      hx (measurableSet_singleton r)
    cases b
    · simp only [pairwiseStep_def, Bool.false_eq_true, ↓reduceIte]
      exact Measurable.ite (heq 1) measurable_const
        (Measurable.ite (heq (9 / 10)) measurable_const
          (Measurable.ite (heq (-9 / 10)) measurable_const
            (Measurable.ite ((heq (4 / 5)).union (heq (-5 / 6)))
              measurable_const measurable_const)))
    · simp only [pairwiseStep_def, ↓reduceIte]
      exact Measurable.ite (heq 1) measurable_const
        (Measurable.ite (heq (9 / 10)) measurable_const
          (Measurable.ite (heq (-9 / 10)) measurable_const
            (Measurable.ite ((heq (-4 / 5)).union (heq (5 / 6)))
              measurable_const measurable_const)))
  exact Measurable.ite
    ((MeasurableSet.of_discrete (s := ({true} : Set Bool))).preimage measurable_snd)
    ((hbranch true).comp measurable_fst) ((hbranch false).comp measurable_fst)

private lemma pairwiseStep_three_block (a b : Bool) :
    pairwiseStep (pairwiseStep (pairwiseStep (fun _ ↦ 1) a) b) (xor a b) = fun _ ↦ 1 := by
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  cases a <;> cases b <;> norm_num [pairwiseStep_def]

private lemma stochTrajectory_pairwiseStep_mul_three (k : ℕ) (ω : PairwiseSampleSpace) :
    stochTrajectory pairwiseStep (fun _ ↦ 1) pairwiseNoise (3 * k) ω = fun _ ↦ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 3 * (k + 1) = 3 * k + 3 := by ring
    have hdiv0 : (3 * k) / 3 = k := by omega
    have hdiv1 : (3 * k + 1) / 3 = k := by omega
    have hdiv2 : (3 * k + 2) / 3 = k := by omega
    have hfin0 : (⟨(3 * k) % 3, Nat.mod_lt (3 * k) (by decide)⟩ : Fin 3) = 0 :=
      Fin.ext (by dsimp; omega)
    have hfin1 : (⟨(3 * k + 1) % 3, Nat.mod_lt (3 * k + 1) (by decide)⟩ : Fin 3) = 1 :=
      Fin.ext (by dsimp; omega)
    have hfin2 : (⟨(3 * k + 2) % 3, Nat.mod_lt (3 * k + 2) (by decide)⟩ : Fin 3) = 2 :=
      Fin.ext (by dsimp; omega)
    have hn0 : pairwiseNoise (3 * k) ω = ((id ω : PairwiseSampleBase) k).1 := by
      rw [pairwiseNoise_def, hfin0, hdiv0]; rfl
    have hn1 : pairwiseNoise (3 * k + 1) ω = ((id ω : PairwiseSampleBase) k).2 := by
      rw [pairwiseNoise_def, hfin1, hdiv1]; rfl
    have hn2 : pairwiseNoise (3 * k + 2) ω =
        xor ((id ω : PairwiseSampleBase) k).1 ((id ω : PairwiseSampleBase) k).2 := by
      rw [pairwiseNoise_def, hfin2, hdiv2]; rfl
    rw [hstep, show 3 * k + 3 = (3 * k + 2) + 1 by omega, stochTrajectory_succ,
      show 3 * k + 2 = (3 * k + 1) + 1 by omega, stochTrajectory_succ,
      stochTrajectory_succ, ih, hn0, hn1, hn2]
    exact pairwiseStep_three_block _ _

private lemma pairwiseSampleMeasure_map_pairwiseNoise (t : ℕ) :
    pairwiseSampleMeasure.map (pairwiseNoise t) =
      pairBitPMF.toMeasure.map (blockBitSelector ⟨t % 3, Nat.mod_lt t (by decide)⟩) := by
  ext S _
  rw [Measure.map_apply (measurable_pairwiseNoise t) MeasurableSet.of_discrete,
    pairwiseSampleMeasure_def, ← pairwiseBaseMeasure_map_pairwiseRawNoise t,
    Measure.map_apply (measurable_pairwiseRawNoise t) MeasurableSet.of_discrete]
  exact pairwiseBaseMeasure.completion_apply (pairwiseRawNoise t ⁻¹' S)

private lemma integral_pairwiseNoise_bool (t : ℕ) (g : Bool → ℝ) :
    (∫ ω, g (pairwiseNoise t ω) ∂pairwiseSampleMeasure) = (g true + g false) / 2 := by
  let r : Fin 3 := ⟨t % 3, Nat.mod_lt t (by decide)⟩
  have hmap := pairwiseSampleMeasure_map_pairwiseNoise t
  have hint_eq : (∫ ω, g (pairwiseNoise t ω) ∂pairwiseSampleMeasure) =
      ∫ b, g b ∂(pairBitPMF.toMeasure.map (blockBitSelector r)) := by
    rw [← hmap, integral_map (measurable_pairwiseNoise t).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  rw [hint_eq, integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have htrue : (pairBitPMF.toMeasure.map (blockBitSelector r)).real {true} = 1 / 2 := by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      pairBitPMF_blockBitSelector_preimage]
    simp
  have hfalse : (pairBitPMF.toMeasure.map (blockBitSelector r)).real {false} = 1 / 2 := by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      pairBitPMF_blockBitSelector_preimage]
    simp
  rw [htrue, hfalse, smul_eq_mul, smul_eq_mul]
  ring

private lemma pairwiseStep_sq_average_le (x : Fin 1 → ℝ) :
    ((pairwiseStep x true 0) ^ 2 + (pairwiseStep x false 0) ^ 2) / 2 ≤ (9 / 10 : ℝ) * (x 0) ^ 2 :=
  by
  by_cases h1 : x 0 = 1
  · norm_num [pairwiseStep_def, h1]
  · by_cases h2 : x 0 = 9 / 10
    · norm_num [pairwiseStep_def, h2]
    · by_cases h3 : x 0 = -9 / 10
      · norm_num [pairwiseStep_def, h3]
      · by_cases h4 : x 0 = 4 / 5
        · norm_num [pairwiseStep_def, h4]
        · by_cases h5 : x 0 = -4 / 5
          · norm_num [pairwiseStep_def, h5]
          · by_cases h6 : x 0 = 5 / 6
            · norm_num [pairwiseStep_def, h6]
            · by_cases h7 : x 0 = -5 / 6
              · norm_num [pairwiseStep_def, h7]
              · have ht : pairwiseStep x true 0 = 0 := by
                  simp [pairwiseStep_def, h1, h2, h3, h5, h6]
                have hf : pairwiseStep x false 0 = 0 := by
                  simp [pairwiseStep_def, h1, h2, h3, h4, h7]
                rw [ht, hf, show ((0 : ℝ) ^ 2 + 0 ^ 2) / 2 = 0 by norm_num]
                positivity

/-- Counterexample on $\mathcal{S} = \mathbb{R}^1$ over a complete probability space showing that
pairwise independence of $(w_t)_{t \in \mathbb{N}}$ ($w_i \perp w_j$ for $i \ne j$) is
insufficient for almost-sure convergence to $\mathcal{M}$ even for a smooth time-invariant radially
unbounded Lyapunov function $V(x) = x_0^2$: every sample path returns to $x(3k, \omega) = 1$ for
all $k \in \mathbb{N}$, so $\mathrm{dist}(x(t), \{0\}) \not\to 0$ almost surely. -/
theorem lemma1_counterexample_pairwise_indep :
    pairwiseSampleMeasure.IsComplete ∧
    IsProbabilityMeasure pairwiseSampleMeasure ∧
    Measurable (fun p : (Fin 1 → ℝ) × Bool ↦ pairwiseStep p.1 p.2) ∧
    (∀ t, Measurable (pairwiseNoise t)) ∧
    (∀ {i j : ℕ}, i ≠ j → pairwiseNoise i ⟂ᵢ[pairwiseSampleMeasure] pairwiseNoise j) ∧
    Continuous (fun x : Fin 1 → ℝ ↦ ∑ i : Fin 1, (x i) ^ 2) ∧
    IsRadiallyUnbounded (Set.univ : Set (Fin 1 → ℝ))
      (fun _ (x : Fin 1 → ℝ) ↦ ∑ i : Fin 1, (x i) ^ 2) ∧
    ((9 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ t, ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)),
        ∫ ω, (∑ i : Fin 1, (pairwiseStep x (pairwiseNoise t ω) i) ^ 2) ∂pairwiseSampleMeasure ≤
          (9 / 10 : ℝ) * ∑ i : Fin 1, (x i) ^ 2) ∧
    lyapunovTargetSet Set.univ (fun _ (x : Fin 1 → ℝ) ↦ ∑ i : Fin 1, (x i) ^ 2) = {0} ∧
    (∀ k ω, stochTrajectory pairwiseStep (fun _ ↦ 1) pairwiseNoise (3 * k) ω = fun _ ↦ 1) ∧
    ¬ ∀ᵐ ω ∂pairwiseSampleMeasure, Tendsto
      (fun t ↦ infDist (stochTrajectory pairwiseStep (fun _ ↦ 1) pairwiseNoise t ω)
        (lyapunovTargetSet Set.univ (fun _ (x : Fin 1 → ℝ) ↦ ∑ i : Fin 1, (x i) ^ 2)))
      atTop (𝓝 0) := by
  have hM : lyapunovTargetSet Set.univ (fun _ (x : Fin 1 → ℝ) ↦ ∑ i : Fin 1, (x i) ^ 2) = {0} :=
    lyapunovTargetSet_sum_sq (mem_univ 0)
  refine ⟨inferInstance, inferInstance, measurable_pairwiseStep, measurable_pairwiseNoise,
    fun hij ↦ indepFun_pairwiseNoise hij,
    continuous_finsetSum univ fun i _ ↦ (continuous_apply i).pow 2,
    isRadiallyUnbounded_sum_sq Set.univ, ⟨by norm_num, fun t x _ ↦ ?_⟩, hM,
    stochTrajectory_pairwiseStep_mul_three, ?_⟩
  · simp only [Fin.sum_univ_one]
    rw [integral_pairwiseNoise_bool t (fun b ↦ (pairwiseStep x b 0) ^ 2)]
    exact pairwiseStep_sq_average_le x
  · intro hae
    have hnot : ∀ ω : PairwiseSampleSpace, ¬ Tendsto
        (fun t ↦ infDist (stochTrajectory pairwiseStep (fun _ ↦ 1) pairwiseNoise t ω)
          (lyapunovTargetSet Set.univ (fun _ (x : Fin 1 → ℝ) ↦ ∑ i : Fin 1, (x i) ^ 2)))
        atTop (𝓝 0) := fun ω h_tend ↦ by
      rw [hM] at h_tend
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h_tend.eventually (gt_mem_nhds zero_lt_one))
      have hge : 1 ≤ infDist
          (stochTrajectory pairwiseStep (fun _ ↦ 1) pairwiseNoise (3 * N) ω) {0} := by
        rw [stochTrajectory_pairwiseStep_mul_three N ω, infDist_singleton, dist_zero_right]
        simp
      linarith [hN (3 * N) (by omega)]
    have hempty : ∀ᵐ _ω ∂pairwiseSampleMeasure, False := by
      filter_upwards [hae] with ω hω
      exact hnot ω hω
    have h0 : pairwiseSampleMeasure Set.univ = 0 := by
      have huniv : ({_ω : PairwiseSampleSpace | ¬False} : Set PairwiseSampleSpace) = Set.univ := by
        ext _; simp
      simpa only [ae_iff, huniv] using hempty
    exact one_ne_zero (measure_univ.symm.trans h0)

end Lemma1Counterexamples

end Papers.arxiv_2103_03432
