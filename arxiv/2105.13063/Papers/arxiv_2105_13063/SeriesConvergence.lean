module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2105_13063.SeriesEstimates
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Perturbation Series Convergence in Disk, Domain, and Sobolev Spaces

This module establishes the uniform convergence and boundary values of the perturbation power
series $F = \sum_{n=0}^\infty F_n \tau^n$ on $\overline{\mathbb{D}}$ and
$f = \sum_{n=0}^\infty f_n \tau^n$ on $\overline{\varOmega}$, the $L^p(\mathbb{D})$ series
estimates `\eqref{F-est}` and `\eqref{der-F-est}`, the $W^{1,p}(\mathbb{D})$ norm convergence
`\eqref{ser-conv}` of the partial sums $S_m$, and the weak Fréchet derivative of $F$ on
$\mathbb{D}$ under standard Lean axioms.

## Main declarations (`Papers.«arxiv-2105.13063»`)

* `summable_diskPerturbTerm_mul_pow`, `tendstoUniformlyOn_diskPerturbPartialSum`,
  `continuousOn_closedBall_diskPerturbSeries`, `diskPerturbSeries_eqOn_sphere`,
  `continuousOn_frontier_of_holderOn_caratheodoryExt`: uniform convergence, continuity on
  $\overline{\mathbb{D}}$, and boundary agreement $F|_{\mathbb{T}} = h \circ \omega$.
* `summable_domainPerturbTerm_mul_pow`, `tendstoUniformlyOn_domainPerturbPartialSum`,
  `continuousOn_closure_domainPerturbSeries`, `domainPerturbSeries_eqOn_frontier`,
  `domainPerturbSeries_comp_ω_eqOn_ball`: uniform convergence, continuity on $\overline{\varOmega}$,
  and boundary agreement $f|_{\varGamma} = h$.
* `memLp_diskPerturbSeries`, `tendsto_eLpNorm_diskPerturbSeries_sub_partialSum`,
  `eLpNorm_diskPerturbSeries_le`, `exists_w1p_tendsto_diskPerturbPartialSum`,
  `exists_weakFDerivOn_and_eLpNorm_wirtinger_diskPerturbSeries_le`: `\eqref{F-est}`,
  `\eqref{der-F-est}`, $W^{1,p}(\mathbb{D})$ norm convergence `\eqref{ser-conv}`, and weak
  Wirtinger derivatives of $F$.

## Source correspondence

`main.tex` (`arXiv:2105.13063v1`): proof of Theorem 1
(`\label{dirprob-solv}`), `\eqref{F-est}`, `\eqref{der-F-est}`, `\eqref{ser-conv}`, lines
367--390 and 446--452.

## Formalization Notes

None.
-/

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal Gradient NNReal Real Topology

noncomputable section

public section

namespace Papers.arxiv_2105_13063

private abbrev μDisk : Measure ℂ := (volume : Measure ℂ).restrict unitDisk

private lemma isFiniteMeasure_μDisk : IsFiniteMeasure μDisk :=
  ⟨by rw [Measure.restrict_apply_univ, unitDisk_def]; exact measure_ball_lt_top⟩

private lemma two_lt_ofReal {p : ℝ} (hp2 : 2 < p) : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hp2

private lemma one_lt_ofReal_of_two_lt {p : ℝ} (hp2 : 2 < p) : (1 : ℝ≥0∞) < ENNReal.ofReal p :=
  ENNReal.one_lt_ofReal.mpr (by linarith)

private lemma fact_one_le_ofReal_of_two_lt {p : ℝ} (hp2 : 2 < p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩

private lemma exists_exponent_between_two_and_inv_one_sub {α : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1) :
    ∃ p : ℝ, 2 < p ∧ p < (1 - (α : ℝ))⁻¹ := by
  have h2_lt : (2 : ℝ) < (1 - (α : ℝ))⁻¹ := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (sub_pos.mpr hα1) (by linarith [show (1 / 2 : ℝ) < α from hα_half])
  exact ⟨(2 + (1 - (α : ℝ))⁻¹) / 2, by linarith, by linarith⟩

private lemma measurable_conformalPhase (ω : ℂ → ℂ) : Measurable (conformalPhase ω) := by
  have h : conformalPhase ω = fun ζ ↦ starRingEnd ℂ (deriv ω ζ) / deriv ω ζ :=
    funext (conformalPhase_def ω)
  rw [h]
  exact (continuous_conj.measurable.comp (measurable_deriv ω)).div (measurable_deriv ω)

private lemma memLp_conformalPhase_mul {q : ℝ≥0∞} (ω : ℂ → ℂ) {ψ : ℂ → ℂ}
    (hψ : MemLp ψ q μDisk) :
    MemLp (fun ζ ↦ conformalPhase ω ζ * ψ ζ) q μDisk :=
  hψ.norm.mono' ((measurable_conformalPhase ω).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_conformalPhase_le_one ω ζ))

/-! ### Part 1: Uniform convergence on `\overline{\mathbb{D}}` and `\overline{\varOmega}` -/

private lemma geom_shift_summable {M₀ a r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ if n = 0 then M₀ else a * r ^ (n - 1) := by
  rw [← summable_nat_add_iff 1]
  simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel] using (summable_geometric_of_lt_one hr0 hr1).mul_left a

private lemma tendstoUniformlyOn_diskPerturbPartialSum_and_summable_of_lt {Ω : Set ℂ}
    {ω h : ℂ → ℂ} {α C_H : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτK : τ * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ < 1) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        Summable (fun n ↦ diskPerturbTerm Ω ω h n z * (τ : ℂ) ^ n)) ∧
      TendstoUniformlyOn (fun m z ↦ diskPerturbPartialSum Ω ω h τ m z)
        (diskPerturbSeries Ω ω h τ) atTop (Metric.closedBall 0 1) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuousOn_closedBall_diskPoissonOp (hH.continuousOn hα0))
  obtain ⟨C, _, hC⟩ :=
    exists_norm_diskPerturbTerm_succ_le_closedBall hα0 hα1 hH hp2 hp_lt hp1 hqtop
  let D₀ : ℝ := (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
    (ENNReal.ofReal p) μDisk).toReal
  let kNorm : ℝ := ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖
  let r : ℝ := τ * kNorm
  have hr0 : 0 ≤ r := mul_nonneg hτ0 (norm_nonneg _)
  let u : ℕ → ℝ := fun n ↦ if n = 0 then M₀ else (C * D₀ * τ) * r ^ (n - 1)
  have hu : Summable u := geom_shift_summable hr0 hτK
  have hbound : ∀ (n : ℕ), ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖diskPerturbTerm Ω ω h n z * (τ : ℂ) ^ n‖ ≤ u n := by
    intro n z hz
    cases n with
    | zero =>
      simpa only [pow_zero, mul_one, u, ↓reduceIte, diskPerturbTerm_zero] using hM₀ z hz
    | succ m =>
      have hnorm_τ : ‖(τ : ℂ) ^ (m + 1)‖ = τ ^ (m + 1) := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ0]
      calc ‖diskPerturbTerm Ω ω h (m + 1) z * (τ : ℂ) ^ (m + 1)‖
          = ‖diskPerturbTerm Ω ω h (m + 1) z‖ * τ ^ (m + 1) := by rw [norm_mul, hnorm_τ]
        _ ≤ (C * kNorm ^ m * D₀) * τ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (hC m z hz) (pow_nonneg hτ0 _)
        _ = (C * D₀ * τ) * (τ * kNorm) ^ m := by rw [pow_succ', mul_pow]; ring
        _ = u (m + 1) := by simp only [u, r, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  refine ⟨fun z hz ↦ Summable.of_norm_bounded hu (fun n ↦ hbound n z hz), ?_⟩
  have ht := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum_nat hu hbound)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht ε hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun m hm z hz ↦ ?_⟩
  simpa only [← diskPerturbPartialSum_def, ← diskPerturbSeries_def] using
    hN (m + 1) (Nat.le_trans hm (Nat.le_succ m)) z hz

/-- For `1 / 2 < α < 1` and `0 ≤ τ < 1`, the disk perturbation series converges pointwise on
`closedBall 0 1`. -/
theorem summable_diskPerturbTerm_mul_pow {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    Summable (fun n ↦ diskPerturbTerm Ω ω h n z * (τ : ℂ) ^ n) := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  obtain ⟨p, hp2, hp_lt, hpK⟩ := exists_exponent_two_lt_and_beurling_mul_lt_one hα_half hα1 hτ1
  let _ := fact_one_le_ofReal_of_two_lt hp2
  exact (tendstoUniformlyOn_diskPerturbPartialSum_and_summable_of_lt hα0 hα1 hH hp2 hp_lt
    (one_lt_ofReal_of_two_lt hp2) ENNReal.ofReal_ne_top hτ0
    (hpK (one_lt_ofReal_of_two_lt hp2) ENNReal.ofReal_ne_top)).1 z hz

/-- Uniform convergence of the disk partial sums `diskPerturbPartialSum Ω ω h τ m` to
`diskPerturbSeries Ω ω h τ` on `closedBall 0 1`. -/
theorem tendstoUniformlyOn_diskPerturbPartialSum {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    TendstoUniformlyOn (fun m z ↦ diskPerturbPartialSum Ω ω h τ m z)
      (diskPerturbSeries Ω ω h τ) atTop (Metric.closedBall 0 1) := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  obtain ⟨p, hp2, hp_lt, hpK⟩ := exists_exponent_two_lt_and_beurling_mul_lt_one hα_half hα1 hτ1
  let _ := fact_one_le_ofReal_of_two_lt hp2
  exact (tendstoUniformlyOn_diskPerturbPartialSum_and_summable_of_lt hα0 hα1 hH hp2 hp_lt
    (one_lt_ofReal_of_two_lt hp2) ENNReal.ofReal_ne_top hτ0
    (hpK (one_lt_ofReal_of_two_lt hp2) ENNReal.ofReal_ne_top)).2

/-- Continuity of `diskPerturbPartialSum Ω ω h τ m` on `closedBall 0 1`. -/
theorem continuousOn_closedBall_diskPerturbPartialSum {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1)) (τ : ℝ) (m : ℕ) :
    ContinuousOn (diskPerturbPartialSum Ω ω h τ m) (Metric.closedBall 0 1) := by
  induction m with
  | zero =>
    rw [show diskPerturbPartialSum Ω ω h τ 0 = diskPerturbTerm Ω ω h 0 from
      funext (diskPerturbPartialSum_zero Ω ω h τ)]
    exact continuousOn_closedBall_diskPerturbTerm hα_half hα1 hH 0
  | succ m ih =>
    rw [show diskPerturbPartialSum Ω ω h τ (m + 1) =
        fun z ↦ diskPerturbPartialSum Ω ω h τ m z +
          diskPerturbTerm Ω ω h (m + 1) z * (τ : ℂ) ^ (m + 1) from
      funext (diskPerturbPartialSum_succ Ω ω h τ m)]
    exact ih.add ((continuousOn_closedBall_diskPerturbTerm hα_half hα1 hH (m + 1)).mul
      continuousOn_const)

/-- Continuity of the disk perturbation series `diskPerturbSeries Ω ω h τ` on `closedBall 0 1`. -/
theorem continuousOn_closedBall_diskPerturbSeries {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    ContinuousOn (diskPerturbSeries Ω ω h τ) (Metric.closedBall 0 1) :=
  (tendstoUniformlyOn_diskPerturbPartialSum hα_half hα1 hH hτ0 hτ1).continuousOn
    (Filter.Eventually.of_forall fun m ↦
      continuousOn_closedBall_diskPerturbPartialSum hα_half hα1 hH τ m).frequently

/-- On the unit circle `sphere 0 1`, `diskPerturbSeries Ω ω h τ` equals
`h ∘ caratheodoryExt Ω ω`. -/
theorem diskPerturbSeries_eqOn_sphere {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    Set.EqOn (diskPerturbSeries Ω ω h τ) (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1) := by
  intro z hz
  have ht := (tendstoUniformlyOn_diskPerturbPartialSum hα_half hα1 hH hτ0 hτ1).tendsto_at
    (sphere_subset_closedBall hz)
  have hconst : (fun m ↦ diskPerturbPartialSum Ω ω h τ m z) =
      fun _ ↦ (h ∘ caratheodoryExt Ω ω) z :=
    funext fun m ↦ diskPerturbPartialSum_eqOn_sphere Ω ω h τ m hz
  rw [hconst, tendsto_const_nhds_iff] at ht
  exact ht.symm

/-- If `h ∘ caratheodoryExt Ω ω` is `α`-Hölder on `sphere 0 1` (`0 < α`), then `h` is continuous on
`frontier Ω`. -/
theorem continuousOn_frontier_of_holderOn_caratheodoryExt {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hα0 : 0 < α)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1)) :
    ContinuousOn h (frontier Ω) := by
  let e := caratheodoryHomeomorph hΩ hωd hωb
  let invMap : ℂ → ℂ := fun w ↦ Function.invFunOn (caratheodoryExt Ω ω) (Metric.closedBall 0 1) w
  have hinv_cont : ContinuousOn invMap (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : (closure Ω).domRestrict invMap = fun w : closure Ω ↦ (e.symm w : ℂ) := by
      ext w
      exact (caratheodoryHomeomorph_symm_apply hΩ hωd hωb w).symm
    rw [hcomp]
    exact continuous_subtype_val.comp e.symm.continuous
  have hinv_maps : Set.MapsTo invMap (frontier Ω) (Metric.sphere 0 1) := by
    intro w hw
    obtain ⟨z₀, hz₀_sph, hz₀_eq⟩ := (caratheodoryExt_bijOn_sphere hΩ hωd hωb).surjOn hw
    have hw_cl : w ∈ closure Ω := frontier_subset_closure hw
    have hmem : invMap w ∈ Metric.closedBall (0 : ℂ) 1 := by
      have heq : invMap w = (e.symm ⟨w, hw_cl⟩ : ℂ) :=
        (caratheodoryHomeomorph_symm_apply hΩ hωd hωb ⟨w, hw_cl⟩).symm
      rw [heq]
      exact (e.symm ⟨w, hw_cl⟩).2
    have hval : caratheodoryExt Ω ω (invMap w) = w :=
      (caratheodoryExt_bijOn_closure hΩ hωd hωb).surjOn.rightInvOn_invFunOn hw_cl
    have hzeq : invMap w = z₀ :=
      caratheodoryExt_injOn hΩ hωd hωb hmem (sphere_subset_closedBall hz₀_sph)
        (hval.trans hz₀_eq.symm)
    rwa [hzeq]
  have heq : Set.EqOn ((h ∘ caratheodoryExt Ω ω) ∘ invMap) h (frontier Ω) := fun w hw ↦ by
    simp only [Function.comp_apply]
    rw [(caratheodoryExt_bijOn_closure hΩ hωd hωb).surjOn.rightInvOn_invFunOn
      (frontier_subset_closure hw)]
  exact ((hH.continuousOn hα0).comp (hinv_cont.mono frontier_subset_closure) hinv_maps).congr
    fun w hw ↦ (heq hw).symm

/-- For `1 / 2 < α < 1` and `0 ≤ τ < 1`, the domain perturbation series converges pointwise on
`closure Ω`. -/
theorem summable_domainPerturbTerm_mul_pow {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {w : ℂ} (hw : w ∈ closure Ω) :
    Summable (fun n ↦ domainPerturbTerm Ω ω h n w * (τ : ℂ) ^ n) := by
  obtain ⟨z, hz, rfl⟩ := (caratheodoryExt_bijOn_closure hΩ hωd hωb).surjOn hw
  simpa only [domainPerturbTerm_comp_caratheodoryExt _ hΩ hωd hωb hz] using
    summable_diskPerturbTerm_mul_pow hα_half hα1 hH hτ0 hτ1 hz

/-- Uniform convergence of `domainPerturbPartialSum Ω ω h τ m` to `domainPerturbSeries Ω ω h τ`
on `closure Ω`. -/
theorem tendstoUniformlyOn_domainPerturbPartialSum {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    TendstoUniformlyOn (fun m w ↦ domainPerturbPartialSum Ω ω h τ m w)
      (domainPerturbSeries Ω ω h τ) atTop (closure Ω) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_diskPerturbPartialSum hα_half hα1 hH hτ0 hτ1) ε hε] with m hm w hw
  obtain ⟨z, hz, rfl⟩ := (caratheodoryExt_bijOn_closure hΩ hωd hωb).surjOn hw
  rw [domainPerturbSeries_comp_caratheodoryExt τ hΩ hωd hωb hz,
    domainPerturbPartialSum_comp_caratheodoryExt τ m hΩ hωd hωb hz]
  exact hm z hz

/-- Continuity of `domainPerturbSeries Ω ω h τ` on `closure Ω`. -/
theorem continuousOn_closure_domainPerturbSeries {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    ContinuousOn (domainPerturbSeries Ω ω h τ) (closure Ω) := by
  let e := caratheodoryHomeomorph hΩ hωd hωb
  let invMap : ℂ → ℂ := fun w ↦ Function.invFunOn (caratheodoryExt Ω ω) (Metric.closedBall 0 1) w
  have hinv_cont : ContinuousOn invMap (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : (closure Ω).domRestrict invMap = fun w : closure Ω ↦ (e.symm w : ℂ) := by
      ext w
      exact (caratheodoryHomeomorph_symm_apply hΩ hωd hωb w).symm
    rw [hcomp]
    exact continuous_subtype_val.comp e.symm.continuous
  have hinv_maps : Set.MapsTo invMap (closure Ω) (Metric.closedBall 0 1) := by
    intro w hw
    have heq : invMap w = (e.symm ⟨w, hw⟩ : ℂ) :=
      (caratheodoryHomeomorph_symm_apply hΩ hωd hωb ⟨w, hw⟩).symm
    rw [heq]
    exact (e.symm ⟨w, hw⟩).2
  have heq : Set.EqOn (diskPerturbSeries Ω ω h τ ∘ invMap) (domainPerturbSeries Ω ω h τ)
      (closure Ω) := fun w hw ↦ by
    simp only [Function.comp_apply]
    have hw_eq : caratheodoryExt Ω ω (invMap w) = w :=
      (caratheodoryExt_bijOn_closure hΩ hωd hωb).surjOn.rightInvOn_invFunOn hw
    nth_rw 2 [← hw_eq]
    exact (domainPerturbSeries_comp_caratheodoryExt τ hΩ hωd hωb (hinv_maps hw)).symm
  exact ((continuousOn_closedBall_diskPerturbSeries hα_half hα1 hH hτ0 hτ1).comp hinv_cont
    hinv_maps).congr fun w hw ↦ (heq hw).symm

/-- On the boundary `frontier Ω`, `domainPerturbSeries Ω ω h τ` coincides with `h`. -/
theorem domainPerturbSeries_eqOn_frontier {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    Set.EqOn (domainPerturbSeries Ω ω h τ) h (frontier Ω) := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := (caratheodoryExt_bijOn_sphere hΩ hωd hωb).surjOn hw
  rw [domainPerturbSeries_comp_caratheodoryExt τ hΩ hωd hωb (sphere_subset_closedBall hz)]
  exact diskPerturbSeries_eqOn_sphere hα_half hα1 hH hτ0 hτ1 hz

/-- On `ball 0 1`, `domainPerturbSeries Ω ω h τ ∘ ω` equals `diskPerturbSeries Ω ω h τ`. -/
theorem domainPerturbSeries_comp_ω_eqOn_ball {Ω : Set ℂ} {ω h : ℂ → ℂ} (τ : ℝ)
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) :
    Set.EqOn (domainPerturbSeries Ω ω h τ ∘ ω) (diskPerturbSeries Ω ω h τ) (Metric.ball 0 1) := by
  intro z hz
  simp only [Function.comp_apply]
  rw [← caratheodoryExt_eqOn_ball hΩ hωd hωb hz]
  exact domainPerturbSeries_comp_caratheodoryExt τ hΩ hωd hωb (ball_subset_closedBall hz)

/-! ### Part 2: `L^p(𝔻)` and `W^{1,p}(𝔻)` bounds and convergence (`\eqref{F-est}`,
`\eqref{der-F-est}`, `\eqref{ser-conv}`) -/

private lemma memLp_of_continuousOn_closedBall {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall 0 1)) (q : ℝ≥0∞) :
    MemLp f q ((volume : Measure ℂ).restrict unitDisk) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  have : IsFiniteMeasure μDisk := isFiniteMeasure_μDisk
  have hsub : (unitDisk : Set ℂ) ⊆ Metric.closedBall 0 1 := by
    rw [unitDisk_def]; exact ball_subset_closedBall
  change MemLp f q μDisk
  refine (memLp_top_of_bound ((hf.mono hsub).aestronglyMeasurable
      unitDisk.isOpen.measurableSet) M ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with z hz
  exact hM z (hsub hz)

/-- The disk perturbation series `diskPerturbSeries Ω ω h τ` belongs to `L^q(𝔻)` for every
`q : ℝ≥0∞`. -/
theorem memLp_diskPerturbSeries {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (q : ℝ≥0∞) :
    MemLp (diskPerturbSeries Ω ω h τ) q ((volume : Measure ℂ).restrict unitDisk) :=
  memLp_of_continuousOn_closedBall
    (continuousOn_closedBall_diskPerturbSeries hα_half hα1 hH hτ0 hτ1) q

/-- Convergence of the partial sums `diskPerturbPartialSum Ω ω h τ m` to `diskPerturbSeries` in
`L^p(𝔻)` (`1 ≤ p < ∞`). -/
theorem tendsto_eLpNorm_diskPerturbSeries_sub_partialSum {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {p : ℝ} (hp1 : 1 ≤ p) :
    Tendsto (fun m ↦ (eLpNorm (fun z ↦ diskPerturbSeries Ω ω h τ z -
        diskPerturbPartialSum Ω ω h τ m z) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk)).toReal) atTop (𝓝 0) := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hF_mem : MemLp (diskPerturbSeries Ω ω h τ) q μDisk :=
    memLp_diskPerturbSeries hα_half hα1 hH hτ0 hτ1 q
  have hS_mem : ∀ m : ℕ, MemLp (diskPerturbPartialSum Ω ω h τ m) q μDisk := fun m ↦
    memLp_of_continuousOn_closedBall
      (continuousOn_closedBall_diskPerturbPartialSum hα_half hα1 hH τ m) q
  let V : ℝ := (μDisk Set.univ ^ q.toReal⁻¹).toReal
  have hV_ne : μDisk Set.univ ^ q.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (by rw [Measure.restrict_apply_univ, unitDisk_def]; exact measure_ball_lt_top.ne)
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have ht := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_diskPerturbPartialSum hα_half hα1 hH hτ0 hτ1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (V + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht δ hδ)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun z ↦ diskPerturbSeries Ω ω h τ z - diskPerturbPartialSum Ω ω h τ m z) μDisk :=
    (hF_mem.sub (hS_mem m)).aestronglyMeasurable
  have hae : ∀ᵐ z ∂μDisk,
      ‖diskPerturbSeries Ω ω h τ z - diskPerturbPartialSum Ω ω h τ m z‖ ≤ δ := by
    filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with z hz
    simpa only [dist_eq_norm] using (hN m hm z (ball_subset_closedBall hz)).le
  have hle := eLpNorm_le_of_ae_bound (p := q) hmeas hae
  have hreal : (eLpNorm (fun z ↦ diskPerturbSeries Ω ω h τ z -
        diskPerturbPartialSum Ω ω h τ m z) q μDisk).toReal ≤ V * δ := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hV_ne ENNReal.ofReal_ne_top) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (eLpNorm (fun z ↦ diskPerturbSeries Ω ω h τ z -
        diskPerturbPartialSum Ω ω h τ m z) q μDisk).toReal
      ≤ V * δ := hreal
    _ < (V + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one V) hδ
    _ = ε / 2 := by dsimp [δ]; field_simp
    _ < ε := half_lt_self hε

/-- Geometric `L^p(𝔻)` bound for the perturbation series sum `F` (`\eqref{F-est}`):
`‖F‖_{L^p(𝔻)} ≤ ‖F_0‖_{L^p(𝔻)} + (τ * ‖P‖_p / (1 - τ * ‖K‖_p)) * ‖∂ F_0‖_{L^p(𝔻)}`. -/
theorem eLpNorm_diskPerturbSeries_le {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτK : τ * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ < 1) :
    (eLpNorm (diskPerturbSeries Ω ω h τ) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk)).toReal ≤
      (eLpNorm (diskPerturbTerm Ω ω h 0) (ENNReal.ofReal p)
        ((volume : Measure ℂ).restrict unitDisk)).toReal +
        (τ * ‖diskGreenDerivLpOp (ENNReal.ofReal p)‖ /
          (1 - τ * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖)) *
          (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
            (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk)).toReal := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let kNorm : ℝ := ‖calderonZygmundBeurlingOp q hp1 hqtop‖
  let pNorm : ℝ := ‖diskGreenDerivLpOp q‖
  let D₀ : ℝ := (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
    q μDisk).toReal
  let F₀Norm : ℝ := (eLpNorm (diskPerturbTerm Ω ω h 0) q μDisk).toReal
  have hp_ge1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hF_mem : MemLp (diskPerturbSeries Ω ω h τ) q μDisk :=
    memLp_diskPerturbSeries hα_half hα1 hH hτ0
      (lt_of_le_of_lt (le_mul_of_one_le_right hτ0
        (one_le_norm_calderonZygmundBeurlingOp_of_two_le q hp1 (two_lt_ofReal hp2).le hqtop)) hτK)
      q
  have hS_le : ∀ m : ℕ,
      (eLpNorm (diskPerturbPartialSum Ω ω h τ m) q μDisk).toReal ≤
        F₀Norm + (τ * pNorm / (1 - τ * kNorm)) * D₀ := by
    intro m
    have hsum_mem : ∀ k : ℕ,
        MemLp (diskPerturbPartialSum Ω ω h τ k) q μDisk := fun k ↦
      memLp_of_continuousOn_closedBall
        (continuousOn_closedBall_diskPerturbPartialSum hα_half hα1 hH τ k) q
    have htri : ∀ k : ℕ,
        (eLpNorm (diskPerturbPartialSum Ω ω h τ k) q μDisk).toReal ≤
          F₀Norm + ∑ n ∈ Finset.range k, (pNorm * kNorm ^ n * D₀) * τ ^ (n + 1) := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        rw [show diskPerturbPartialSum Ω ω h τ 0 = diskPerturbTerm Ω ω h 0 from
          funext (diskPerturbPartialSum_zero Ω ω h τ)]
      | succ k ih =>
        have hterm_mem : MemLp (fun z ↦ diskPerturbTerm Ω ω h (k + 1) z * (τ : ℂ) ^ (k + 1))
            q μDisk :=
          (memLp_diskPerturbTerm hα0 hα1 hH hp2 hp_lt (k + 1)).mul_const _
        have hS_eq : diskPerturbPartialSum Ω ω h τ (k + 1) =
            diskPerturbPartialSum Ω ω h τ k +
              fun z ↦ diskPerturbTerm Ω ω h (k + 1) z * (τ : ℂ) ^ (k + 1) :=
          funext (diskPerturbPartialSum_succ Ω ω h τ k)
        have hadd := eLpNorm_add_le (μ := μDisk)
          (f := diskPerturbPartialSum Ω ω h τ k)
          (g := fun z ↦ diskPerturbTerm Ω ω h (k + 1) z * (τ : ℂ) ^ (k + 1)) hp_ge1
        have hadd_real := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨(hsum_mem k).eLpNorm_ne_top, hterm_mem.eLpNorm_ne_top⟩) hadd
        rw [ENNReal.toReal_add (hsum_mem k).eLpNorm_ne_top hterm_mem.eLpNorm_ne_top,
          ← hS_eq] at hadd_real
        have hterm_norm : (eLpNorm (fun z ↦ diskPerturbTerm Ω ω h (k + 1) z * (τ : ℂ) ^ (k + 1))
            q μDisk).toReal ≤ (pNorm * kNorm ^ k * D₀) * τ ^ (k + 1) := by
          have hcmul : (fun z ↦ diskPerturbTerm Ω ω h (k + 1) z * (τ : ℂ) ^ (k + 1)) =
              ((τ : ℂ) ^ (k + 1)) • diskPerturbTerm Ω ω h (k + 1) := by
            ext z; simp [smul_eq_mul, mul_comm]
          rw [hcmul, eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
            ENNReal.toReal_ofReal (norm_nonneg _), norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hτ0, mul_comm (τ ^ (k + 1))]
          exact mul_le_mul_of_nonneg_right
            (eLpNorm_diskPerturbTerm_succ_le hα0 hα1 hH hp2 hp_lt hp1 hqtop k) (pow_nonneg hτ0 _)
        rw [Finset.sum_range_succ]
        linarith
    have hgeom : ∑ n ∈ Finset.range m, (pNorm * kNorm ^ n * D₀) * τ ^ (n + 1) ≤
        (τ * pNorm / (1 - τ * kNorm)) * D₀ := by
      have hrewrite : (∑ n ∈ Finset.range m, (pNorm * kNorm ^ n * D₀) * τ ^ (n + 1)) =
          (τ * pNorm * D₀) * ∑ n ∈ Finset.range m, (τ * kNorm) ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [pow_succ', mul_pow]; ring
      have hhas := (hasSum_geometric_of_lt_one (mul_nonneg hτ0 (norm_nonneg _)) hτK).mul_left
        (τ * pNorm * D₀)
      have hsum_le : (τ * pNorm * D₀) * ∑ n ∈ Finset.range m, (τ * kNorm) ^ n ≤
          (τ * pNorm * D₀) * (1 - τ * kNorm)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_le_hasSum (Finset.range m)
          (fun _ _ ↦ pow_nonneg (mul_nonneg hτ0 (norm_nonneg _)) _)
          (hasSum_geometric_of_lt_one (mul_nonneg hτ0 (norm_nonneg _)) hτK)
      rw [hrewrite]
      exact hsum_le.trans_eq (by rw [div_eq_mul_inv]; ring)
    exact (htri m).trans (add_le_add_right hgeom _)
  have hτ1 : τ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hτ0
    (one_le_norm_calderonZygmundBeurlingOp_of_two_le q hp1 (two_lt_ofReal hp2).le hqtop)) hτK
  have hlim_sub := tendsto_eLpNorm_diskPerturbSeries_sub_partialSum hα_half hα1 hH hτ0 hτ1
    (by linarith : 1 ≤ p)
  have hF_le : ∀ m : ℕ,
      (eLpNorm (diskPerturbSeries Ω ω h τ) q μDisk).toReal ≤
        (eLpNorm (fun z ↦ diskPerturbSeries Ω ω h τ z -
          diskPerturbPartialSum Ω ω h τ m z) q μDisk).toReal +
        (F₀Norm + (τ * pNorm / (1 - τ * kNorm)) * D₀) := fun m ↦ by
    have hS_mem : MemLp (diskPerturbPartialSum Ω ω h τ m) q μDisk :=
      memLp_of_continuousOn_closedBall
        (continuousOn_closedBall_diskPerturbPartialSum hα_half hα1 hH τ m) q
    have hsplit : diskPerturbSeries Ω ω h τ =
        (fun z ↦ diskPerturbSeries Ω ω h τ z - diskPerturbPartialSum Ω ω h τ m z) +
          diskPerturbPartialSum Ω ω h τ m := by ext z; simp
    have htri := eLpNorm_add_le (μ := μDisk)
      (f := fun z ↦ diskPerturbSeries Ω ω h τ z - diskPerturbPartialSum Ω ω h τ m z)
      (g := diskPerturbPartialSum Ω ω h τ m) hp_ge1
    have htri_r := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hF_mem.sub hS_mem).eLpNorm_ne_top, hS_mem.eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add (hF_mem.sub hS_mem).eLpNorm_ne_top hS_mem.eLpNorm_ne_top,
      ← hsplit] at htri_r
    exact htri_r.trans (add_le_add_right (hS_le m) _)
  have ht_rhs : Tendsto (fun m ↦
      (eLpNorm (fun z ↦ diskPerturbSeries Ω ω h τ z -
        diskPerturbPartialSum Ω ω h τ m z) q μDisk).toReal +
        (F₀Norm + (τ * pNorm / (1 - τ * kNorm)) * D₀)) atTop
      (𝓝 (F₀Norm + (τ * pNorm / (1 - τ * kNorm)) * D₀)) := by
    simpa only [zero_add] using hlim_sub.add tendsto_const_nhds
  exact ge_of_tendsto ht_rhs (Filter.Eventually.of_forall hF_le)

private lemma eLpNorm_real_comp_le {f : ℂ → ℂ} {q : ℝ≥0∞}
    (hf : MemLp f q μDisk) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    (eLpNorm (fun z ↦ L (f z)) q μDisk).toReal ≤ (eLpNorm f q μDisk).toReal := by
  have hmem := L.comp_memLp' hf
  refine ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_ae hmem.aestronglyMeasurable ?_)
  exact Filter.Eventually.of_forall fun z ↦ (L.le_opNorm (f z)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

private lemma eLpNorm_toReal_fderiv_diskPerturbTerm_succ_le {Ω : Set ℂ} {ω h : ℂ → ℂ}
    {α C_H : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) (n : ℕ) :
    (eLpNorm (fderiv ℝ (diskPerturbTerm Ω ω h (n + 1))) (ENNReal.ofReal p) μDisk).toReal ≤
      (1 + 2 * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖) *
        ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
          (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
            (ENNReal.ofReal p) μDisk).toReal := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let kNorm : ℝ := ‖calderonZygmundBeurlingOp q hp1 hqtop‖
  let D₀ : ℝ := (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
    q μDisk).toReal
  have hdz := memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt (n + 1)
  have hdbar := memLp_conjWirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt (n + 1)
  have hfd := memLp_fderiv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt (n + 1)
  have hnorm_le : eLpNorm (fderiv ℝ (diskPerturbTerm Ω ω h (n + 1))) q μDisk ≤
      eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1) q μDisk +
        eLpNorm (fun z ↦ TauCeti.conjWirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1)
          q μDisk := by
    refine (eLpNorm_mono hfd.aestronglyMeasurable fun z ↦ ?_).trans
      ((eLpNorm_add_le (μ := μDisk)
        (f := fun z ↦ ‖TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1‖)
        (g := fun z ↦ ‖TauCeti.conjWirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1‖)
        (Fact.out : 1 ≤ q)).trans_eq ?_)
    · rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact TauCeti.norm_fderiv_le_norm_wirtingerDeriv_add_norm_conjWirtingerDeriv _ _
    · rw [eLpNorm_norm _ hdz.aestronglyMeasurable, eLpNorm_norm _ hdbar.aestronglyMeasurable]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hdz.eLpNorm_ne_top, hdbar.eLpNorm_ne_top⟩) hnorm_le
  rw [ENNReal.toReal_add hdz.eLpNorm_ne_top hdbar.eLpNorm_ne_top] at hreal
  have h1 := eLpNorm_wirtingerDeriv_diskPerturbTerm_le hα0 hα1 hH hp2 hp_lt hp1 hqtop (n + 1)
  have h2 := eLpNorm_conjWirtingerDeriv_diskPerturbTerm_succ_le hα0 hα1 hH hp2 hp_lt hp1 hqtop n
  rw [pow_succ'] at h1
  linarith

private lemma ae_fderiv_diskPerturbTerm_clm_norm_le {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1)) (n : ℕ)
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    ∀ᵐ z ∂μDisk, ‖∇ (fun w ↦ L (diskPerturbTerm Ω ω h n w)) z‖ ≤
      ‖fderiv ℝ (diskPerturbTerm Ω ω h n) z‖ := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  obtain ⟨p, hp2, hp_lt⟩ := exists_exponent_between_two_and_inv_one_sub hα_half hα1
  let _ := fact_one_le_ofReal_of_two_lt hp2
  have hae_diff : ∀ᵐ z ∂μDisk, DifferentiableAt ℝ (diskPerturbTerm Ω ω h n) z := by
    cases n with
    | zero =>
      have hφ_ci : CircleIntegrable (h ∘ caratheodoryExt Ω ω) 0 1 := by
        have hc := hH.continuousOn hα0
        rw [← abs_one] at hc
        exact hc.circleIntegrable'
      have hcd := contDiffOn_ball_diskPoissonOp hφ_ci
      filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with z hz
      rw [diskPerturbTerm_zero]
      exact (hcd.differentiableOn (by simp)).differentiableAt (unitDisk.isOpen.mem_nhds hz)
    | succ n =>
      have hφ := memLp_conformalPhase_mul ω
        (memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n)
      filter_upwards [ae_hasFDerivAt_diskGreenDerivOp_of_memLp (two_lt_ofReal hp2)
        ENNReal.ofReal_ne_top hφ] with z hz
      rw [diskPerturbTerm_succ]
      exact hz.differentiableAt
  filter_upwards [hae_diff] with z hz
  have hfd : fderiv ℝ (fun w ↦ L (diskPerturbTerm Ω ω h n w)) z =
      L.comp (fderiv ℝ (diskPerturbTerm Ω ω h n) z) := (L.hasFDerivAt.comp z hz.hasFDerivAt).fderiv
  rw [show ∇ (fun w ↦ L (diskPerturbTerm Ω ω h n w)) z =
      (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (fun w ↦ L (diskPerturbTerm Ω ω h n w)) z)
      from rfl, LinearIsometryEquiv.norm_map, hfd]
  exact (ContinuousLinearMap.opNorm_comp_le L _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

private lemma exists_summable_w1p_clm_comp {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτK : τ * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ < 1)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1)
    (h_each : ∀ n : ℕ, ∃ w : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p),
      TauCeti.W1p.value w =ᵐ[μDisk] (fun z ↦ L (diskPerturbTerm Ω ω h n z)) ∧
      TauCeti.W1p.gradient w =ᵐ[μDisk] ∇ (fun z ↦ L (diskPerturbTerm Ω ω h n z))) :
    ∃ (w_seq : ℕ → TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p))
      (W : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p)),
      (∀ m : ℕ,
        TauCeti.W1p.value (w_seq m) =ᵐ[μDisk]
          (fun z ↦ L (diskPerturbPartialSum Ω ω h τ m z)) ∧
        TauCeti.W1p.gradient (w_seq m) =ᵐ[μDisk]
          ∇ (fun z ↦ L (diskPerturbPartialSum Ω ω h τ m z))) ∧
      TauCeti.W1p.value W =ᵐ[μDisk] (fun z ↦ L (diskPerturbSeries Ω ω h τ z)) ∧
      Tendsto w_seq atTop (𝓝 W) := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let kNorm : ℝ := ‖calderonZygmundBeurlingOp q hp1 hqtop‖
  let pNorm : ℝ := ‖diskGreenDerivLpOp q‖
  let D₀ : ℝ := (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
    q μDisk).toReal
  choose w hw_val hw_grad using h_each
  let M : ℝ := (pNorm + (1 + 2 * kNorm)) * D₀ * τ
  let r : ℝ := τ * kNorm
  have hr0 : 0 ≤ r := mul_nonneg hτ0 (norm_nonneg _)
  have hnorm_le : ∀ n : ℕ, ‖(τ ^ (n + 1)) • w (n + 1)‖ ≤ M * r ^ n := fun n ↦ by
    have hval_le : ‖TauCeti.W1p.value (w (n + 1))‖ ≤ pNorm * kNorm ^ n * D₀ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hw_val (n + 1))]
      exact (eLpNorm_real_comp_le (memLp_diskPerturbTerm hα0 hα1 hH hp2 hp_lt (n + 1)) L hL).trans
        (eLpNorm_diskPerturbTerm_succ_le hα0 hα1 hH hp2 hp_lt hp1 hqtop n)
    have hgrad_le : ‖TauCeti.W1p.gradient (w (n + 1))‖ ≤ (1 + 2 * kNorm) * kNorm ^ n * D₀ := by
      have hfd := memLp_fderiv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt (n + 1)
      have hae := ae_fderiv_diskPerturbTerm_clm_norm_le hα_half hα1 hH (n + 1) L hL
      have hmeas : AEStronglyMeasurable
          (∇ (fun z ↦ L (diskPerturbTerm Ω ω h (n + 1) z))) μDisk :=
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (w (n + 1)))).congr (hw_grad (n + 1))
      have hel : eLpNorm (∇ (fun z ↦ L (diskPerturbTerm Ω ω h (n + 1) z))) q μDisk ≤
          eLpNorm (fderiv ℝ (diskPerturbTerm Ω ω h (n + 1))) q μDisk :=
        eLpNorm_mono_ae hmeas hae
      have hreal := ENNReal.toReal_mono hfd.eLpNorm_ne_top hel
      rw [Lp.norm_def, eLpNorm_congr_ae (hw_grad (n + 1))]
      exact hreal.trans
        (eLpNorm_toReal_fderiv_diskPerturbTerm_succ_le hα0 hα1 hH hp2 hp_lt hp1 hqtop n)
    calc ‖(τ ^ (n + 1)) • w (n + 1)‖
        = |τ ^ (n + 1)| * ‖w (n + 1)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = τ ^ (n + 1) * ‖w (n + 1)‖ := by rw [abs_of_nonneg (pow_nonneg hτ0 _)]
      _ ≤ τ ^ (n + 1) * (‖TauCeti.W1p.value (w (n + 1))‖ + ‖TauCeti.W1p.gradient (w (n + 1))‖) :=
          mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _)
            (pow_nonneg hτ0 _)
      _ ≤ τ ^ (n + 1) * (pNorm * kNorm ^ n * D₀ + (1 + 2 * kNorm) * kNorm ^ n * D₀) :=
          mul_le_mul_of_nonneg_left (add_le_add hval_le hgrad_le) (pow_nonneg hτ0 _)
      _ = M * r ^ n := by dsimp [M, r]; rw [pow_succ', mul_pow]; ring
  have hs_norm : Summable (fun n ↦ ‖(τ ^ n) • w n‖) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
      ((summable_geometric_of_lt_one hr0 hτK).mul_left M)
  have hs : Summable (fun n ↦ (τ ^ n) • w n) := Summable.of_norm hs_norm
  let W : TauCeti.W1p (volume : Measure ℂ) unitDisk q := ∑' n : ℕ, (τ ^ n) • w n
  let w_seq : ℕ → TauCeti.W1p (volume : Measure ℂ) unitDisk q :=
    fun m ↦ ∑ n ∈ Finset.range (m + 1), (τ ^ n) • w n
  have htend : Tendsto w_seq atTop (𝓝 W) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hval_seq : ∀ m : ℕ,
      TauCeti.W1p.value (w_seq m) =ᵐ[μDisk]
        (fun z ↦ L (diskPerturbPartialSum Ω ω h τ m z)) := fun m ↦ by
    have hsm : ∀ n : ℕ,
        TauCeti.W1p.value ((τ ^ n) • w n) =ᵐ[μDisk]
          (fun z ↦ (τ ^ n) • L (diskPerturbTerm Ω ω h n z)) := fun n ↦ by
      filter_upwards [TauCeti.W1p.value_smul_ae (τ ^ n) (w n), hw_val n] with z hz1 hz2
      rw [hz1, Pi.smul_apply, hz2]
    have hfin := TauCeti.W1p.value_finsetSum_ae (Finset.range (m + 1)) (fun n ↦ (τ ^ n) • w n)
    have hforall : ∀ᵐ z ∂μDisk, ∀ n ∈ Finset.range (m + 1),
        TauCeti.W1p.value ((τ ^ n) • w n) z = (τ ^ n) • L (diskPerturbTerm Ω ω h n z) :=
      (ae_all_iff.mpr fun n ↦ hsm n).mono fun z hz n _ ↦ hz n
    filter_upwards [hfin, hforall] with z hfz hnz
    rw [hfz]
    change ∑ n ∈ Finset.range (m + 1), TauCeti.W1p.value ((τ ^ n) • w n) z = _
    rw [Finset.sum_congr rfl hnz, diskPerturbPartialSum_def, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show diskPerturbTerm Ω ω h n z * (τ : ℂ) ^ n =
        (τ ^ n : ℝ) • diskPerturbTerm Ω ω h n z by
      rw [Complex.real_smul, mul_comm]; push_cast; rfl, map_smul]
  have hgrad_seq : ∀ m : ℕ,
      TauCeti.W1p.gradient (w_seq m) =ᵐ[μDisk]
        ∇ (fun z ↦ L (diskPerturbPartialSum Ω ω h τ m z)) := fun m ↦ by
    have hweak_m : TauCeti.HasWeakFDerivOn volume unitDisk
        (fun z ↦ L (diskPerturbPartialSum Ω ω h τ m z))
        (fun z ↦ ∑ n ∈ Finset.range (m + 1),
          (τ ^ n) • L.comp (fderiv ℝ (diskPerturbTerm Ω ω h n) z)) := by
      rw [show (fun z ↦ L (diskPerturbPartialSum Ω ω h τ m z)) =
          fun z ↦ ∑ n ∈ Finset.range (m + 1), (τ ^ n) • L (diskPerturbTerm Ω ω h n z) by
        ext z; rw [diskPerturbPartialSum_def, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show diskPerturbTerm Ω ω h n z * (τ : ℂ) ^ n =
            (τ ^ n : ℝ) • diskPerturbTerm Ω ω h n z by
          rw [Complex.real_smul, mul_comm]; push_cast; rfl, map_smul]]
      exact TauCeti.HasWeakFDerivOn.sum (Finset.range (m + 1)) fun n _ ↦
        ((hasWeakFDerivOn_diskPerturbTerm_of_holderOn hα_half hα1 hH n).clm_comp L).const_smul
          (τ ^ n)
    have hweak_w := (TauCeti.W1p.hasWeakFDerivOn (w_seq m)).congr_ae (hval_seq m)
    have hae_clm := hweak_w.ae_eq hweak_m
    have hae_diff : ∀ᵐ z ∂μDisk, ∀ n ∈ Finset.range (m + 1),
        DifferentiableAt ℝ (diskPerturbTerm Ω ω h n) z := by
      refine (ae_all_iff.mpr fun n ↦ ?_).mono fun z hz n _ ↦ hz n
      cases n with
      | zero =>
        have hφ_ci : CircleIntegrable (h ∘ caratheodoryExt Ω ω) 0 1 := by
          have hc := hH.continuousOn hα0; rw [← abs_one] at hc; exact hc.circleIntegrable'
        have hcd := contDiffOn_ball_diskPoissonOp hφ_ci
        filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with z hz
        rw [diskPerturbTerm_zero]
        exact (hcd.differentiableOn (by simp)).differentiableAt (unitDisk.isOpen.mem_nhds hz)
      | succ n =>
        have hφ := memLp_conformalPhase_mul ω
          (memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n)
        filter_upwards [ae_hasFDerivAt_diskGreenDerivOp_of_memLp (two_lt_ofReal hp2)
          ENNReal.ofReal_ne_top hφ] with z hz
        rw [diskPerturbTerm_succ]
        exact hz.differentiableAt
    filter_upwards [hae_clm, hae_diff] with z hz hdz
    have hfd_S : fderiv ℝ (fun x ↦ L (diskPerturbPartialSum Ω ω h τ m x)) z =
        ∑ n ∈ Finset.range (m + 1), (τ ^ n) • L.comp (fderiv ℝ (diskPerturbTerm Ω ω h n) z) := by
      have hhas : HasFDerivAt (fun x ↦ L (diskPerturbPartialSum Ω ω h τ m x))
          (∑ n ∈ Finset.range (m + 1),
            (τ ^ n) • L.comp (fderiv ℝ (diskPerturbTerm Ω ω h n) z)) z := by
        rw [show (fun x ↦ L (diskPerturbPartialSum Ω ω h τ m x)) =
            fun x ↦ ∑ n ∈ Finset.range (m + 1), (τ ^ n) • L (diskPerturbTerm Ω ω h n x) by
          ext x; rw [diskPerturbPartialSum_def, map_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [show diskPerturbTerm Ω ω h n x * (τ : ℂ) ^ n =
              (τ ^ n : ℝ) • diskPerturbTerm Ω ω h n x by
            rw [Complex.real_smul, mul_comm]; push_cast; rfl, map_smul]]
        exact HasFDerivAt.fun_sum fun n hn ↦
          ((L.hasFDerivAt.comp z (hdz n hn).hasFDerivAt).const_smul (τ ^ n))
      exact hhas.fderiv
    have heq_dual : (InnerProductSpace.toDual ℝ ℂ) (TauCeti.W1p.gradient (w_seq m) z) =
        fderiv ℝ (fun x ↦ L (diskPerturbPartialSum Ω ω h τ m x)) z := by
      ext v
      rw [toDual_apply_apply, ← innerSL_apply_apply ℝ, hz, hfd_S]
    change TauCeti.W1p.gradient (w_seq m) z =
      (InnerProductSpace.toDual ℝ ℂ).symm
        (fderiv ℝ (fun x ↦ L (diskPerturbPartialSum Ω ω h τ m x)) z)
    rw [← heq_dual, LinearIsometryEquiv.symm_apply_apply]
  have hval_W : TauCeti.W1p.value W =ᵐ[μDisk] (fun z ↦ L (diskPerturbSeries Ω ω h τ z)) := by
    have hτ1 : τ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hτ0
      (one_le_norm_calderonZygmundBeurlingOp_of_two_le q hp1 (two_lt_ofReal hp2).le hqtop)) hτK
    have hF_mem := memLp_diskPerturbSeries hα_half hα1 hH hτ0 hτ1 q
    have hLF_mem : MemLp (fun z ↦ L (diskPerturbSeries Ω ω h τ z)) q μDisk := L.comp_memLp' hF_mem
    have hlim_W : Tendsto (fun m ↦ TauCeti.W1p.value (w_seq m)) atTop
        (𝓝 (TauCeti.W1p.value W)) := (TauCeti.W1p.tendsto_iff_value_gradient.mp htend).1
    have hlim_F : Tendsto (fun m ↦ TauCeti.W1p.value (w_seq m)) atTop
        (𝓝 (hLF_mem.toLp _)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsub := tendsto_eLpNorm_diskPerturbSeries_sub_partialSum hα_half hα1 hH hτ0 hτ1
        (by linarith : 1 ≤ p)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsub
      have hae_sub : (↑(TauCeti.W1p.value (w_seq m) - hLF_mem.toLp _) : ℂ → ℝ) =ᵐ[μDisk]
          fun z ↦ L (diskPerturbPartialSum Ω ω h τ m z - diskPerturbSeries Ω ω h τ z) := by
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (w_seq m)) (hLF_mem.toLp _),
          hval_seq m, hLF_mem.coeFn_toLp] with z hz1 hz2 hz3
        rw [hz1, Pi.sub_apply, hz2, hz3, ← map_sub]
      rw [Lp.norm_def, eLpNorm_congr_ae hae_sub,
        show (fun z ↦ L (diskPerturbPartialSum Ω ω h τ m z - diskPerturbSeries Ω ω h τ z)) =
          -(fun z ↦ L (diskPerturbSeries Ω ω h τ z - diskPerturbPartialSum Ω ω h τ m z)) by
        ext z; rw [Pi.neg_apply, ← map_neg, neg_sub], eLpNorm_neg]
      have hSm_mem : MemLp (diskPerturbPartialSum Ω ω h τ m) q μDisk :=
        memLp_of_continuousOn_closedBall
          (continuousOn_closedBall_diskPerturbPartialSum hα_half hα1 hH τ m) q
      exact eLpNorm_real_comp_le (hF_mem.sub hSm_mem) L hL
    have heq_lp : TauCeti.W1p.value W = hLF_mem.toLp _ := tendsto_nhds_unique hlim_W hlim_F
    rw [heq_lp]
    exact hLF_mem.coeFn_toLp
  exact ⟨w_seq, W, fun m ↦ ⟨hval_seq m, hgrad_seq m⟩, hval_W, htend⟩

/-- Sobolev `W^{1,p}(\mathbb{D})` norm convergence `\eqref{ser-conv}` for both the real and
imaginary parts of `diskPerturbPartialSum Ω ω h τ m` to `diskPerturbSeries Ω ω h τ`. -/
theorem exists_w1p_tendsto_diskPerturbPartialSum {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτK : τ * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ < 1) :
    (∃ (U_seq : ℕ → TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p))
       (U : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p)),
      (∀ m : ℕ,
        TauCeti.W1p.value (U_seq m) =ᵐ[(volume : Measure ℂ).restrict unitDisk]
          (fun z ↦ (diskPerturbPartialSum Ω ω h τ m z).re) ∧
        TauCeti.W1p.gradient (U_seq m) =ᵐ[(volume : Measure ℂ).restrict unitDisk]
          ∇ (fun z ↦ (diskPerturbPartialSum Ω ω h τ m z).re)) ∧
      TauCeti.W1p.value U =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ (diskPerturbSeries Ω ω h τ z).re) ∧
      Tendsto U_seq atTop (𝓝 U)) ∧
    (∃ (V_seq : ℕ → TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p))
       (V : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p)),
      (∀ m : ℕ,
        TauCeti.W1p.value (V_seq m) =ᵐ[(volume : Measure ℂ).restrict unitDisk]
          (fun z ↦ (diskPerturbPartialSum Ω ω h τ m z).im) ∧
        TauCeti.W1p.gradient (V_seq m) =ᵐ[(volume : Measure ℂ).restrict unitDisk]
          ∇ (fun z ↦ (diskPerturbPartialSum Ω ω h τ m z).im)) ∧
      TauCeti.W1p.value V =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ (diskPerturbSeries Ω ω h τ z).im) ∧
      Tendsto V_seq atTop (𝓝 V)) := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  have hre : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by
    simpa only [one_mul, Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him : ‖Complex.imCLM‖ ≤ 1 := Complex.imCLM.opNorm_le_bound zero_le_one fun z ↦ by
    simpa only [one_mul, Complex.imCLM_apply, Real.norm_eq_abs] using Complex.abs_im_le_norm z
  exact ⟨exists_summable_w1p_clm_comp hα_half hα1 hH hp2 hp_lt hp1 hqtop hτ0 hτK hre
      fun n ↦ (exists_w1p_re_im_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n).1,
    exists_summable_w1p_clm_comp hα_half hα1 hH hp2 hp_lt hp1 hqtop hτ0 hτK him
      fun n ↦ (exists_w1p_re_im_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n).2⟩

/-- Weak Fréchet derivative and `\eqref{der-F-est}` bounds for the disk perturbation series
`F = diskPerturbSeries Ω ω h τ` in `L^p(𝔻)` (`2 < p < (1 - α)⁻¹`, `τ * ‖K‖_p < 1`). -/
theorem exists_weakFDerivOn_and_eLpNorm_wirtinger_diskPerturbSeries_le {Ω : Set ℂ} {ω h : ℂ → ℂ}
    {α C_H : ℝ≥0} (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτK : τ * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ < 1) :
    ∃ dF dbarF : ℂ → ℂ,
      MemLp dF (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk) ∧
      MemLp dbarF (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk) ∧
      TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskPerturbSeries Ω ω h τ)
        (fun z ↦ Complex.mrWirtCLM (dF z) (dbarF z)) ∧
      (eLpNorm dF (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk)).toReal ≤
        (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
          (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk)).toReal /
          (1 - ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ * τ) ∧
      (eLpNorm dbarF (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk)).toReal ≤
        (eLpNorm (fun z ↦ TauCeti.conjWirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
          (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk)).toReal +
        (τ * (1 + ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖) /
          (1 - τ * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖)) *
          (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
            (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk)).toReal := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let kNorm : ℝ := ‖calderonZygmundBeurlingOp q hp1 hqtop‖
  let D₀ : ℝ := (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
    q μDisk).toReal
  let C₀ : ℝ := (eLpNorm (fun z ↦ TauCeti.conjWirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
    q μDisk).toReal
  let r : ℝ := τ * kNorm
  have hr0 : 0 ≤ r := mul_nonneg hτ0 (norm_nonneg _)
  let dF_n : ℕ → Lp ℂ q μDisk := fun n ↦
    (memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n).toLp _
  let dbarF_n : ℕ → Lp ℂ q μDisk := fun n ↦
    (memLp_conjWirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n).toLp _
  have hdF_norm : ∀ n : ℕ, ‖((τ : ℂ) ^ n) • dF_n n‖ ≤ D₀ * r ^ n := fun n ↦ by
    have hnorm_τ : ‖(τ : ℂ) ^ n‖ = τ ^ n := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ0]
    rw [norm_smul, hnorm_τ, Lp.norm_toLp]
    calc τ ^ n * (eLpNorm
          (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1) q μDisk).toReal
        ≤ τ ^ n * (kNorm ^ n * D₀) :=
          mul_le_mul_of_nonneg_left
            (eLpNorm_wirtingerDeriv_diskPerturbTerm_le hα0 hα1 hH hp2 hp_lt hp1 hqtop n)
            (pow_nonneg hτ0 _)
      _ = D₀ * r ^ n := by dsimp [r]; rw [mul_pow]; ring
  have hdbarF_norm : ∀ n : ℕ,
      ‖((τ : ℂ) ^ (n + 1)) • dbarF_n (n + 1)‖ ≤ ((1 + kNorm) * D₀ * τ) * r ^ n := fun n ↦ by
    have hnorm_τ : ‖(τ : ℂ) ^ (n + 1)‖ = τ ^ (n + 1) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ0]
    rw [norm_smul, hnorm_τ, Lp.norm_toLp]
    calc τ ^ (n + 1) * (eLpNorm
          (fun z ↦ TauCeti.conjWirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1) q μDisk).toReal
        ≤ τ ^ (n + 1) * ((1 + kNorm) * kNorm ^ n * D₀) :=
          mul_le_mul_of_nonneg_left
            (eLpNorm_conjWirtingerDeriv_diskPerturbTerm_succ_le hα0 hα1 hH hp2 hp_lt hp1 hqtop n)
            (pow_nonneg hτ0 _)
      _ = ((1 + kNorm) * D₀ * τ) * r ^ n := by dsimp [r]; rw [pow_succ', mul_pow]; ring
  have hs_dF : Summable (fun n ↦ ((τ : ℂ) ^ n) • dF_n n) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdF_norm
      ((summable_geometric_of_lt_one hr0 hτK).mul_left D₀)
  have hs_dbarF : Summable (fun n ↦ ((τ : ℂ) ^ n) • dbarF_n n) :=
    Summable.of_norm <| (summable_nat_add_iff 1).mp <|
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdbarF_norm
        ((summable_geometric_of_lt_one hr0 hτK).mul_left ((1 + kNorm) * D₀ * τ))
  let dF_Lp : Lp ℂ q μDisk := ∑' n : ℕ, ((τ : ℂ) ^ n) • dF_n n
  let dbarF_Lp : Lp ℂ q μDisk := ∑' n : ℕ, ((τ : ℂ) ^ n) • dbarF_n n
  refine ⟨dF_Lp, dbarF_Lp, Lp.memLp dF_Lp, Lp.memLp dbarF_Lp, ?_, ?_, ?_⟩
  · have hτ1 : τ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hτ0
      (one_le_norm_calderonZygmundBeurlingOp_of_two_le q hp1 (two_lt_ofReal hp2).le hqtop)) hτK
    have hF_mem := memLp_diskPerturbSeries hα_half hα1 hH hτ0 hτ1 q
    have hW_mem : MemLp (fun z ↦ Complex.mrWirtCLM (dF_Lp z) (dbarF_Lp z)) q μDisk :=
      ((Lp.memLp dF_Lp).norm.add (Lp.memLp dbarF_Lp).norm).mono
        (((Lp.aestronglyMeasurable dF_Lp).smul_const _).add
          ((Lp.aestronglyMeasurable dbarF_Lp).smul_const _))
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact Complex.mr_norm_wirtCLM_le _ _)
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv_loc : LocallyIntegrableOn (fun z ↦ Complex.mrWirtCLM (dF_Lp z) (dbarF_Lp z) v)
        unitDisk volume := by
      have hmem_v : MemLp (fun z ↦ Complex.mrWirtCLM (dF_Lp z) (dbarF_Lp z) v) q μDisk :=
        (hW_mem.norm.const_mul ‖v‖).mono'
          (((Lp.aestronglyMeasurable dF_Lp).mul_const v).add
            ((Lp.aestronglyMeasurable dbarF_Lp).mul_const (starRingEnd ℂ v)))
          (Filter.Eventually.of_forall fun z ↦ by
            simpa only [mul_comm ‖v‖] using (Complex.mrWirtCLM (dF_Lp z) (dbarF_Lp z)).le_opNorm v)
      have : IsFiniteMeasure μDisk := isFiniteMeasure_μDisk
      exact IntegrableOn.locallyIntegrableOn (hmem_v.integrable Fact.out)
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, (continuousOn_closedBall_diskPerturbSeries hα_half hα1 hH hτ0 hτ1 |>.mono
      ball_subset_closedBall).locallyIntegrableOn unitDisk.isOpen.measurableSet, hv_loc, fun φ ↦ ?_⟩
    let S_m : ℕ → ℂ → ℂ := fun m z ↦ diskPerturbPartialSum Ω ω h τ m z
    let dS_m : ℕ → Lp ℂ q μDisk := fun m ↦ ∑ n ∈ Finset.range (m + 1), ((τ : ℂ) ^ n) • dF_n n
    let dbarS_m : ℕ → Lp ℂ q μDisk := fun m ↦ ∑ n ∈ Finset.range (m + 1), ((τ : ℂ) ^ n) • dbarF_n n
    have hweak_m : ∀ m : ℕ,
        TauCeti.HasWeakFDerivOn volume unitDisk (S_m m)
          (fun z ↦ Complex.mrWirtCLM ((dS_m m : ℂ → ℂ) z) ((dbarS_m m : ℂ → ℂ) z)) := fun m ↦ by
      have hraw : TauCeti.HasWeakFDerivOn volume unitDisk (S_m m)
          (fun z ↦ ∑ n ∈ Finset.range (m + 1),
            (τ ^ n) • fderiv ℝ (diskPerturbTerm Ω ω h n) z) := by
        rw [show S_m m = fun z ↦ ∑ n ∈ Finset.range (m + 1),
            (τ ^ n) • diskPerturbTerm Ω ω h n z by
          ext z; dsimp only [S_m]; rw [diskPerturbPartialSum_def]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Complex.real_smul, mul_comm]; push_cast; rfl]
        exact TauCeti.HasWeakFDerivOn.sum (Finset.range (m + 1)) fun n _ ↦
          (hasWeakFDerivOn_diskPerturbTerm_of_holderOn hα_half hα1 hH n).const_smul (τ ^ n)
      refine hraw.congr_ae_deriv ?_
      have hdF_all : ∀ᵐ z ∂μDisk, ∀ n ∈ Finset.range (m + 1),
          (dF_n n : ℂ → ℂ) z = TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1 :=
        (ae_all_iff.mpr fun n ↦
          (memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n).coeFn_toLp).mono
          fun z hz n _ ↦ hz n
      have hdbarF_all : ∀ᵐ z ∂μDisk, ∀ n ∈ Finset.range (m + 1),
          (dbarF_n n : ℂ → ℂ) z = TauCeti.conjWirtingerDeriv (diskPerturbTerm Ω ω h n) z 1 :=
        (ae_all_iff.mpr fun n ↦
          (memLp_conjWirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n).coeFn_toLp).mono
          fun z hz n _ ↦ hz n
      filter_upwards [
        Lp.coeFn_fun_finsetSum (Finset.range (m + 1)) (fun n ↦ ((τ : ℂ) ^ n) • dF_n n),
        Lp.coeFn_fun_finsetSum (Finset.range (m + 1)) (fun n ↦ ((τ : ℂ) ^ n) • dbarF_n n),
        ae_all_iff.mpr (fun n ↦ Lp.coeFn_smul ((τ : ℂ) ^ n) (dF_n n)),
        ae_all_iff.mpr (fun n ↦ Lp.coeFn_smul ((τ : ℂ) ^ n) (dbarF_n n)),
        hdF_all, hdbarF_all] with z hs1 hs2 hsm1 hsm2 hz1 hz2
      ext w
      change (∑ n ∈ Finset.range (m + 1), τ ^ n • fderiv ℝ (diskPerturbTerm Ω ω h n) z) w =
        Complex.mrWirtCLM ((dS_m m : ℂ → ℂ) z) ((dbarS_m m : ℂ → ℂ) z) w
      rw [sum_apply]
      dsimp only [dS_m, dbarS_m]
      rw [hs1, hs2, Complex.mr_wirtCLM_apply]
      simp_rw [hsm1, hsm2, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [smul_apply, Complex.real_smul, Complex.beurling_fderiv_wirt,
        Complex.mr_wirtCLM_apply, hz1 n hn, hz2 n hn,
        Complex.planarWirtingerDeriv_apply, Complex.planarWirtingerDerivBar_apply]
      push_cast
      ring
    have hibp_m : ∀ m : ℕ,
        ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • S_m m z =
          -∫ z, (φ : ℂ → ℝ) z • Complex.mrWirtCLM ((dS_m m : ℂ → ℂ) z) ((dbarS_m m : ℂ → ℂ) z) v :=
      fun m ↦ ((hweak_m m).hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul φ
    let q' : ℝ≥0∞ := ENNReal.conjExponent q
    let _ : q'.HolderConjugate q := ENNReal.HolderConjugate.symm
    let _ : q.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent Fact.out
    let ldφ : ℂ → ℂ := fun z ↦ Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) z v)
    have hld_mem : MemLp ldφ q' μDisk := by
      let ldφ_r : ℂ → ℝ := fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z v
      have hld_eq : ldφ_r = fun z ↦ fderiv ℝ (φ : ℂ → ℝ) z v :=
        funext fun z ↦ ((φ.contDiff.differentiable (by simp)) z).lineDeriv_eq_fderiv
      have hld_cont : Continuous (Complex.ofReal ∘ ldφ_r) := by
        rw [hld_eq]
        exact Complex.continuous_ofReal.comp
          ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hld_cpt : HasCompactSupport (Complex.ofReal ∘ ldφ_r) := by
        rw [hld_eq]
        exact ((φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L v)
          (zero_apply v)).comp_left Complex.ofReal_zero
      simpa only [Function.comp_def] using
        (hld_cont.memLp_of_hasCompactSupport hld_cpt).restrict (unitDisk : Set ℂ)
    have hφ_mem : MemLp (fun z ↦ ((φ : ℂ → ℝ) z : ℂ)) q' μDisk := by
      simpa only [Function.comp_def] using
        ((Complex.continuous_ofReal.comp φ.continuous).memLp_of_hasCompactSupport
          (φ.hasCompactSupport.comp_left Complex.ofReal_zero)).restrict (unitDisk : Set ℂ)
    have ht_lhs : Tendsto (fun m ↦ ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • S_m m z) atTop
        (𝓝 (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • diskPerturbSeries Ω ω h τ z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hsub := tendsto_eLpNorm_diskPerturbSeries_sub_partialSum hα_half hα1 hH hτ0 hτ1
        (by linarith : 1 ≤ p)
      let C₁ : ℝ := (eLpNorm ldφ q' μDisk).toReal + 1
      have hC₁ : 0 < C₁ := by positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsub (ε / C₁) (div_pos hε hC₁)
      refine ⟨N, fun m hm ↦ ?_⟩
      have hS_mem : MemLp (S_m m) q μDisk :=
        memLp_of_continuousOn_closedBall
          (continuousOn_closedBall_diskPerturbPartialSum hα_half hα1 hH τ m) q
      have h1 : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z v • S_m m z) volume :=
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
          ((continuousOn_closedBall_diskPerturbPartialSum hα_half hα1 hH τ m |>.mono
            ball_subset_closedBall).locallyIntegrableOn unitDisk.isOpen.measurableSet) φ v
      have h2 : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z v •
          diskPerturbSeries Ω ω h τ z) volume :=
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
          ((continuousOn_closedBall_diskPerturbSeries hα_half hα1 hH hτ0 hτ1 |>.mono
            ball_subset_closedBall).locallyIntegrableOn unitDisk.isOpen.measurableSet) φ v
      have hdiff_eq : (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • S_m m z) -
            (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • diskPerturbSeries Ω ω h τ z) =
          ∫ z in unitDisk, ldφ z * (S_m m z - diskPerturbSeries Ω ω h τ z) := by
        rw [← integral_sub h1 h2, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
        · refine setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z _ ↦ ?_
          dsimp only [ldφ]; rw [Complex.real_smul, Complex.real_smul]; ring
        · intro z hz
          have hnot : z ∉ tsupport (φ : ℂ → ℝ) := fun hm ↦ hz (φ.tsupport_subset hm)
          rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).lineDeriv_eq]
          simp
      rw [dist_eq_norm, hdiff_eq, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm]
      have hholder := TauCeti.enorm_integral_mul_le (μ := μDisk) (p := q') (q := q)
        (u := ldφ) (v := fun z ↦ S_m m z - diskPerturbSeries Ω ω h τ z)
      have hle_top1 : eLpNorm ldφ q' μDisk ≠ ⊤ := hld_mem.eLpNorm_ne_top
      have hle_top2 : eLpNorm (fun z ↦ S_m m z - diskPerturbSeries Ω ω h τ z) q μDisk ≠ ⊤ :=
        (hS_mem.sub hF_mem).eLpNorm_ne_top
      have hmul_lt : eLpNorm ldφ q' μDisk *
          eLpNorm (fun z ↦ S_m m z - diskPerturbSeries Ω ω h τ z) q μDisk < ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_toReal hle_top1, ← ENNReal.ofReal_toReal hle_top2,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        apply ENNReal.ofReal_lt_ofReal_iff hε |>.mpr
        have hm_lt := hN m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hm_lt
        have hswap : (eLpNorm (fun z ↦ S_m m z - diskPerturbSeries Ω ω h τ z) q μDisk).toReal =
            (eLpNorm (fun z ↦ diskPerturbSeries Ω ω h τ z - S_m m z) q μDisk).toReal := by
          rw [show (fun z ↦ S_m m z - diskPerturbSeries Ω ω h τ z) =
              -(fun z ↦ diskPerturbSeries Ω ω h τ z - S_m m z) by ext z; simp, eLpNorm_neg]
        rw [hswap]
        calc (eLpNorm ldφ q' μDisk).toReal *
              (eLpNorm (fun z ↦ diskPerturbSeries Ω ω h τ z - S_m m z) q μDisk).toReal
            < C₁ * (ε / C₁) :=
              mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (lt_add_one _).le hm_lt
                ENNReal.toReal_nonneg hC₁
          _ = ε := mul_div_cancel₀ ε hC₁.ne'
      exact hholder.trans_lt hmul_lt
    have ht_rhs : Tendsto (fun m ↦ -∫ z, (φ : ℂ → ℝ) z •
          Complex.mrWirtCLM ((dS_m m : ℂ → ℂ) z) ((dbarS_m m : ℂ → ℂ) z) v) atTop
        (𝓝 (-∫ z, (φ : ℂ → ℝ) z • Complex.mrWirtCLM (dF_Lp z) (dbarF_Lp z) v)) := by
      refine Tendsto.neg ?_
      have ht_dF : Tendsto dS_m atTop (𝓝 dF_Lp) :=
        hs_dF.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have ht_dbarF : Tendsto dbarS_m atTop (𝓝 dbarF_Lp) :=
        hs_dbarF.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C₂ : ℝ := ‖v‖ * (eLpNorm (fun z ↦ ((φ : ℂ → ℝ) z : ℂ)) q' μDisk).toReal + 1
      have hC₂ : 0 < C₂ := by positivity
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_iff_norm_sub_tendsto_zero.mp ht_dF)
        (ε / (2 * C₂)) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_iff_norm_sub_tendsto_zero.mp ht_dbarF)
        (ε / (2 * C₂)) (by positivity)
      refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
      have hm₁ : ‖dS_m m - dF_Lp‖ < ε / (2 * C₂) := by
        simpa [dist_zero_right] using hN₁ m (le_trans (le_max_left _ _) hm)
      have hm₂ : ‖dbarS_m m - dbarF_Lp‖ < ε / (2 * C₂) := by
        simpa [dist_zero_right] using hN₂ m (le_trans (le_max_right _ _) hm)
      have hi1 : Integrable (fun z ↦ (φ : ℂ → ℝ) z •
          Complex.mrWirtCLM ((dS_m m : ℂ → ℂ) z) ((dbarS_m m : ℂ → ℂ) z) v) volume :=
        MeasureTheory.LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
          (((hweak_m m).hasWeakLineDerivOn v).locallyIntegrableOn_deriv)
          φ.continuous φ.hasCompactSupport φ.tsupport_subset
      have hi2 : Integrable (fun z ↦ (φ : ℂ → ℝ) z •
          Complex.mrWirtCLM (dF_Lp z) (dbarF_Lp z) v) volume :=
        MeasureTheory.LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
          hv_loc φ.continuous φ.hasCompactSupport φ.tsupport_subset
      have hdiff_eq : (∫ z, (φ : ℂ → ℝ) z •
            Complex.mrWirtCLM ((dS_m m : ℂ → ℂ) z) ((dbarS_m m : ℂ → ℂ) z) v) -
          (∫ z, (φ : ℂ → ℝ) z • Complex.mrWirtCLM (dF_Lp z) (dbarF_Lp z) v) =
          v * (∫ z in unitDisk, ((φ : ℂ → ℝ) z : ℂ) * ((dS_m m : ℂ → ℂ) z - dF_Lp z)) +
          starRingEnd ℂ v *
            (∫ z in unitDisk, ((φ : ℂ → ℝ) z : ℂ) * ((dbarS_m m : ℂ → ℂ) z - dbarF_Lp z)) := by
        rw [← integral_sub hi1 hi2, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
        · have hint_a : IntegrableOn (fun z ↦ ((φ : ℂ → ℝ) z : ℂ) *
              ((dS_m m : ℂ → ℂ) z - dF_Lp z)) unitDisk volume :=
            hφ_mem.integrable_mul ((Lp.memLp (dS_m m)).sub (Lp.memLp dF_Lp))
          have hint_b : IntegrableOn (fun z ↦ ((φ : ℂ → ℝ) z : ℂ) *
              ((dbarS_m m : ℂ → ℂ) z - dbarF_Lp z)) unitDisk volume :=
            hφ_mem.integrable_mul ((Lp.memLp (dbarS_m m)).sub (Lp.memLp dbarF_Lp))
          rw [← integral_const_mul v, ← integral_const_mul (starRingEnd ℂ v),
            ← integral_add (hint_a.const_mul v) (hint_b.const_mul (starRingEnd ℂ v))]
          refine setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z _ ↦ ?_
          simp only [Complex.real_smul, Complex.mr_wirtCLM_apply]; ring
        · intro z hz
          have hnot : z ∉ tsupport (φ : ℂ → ℝ) := fun hm ↦ hz (φ.tsupport_subset hm)
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul, zero_smul, sub_self]
      have hterm1 : ‖v * ∫ z in unitDisk, ((φ : ℂ → ℝ) z : ℂ) * ((dS_m m : ℂ → ℂ) z - dF_Lp z)‖ <
          ε / 2 := by
        rw [norm_mul, ← ENNReal.ofReal_lt_ofReal_iff (half_pos hε),
          ENNReal.ofReal_mul (norm_nonneg v), ofReal_norm, ofReal_norm]
        have hholder := TauCeti.enorm_integral_mul_le (μ := μDisk) (p := q') (q := q)
          (u := fun z ↦ ((φ : ℂ → ℝ) z : ℂ)) (v := fun z ↦ (dS_m m : ℂ → ℂ) z - dF_Lp z)
        have hsub_norm : (eLpNorm (fun z ↦ (dS_m m : ℂ → ℂ) z - dF_Lp z) q μDisk).toReal =
            ‖dS_m m - dF_Lp‖ := by
          rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub (dS_m m) dF_Lp)]; rfl
        have he_ne : eLpNorm (fun z ↦ (dS_m m : ℂ → ℂ) z - dF_Lp z) q μDisk ≠ ⊤ :=
          ((Lp.memLp (dS_m m)).sub (Lp.memLp dF_Lp)).eLpNorm_ne_top
        have hmul_lt : ‖v‖ₑ *
            (eLpNorm (fun z ↦ ((φ : ℂ → ℝ) z : ℂ)) q' μDisk *
              eLpNorm (fun z ↦ (dS_m m : ℂ → ℂ) z - dF_Lp z) q μDisk) <
            ENNReal.ofReal (ε / 2) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_toReal hφ_mem.eLpNorm_ne_top,
            ← ENNReal.ofReal_toReal he_ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (norm_nonneg v)]
          apply (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr
          rw [hsub_norm, ← mul_assoc]
          calc (‖v‖ * (eLpNorm (fun z ↦ ((φ : ℂ → ℝ) z : ℂ)) q' μDisk).toReal) * ‖dS_m m - dF_Lp‖
              < C₂ * (ε / (2 * C₂)) :=
                mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (lt_add_one _).le hm₁
                  (norm_nonneg _) hC₂
            _ = ε / 2 := by field_simp [hC₂.ne']
        exact (mul_le_mul_right hholder _).trans_lt hmul_lt
      have hterm2 : ‖starRingEnd ℂ v *
            ∫ z in unitDisk, ((φ : ℂ → ℝ) z : ℂ) * ((dbarS_m m : ℂ → ℂ) z - dbarF_Lp z)‖ <
          ε / 2 := by
        rw [norm_mul, Complex.norm_conj, ← ENNReal.ofReal_lt_ofReal_iff (half_pos hε),
          ENNReal.ofReal_mul (norm_nonneg v), ofReal_norm, ofReal_norm]
        have hholder := TauCeti.enorm_integral_mul_le (μ := μDisk) (p := q') (q := q)
          (u := fun z ↦ ((φ : ℂ → ℝ) z : ℂ)) (v := fun z ↦ (dbarS_m m : ℂ → ℂ) z - dbarF_Lp z)
        have hsub_norm : (eLpNorm (fun z ↦ (dbarS_m m : ℂ → ℂ) z - dbarF_Lp z) q μDisk).toReal =
            ‖dbarS_m m - dbarF_Lp‖ := by
          rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub (dbarS_m m) dbarF_Lp)]; rfl
        have he_ne : eLpNorm (fun z ↦ (dbarS_m m : ℂ → ℂ) z - dbarF_Lp z) q μDisk ≠ ⊤ :=
          ((Lp.memLp (dbarS_m m)).sub (Lp.memLp dbarF_Lp)).eLpNorm_ne_top
        have hmul_lt : ‖v‖ₑ *
            (eLpNorm (fun z ↦ ((φ : ℂ → ℝ) z : ℂ)) q' μDisk *
              eLpNorm (fun z ↦ (dbarS_m m : ℂ → ℂ) z - dbarF_Lp z) q μDisk) <
            ENNReal.ofReal (ε / 2) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_toReal hφ_mem.eLpNorm_ne_top,
            ← ENNReal.ofReal_toReal he_ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (norm_nonneg v)]
          apply (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr
          rw [hsub_norm, ← mul_assoc]
          calc (‖v‖ * (eLpNorm (fun z ↦ ((φ : ℂ → ℝ) z : ℂ)) q' μDisk).toReal) *
                ‖dbarS_m m - dbarF_Lp‖
              < C₂ * (ε / (2 * C₂)) :=
                mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (lt_add_one _).le hm₂
                  (norm_nonneg _) hC₂
            _ = ε / 2 := by field_simp [hC₂.ne']
        exact (mul_le_mul_right hholder _).trans_lt hmul_lt
      rw [dist_eq_norm, hdiff_eq]
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact tendsto_nhds_unique (ht_lhs.congr' (Filter.Eventually.of_forall hibp_m)) ht_rhs
  · rw [← Lp.norm_def]
    have hhas := (hasSum_geometric_of_lt_one hr0 hτK).mul_left D₀
    exact (tsum_of_norm_bounded hhas hdF_norm).trans_eq (by dsimp [r, kNorm, D₀, q]; ring)
  · rw [← Lp.norm_def]
    have hts : dbarF_Lp = dbarF_n 0 + ∑' n : ℕ, ((τ : ℂ) ^ (n + 1)) • dbarF_n (n + 1) := by
      simpa only [dbarF_Lp, pow_zero, one_smul] using hs_dbarF.tsum_eq_zero_add
    have htail_has := (hasSum_geometric_of_lt_one hr0 hτK).mul_left ((1 + kNorm) * D₀ * τ)
    have htail_norm : ‖∑' n : ℕ, ((τ : ℂ) ^ (n + 1)) • dbarF_n (n + 1)‖ ≤
        (τ * (1 + kNorm) / (1 - τ * kNorm)) * D₀ :=
      (tsum_of_norm_bounded htail_has hdbarF_norm).trans_eq
        (by dsimp [r]; rw [div_eq_mul_inv]; ring)
    have hd0 : ‖dbarF_n 0‖ = C₀ := by rw [Lp.norm_toLp]
    rw [hts]
    exact (norm_add_le _ _).trans (by linarith [hd0, htail_norm])

end Papers.arxiv_2105_13063
end
