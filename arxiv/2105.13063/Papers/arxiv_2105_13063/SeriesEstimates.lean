module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2105_13063.DiskLpBounds
public import Papers.arxiv_2105_13063.PerturbationRecursion
public import Papers.arxiv_2105_13063.PoissonSobolev

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Inductive `W^{1,p}` Estimates and Geometric Bounds for Perturbation Terms

This module establishes the boundary values and inductive $W^{1,p}(\mathbb{D})$ and
$C(\overline{\mathbb{D}})$ regularity of the perturbation terms $F_n$, together with the
geometric $L^p(\mathbb{D})$ norm estimates `\eqref{der-Fn-est}`, `\eqref{Fn-est}`, and the uniform
pointwise bound on `closedBall 0 1` under standard Lean axioms. (Uniform convergence, $W^{1,p}$
series convergence, and boundary values of the sum are proved in
`Papers.«arxiv-2105.13063».SeriesConvergence`.)

## Main declarations (`Papers.«arxiv-2105.13063»`)

* `diskPerturbTerm_zero_eqOn_sphere`, `diskPerturbTerm_succ_eq_zero_of_mem_sphere`,
  `diskPerturbPartialSum_eqOn_sphere`, `continuousOn_closedBall_diskPerturbTerm`: boundary values
  and $C(\overline{\mathbb{D}})$ continuity of $F_n$ and $S_m$.
* `memLp_wirtingerDeriv_diskPerturbTerm`, `memLp_diskPerturbTerm`,
  `memLp_conjWirtingerDeriv_diskPerturbTerm`, `memLp_fderiv_diskPerturbTerm`,
  `hasWeakFDerivOn_diskPerturbTerm_of_holderOn`, `exists_w1p_re_im_diskPerturbTerm`: inductive
  $L^p$ and $W^{1,p}(\mathbb{D})$ regularity of $F_n$.
* `eLpNorm_wirtingerDeriv_diskPerturbTerm_le`,
  `eLpNorm_conjWirtingerDeriv_diskPerturbTerm_succ_le`, `eLpNorm_diskPerturbTerm_succ_le`,
  `exists_norm_diskPerturbTerm_succ_le_closedBall`: geometric $L^p$ and uniform bounds for $F_n$
  and its Wirtinger derivatives.

## Source correspondence

`main.tex` (`arXiv:2105.13063v1`): proof of Theorem 1
(`\label{dirprob-solv}`), `\eqref{der-Fn-est}` and `\eqref{Fn-est}`, lines 346--366 and 446--449.

## Formalization notes

None (uses the corrected $\overline{\partial}\mathcal{K}[\varphi] = -\varphi +
\mathcal{K}_{\overline{z}}[\varphi]$ identity established in `PoissonSobolev`, which yields the
same triangle-inequality upper bound $1 + \|K\|_p$ in `\eqref{der-Fn-est}`).
-/

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal Gradient NNReal Real Topology

noncomputable section

public section

namespace Papers.arxiv_2105_13063

private abbrev μDisk : Measure ℂ := (volume : Measure ℂ).restrict unitDisk

private lemma two_lt_ofReal {p : ℝ} (hp2 : 2 < p) : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hp2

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

private lemma eLpNorm_toReal_conformalPhase_mul_le {q : ℝ≥0∞} (ω : ℂ → ℂ) {ψ : ℂ → ℂ}
    (hψ : MemLp ψ q μDisk) :
    (eLpNorm (fun ζ ↦ conformalPhase ω ζ * ψ ζ) q μDisk).toReal ≤
      (eLpNorm ψ q μDisk).toReal :=
  ENNReal.toReal_mono hψ.eLpNorm_ne_top <|
    eLpNorm_mono ((measurable_conformalPhase ω).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
      fun ζ ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_conformalPhase_le_one ω ζ)

/-! ### Part 1: Boundary values and inductive `W^{1,p}` / `C(\overline{\mathbb{D}})` regularity -/

/-- On the unit circle `sphere 0 1`, the zeroth perturbation term `diskPerturbTerm Ω ω h 0` agrees
with the pulled-back boundary data `h ∘ caratheodoryExt Ω ω`. -/
theorem diskPerturbTerm_zero_eqOn_sphere (Ω : Set ℂ) (ω h : ℂ → ℂ) :
    Set.EqOn (diskPerturbTerm Ω ω h 0) (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1) :=
  diskPoissonOp_eqOn_sphere (h ∘ caratheodoryExt Ω ω)

/-- On the unit circle `sphere 0 1`, all higher perturbation terms `diskPerturbTerm Ω ω h (n + 1)`
vanish identically. -/
theorem diskPerturbTerm_succ_eq_zero_of_mem_sphere (Ω : Set ℂ) (ω h : ℂ → ℂ) (n : ℕ)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    diskPerturbTerm Ω ω h (n + 1) z = 0 := by
  rw [diskPerturbTerm_succ]
  exact diskGreenDerivOp_eq_zero_of_norm_eq_one _ (mem_sphere_zero_iff_norm.mp hz)

/-- Every partial sum `diskPerturbPartialSum Ω ω h τ m` agrees with `h ∘ caratheodoryExt Ω ω` on
`sphere 0 1`. -/
theorem diskPerturbPartialSum_eqOn_sphere (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (m : ℕ) :
    Set.EqOn (diskPerturbPartialSum Ω ω h τ m) (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1) := by
  induction m with
  | zero =>
    intro z hz
    rw [diskPerturbPartialSum_zero]
    exact diskPerturbTerm_zero_eqOn_sphere Ω ω h hz
  | succ m ih =>
    intro z hz
    rw [diskPerturbPartialSum_succ, ih hz, diskPerturbTerm_succ_eq_zero_of_mem_sphere Ω ω h m hz,
      zero_mul, add_zero]

/-- For every `n : ℕ`, the Wirtinger derivative `∂(diskPerturbTerm Ω ω h n)` belongs to `L^p(𝔻)`
when `2 < p < (1 - α)⁻¹`. -/
theorem memLp_wirtingerDeriv_diskPerturbTerm {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹) (n : ℕ) :
    MemLp (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  induction n with
  | zero =>
    rw [diskPerturbTerm_zero]
    exact memLp_wirtingerDeriv_diskPoissonOp_of_holderOn hα0 hα1 hH (by linarith) hp_lt
  | succ n ih =>
    have hφ := memLp_conformalPhase_mul ω ih
    rw [diskPerturbTerm_succ]
    exact (Lp.memLp _).ae_eq
      (ae_wirtingerDeriv_diskGreenDerivOp_of_memLp (two_lt_ofReal hp2) ENNReal.ofReal_ne_top
        hφ).symm

private lemma exists_exponent_between_two_and_inv_one_sub {α : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1) :
    ∃ p : ℝ, 2 < p ∧ p < (1 - (α : ℝ))⁻¹ := by
  have h2_lt : (2 : ℝ) < (1 - (α : ℝ))⁻¹ := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (sub_pos.mpr hα1) (by linarith [show (1 / 2 : ℝ) < α from hα_half])
  exact ⟨(2 + (1 - (α : ℝ))⁻¹) / 2, by linarith, by linarith⟩

private lemma succ_memLp_conformalPhase_and_conj {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹) (n : ℕ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
    2 < ENNReal.ofReal p ∧
      MemLp (fun ζ ↦ conformalPhase ω ζ *
          TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) ζ 1)
        (ENNReal.ofReal p) μDisk ∧
      MemLp (diskBeurlingConjOp fun ζ ↦ conformalPhase ω ζ *
          TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) ζ 1)
        (ENNReal.ofReal p) μDisk := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hq2 := two_lt_ofReal hp2
  have hφ := memLp_conformalPhase_mul ω
    (memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n)
  exact ⟨hq2, hφ, memLp_diskBeurlingConjOp hq2.le ENNReal.ofReal_ne_top hφ⟩

/-- Each perturbation term `diskPerturbTerm Ω ω h n` is continuous on `closedBall 0 1` when
`1 / 2 < α < 1`. -/
theorem continuousOn_closedBall_diskPerturbTerm {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1)) (n : ℕ) :
    ContinuousOn (diskPerturbTerm Ω ω h n) (Metric.closedBall 0 1) := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  cases n with
  | zero =>
    rw [diskPerturbTerm_zero]
    exact continuousOn_closedBall_diskPoissonOp (hH.continuousOn hα0)
  | succ n =>
    obtain ⟨p, hp2, hp_lt⟩ := exists_exponent_between_two_and_inv_one_sub hα_half hα1
    have hφ := memLp_conformalPhase_mul ω
      (memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n)
    rw [diskPerturbTerm_succ]
    exact continuousOn_closedBall_diskGreenDerivOp_of_memLp (two_lt_ofReal hp2)
      ENNReal.ofReal_ne_top hφ

/-- Each perturbation term `diskPerturbTerm Ω ω h n` belongs to `L^p(𝔻)`. -/
theorem memLp_diskPerturbTerm {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹) (n : ℕ) :
    MemLp (diskPerturbTerm Ω ω h n) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) := by
  cases n with
  | zero =>
    rw [diskPerturbTerm_zero]
    exact memLp_diskPoissonOp_of_continuousOn (hH.continuousOn hα0) (ENNReal.ofReal p)
  | succ n =>
    have hφ := memLp_conformalPhase_mul ω
      (memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n)
    rw [diskPerturbTerm_succ]
    exact memLp_diskGreenDerivOp_of_memLp (two_lt_ofReal hp2) ENNReal.ofReal_ne_top hφ

/-- For every `n : ℕ`, the conjugate Wirtinger derivative `∂̄(diskPerturbTerm Ω ω h n)` belongs to
`L^p(𝔻)` when `2 < p < (1 - α)⁻¹`. -/
theorem memLp_conjWirtingerDeriv_diskPerturbTerm {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹) (n : ℕ) :
    MemLp (fun z ↦ TauCeti.conjWirtingerDeriv (diskPerturbTerm Ω ω h n) z 1) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  cases n with
  | zero =>
    rw [diskPerturbTerm_zero]
    exact memLp_conjWirtingerDeriv_diskPoissonOp_of_holderOn hα0 hα1 hH (by linarith) hp_lt
  | succ n =>
    obtain ⟨hq2, hφ, hconj⟩ := succ_memLp_conformalPhase_and_conj hα0 hα1 hH hp2 hp_lt n
    rw [diskPerturbTerm_succ]
    exact (hφ.neg.add hconj).ae_eq
      (ae_conjWirtingerDeriv_diskGreenDerivOp_of_memLp hq2 ENNReal.ofReal_ne_top hφ).symm

/-- For every `n : ℕ`, the real Fréchet derivative `fderiv ℝ (diskPerturbTerm Ω ω h n)` belongs to
`L^p(𝔻)` when `2 < p < (1 - α)⁻¹`. -/
theorem memLp_fderiv_diskPerturbTerm {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹) (n : ℕ) :
    MemLp (fderiv ℝ (diskPerturbTerm Ω ω h n)) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  cases n with
  | zero =>
    rw [diskPerturbTerm_zero]
    exact memLp_fderiv_diskPoissonOp_of_holderOn hα0 hα1 hH (by linarith) hp_lt
  | succ n =>
    obtain ⟨hq2, hφ, hconj⟩ := succ_memLp_conformalPhase_and_conj hα0 hα1 hH hp2 hp_lt n
    rw [diskPerturbTerm_succ]
    exact memLp_fderiv_diskGreenDerivOp_of_memLp hq2 ENNReal.ofReal_ne_top hφ hconj

/-- For every `n : ℕ`, `diskPerturbTerm Ω ω h n` has weak Fréchet derivative equal to its
almost-everywhere classical derivative `fderiv ℝ (diskPerturbTerm Ω ω h n)` on `unitDisk` when
`1 / 2 < α < 1`. -/
theorem hasWeakFDerivOn_diskPerturbTerm_of_holderOn {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1)) (n : ℕ) :
    TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskPerturbTerm Ω ω h n)
      (fderiv ℝ (diskPerturbTerm Ω ω h n)) := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα_half
  obtain ⟨p, hp2, hp_lt⟩ := exists_exponent_between_two_and_inv_one_sub hα_half hα1
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  cases n with
  | zero =>
    rw [diskPerturbTerm_zero]
    exact (exists_w1p_re_im_diskPoissonOp_of_holderOn hα0 hα1 hH hp_lt).2.2
  | succ n =>
    have hq2 := two_lt_ofReal hp2
    have hφ := memLp_conformalPhase_mul ω
      (memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n)
    rw [diskPerturbTerm_succ]
    exact (hasWeakFDerivOn_diskGreenDerivOp_of_memLp hq2 ENNReal.ofReal_ne_top hφ).congr_ae_deriv
      ((ae_hasFDerivAt_diskGreenDerivOp_of_memLp hq2 ENNReal.ofReal_ne_top hφ).mono
        fun _ hz ↦ hz.fderiv.symm)

/-- Both the real and imaginary parts of `diskPerturbTerm Ω ω h n` belong to the Sobolev space
`W^{1,p}(𝔻)` for `2 < p < (1 - α)⁻¹`. -/
theorem exists_w1p_re_im_diskPerturbTerm {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹) (n : ℕ) :
    (∃ u : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p),
      TauCeti.W1p.value u =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ (diskPerturbTerm Ω ω h n z).re) ∧
      TauCeti.W1p.gradient u =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        ∇ (fun z ↦ (diskPerturbTerm Ω ω h n z).re)) ∧
    (∃ v : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p),
      TauCeti.W1p.value v =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ (diskPerturbTerm Ω ω h n z).im) ∧
      TauCeti.W1p.gradient v =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        ∇ (fun z ↦ (diskPerturbTerm Ω ω h n z).im)) := by
  cases n with
  | zero =>
    rw [diskPerturbTerm_zero]
    have h0 := exists_w1p_re_im_diskPoissonOp_of_holderOn hα0 hα1 hH hp_lt
    exact ⟨h0.1, h0.2.1⟩
  | succ n =>
    obtain ⟨hq2, hφ, hconj⟩ := succ_memLp_conformalPhase_and_conj hα0 hα1 hH hp2 hp_lt n
    rw [diskPerturbTerm_succ]
    exact exists_w1p_re_im_diskGreenDerivOp_of_memLp hq2 ENNReal.ofReal_ne_top hφ hconj

/-! ### Part 2: Geometric `L^p(𝔻)` and uniform estimates
(`\eqref{der-Fn-est}` and `\eqref{Fn-est}`) -/

private lemma eLpNorm_wirtingerDeriv_diskPerturbTerm_succ_step {Ω : Set ℂ} {ω h : ℂ → ℂ}
    {α C_H : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) (n : ℕ) :
    (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1)
      (ENNReal.ofReal p) μDisk).toReal ≤
      ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ *
        (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1)
          (ENNReal.ofReal p) μDisk).toReal := by
  have hq2 := two_lt_ofReal hp2
  have hdF := memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n
  have hφ := memLp_conformalPhase_mul ω hdF
  have hae : (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1) =ᵐ[μDisk]
      (diskBeurlingZOp (ENNReal.ofReal p) hp1 hqtop (hφ.toLp _) : ℂ → ℂ) := by
    rw [diskPerturbTerm_succ]
    exact ae_wirtingerDeriv_diskGreenDerivOp_of_memLp hq2 hqtop hφ
  calc
    (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1)
        (ENNReal.ofReal p) μDisk).toReal
      = ‖diskBeurlingZOp (ENNReal.ofReal p) hp1 hqtop (hφ.toLp _)‖ := by
          rw [eLpNorm_congr_ae hae, ← Lp.norm_def]
    _ ≤ ‖diskBeurlingZOp (ENNReal.ofReal p) hp1 hqtop‖ * ‖hφ.toLp _‖ :=
          (diskBeurlingZOp (ENNReal.ofReal p) hp1 hqtop).le_opNorm _
    _ ≤ ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ *
          (eLpNorm (fun ζ ↦ conformalPhase ω ζ *
            TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) ζ 1)
            (ENNReal.ofReal p) μDisk).toReal := by
          rw [Lp.norm_toLp]
          exact mul_le_mul_of_nonneg_right (norm_diskBeurlingZOp_le _ hp1 hqtop)
            ENNReal.toReal_nonneg
    _ ≤ ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ *
          (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1)
            (ENNReal.ofReal p) μDisk).toReal :=
          mul_le_mul_of_nonneg_left (eLpNorm_toReal_conformalPhase_mul_le ω hdF) (norm_nonneg _)

/-- Geometric `L^p(𝔻)` bound for `∂ F_n` (`\eqref{der-Fn-est}`, first inequality):
`‖∂ F_n‖_{L^p(𝔻)} ≤ ‖K‖_p ^ n * ‖∂ F_0‖_{L^p(𝔻)}`. -/
theorem eLpNorm_wirtingerDeriv_diskPerturbTerm_le {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) (n : ℕ) :
    (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk)).toReal ≤
      ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
        (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1) (ENNReal.ofReal p)
          ((volume : Measure ℂ).restrict unitDisk)).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1)
          (ENNReal.ofReal p) μDisk).toReal
        ≤ ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ *
            (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1)
              (ENNReal.ofReal p) μDisk).toReal :=
            eLpNorm_wirtingerDeriv_diskPerturbTerm_succ_step hα0 hα1 hH hp2 hp_lt hp1 hqtop n
      _ ≤ ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ *
            (‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
              (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
                (ENNReal.ofReal p) μDisk).toReal) :=
            mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ (n + 1) *
            (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
              (ENNReal.ofReal p) μDisk).toReal := by rw [pow_succ', mul_assoc]

/-- Geometric `L^p(𝔻)` bound for `∂̄ F_{n+1}` (`\eqref{der-Fn-est}`, second inequality):
`‖∂̄ F_{n+1}‖_{L^p(𝔻)} ≤ (1 + ‖K‖_p) * ‖K‖_p ^ n * ‖∂ F_0‖_{L^p(𝔻)}`. -/
theorem eLpNorm_conjWirtingerDeriv_diskPerturbTerm_succ_le {Ω : Set ℂ} {ω h : ℂ → ℂ}
    {α C_H : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) (n : ℕ) :
    (eLpNorm (fun z ↦ TauCeti.conjWirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1)
      (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk)).toReal ≤
      (1 + ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖) *
        ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
          (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
            (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk)).toReal := by
  have hq2 := two_lt_ofReal hp2
  have hdF := memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n
  have hφ := memLp_conformalPhase_mul ω hdF
  have hconj := memLp_diskBeurlingConjOp hq2.le hqtop hφ
  let u₁ : Lp ℂ (ENNReal.ofReal p) μDisk := hφ.neg.toLp _
  let u₂ : Lp ℂ (ENNReal.ofReal p) μDisk := hconj.toLp (diskBeurlingConjOp _)
  have hae : (fun z ↦ TauCeti.conjWirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1) =ᵐ[μDisk]
      (↑(u₁ + u₂) : ℂ → ℂ) := by
    have h1 := ae_conjWirtingerDeriv_diskGreenDerivOp_of_memLp hq2 hqtop hφ
    rw [← diskPerturbTerm_succ] at h1
    filter_upwards [h1, Lp.coeFn_add u₁ u₂, hφ.neg.coeFn_toLp, hconj.coeFn_toLp] with
      z hz hadd hu₁ hu₂
    rw [hz, hadd, Pi.add_apply, hu₁, hu₂, Pi.neg_apply]
  have hnorm_u₁ : ‖u₁‖ ≤ (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1)
      (ENNReal.ofReal p) μDisk).toReal := by
    rw [Lp.norm_toLp, eLpNorm_neg]
    exact eLpNorm_toReal_conformalPhase_mul_le ω hdF
  have hnorm_u₂ : ‖u₂‖ ≤ ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ *
      (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1)
        (ENNReal.ofReal p) μDisk).toReal := by
    rw [Lp.norm_toLp]
    exact (eLpNorm_toReal_diskBeurlingConjOp_le hq2.le hqtop hφ).trans
      (mul_le_mul_of_nonneg_left (eLpNorm_toReal_conformalPhase_mul_le ω hdF) (norm_nonneg _))
  calc
    (eLpNorm (fun z ↦ TauCeti.conjWirtingerDeriv (diskPerturbTerm Ω ω h (n + 1)) z 1)
        (ENNReal.ofReal p) μDisk).toReal
      = ‖u₁ + u₂‖ := by rw [eLpNorm_congr_ae hae, ← Lp.norm_def]
    _ ≤ ‖u₁‖ + ‖u₂‖ := norm_add_le u₁ u₂
    _ ≤ (1 + ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖) *
          (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1)
            (ENNReal.ofReal p) μDisk).toReal := by linarith
    _ ≤ (1 + ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖) *
          (‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
            (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
              (ENNReal.ofReal p) μDisk).toReal) :=
          mul_le_mul_of_nonneg_left
            (eLpNorm_wirtingerDeriv_diskPerturbTerm_le hα0 hα1 hH hp2 hp_lt hp1 hqtop n)
            (by positivity)
    _ = (1 + ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖) *
          ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
            (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
              (ENNReal.ofReal p) μDisk).toReal := by rw [mul_assoc]

/-- Geometric `L^p(𝔻)` bound for `F_{n+1}` (`\eqref{Fn-est}`):
`‖F_{n+1}‖_{L^p(𝔻)} ≤ ‖diskGreenDerivLpOp p‖ * ‖K‖_p ^ n * ‖∂ F_0‖_{L^p(𝔻)}`. -/
theorem eLpNorm_diskPerturbTerm_succ_le {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) (n : ℕ) :
    (eLpNorm (diskPerturbTerm Ω ω h (n + 1)) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk)).toReal ≤
      ‖diskGreenDerivLpOp (ENNReal.ofReal p)‖ *
        ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
          (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
            (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk)).toReal := by
  have hdF := memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n
  have hφ := memLp_conformalPhase_mul ω hdF
  rw [diskPerturbTerm_succ]
  calc
    (eLpNorm (diskGreenDerivOp _) (ENNReal.ofReal p) μDisk).toReal
      ≤ ‖diskGreenDerivLpOp (ENNReal.ofReal p)‖ *
          (eLpNorm (fun ζ ↦ conformalPhase ω ζ *
            TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) ζ 1)
            (ENNReal.ofReal p) μDisk).toReal := eLpNorm_toReal_diskGreenDerivOp_le hφ
    _ ≤ ‖diskGreenDerivLpOp (ENNReal.ofReal p)‖ *
          (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1)
            (ENNReal.ofReal p) μDisk).toReal :=
          mul_le_mul_of_nonneg_left (eLpNorm_toReal_conformalPhase_mul_le ω hdF) (norm_nonneg _)
    _ ≤ ‖diskGreenDerivLpOp (ENNReal.ofReal p)‖ *
          (‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
            (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
              (ENNReal.ofReal p) μDisk).toReal) :=
          mul_le_mul_of_nonneg_left
            (eLpNorm_wirtingerDeriv_diskPerturbTerm_le hα0 hα1 hH hp2 hp_lt hp1 hqtop n)
            (norm_nonneg _)
    _ = ‖diskGreenDerivLpOp (ENNReal.ofReal p)‖ *
          ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
            (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
              (ENNReal.ofReal p) μDisk).toReal := by rw [mul_assoc]

/-- Uniform pointwise geometric bound on `closedBall 0 1` for `diskPerturbTerm Ω ω h (n + 1)`. -/
theorem exists_norm_diskPerturbTerm_succ_le_closedBall {Ω : Set ℂ} {ω h : ℂ → ℂ} {α C_H : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith C_H α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹)
    (hp1 : 1 < ENNReal.ofReal p) (hqtop : ENNReal.ofReal p ≠ ⊤) :
    ∃ C > 0, ∀ (n : ℕ), ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖diskPerturbTerm Ω ω h (n + 1) z‖ ≤
        C * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
          (eLpNorm (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) z 1)
            (ENNReal.ofReal p) ((volume : Measure ℂ).restrict unitDisk)).toReal := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_diskGreenDerivOp_le_closedBall (two_lt_ofReal hp2) hqtop
  refine ⟨C, hC_pos, fun n z hz ↦ ?_⟩
  have hdF := memLp_wirtingerDeriv_diskPerturbTerm hα0 hα1 hH hp2 hp_lt n
  have hφ := memLp_conformalPhase_mul ω hdF
  rw [diskPerturbTerm_succ]
  calc
    ‖diskGreenDerivOp _ z‖
      ≤ C * (eLpNorm (fun ζ ↦ conformalPhase ω ζ *
          TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) ζ 1)
          (ENNReal.ofReal p) μDisk).toReal := hC _ hφ z hz
    _ ≤ C * (eLpNorm (fun w ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) w 1)
          (ENNReal.ofReal p) μDisk).toReal :=
          mul_le_mul_of_nonneg_left (eLpNorm_toReal_conformalPhase_mul_le ω hdF) hC_pos.le
    _ ≤ C * (‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
          (eLpNorm (fun w ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) w 1)
            (ENNReal.ofReal p) μDisk).toReal) :=
          mul_le_mul_of_nonneg_left
            (eLpNorm_wirtingerDeriv_diskPerturbTerm_le hα0 hα1 hH hp2 hp_lt hp1 hqtop n) hC_pos.le
    _ = C * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hqtop‖ ^ n *
          (eLpNorm (fun w ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h 0) w 1)
            (ENNReal.ofReal p) μDisk).toReal := by rw [mul_assoc]

end Papers.arxiv_2105_13063
end
end
