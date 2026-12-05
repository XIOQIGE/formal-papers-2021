module

public import PaperLib.Analysis.Variational.TikhonovViscosity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Foundations for Inertial Dynamics with Vanishing Tikhonov Regularization

This module provides shared real Hilbert-space foundations for the analysis of the non-autonomous
damped inertial gradient system with vanishing Tikhonov regularization (TRIGS) from Hedy Attouch
and Szilárd Csaba László, *Convex optimization via inertial algorithms with vanishing Tikhonov
regularization: fast convergence to the minimum norm solution* (`arXiv:2104.11987v1`, CC0 1.0). All
results work on an arbitrary complete real inner product space `H` without finite-dimensionality
assumptions.

## Main declarations

* Minimizer set and minimum-norm solution:
  `Papers.«arxiv-2104.11987».argminSet`, `Papers.«arxiv-2104.11987».argminSet_def`,
  `Papers.«arxiv-2104.11987».mem_argminSet_iff`,
  `Papers.«arxiv-2104.11987».isClosed_argminSet`,
  `Papers.«arxiv-2104.11987».convex_argminSet`,
  `Papers.«arxiv-2104.11987».existsUnique_minNormMinimizer`,
  `Papers.«arxiv-2104.11987».minNormMinimizer`,
  `Papers.«arxiv-2104.11987».minNormMinimizer_def`,
  `Papers.«arxiv-2104.11987».minNormMinimizer_mem`,
  `Papers.«arxiv-2104.11987».norm_minNormMinimizer_le`,
  `Papers.«arxiv-2104.11987».eq_minNormMinimizer_of_mem_of_norm_le`.
* Weak-to-strong convergence to the minimum-norm minimizer:
  `Papers.«arxiv-2104.11987».tendsto_minNormMinimizer_of_tendsto_val_of_norm_le_seq`,
  `Papers.«arxiv-2104.11987».tendsto_minNormMinimizer_of_tendsto_val_of_norm_le`.
* Tikhonov regularization and approximation curve:
  `Papers.«arxiv-2104.11987».tikhonovObj`, `Papers.«arxiv-2104.11987».tikhonovObj_def`,
  `Papers.«arxiv-2104.11987».tikhonovObj_apply`,
  `Papers.«arxiv-2104.11987».hasGradientAt_tikhonovObj`,
  `Papers.«arxiv-2104.11987».strongConvexOn_tikhonovObj`,
  `Papers.«arxiv-2104.11987».tikhonovObj_sub_ge_grad`,
  `Papers.«arxiv-2104.11987».existsUnique_isMinOn_tikhonovObj`,
  `Papers.«arxiv-2104.11987».tikhonovMinimizer`,
  `Papers.«arxiv-2104.11987».tikhonovMinimizer_def`,
  `Papers.«arxiv-2104.11987».isMinOn_tikhonovMinimizer`,
  `Papers.«arxiv-2104.11987».eq_tikhonovMinimizer_of_isMinOn`,
  `Papers.«arxiv-2104.11987».norm_tikhonovMinimizer_le`,
  `Papers.«arxiv-2104.11987».tendsto_tikhonovMinimizer_nhdsWithin_zero`,
  `Papers.«arxiv-2104.11987».tendsto_tikhonovMinimizer_comp`,
  `Papers.«arxiv-2104.11987».tikhonovObj_sub_ge_excess`.
* Classical ODE predicates and exponential convergence for strongly convex heavy-ball dynamics:
  `Papers.«arxiv-2104.11987».IsHeavyBallSol`,
  `Papers.«arxiv-2104.11987».isHeavyBallSol_def`,
  `Papers.«arxiv-2104.11987».isHeavyBallSol_iff`,
  `Papers.«arxiv-2104.11987».IsHeavyBallSol.continuousOn`,
  `Papers.«arxiv-2104.11987».isHeavyBallSol_exp_neg_sqrt`,
  `Papers.«arxiv-2104.11987».IsTrigsSol`, `Papers.«arxiv-2104.11987».isTrigsSol_def`,
  `Papers.«arxiv-2104.11987».isTrigsSol_iff`,
  `Papers.«arxiv-2104.11987».IsTrigsSol.continuousOn`,
  `Papers.«arxiv-2104.11987».existsUnique_isMinOn_of_strongConvexOn_hilbert`,
  `Papers.«arxiv-2104.11987».strong_conv_heavyBall_exp_rate`,
  `Papers.«arxiv-2104.11987».strong_conv_heavyBall_exp_rate_exists`,
  `Papers.«arxiv-2104.11987».strong_conv_heavyBall_exp_rate_ciInf`.
* Reusable real-analysis helpers:
  `Papers.«arxiv-2104.11987».tendsto_div_integral_mul_zero`,
  `Papers.«arxiv-2104.11987».le_of_hasDerivWithinAt_add_mul_le_of_factor`,
  `Papers.«arxiv-2104.11987».le_of_hasDerivWithinAt_add_mul_le`,
  `Papers.«arxiv-2104.11987».liminf_norm_sub_eq_zero_of_exists_subseq`,
  `Papers.«arxiv-2104.11987».exists_seq_norm_eq_of_oscillating`.

## Source correspondence

* `main.tex` (`arXiv:2104.11987v1`):
  - Standing hypotheses `(H₁)`, `(H₂)`, minimum-norm minimizer `x* = proj_S(0)`:
    `Papers.«arxiv-2104.11987».argminSet`,
    `Papers.«arxiv-2104.11987».isClosed_argminSet`,
    `Papers.«arxiv-2104.11987».convex_argminSet`,
    `Papers.«arxiv-2104.11987».existsUnique_minNormMinimizer`,
    `Papers.«arxiv-2104.11987».minNormMinimizer`.
  - `\label{strong-conv-thm}`, `\label{dyn-sc-a}`:
    `Papers.«arxiv-2104.11987».IsHeavyBallSol`,
    `Papers.«arxiv-2104.11987».isHeavyBallSol_exp_neg_sqrt`,
    `Papers.«arxiv-2104.11987».strong_conv_heavyBall_exp_rate`,
    `Papers.«arxiv-2104.11987».strong_conv_heavyBall_exp_rate_exists`,
    `Papers.«arxiv-2104.11987».strong_conv_heavyBall_exp_rate_ciInf`.
  - `\label{TRIGS}`: `Papers.«arxiv-2104.11987».IsTrigsSol`.
  - `\label{forenergy4-a}`, `\label{Tikh-properties}`, `\label{forf}`, `\label{forfgeneral}`:
    `Papers.«arxiv-2104.11987».tikhonovObj`,
    `Papers.«arxiv-2104.11987».tikhonovObj_sub_ge_grad`,
    `Papers.«arxiv-2104.11987».tikhonovMinimizer`,
    `Papers.«arxiv-2104.11987».norm_tikhonovMinimizer_le`,
    `Papers.«arxiv-2104.11987».tendsto_tikhonovMinimizer_nhdsWithin_zero`,
    `Papers.«arxiv-2104.11987».tikhonovObj_sub_ge_excess`.
  - Asymptotic integral lemma (Attouch–Chbani–Riahi Lemma A.3), Gronwall integrating factor,
    and continuous-time Cases II–III helpers:
    `Papers.«arxiv-2104.11987».tendsto_div_integral_mul_zero`,
    `Papers.«arxiv-2104.11987».le_of_hasDerivWithinAt_add_mul_le`,
    `Papers.«arxiv-2104.11987».tendsto_minNormMinimizer_of_tendsto_val_of_norm_le`,
    `Papers.«arxiv-2104.11987».liminf_norm_sub_eq_zero_of_exists_subseq`,
    `Papers.«arxiv-2104.11987».exists_seq_norm_eq_of_oscillating`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11987

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Section 1: Minimizer set and minimum-norm solution -/

section ArgminBasic

variable {H : Type*}

/-- The global minimizer set `argmin f = {x : H | IsMinOn f Set.univ x}` of a real-valued
function `f : H → ℝ`. -/
@[expose] def argminSet (f : H → ℝ) : Set H :=
  {x : H | IsMinOn f Set.univ x}

/-- Definitional characterization of `argminSet f`. -/
theorem argminSet_def (f : H → ℝ) : argminSet f = {x : H | IsMinOn f Set.univ x} :=
  rfl

/-- Membership characterization of `argminSet f`. -/
@[simp, grind =]
theorem mem_argminSet_iff {f : H → ℝ} {x : H} : x ∈ argminSet f ↔ IsMinOn f Set.univ x :=
  Iff.rfl

end ArgminBasic

section ArgminTopology

variable {H : Type*} [TopologicalSpace H]

/-- The global minimizer set of a continuous function `f : H → ℝ` is closed. -/
theorem isClosed_argminSet {f : H → ℝ} (hf : Continuous f) : IsClosed (argminSet f) := by
  have heq : argminSet f = ⋂ y : H, {x : H | f x ≤ f y} := by
    ext x
    simp [isMinOn_univ_iff]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_le hf continuous_const

end ArgminTopology

section ArgminConvex

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- The global minimizer set of a convex function `f : H → ℝ` is convex. -/
theorem convex_argminSet {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) : Convex ℝ (argminSet f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_argminSet_iff, isMinOn_univ_iff] at hx hy ⊢
  intro z
  have hconv := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have hxz : a * f x ≤ a * f z := mul_le_mul_of_nonneg_left (hx z) ha
  have hyz : b * f y ≤ b * f z := mul_le_mul_of_nonneg_left (hy z) hb
  simp only [smul_eq_mul] at hconv
  calc
    f (a • x + b • y) ≤ a * f x + b * f y := hconv
    _ ≤ a * f z + b * f z := add_le_add hxz hyz
    _ = f z := by linear_combination f z * hab

end ArgminConvex

section MinNormMinimizerDef

variable {H : Type*} [NormedAddCommGroup H]

/-- The canonical minimum-norm global minimizer of `f : H → ℝ` (defaulting to `0` when no
minimum-norm minimizer exists). -/
noncomputable abbrev minNormMinimizer (f : H → ℝ) : H :=
  VariationalAnalysis.minNormMinimizer f

/-- Definitional characterization of `minNormMinimizer f`. -/
theorem minNormMinimizer_def (f : H → ℝ) :
    minNormMinimizer f =
      @dite H (∃ xStar : H, xStar ∈ argminSet f ∧ ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

end MinNormMinimizerDef

section MinNormMinimizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every convex continuous function `f : H → ℝ` on a complete real Hilbert space with nonempty
minimizer set admits a unique minimizer of minimum norm. -/
theorem existsUnique_minNormMinimizer {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hne : (argminSet f).Nonempty) :
    ∃! xStar : H, xStar ∈ argminSet f ∧ ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖ :=
  VariationalAnalysis.existsUnique_minNorm_isMinOn hf_conv hf_cont hne

/-- For a convex continuous function `f : H → ℝ` with nonempty minimizer set, `minNormMinimizer f`
belongs to `argminSet f`. -/
theorem minNormMinimizer_mem {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hne : (argminSet f).Nonempty) :
    minNormMinimizer f ∈ argminSet f :=
  VariationalAnalysis.minNormMinimizer_isMinOn hf_conv hf_cont hne

/-- For a convex continuous function `f : H → ℝ`, `minNormMinimizer f` has norm at most that of
every global minimizer `y ∈ argminSet f`. -/
theorem norm_minNormMinimizer_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {y : H} (hy : y ∈ argminSet f) :
    ‖minNormMinimizer f‖ ≤ ‖y‖ :=
  VariationalAnalysis.norm_minNormMinimizer_le hf_conv hf_cont ⟨y, hy⟩ hy

/-- Any minimizer `x ∈ argminSet f` of minimum norm coincides with `minNormMinimizer f`. -/
theorem eq_minNormMinimizer_of_mem_of_norm_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {x : H} (hx : x ∈ argminSet f)
    (hnorm : ∀ y ∈ argminSet f, ‖x‖ ≤ ‖y‖) : x = minNormMinimizer f :=
  VariationalAnalysis.eq_minNormMinimizer_of_isMinOn hf_conv hf_cont hx hnorm

end MinNormMinimizer

/-! ### Section 2: Weak-to-strong convergence to the minimum-norm minimizer -/

section WeakLSC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma le_of_convexOn_continuous_of_tendsto_weak {φ : H → ℝ} {u : ℕ → H} {z : H} {a : ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hev : ∀ᶠ n in atTop, φ (u n) ≤ a) : φ z ≤ a := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hshift : Tendsto (fun k ↦ toWeakSpace ℝ H (u (k + N))) atTop (𝓝 (toWeakSpace ℝ H z)) :=
    hweak.comp (tendsto_add_atTop_nat N)
  have hconv : Convex ℝ {x : H | φ x ≤ a} := by
    simpa only [mem_univ, true_and] using hφ_conv.convex_le a
  have hclosed : IsClosed {x : H | φ x ≤ a} := isClosed_le hφ_cont continuous_const
  exact hconv.mem_of_tendsto_weak hclosed (fun k ↦ hN (k + N) (Nat.le_add_left N k)) hshift

end WeakLSC

section WeakToStrong

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hilbert_surjective_inclusionInDoubleDual :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := fun Φ ↦ by
  let D := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H := Φ.comp D.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨D.symm ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨y, rfl⟩ := D.surjective f
  exact InnerProductSpace.toDual_apply_apply.trans
    ((real_inner_comm (D.symm ψ) y).trans InnerProductSpace.toDual_symm_apply)

private lemma existsUnique_isMinOn_of_strictConvexOn_quad_coercive {φ : H → ℝ} {α β : ℝ}
    (hφ_strict : StrictConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (hα : 0 < α) (hgrowth : ∀ x : H, α * ‖x‖ ^ 2 - β ≤ φ x) :
    ∃! x₀ : H, IsMinOn φ Set.univ x₀ := by
  set m : ℝ := sInf (range φ)
  have hne : (range φ).Nonempty := ⟨φ 0, 0, rfl⟩
  have hbdd_below : BddBelow (range φ) := by
    refine ⟨-β, forall_mem_range.mpr fun x ↦ ?_⟩
    have hnonneg : 0 ≤ α * ‖x‖ ^ 2 := by positivity
    linarith [hgrowth x]
  have hex (n : ℕ) : ∃ u : H, φ u < m + 1 / ((n : ℝ) + 1) := by
    have hlt : m < m + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m (by positivity)
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨u, hu⟩
  choose u hu using hex
  have hu_bdd : IsBounded (range u) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (max 0 ((m + 1 + β) / α)), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq : ‖u n‖ ^ 2 ≤ (m + 1 + β) / α := by
      rw [le_div_iff₀ hα]
      linarith [hgrowth (u n), hu n, hinv_le]
    have hsq' : ‖u n‖ ^ 2 ≤ max 0 ((m + 1 + β) / α) := hsq.trans (le_max_right _ _)
    simpa only [Real.sqrt_sq (norm_nonneg (u n))] using Real.sqrt_le_sqrt hsq'
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      hilbert_surjective_inclusionInDoubleDual hu_bdd
  obtain ⟨x₀, σ, hσ, hx₀_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    hcomp fun n ↦ mem_range_self n
  have hx₀_le_m : φ x₀ ≤ m := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlim_inv : Tendsto (fun k ↦ 1 / ((σ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
    have hev : ∀ᶠ k in atTop, φ (u (σ k)) ≤ m + ε := by
      filter_upwards [hlim_inv.eventually (Iio_mem_nhds hε)] with k hk
      linarith [hu (σ k), mem_Iio.mp hk]
    exact le_of_convexOn_continuous_of_tendsto_weak hφ_strict.convexOn hφ_cont hx₀_weak hev
  have hx₀_min : IsMinOn φ Set.univ x₀ := isMinOn_univ_iff.mpr fun y ↦
    hx₀_le_m.trans (csInf_le hbdd_below (mem_range_self y))
  exact ⟨x₀, hx₀_min, fun y hy ↦ hφ_strict.eq_of_isMinOn hy hx₀_min (mem_univ y) (mem_univ x₀)⟩

/-- **Hilbert-space weak-to-strong convergence criterion (sequential form).** Let `f : H → ℝ` be
convex and continuous on a complete real Hilbert space `H`, and let `xStar` be its minimum-norm
minimizer. If a sequence `u : ℕ → H` satisfies `f (u n) → f xStar` and eventually
`‖u n‖ ≤ ‖xStar‖`, then `u n → xStar` strongly in norm. -/
theorem tendsto_minNormMinimizer_of_tendsto_val_of_norm_le_seq {f : H → ℝ} {xStar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hxStar : xStar ∈ argminSet f) (hmin_norm : ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖)
    {u : ℕ → H} (hf_lim : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xStar)))
    (hnorm_le : ∀ᶠ n in atTop, ‖u n‖ ≤ ‖xStar‖) :
    Tendsto u atTop (𝓝 xStar) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnorm_le
  have hu_bdd : IsBounded (range u) := by
    have htail : IsBounded (u '' {n : ℕ | N ≤ n}) :=
      isBounded_iff_forall_norm_le.mpr ⟨‖xStar‖, fun _ ⟨n, hn, h⟩ ↦ h ▸ hN n hn⟩
    have hhead : IsBounded (u '' {n : ℕ | n < N}) := ((finite_lt_nat N).image u).isBounded
    refine (hhead.union htail).subset fun _ ⟨n, hn⟩ ↦ ?_
    rw [← hn]
    exact (lt_or_ge n N).imp (fun h ↦ ⟨n, h, rfl⟩) (fun h ↦ ⟨n, h, rfl⟩)
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      hilbert_surjective_inclusionInDoubleDual hu_bdd
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨z, τ, hτ, hz_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (u := fun k ↦ u (ν k)) hcomp fun k ↦ mem_range_self (ν k)
    have hντ : Tendsto (fun j ↦ ν (τ j)) atTop atTop := hν.comp hτ.tendsto_atTop
    have hf_sub : Tendsto (fun j ↦ f (u (ν (τ j)))) atTop (𝓝 (f xStar)) := hf_lim.comp hντ
    have hfz_le : f z ≤ f xStar := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev : ∀ᶠ j in atTop, f (u (ν (τ j))) ≤ f xStar + ε :=
        (hf_sub.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))).mono fun _ hj ↦
          (mem_Iio.mp hj).le
      exact le_of_convexOn_continuous_of_tendsto_weak hf_conv hf_cont hz_weak hev
    have hz_mem : z ∈ argminSet f := by
      rw [mem_argminSet_iff, isMinOn_univ_iff]
      intro y
      exact hfz_le.trans (hxStar (mem_univ y))
    have hz_norm_le : ‖z‖ ≤ ‖xStar‖ :=
      le_of_convexOn_continuous_of_tendsto_weak convexOn_univ_norm continuous_norm hz_weak
        (hντ.eventually hnorm_le)
    have hz_eq : z = xStar := by
      have h1 := eq_minNormMinimizer_of_mem_of_norm_le hf_conv hf_cont hz_mem
        fun y hy ↦ hz_norm_le.trans (hmin_norm y hy)
      have h2 := eq_minNormMinimizer_of_mem_of_norm_le hf_conv hf_cont hxStar hmin_norm
      exact h1.trans h2.symm
    exact ⟨τ, hz_eq ▸ hz_weak⟩
  have hinner : Tendsto (fun n ↦ ⟪xStar, u n⟫_ℝ) atTop (𝓝 (‖xStar‖ ^ 2)) := by
    have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak (innerSL ℝ xStar)
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using heval
  have hupper : Tendsto (fun n ↦ 2 * ‖xStar‖ ^ 2 - 2 * ⟪xStar, u n⟫_ℝ) atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := 2 * ‖xStar‖ ^ 2)).sub (hinner.const_mul (2 : ℝ))
    simpa only [sub_self] using hlim
  have hsq_lim : Tendsto (fun n ↦ ‖u n - xStar‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hnorm_le] with n hn
    have hsq : ‖u n‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by
      nlinarith [norm_nonneg (u n), norm_nonneg xStar]
    have hexp : ‖u n - xStar‖ ^ 2 = ‖u n‖ ^ 2 - 2 * ⟪xStar, u n⟫_ℝ + ‖xStar‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    linarith
  have hnorm_lim : Tendsto (fun n ↦ ‖u n - xStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- **Hilbert-space weak-to-strong convergence criterion (continuous-time form).** Let `f : H → ℝ`
be convex and continuous on a complete real Hilbert space `H`, and let `xStar` be its minimum-norm
minimizer. If `x : ℝ → H` satisfies `f (x t) → f xStar` as `t → ∞` and eventually
`‖x t‖ ≤ ‖xStar‖`, then `x t → xStar` strongly as `t → ∞`. -/
theorem tendsto_minNormMinimizer_of_tendsto_val_of_norm_le {f : H → ℝ} {xStar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hxStar : xStar ∈ argminSet f) (hmin_norm : ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖)
    {x : ℝ → H} (hf_lim : Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f xStar)))
    (hnorm_le : ∀ᶠ t in atTop, ‖x t‖ ≤ ‖xStar‖) :
    Tendsto x atTop (𝓝 xStar) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  have hex (n : ℕ) : ∃ t : ℝ, (n : ℝ) ≤ t ∧ δ ≤ dist (x t) xStar := hfreq n
  choose t ht_ge hdist using hex
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop
  have hu_lim : Tendsto (fun n ↦ x (t n)) atTop (𝓝 xStar) :=
    tendsto_minNormMinimizer_of_tendsto_val_of_norm_le_seq hf_conv hf_cont hxStar hmin_norm
      (hf_lim.comp ht_top) (ht_top.eventually hnorm_le)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu_lim) δ hδ_pos
  exact not_lt_of_ge (hdist N) (hN N le_rfl)

end WeakToStrong

/-! ### Section 3: Tikhonov regularization -/

section TikhonovDef

variable {H : Type*} [Norm H]

/-- The Tikhonov-regularized objective `f_ε(x) = f(x) + (ε / 2) * ‖x‖ ^ 2`. -/
noncomputable abbrev tikhonovObj (f : H → ℝ) (ε : ℝ) (x : H) : ℝ :=
  VariationalAnalysis.tikhonovObjective f ε x

/-- Definitional function equality for `tikhonovObj f ε`. -/
theorem tikhonovObj_def (f : H → ℝ) (ε : ℝ) :
    tikhonovObj f ε = fun x ↦ f x + (ε / 2) * ‖x‖ ^ 2 :=
  rfl

/-- Evaluation lemma for `tikhonovObj f ε x`. -/
@[simp, grind =]
theorem tikhonovObj_apply (f : H → ℝ) (ε : ℝ) (x : H) :
    tikhonovObj f ε x = f x + (ε / 2) * ‖x‖ ^ 2 :=
  rfl

end TikhonovDef

section TikhonovMinimizerDef

variable {H : Type*} [NormedAddCommGroup H]

/-- The canonical global minimizer of `tikhonovObj f ε` (defined via the Moreau–Yosida
viscosity point `VariationalAnalysis.viscosityPoint f ε`). -/
noncomputable abbrev tikhonovMinimizer (f : H → ℝ) (ε : ℝ) : H :=
  VariationalAnalysis.viscosityPoint f ε

/-- Definitional characterization of `tikhonovMinimizer f ε`. -/
theorem tikhonovMinimizer_def (f : H → ℝ) (ε : ℝ) :
    tikhonovMinimizer f ε =
      TauCeti.proximalMap (fun x ↦ (f x : EReal)) (ε⁻¹).toNNReal 0 :=
  VariationalAnalysis.viscosityPoint_def f ε

end TikhonovMinimizerDef

section TikhonovInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `f : H → ℝ` is convex on `Set.univ`, then `tikhonovObj f ε` is `ε`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_tikhonovObj {f : H → ℝ} {ε : ℝ} (hf : ConvexOn ℝ Set.univ f) :
    StrongConvexOn Set.univ ε (tikhonovObj f ε) :=
  VariationalAnalysis.strongConvexOn_tikhonovObjective hf ε

end TikhonovInnerProduct

section TikhonovTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `f` has gradient `v` at `x`, then `tikhonovObj f ε` has gradient `v + ε • x` at `x`. -/
theorem hasGradientAt_tikhonovObj {f : H → ℝ} {ε : ℝ} {x v : H} (hf : HasGradientAt f v x) :
    HasGradientAt (tikhonovObj f ε) (v + ε • x) x :=
  VariationalAnalysis.hasGradientAt_tikhonovObjective ε hf

/-- First-order strong-convexity gradient inequality for `tikhonovObj f ε`:
`f_ε(x) + ⟪v + ε • x, y - x⟫ + (ε / 2) ‖y - x‖² ≤ f_ε(y)` whenever `f` is convex on `Set.univ`
and has gradient `v` at `x`. -/
theorem tikhonovObj_sub_ge_grad {f : H → ℝ} {ε : ℝ} {x v : H}
    (hf : ConvexOn ℝ Set.univ f) (hg : HasGradientAt f v x) (y : H) :
    tikhonovObj f ε x + ⟪v + ε • x, y - x⟫_ℝ + (ε / 2) * ‖y - x‖ ^ 2 ≤ tikhonovObj f ε y := by
  have hsc : StrongConvexOn Set.univ ε (tikhonovObj f ε) := strongConvexOn_tikhonovObj hf
  have hfd : HasFDerivWithinAt (tikhonovObj f ε) (InnerProductSpace.toDual ℝ H (v + ε • x))
      Set.univ x :=
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_tikhonovObj hg)).hasFDerivWithinAt
  have hineq := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y) hfd
  simpa only [InnerProductSpace.toDual_apply_apply] using hineq

/-- In any complete real Hilbert space `H`, for convex continuous `f : H → ℝ` and `ε > 0`, the
Tikhonov objective `tikhonovObj f ε` admits a unique global minimizer. -/
theorem existsUnique_isMinOn_tikhonovObj {f : H → ℝ} {ε : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (hε : 0 < ε) :
    ∃! xε : H, IsMinOn (tikhonovObj f ε) Set.univ xε :=
  VariationalAnalysis.existsUnique_isMinOn_tikhonovObjective hf_conv hf_cont hε

/-- For convex continuous `f : H → ℝ` and `ε > 0`, `tikhonovMinimizer f ε` minimizes
`tikhonovObj f ε` globally on `H`. -/
theorem isMinOn_tikhonovMinimizer {f : H → ℝ} {ε : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (hε : 0 < ε) :
    IsMinOn (tikhonovObj f ε) Set.univ (tikhonovMinimizer f ε) :=
  VariationalAnalysis.isMinOn_tikhonovObjective_viscosityPoint hf_conv hf_cont hε

/-- Any global minimizer of `tikhonovObj f ε` (for convex continuous `f` and `ε > 0`) equals
`tikhonovMinimizer f ε`. -/
theorem eq_tikhonovMinimizer_of_isMinOn {f : H → ℝ} {ε : ℝ} {x : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (hε : 0 < ε)
    (hx : IsMinOn (tikhonovObj f ε) Set.univ x) :
    x = tikhonovMinimizer f ε :=
  VariationalAnalysis.eq_viscosityPoint_of_isMinOn hf_conv hf_cont hε hx

/-- Classical norm bound for Tikhonov regularization: for any `xStar ∈ argminSet f` and `ε > 0`,
`‖tikhonovMinimizer f ε‖ ≤ ‖xStar‖`. -/
theorem norm_tikhonovMinimizer_le {f : H → ℝ} {xStar : H} {ε : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hxStar : xStar ∈ argminSet f) (hε : 0 < ε) :
    ‖tikhonovMinimizer f ε‖ ≤ ‖xStar‖ :=
  VariationalAnalysis.norm_viscosityPoint_le_of_isMinOn hf_conv hf_cont hε hxStar

/-- Classical strong convergence of the Tikhonov regularization path: as `ε → 0⁺`,
`tikhonovMinimizer f ε` converges strongly to the minimum-norm minimizer `xStar` of `f`. -/
theorem tendsto_tikhonovMinimizer_nhdsWithin_zero {f : H → ℝ} {xStar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hxStar : xStar ∈ argminSet f) (hmin_norm : ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖) :
    Tendsto (fun ε ↦ tikhonovMinimizer f ε) (𝓝[>] 0) (𝓝 xStar) :=
  VariationalAnalysis.tendsto_viscosityPoint_nhdsGT hf_conv hf_cont hxStar hmin_norm

/-- Composition form of Tikhonov strong convergence: along any filter `l` where `ε` is eventually
positive and converges to `0`, `tikhonovMinimizer f (ε i)` converges strongly to `xStar`. -/
theorem tendsto_tikhonovMinimizer_comp {ι : Type*} {l : Filter ι} {f : H → ℝ} {xStar : H}
    {ε : ι → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hxStar : xStar ∈ argminSet f) (hmin_norm : ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖)
    (hpos : ∀ᶠ i in l, 0 < ε i) (hlim : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i ↦ tikhonovMinimizer f (ε i)) l (𝓝 xStar) :=
  (tendsto_tikhonovMinimizer_nhdsWithin_zero hf_conv hf_cont hxStar hmin_norm).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hlim hpos)

/-- Tikhonov excess inequality: for convex continuous `f : H → ℝ`, `xStar ∈ argminSet f`, `ε > 0`,
and any `x : H`,
`(ε / 2) * (‖x - tikhonovMinimizer f ε‖ ^ 2 + ‖tikhonovMinimizer f ε‖ ^ 2 - ‖xStar‖ ^ 2)`
is bounded above by `tikhonovObj f ε x - tikhonovObj f ε xStar`. -/
theorem tikhonovObj_sub_ge_excess {f : H → ℝ} {xStar : H} {ε : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hxStar : xStar ∈ argminSet f) (hε : 0 < ε) (x : H) :
    (ε / 2) * (‖x - tikhonovMinimizer f ε‖ ^ 2 + ‖tikhonovMinimizer f ε‖ ^ 2 - ‖xStar‖ ^ 2) ≤
      tikhonovObj f ε x - tikhonovObj f ε xStar := by
  have h1 := VariationalAnalysis.viscosityPoint_add_sq_le hf_conv hf_cont hε x
  have hfx : f xStar ≤ f (tikhonovMinimizer f ε) := hxStar (mem_univ _)
  simp only [tikhonovObj_apply] at h1 ⊢
  linarith

end TikhonovTheory

/-! ### Section 4: Classical ODE predicates and strongly convex heavy-ball exponential rate -/

section DynamicsPredicates

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Classical solution predicate on `[t₀, +∞)` for the Polyak heavy-ball ODE
`x''(t) + 2 √μ x'(t) + g(x(t)) = 0`. -/
@[expose] def IsHeavyBallSol (g : H → H) (μ t₀ : ℝ) (x : ℝ → H) : Prop :=
  ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
    ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(2 * Real.sqrt μ) • v t - g (x t)) (Ici t₀) t

/-- Definitional characterization of `IsHeavyBallSol`. -/
theorem isHeavyBallSol_def (g : H → H) (μ t₀ : ℝ) (x : ℝ → H) :
    IsHeavyBallSol g μ t₀ x ↔
      ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
          HasDerivWithinAt v (-(2 * Real.sqrt μ) • v t - g (x t)) (Ici t₀) t :=
  Iff.rfl

/-- Simp characterization of `IsHeavyBallSol`. -/
@[simp, grind =]
theorem isHeavyBallSol_iff {g : H → H} {μ t₀ : ℝ} {x : ℝ → H} :
    IsHeavyBallSol g μ t₀ x ↔
      ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
          HasDerivWithinAt v (-(2 * Real.sqrt μ) • v t - g (x t)) (Ici t₀) t :=
  Iff.rfl

/-- Every heavy-ball solution trajectory is continuous on `[t₀, +∞)`. -/
theorem IsHeavyBallSol.continuousOn {g : H → H} {μ t₀ : ℝ} {x : ℝ → H}
    (hsol : IsHeavyBallSol g μ t₀ x) : ContinuousOn x (Ici t₀) := by
  obtain ⟨_, -, hderiv⟩ := hsol
  exact fun t ht ↦ (hderiv t ht).1.continuousWithinAt

/-- Classical solution predicate on `[t₀, +∞)` for the Tikhonov-regularized inertial gradient
system (TRIGS): `x''(t) + δ √(ε(t)) x'(t) + g(x(t)) + ε(t) x(t) = 0`. -/
@[expose] def IsTrigsSol (g : H → H) (δ : ℝ) (ε : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → H) : Prop :=
  ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
    ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Ici t₀) t

/-- Definitional characterization of `IsTrigsSol`. -/
theorem isTrigsSol_def (g : H → H) (δ : ℝ) (ε : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → H) :
    IsTrigsSol g δ ε t₀ x ↔
      ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
          HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Ici t₀) t :=
  Iff.rfl

/-- Simp characterization of `IsTrigsSol`. -/
@[simp, grind =]
theorem isTrigsSol_iff {g : H → H} {δ : ℝ} {ε : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → H} :
    IsTrigsSol g δ ε t₀ x ↔
      ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
          HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Ici t₀) t :=
  Iff.rfl

/-- Every TRIGS solution trajectory is continuous on `[t₀, +∞)`. -/
theorem IsTrigsSol.continuousOn {g : H → H} {δ : ℝ} {ε : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → H}
    (hsol : IsTrigsSol g δ ε t₀ x) : ContinuousOn x (Ici t₀) := by
  obtain ⟨_, -, hderiv⟩ := hsol
  exact fun t ht ↦ (hderiv t ht).1.continuousWithinAt

/-- Explicit global exponential solution to the strongly convex Polyak heavy-ball ODE
`x''(t) + 2 √μ x'(t) + μ (x(t) - xStar) = 0` on `[t₀, +∞)`. -/
theorem isHeavyBallSol_exp_neg_sqrt {μ : ℝ} (hμ : 0 < μ) (t₀ : ℝ) (xStar u₀ : H) :
    IsHeavyBallSol (fun z ↦ μ • (z - xStar)) μ t₀
      (fun t ↦ xStar + Real.exp (-Real.sqrt μ * t) • u₀) := by
  set s : ℝ := Real.sqrt μ
  have hs_sq : s ^ 2 = μ := Real.sq_sqrt hμ.le
  set v : ℝ → H := fun t ↦ (-s * Real.exp (-s * t)) • u₀
  have hexp_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ ↦ Real.exp (-s * τ)) (-s * Real.exp (-s * t)) t := by
    intro t
    have hlin : HasDerivAt (fun τ : ℝ ↦ -s * τ) (-s) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-s)
    simpa only [mul_comm] using hlin.exp
  have hx_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ ↦ xStar + Real.exp (-s * τ) • u₀) (v t) t := fun t ↦
    ((hexp_deriv t).smul_const u₀).const_add xStar
  have hv_deriv : ∀ t : ℝ,
      HasDerivAt v (-(2 * s) • v t - μ • ((xStar + Real.exp (-s * t) • u₀) - xStar)) t := by
    intro t
    have hcoeff : HasDerivAt (fun τ ↦ -s * Real.exp (-s * τ)) (μ * Real.exp (-s * t)) t := by
      have hd := (hexp_deriv t).const_mul (-s)
      have halg : -s * (-s * Real.exp (-s * t)) = μ * Real.exp (-s * t) := by
        calc
          -s * (-s * Real.exp (-s * t)) = s ^ 2 * Real.exp (-s * t) := by ring
          _ = μ * Real.exp (-s * t) := by rw [hs_sq]
      rwa [halg] at hd
    have hv_d := hcoeff.smul_const u₀
    have hrhs : (μ * Real.exp (-s * t)) • u₀ =
        -(2 * s) • v t - μ • ((xStar + Real.exp (-s * t) • u₀) - xStar) := by
      simp only [v, add_sub_cancel_left, smul_smul]
      rw [← sub_smul]
      congr 1
      calc
        μ * Real.exp (-s * t) = (2 * s ^ 2 - μ) * Real.exp (-s * t) := by rw [hs_sq]; ring
        _ = -(2 * s) * (-s * Real.exp (-s * t)) - μ * Real.exp (-s * t) := by ring
    rwa [hrhs] at hv_d
  rw [isHeavyBallSol_iff]
  exact ⟨v, fun t _ ↦ (hv_deriv t).continuousAt.continuousWithinAt,
    fun t _ ↦ ⟨(hx_deriv t).hasDerivWithinAt, (hv_deriv t).hasDerivWithinAt⟩⟩

end DynamicsPredicates

section HeavyBallExpRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every `μ`-strongly convex (`μ > 0`) differentiable function on a complete real Hilbert space
admits a unique global minimizer. -/
theorem existsUnique_isMinOn_of_strongConvexOn_hilbert {f : H → ℝ} {g : H → H} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hg : ∀ x, HasGradientAt f (g x) x) :
    ∃! xStar : H, IsMinOn f Set.univ xStar := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt
  have hstrict : StrictConvexOn ℝ Set.univ f := hf.strictConvexOn hμ
  refine existsUnique_isMinOn_of_strictConvexOn_quad_coercive (α := μ / 4)
    (β := ‖g 0‖ ^ 2 / μ - f 0) hstrict hcont (by positivity) fun y ↦ ?_
  have hfd0 : HasFDerivWithinAt f (InnerProductSpace.toDual ℝ H (g 0)) Set.univ 0 :=
    (hasGradientAt_iff_hasFDerivAt.mp (hg 0)).hasFDerivWithinAt
  have htan := hf.add_add_le_of_hasFDerivWithinAt (mem_univ 0) (mem_univ y) hfd0
  simp only [sub_zero, InnerProductSpace.toDual_apply_apply] at htan
  have hcs : -‖g 0‖ * ‖y‖ ≤ ⟪g 0, y⟫_ℝ := by
    have habs := abs_real_inner_le_norm (g 0) y
    linarith [neg_abs_le ⟪g 0, y⟫_ℝ]
  have hsq : 0 ≤ (μ * ‖y‖ - 2 * ‖g 0‖) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (μ * ‖y‖ - 2 * ‖g 0‖) ^ 2 / (4 * μ) := div_nonneg hsq (by positivity)
  have halg : (μ * ‖y‖ - 2 * ‖g 0‖) ^ 2 / (4 * μ) =
      (μ / 4) * ‖y‖ ^ 2 - ‖g 0‖ * ‖y‖ + ‖g 0‖ ^ 2 / μ := by
    field_simp [hμ.ne']
    ring
  linarith

/-- **Exponential convergence of the Polyak heavy-ball dynamic for strongly convex functions.**
If `f : H → ℝ` is `μ`-strongly convex (`μ > 0`) with gradient `g`, `xStar` is its global
minimizer, and `x : ℝ → H` solves `x''(t) + 2 √μ x'(t) + g(x(t)) = 0` on `[t₀, +∞)`, then
`f(x(t)) - f(xStar) = O(exp (-√μ * t))` as `t → +∞`. -/
theorem strong_conv_heavyBall_exp_rate {f : H → ℝ} {g : H → H} {xStar : H} {μ t₀ : ℝ}
    {x : ℝ → H} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hg : ∀ x, HasGradientAt f (g x) x) (hxStar : IsMinOn f Set.univ xStar)
    (hsol : IsHeavyBallSol g μ t₀ x) :
    (fun t ↦ f (x t) - f xStar) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt μ * t)) := by
  obtain ⟨v, -, hderiv⟩ := hsol
  set s : ℝ := Real.sqrt μ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ
  have hs_sq : s ^ 2 = μ := Real.sq_sqrt hμ.le
  set w : ℝ → H := fun t ↦ s • (x t - xStar) + v t
  set E : ℝ → ℝ := fun t ↦ (f (x t) - f xStar) + (1 / 2) * ‖w t‖ ^ 2
  set E' : ℝ → ℝ := fun t ↦
    -(s ^ 2) * ⟪v t, x t - xStar⟫_ℝ - s * ‖v t‖ ^ 2 - s * ⟪g (x t), x t - xStar⟫_ℝ
  have hE_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt E (E' t) (Ici t₀) t := by
    intro t ht
    obtain ⟨hx_d, hv_d⟩ := hderiv t ht
    have hf_d : HasDerivWithinAt (fun τ ↦ f (x τ) - f xStar) ⟪g (x t), v t⟫_ℝ (Ici t₀) t := by
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp (hg (x t))).comp_hasDerivWithinAt t hx_d
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, sub_zero] using
        hfd.sub_const (f xStar)
    have hw_d : HasDerivWithinAt w (-(s • v t) - g (x t)) (Ici t₀) t := by
      have h1 : HasDerivWithinAt (fun τ ↦ s • (x τ - xStar)) (s • v t) (Ici t₀) t :=
        (hx_d.sub_const xStar).const_smul s
      have hsum : HasDerivWithinAt w (s • v t + (-(2 * s) • v t - g (x t))) (Ici t₀) t :=
        h1.fun_add hv_d
      have hvec : s • v t + (-(2 * s) • v t - g (x t)) = -(s • v t) - g (x t) := by
        module
      rwa [hvec] at hsum
    have hnorm_d : HasDerivWithinAt (fun τ ↦ (1 / 2) * ‖w τ‖ ^ 2)
        ⟪-(s • v t) - g (x t), w t⟫_ℝ (Ici t₀) t := by
      have hinner : HasDerivWithinAt (fun τ ↦ ⟪w τ, w τ⟫_ℝ)
          (⟪w t, -(s • v t) - g (x t)⟫_ℝ + ⟪-(s • v t) - g (x t), w t⟫_ℝ) (Ici t₀) t :=
        hw_d.inner ℝ hw_d
      have hhalf := hinner.const_mul (1 / 2 : ℝ)
      have heq_fn : (fun τ ↦ (1 / 2) * ⟪w τ, w τ⟫_ℝ) = fun τ ↦ (1 / 2) * ‖w τ‖ ^ 2 := by
        ext τ; rw [real_inner_self_eq_norm_sq]
      rw [heq_fn] at hhalf
      have hval : (1 / 2 : ℝ) *
          (⟪w t, -(s • v t) - g (x t)⟫_ℝ + ⟪-(s • v t) - g (x t), w t⟫_ℝ) =
          ⟪-(s • v t) - g (x t), w t⟫_ℝ := by
        rw [real_inner_comm (w t)]; ring
      rwa [hval] at hhalf
    have hadd : HasDerivWithinAt E (⟪g (x t), v t⟫_ℝ + ⟪-(s • v t) - g (x t), w t⟫_ℝ)
        (Ici t₀) t :=
      hf_d.fun_add hnorm_d
    have hexp : ⟪g (x t), v t⟫_ℝ + ⟪-(s • v t) - g (x t), w t⟫_ℝ = E' t := by
      simp only [w, E', inner_sub_left, inner_neg_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    rwa [hexp] at hadd
  have hE_ineq : ∀ t ∈ Ici t₀, E' t + s * E t ≤ 0 := by
    intro t _
    have hfd : HasFDerivWithinAt f (InnerProductSpace.toDual ℝ H (g (x t))) Set.univ (x t) :=
      (hasGradientAt_iff_hasFDerivAt.mp (hg (x t))).hasFDerivWithinAt
    have hsc := hf.add_add_le_of_hasFDerivWithinAt (mem_univ (x t)) (mem_univ xStar) hfd
    simp only [InnerProductSpace.toDual_apply_apply] at hsc
    have hneg_inner : ⟪g (x t), xStar - x t⟫_ℝ = -⟪g (x t), x t - xStar⟫_ℝ := by
      rw [← neg_sub (x t) xStar, inner_neg_right]
    rw [hneg_inner, norm_sub_rev xStar (x t), ← hs_sq] at hsc
    have hw_sq : ‖w t‖ ^ 2 = s ^ 2 * ‖x t - xStar‖ ^ 2 +
        2 * s * ⟪v t, x t - xStar⟫_ℝ + ‖v t‖ ^ 2 := by
      simp only [w, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow,
        real_inner_smul_left, real_inner_comm (x t - xStar) (v t)]
      ring
    have hE_eq : s * E t = s * (f (x t) - f xStar) + (s ^ 3 / 2) * ‖x t - xStar‖ ^ 2 +
        s ^ 2 * ⟪v t, x t - xStar⟫_ℝ + (s / 2) * ‖v t‖ ^ 2 := by
      simp only [E, hw_sq]
      ring
    have hmul_sc : -s * ⟪g (x t), x t - xStar⟫_ℝ ≤
        -s * (f (x t) - f xStar) - (s ^ 3 / 2) * ‖x t - xStar‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsc hs_pos.le
      linarith
    have hv_nonneg : 0 ≤ (s / 2) * ‖v t‖ ^ 2 := by positivity
    simp only [E'] at *
    linarith
  set F : ℝ → ℝ := fun t ↦ Real.exp (s * t) * E t
  have hF_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt F
      (Real.exp (s * t) * (E' t + s * E t)) (Ici t₀) t := by
    intro t ht
    have hexp_d :
        HasDerivWithinAt (fun τ ↦ Real.exp (s * τ)) (Real.exp (s * t) * s) (Ici t₀) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ s * τ) s t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul s
      exact hlin.exp.hasDerivWithinAt
    have hmul : HasDerivWithinAt F (Real.exp (s * t) * s * E t + Real.exp (s * t) * E' t)
        (Ici t₀) t :=
      hexp_d.fun_mul (hE_deriv t ht)
    have halg : Real.exp (s * t) * s * E t + Real.exp (s * t) * E' t =
        Real.exp (s * t) * (E' t + s * E t) := by ring
    rwa [halg] at hmul
  have hF_cont : ContinuousOn F (Ici t₀) := fun t ht ↦ (hF_deriv t ht).continuousWithinAt
  have hF_anti : AntitoneOn F (Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ Real.exp (s * t) * (E' t + s * E t)) (convex_Ici t₀) hF_cont ?_ ?_
    · intro t ht
      exact (hF_deriv t (interior_subset ht)).mono interior_subset
    · intro t ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hE_ineq t (interior_subset ht))
  rw [Asymptotics.isBigO_iff]
  refine ⟨F t₀, ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hFt_le : F t ≤ F t₀ := hF_anti self_mem_Ici ht ht
  have hval_nonneg : 0 ≤ f (x t) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (x t)))
  have hval_le_E : f (x t) - f xStar ≤ E t := by
    simp only [E]
    have : 0 ≤ (1 / 2 : ℝ) * ‖w t‖ ^ 2 := by positivity
    linarith
  have hE_le : E t ≤ F t₀ * Real.exp (-s * t) := by
    have h1 : Real.exp (s * t) * E t ≤ F t₀ := hFt_le
    have h2 : E t ≤ F t₀ * (Real.exp (s * t))⁻¹ := by
      have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos (s * t)).le)
      rwa [mul_comm (Real.exp (s * t)), mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne',
        mul_one] at this
    rwa [← Real.exp_neg, ← neg_mul] at h2
  rw [Real.norm_of_nonneg hval_nonneg, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hval_le_E.trans hE_le

/-- Existential form of exponential convergence for strongly convex heavy-ball dynamics: there
exists a unique global minimizer `xStar` of `f`, and `f(x(t)) - f(xStar) = O(exp (-√μ * t))` as
`t → +∞`. -/
theorem strong_conv_heavyBall_exp_rate_exists {f : H → ℝ} {g : H → H} {μ t₀ : ℝ} {x : ℝ → H}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hsol : IsHeavyBallSol g μ t₀ x) :
    ∃! xStar : H, IsMinOn f Set.univ xStar ∧
      (fun t ↦ f (x t) - f xStar) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt μ * t)) := by
  obtain ⟨xStar, hxStar, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn_hilbert hμ hf hg
  exact ⟨xStar, ⟨hxStar, strong_conv_heavyBall_exp_rate hμ hf hg hxStar hsol⟩,
    fun y hy ↦ huniq y hy.1⟩

/-- **Exponential convergence of the Polyak heavy-ball dynamic for strongly convex functions
(infimum form).** If `f : H → ℝ` is `μ`-strongly convex (`μ > 0`) with gradient `g` and
`x : ℝ → H` solves `x''(t) + 2 √μ x'(t) + g(x(t)) = 0` on `[t₀, +∞)`, then
`f(x(t)) - ⨅ y : H, f y = O(exp (-√μ * t))` as `t → +∞`. -/
theorem strong_conv_heavyBall_exp_rate_ciInf {f : H → ℝ} {g : H → H} {μ t₀ : ℝ} {x : ℝ → H}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hsol : IsHeavyBallSol g μ t₀ x) :
    (fun t ↦ f (x t) - ⨅ y : H, f y) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt μ * t)) := by
  obtain ⟨xStar, hxStar, -⟩ := existsUnique_isMinOn_of_strongConvexOn_hilbert hμ hf hg
  have hbdd : BddBelow (range f) := ⟨f xStar, forall_mem_range.mpr fun y ↦ hxStar (mem_univ y)⟩
  have hinf : (⨅ y : H, f y) = f xStar :=
    le_antisymm (ciInf_le hbdd xStar) (le_ciInf fun y ↦ hxStar (mem_univ y))
  rw [hinf]
  exact strong_conv_heavyBall_exp_rate hμ hf hg hxStar hsol

end HeavyBallExpRate

/-! ### Section 5: Reusable real-analysis helpers -/

section AnalysisHelpers

/-- **Asymptotic weighted-integral lemma (Attouch–Chbani–Riahi Lemma A.3).** If `M : ℝ → ℝ` is
continuous, positive, and nondecreasing on `[t₁, +∞)` with `M(t) → +∞`, and `h : ℝ → ℝ` is
continuous, nonnegative, and integrable on `[t₁, +∞)`, then
`(∫ s in t₁..t, h s * M s) / M t → 0` as `t → +∞`. -/
theorem tendsto_div_integral_mul_zero {M h : ℝ → ℝ} {t₁ : ℝ}
    (hM_cont : ContinuousOn M (Ici t₁)) (hM_mono : MonotoneOn M (Ici t₁))
    (hM_pos : ∀ t ∈ Ici t₁, 0 < M t) (hM_top : Tendsto M atTop atTop)
    (hh_cont : ContinuousOn h (Ici t₁)) (hh_nonneg : ∀ t ∈ Ici t₁, 0 ≤ h t)
    (hh_int : IntegrableOn h (Ici t₁)) :
    Tendsto (fun t ↦ (∫ s in t₁..t, h s * M s) / M t) atTop (𝓝 0) := by
  have hh_int_Ioi : IntegrableOn h (Ioi t₁) := hh_int.mono_set Ioi_subset_Ici_self
  set L : ℝ := ∫ s in Ioi t₁, h s
  have hlim_int : Tendsto (fun t ↦ ∫ s in t₁..t, h s) atTop (𝓝 L) :=
    intervalIntegral_tendsto_integral_Ioi t₁ hh_int_Ioi tendsto_id
  rw [Metric.tendsto_atTop]
  intro η hη_pos
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim_int) (η / 2) (half_pos hη_pos)
  set t₂ : ℝ := max t₁ T₁
  have ht₁₂ : t₁ ≤ t₂ := le_max_left t₁ T₁
  have hT₁₂ : T₁ ≤ t₂ := le_max_right t₁ T₁
  have htail_small : L - ∫ s in t₁..t₂, h s < η / 2 := by
    have hdist := hT₁ t₂ hT₁₂
    rw [Real.dist_eq] at hdist
    linarith [neg_abs_le ((∫ s in t₁..t₂, h s) - L)]
  set C : ℝ := ∫ s in t₁..t₂, h s * M s
  have hC_nonneg : 0 ≤ C := by
    refine intervalIntegral.integral_nonneg ht₁₂ fun s hs ↦ ?_
    exact mul_nonneg (hh_nonneg s hs.1) (hM_pos s hs.1).le
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hM_top.eventually_ge_atTop (2 * C / η + 1))
  refine ⟨max t₂ T₂, fun t ht ↦ ?_⟩
  have ht₂t : t₂ ≤ t := (le_max_left t₂ T₂).trans ht
  have ht₁t : t₁ ≤ t := ht₁₂.trans ht₂t
  have hT₂t : T₂ ≤ t := (le_max_right t₂ T₂).trans ht
  have hMt_pos : 0 < M t := hM_pos t ht₁t
  have hhM_cont : ContinuousOn (fun s ↦ h s * M s) (Ici t₁) := hh_cont.mul hM_cont
  have hint_hM1 : IntervalIntegrable (fun s ↦ h s * M s) volume t₁ t₂ :=
    (hhM_cont.mono (by rw [uIcc_of_le ht₁₂]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hint_hM2 : IntervalIntegrable (fun s ↦ h s * M s) volume t₂ t :=
    (hhM_cont.mono (by rw [uIcc_of_le ht₂t]; exact fun s hs ↦ ht₁₂.trans hs.1)).intervalIntegrable
  have hint_h1 : IntervalIntegrable h volume t₁ t₂ :=
    (hh_cont.mono (by rw [uIcc_of_le ht₁₂]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hint_h2 : IntervalIntegrable h volume t₂ t :=
    (hh_cont.mono (by rw [uIcc_of_le ht₂t]; exact fun s hs ↦ ht₁₂.trans hs.1)).intervalIntegrable
  have hsplit : (∫ s in t₁..t, h s * M s) = C + ∫ s in t₂..t, h s * M s :=
    (intervalIntegral.integral_add_adjacent_intervals hint_hM1 hint_hM2).symm
  have hsplit_h : (∫ s in t₁..t, h s) = (∫ s in t₁..t₂, h s) + ∫ s in t₂..t, h s :=
    (intervalIntegral.integral_add_adjacent_intervals hint_h1 hint_h2).symm
  have hint_le_L : (∫ s in t₁..t, h s) ≤ L := by
    rw [intervalIntegral.integral_of_le ht₁t]
    refine setIntegral_mono_set hh_int_Ioi ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hh_nonneg s (le_of_lt hs)
  have htail_le : (∫ s in t₂..t, h s) < η / 2 := by linarith
  have hpiece2_le : (∫ s in t₂..t, h s * M s) ≤ (∫ s in t₂..t, h s) * M t := by
    have hmono_int : (∫ s in t₂..t, h s * M s) ≤ ∫ s in t₂..t, h s * M t := by
      refine intervalIntegral.integral_mono_on ht₂t hint_hM2 (hint_h2.mul_const (M t)) fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_left (hM_mono (ht₁₂.trans hs.1) ht₁t hs.2)
        (hh_nonneg s (ht₁₂.trans hs.1))
    simpa only [intervalIntegral.integral_mul_const] using hmono_int
  have hpiece2_div : (∫ s in t₂..t, h s * M s) / M t < η / 2 := by
    have h1 : (∫ s in t₂..t, h s * M s) / M t ≤ ∫ s in t₂..t, h s :=
      (div_le_iff₀ hMt_pos).mpr hpiece2_le
    exact h1.trans_lt htail_le
  have hpiece1_div : C / M t < η / 2 := by
    have hMt_big : 2 * C / η + 1 ≤ M t := hT₂ t hT₂t
    have hMt_gt : 2 * C / η < M t := by linarith
    rw [div_lt_iff₀ hMt_pos]
    have hmul := mul_lt_mul_of_pos_left hMt_gt (half_pos hη_pos)
    have hcancel : η / 2 * (2 * C / η) = C := by
      field_simp [hη_pos.ne']
    linarith
  have htotal_nonneg : 0 ≤ (∫ s in t₁..t, h s * M s) / M t := by
    refine div_nonneg ?_ hMt_pos.le
    refine intervalIntegral.integral_nonneg ht₁t fun s hs ↦ ?_
    exact mul_nonneg (hh_nonneg s hs.1) (hM_pos s hs.1).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htotal_nonneg, hsplit, add_div]
  linarith

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ} {t₁ : ℝ} (hg : ContinuousOn g (Ici t₁)) :
    ContinuousOn (fun t ↦ ∫ s in t₁..t, g s) (Ici t₁) := by
  intro x hx
  have htx : t₁ ≤ x := mem_Ici.mp hx
  have hle : t₁ ≤ x + 1 := by linarith
  have hsub : Icc t₁ (x + 1) ⊆ Ici t₁ := fun s hs ↦ hs.1
  have hint : IntegrableOn g (uIcc t₁ (x + 1)) volume := by
    rw [uIcc_of_le hle]
    exact (hg.mono hsub).integrableOn_Icc
  have hcont_Icc : ContinuousOn (fun t ↦ ∫ s in t₁..t, g s) (Icc t₁ (x + 1)) := by
    simpa only [uIcc_of_le hle] using intervalIntegral.continuousOn_primitive_interval hint
  have hmem : Icc t₁ (x + 1) ∈ 𝓝[Ici t₁] x := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun s hs ↦ ⟨hs.2, (mem_Iio.mp hs.1).le⟩⟩
  exact (hcont_Icc x ⟨htx, by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma hasDerivAt_primitive_Ioi {g : ℝ → ℝ} {t₁ t : ℝ} (hg : ContinuousOn g (Ici t₁))
    (ht : t ∈ Ioi t₁) : HasDerivAt (fun τ ↦ ∫ s in t₁..τ, g s) (g t) t := by
  have hint : IntervalIntegrable g volume t₁ t :=
    (hg.mono (by rw [uIcc_of_le (le_of_lt ht)]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hcont_at : ContinuousAt g t := hg.continuousAt (Ici_mem_nhds ht)
  have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    (hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at

/-- **Gronwall integrating-factor inequality (general positive factor form).** If `E` and `M`
satisfy `E' + μ * E ≤ r` and `M' = μ * M` on `[t₁, +∞)` with `M > 0`, and `r * M` is continuous
on `[t₁, +∞)`, then for every `t ≥ t₁`,
`E t ≤ (M t₁ * E t₁ + ∫ s in t₁..t, r s * M s) / M t`. -/
theorem le_of_hasDerivWithinAt_add_mul_le_of_factor {E E' μ r M : ℝ → ℝ} {t₁ : ℝ}
    (hE : ∀ t ∈ Ici t₁, HasDerivWithinAt E (E' t) (Ici t₁) t)
    (hM_cont : ContinuousOn M (Ici t₁))
    (hM_deriv : ∀ t ∈ Ioi t₁, HasDerivAt M (μ t * M t) t)
    (hM_pos : ∀ t ∈ Ici t₁, 0 < M t)
    (hr : ContinuousOn r (Ici t₁))
    (hineq : ∀ t ∈ Ici t₁, E' t + μ t * E t ≤ r t)
    {t : ℝ} (ht : t₁ ≤ t) :
    E t ≤ (M t₁ * E t₁ + ∫ s in t₁..t, r s * M s) / M t := by
  set G : ℝ → ℝ := fun τ ↦ M τ * E τ - ∫ s in t₁..τ, r s * M s
  have hE_cont : ContinuousOn E (Ici t₁) := fun τ hτ ↦ (hE τ hτ).continuousWithinAt
  have hrM_cont : ContinuousOn (fun s ↦ r s * M s) (Ici t₁) := hr.mul hM_cont
  have hG_cont : ContinuousOn G (Ici t₁) :=
    (hM_cont.mul hE_cont).sub (continuousOn_primitive_Ici hrM_cont)
  have hG_deriv : ∀ τ ∈ interior (Ici t₁),
      HasDerivWithinAt G (M τ * (E' τ + μ τ * E τ - r τ)) (interior (Ici t₁)) τ := by
    intro τ hτ
    rw [interior_Ici] at hτ
    have hE_at : HasDerivAt E (E' τ) τ := (hE τ (le_of_lt hτ)).hasDerivAt (Ici_mem_nhds hτ)
    have hM_at : HasDerivAt M (μ τ * M τ) τ := hM_deriv τ hτ
    have hint_at : HasDerivAt (fun u ↦ ∫ s in t₁..u, r s * M s) (r τ * M τ) τ :=
      hasDerivAt_primitive_Ioi hrM_cont hτ
    have hsub := (hM_at.fun_mul hE_at).fun_sub hint_at
    have halg : μ τ * M τ * E τ + M τ * E' τ - r τ * M τ =
        M τ * (E' τ + μ τ * E τ - r τ) := by ring
    exact (halg ▸ hsub).hasDerivWithinAt
  have hG_anti : AntitoneOn G (Ici t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₁) hG_cont hG_deriv fun τ hτ ↦ ?_
    rw [interior_Ici] at hτ
    have hle := hineq τ (le_of_lt hτ)
    exact mul_nonpos_of_nonneg_of_nonpos (hM_pos τ (le_of_lt hτ)).le (by linarith)
  have hGt_le : G t ≤ G t₁ := hG_anti self_mem_Ici ht ht
  simp only [G, intervalIntegral.integral_same, sub_zero] at hGt_le
  exact (le_div_iff₀ (hM_pos t ht)).mpr (by linarith)

/-- **Gronwall integrating-factor inequality on `[t₁, +∞)`.** If `E` has right/within derivative
`E'` on `[t₁, +∞)` satisfying `E' t + μ t * E t ≤ r t` with `μ` and `r` continuous on `[t₁, +∞)`,
then for every `t ≥ t₁`,
`E t ≤ (E t₁ + ∫ s in t₁..t, r s * Real.exp (∫ u in t₁..s, μ u)) / Real.exp (∫ u in t₁..t, μ u)`.
-/
theorem le_of_hasDerivWithinAt_add_mul_le {E E' μ r : ℝ → ℝ} {t₁ : ℝ}
    (hE : ∀ t ∈ Ici t₁, HasDerivWithinAt E (E' t) (Ici t₁) t)
    (hμ : ContinuousOn μ (Ici t₁)) (hr : ContinuousOn r (Ici t₁))
    (hineq : ∀ t ∈ Ici t₁, E' t + μ t * E t ≤ r t)
    {t : ℝ} (ht : t₁ ≤ t) :
    E t ≤ (E t₁ + ∫ s in t₁..t, r s * Real.exp (∫ u in t₁..s, μ u)) /
      Real.exp (∫ u in t₁..t, μ u) := by
  set M : ℝ → ℝ := fun τ ↦ Real.exp (∫ u in t₁..τ, μ u)
  have hM_cont : ContinuousOn M (Ici t₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_primitive_Ici hμ)
  have hM_deriv : ∀ τ ∈ Ioi t₁, HasDerivAt M (μ τ * M τ) τ := by
    intro τ hτ
    have hd : HasDerivAt M (Real.exp (∫ u in t₁..τ, μ u) * μ τ) τ :=
      (hasDerivAt_primitive_Ioi hμ hτ).exp
    rwa [mul_comm] at hd
  have hM_pos : ∀ τ ∈ Ici t₁, 0 < M τ := fun _ _ ↦ Real.exp_pos _
  have hres := le_of_hasDerivWithinAt_add_mul_le_of_factor hE hM_cont hM_deriv hM_pos hr hineq ht
  have hMt₁ : M t₁ = 1 := by simp [M]
  simpa only [M, hMt₁, one_mul] using hres

/-- If a curve `x : ℝ → H` admits a sequence of times `t n → +∞` with `x (t n) → xStar`, then
`fun t ↦ ‖x t - xStar‖` is cobounded under `(· ≥ ·)` along `atTop` and satisfies
`Filter.liminf (fun t ↦ ‖x t - xStar‖) atTop = 0`. -/
theorem liminf_norm_sub_eq_zero_of_exists_subseq {H : Type*} [SeminormedAddCommGroup H]
    {x : ℝ → H} {xStar : H}
    (hsub : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 xStar)) :
    IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - xStar‖) ∧
      Filter.liminf (fun t ↦ ‖x t - xStar‖) atTop = 0 := by
  obtain ⟨t, ht_top, hx_lim⟩ := hsub
  have hnorm_lim : Tendsto (fun n ↦ ‖x (t n) - xStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hx_lim
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun τ ↦ ‖x τ - xStar‖) :=
    ⟨0, fun a ha ↦ ge_of_tendsto hnorm_lim (ht_top.eventually (eventually_map.mp ha))⟩
  refine ⟨hcobdd, ?_⟩
  rw [Filter.liminf_eq]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, Eventually.of_forall fun _ ↦ norm_nonneg _⟩ fun a ha ↦ ?_
    exact ge_of_tendsto hnorm_lim (ht_top.eventually ha)
  · exact le_csSup ⟨0, fun a ha ↦ ge_of_tendsto hnorm_lim (ht_top.eventually ha)⟩
      (Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- **Continuous-time oscillation sphere-crossing lemma.** If `x : ℝ → H` is continuous on
`[t₀, +∞)` and for every `T ≥ t₀` visits both `{‖x‖ < R}` and `{‖x‖ ≥ R}` at times `≥ T`, then
there is a sequence `t : ℕ → ℝ` in `[t₀, +∞)` with `t n → +∞` and `‖x (t n)‖ = R` for all `n`. -/
theorem exists_seq_norm_eq_of_oscillating {H : Type*} [SeminormedAddCommGroup H]
    {x : ℝ → H} {t₀ R : ℝ} (hx_cont : ContinuousOn x (Ici t₀))
    (hosc : ∀ T ≥ t₀, (∃ t ≥ T, ‖x t‖ < R) ∧ (∃ s ≥ T, R ≤ ‖x s‖)) :
    ∃ t : ℕ → ℝ, (∀ n, t₀ ≤ t n) ∧ Tendsto t atTop atTop ∧ ∀ n, ‖x (t n)‖ = R := by
  have hnorm_cont : ContinuousOn (fun τ ↦ ‖x τ‖) (Ici t₀) :=
    continuous_norm.comp_continuousOn hx_cont
  have hex (n : ℕ) : ∃ c : ℝ, t₀ ≤ c ∧ (n : ℝ) ≤ c ∧ ‖x c‖ = R := by
    set T : ℝ := max t₀ (n : ℝ)
    have hT : t₀ ≤ T := le_max_left t₀ (n : ℝ)
    obtain ⟨⟨a, haT, ha_lt⟩, ⟨b, hbT, hb_ge⟩⟩ := hosc T hT
    rcases le_total a b with hab | hba
    · have hsub : Icc a b ⊆ Ici t₀ := fun τ hτ ↦ hT.trans (haT.trans hτ.1)
      have hmem : R ∈ Icc ‖x a‖ ‖x b‖ := ⟨ha_lt.le, hb_ge⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hab (hnorm_cont.mono hsub) hmem
      exact ⟨c, hT.trans (haT.trans hc_mem.1), (le_max_right t₀ (n : ℝ)).trans (haT.trans hc_mem.1),
        hc_eq⟩
    · have hsub : Icc b a ⊆ Ici t₀ := fun τ hτ ↦ hT.trans (hbT.trans hτ.1)
      have hmem : R ∈ Icc ‖x a‖ ‖x b‖ := ⟨ha_lt.le, hb_ge⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hba (hnorm_cont.mono hsub) hmem
      exact ⟨c, hT.trans (hbT.trans hc_mem.1), (le_max_right t₀ (n : ℝ)).trans (hbT.trans hc_mem.1),
        hc_eq⟩
  choose t ht₀ htn hnorm using hex
  exact ⟨t, ht₀, tendsto_atTop_mono htn tendsto_natCast_atTop_atTop, hnorm⟩

end AnalysisHelpers

end Papers.arxiv_2104_11987
