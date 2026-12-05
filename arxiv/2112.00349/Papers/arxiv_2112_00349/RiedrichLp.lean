module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ciesielski, Grzegorz Lewicki,
   "Admissibility of Frechet spaces", arXiv:2112.00349, https://arxiv.org/abs/2112.00349.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Papers.arxiv_2112_00349.Admissibility
public import Papers.arxiv_2112_00349.ModularAdmissibility
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Non-Locally-Convex $L^p$ ($0 < p \le 1$) and Concrete $L^{1/2}([0, 1])$ Admissibility Witness

This module formalizes the non-locally-convex Fréchet function spaces $L^p(T, \mu; W)$ for
$0 < p \le 1$ cited in Section 1 (`\cite{R2}`) and Section 4 (Remark 4.8) of Maciej Ciesielski
and Grzegorz Lewicki, *"Admissibility of Frechet spaces"* (`arXiv:2112.00349v1`), together with a
concrete non-locally-convex Fréchet Klee-admissible witness on $([0, 1], m|_{[0, 1]})$ at
$p = 1 / 2$, under standard Lean axioms:

1. **Riedrich $L^p(T, \mu; W)$ (`0 < p ≤ 1`)**: Equipped with the $p$-homogeneous $F$-norm
   $f \mapsto \int_T \|f(t)\|^p \, d\mu$, `riedrichLpSubmodule` coincides with the Musielak
   modular space of `orliczSemimodular` for `orliczPow p`, is complete (`IsFrechetFSpace`), is
   $F$-admissible (`IsFAdmissible`), and is Klee admissible (`IsAdmissibleSpace`) over every
   $\sigma$-finite measure space `(T, μ)` with Banach codomain `W`.
2. **Concrete Non-Locally-Convex Witness $L^{1/2}([0, 1])$**: On `[0, 1]` with restricted Lebesgue
   measure, we prove directly that closed $F$-norm balls fail convexity
   (`not_convex_closedBall_riedrichHalf`) and that `WithFNorm riedrichHalfFNorm` is not locally
   convex (`not_locallyConvexSpace_riedrichHalf`), witnessing non-vacuity of Theorem 3.4 outside
   the locally convex setting.

## Main declarations

* `Papers.«arxiv-2112.00349».riedrichLpSubmodule`,
  `Papers.«arxiv-2112.00349».riedrichLpSubmodule_eq_modularSubmodule`,
  `Papers.«arxiv-2112.00349».riedrichLpSNorm`,
  `Papers.«arxiv-2112.00349».riedrichLpFNorm`: $p$-homogeneous $s$-norm and $F$-norm on
  $L^p(T, \mu; W)$ for `0 < p ≤ 1`.
* `Papers.«arxiv-2112.00349».isFrechetFSpace_riedrichLp`,
  `Papers.«arxiv-2112.00349».isFAdmissible_riedrichLp`,
  `Papers.«arxiv-2112.00349».isAdmissibleSpace_riedrichLp`: completeness, $F$-admissibility, and
  Klee admissibility of $L^p(T, \mu; W)$ (`0 < p ≤ 1`).
* `Papers.«arxiv-2112.00349».unitIntervalMeasure`,
  `Papers.«arxiv-2112.00349».riedrichHalfSubmodule`,
  `Papers.«arxiv-2112.00349».riedrichHalfFNorm`,
  `Papers.«arxiv-2112.00349».not_convex_closedBall_riedrichHalf`,
  `Papers.«arxiv-2112.00349».not_locallyConvexSpace_riedrichHalf`,
  `Papers.«arxiv-2112.00349».riedrichHalf_frechet_admissible_not_locallyConvex`: concrete
  $p = 1/2$ non-locally-convex Fréchet admissible witness on `[0, 1]`.

## Source correspondence

* Section 1 (`\cite{R2}`, line 78) and Section 4 (Remark 4.8, lines 887–892) ->
  `riedrichLpSubmodule`, `riedrichLpFNorm`, `isFrechetFSpace_riedrichLp`,
  `isFAdmissible_riedrichLp`, `isAdmissibleSpace_riedrichLp`,
  `riedrichHalf_frechet_admissible_not_locallyConvex`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2112_00349

section RiedrichLp

private lemma aemeasurable_ofReal_norm_rpow {T W : Type*} [MeasurableSpace T]
    (μ : Measure T) [NormedAddCommGroup W] {p : ℝ} (hp0 : 0 < p) (f : T →ₘ[μ] W) :
    AEMeasurable (fun t ↦ ENNReal.ofReal (‖f t‖ ^ p)) μ := by
  have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal ((max r 0) ^ p)) :=
    ENNReal.continuous_ofReal.comp
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp0.le)
  have hEq : (fun t ↦ ENNReal.ofReal (‖f t‖ ^ p)) =
      fun t ↦ ENNReal.ofReal ((max ‖f t‖ 0) ^ p) := by
    ext t
    rw [max_eq_left (norm_nonneg (f t))]
  rw [hEq]
  exact hcont.measurable.comp_aemeasurable f.aestronglyMeasurable.norm.aemeasurable

private lemma rpow_add_le_of_le_one {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  let x₁ : ℝ≥0 := ⟨a, ha⟩
  let x₂ : ℝ≥0 := ⟨b, hb⟩
  exact_mod_cast NNReal.rpow_add_le_add_rpow x₁ x₂ hp0.le hp1

/-- The `𝕜`-submodule of `T →ₘ[μ] W` consisting of functions with finite $p$-integral
`∫⁻ t, ENNReal.ofReal (‖f t‖ ^ p) ∂μ < ⊤` for `0 < p ≤ 1`. -/
noncomputable def riedrichLpSubmodule (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Submodule 𝕜 (T →ₘ[μ] W) where
  carrier := {f : T →ₘ[μ] W | ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ p) ∂μ < ⊤}
  zero_mem' := by
    change (∫⁻ t, ENNReal.ofReal (‖((0 : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ) < ⊤
    have h0 : ∀ᵐ t ∂μ, ENNReal.ofReal (‖((0 : T →ₘ[μ] W) : T → W) t‖ ^ p) = 0 := by
      filter_upwards [AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t ht
      simp [ht, Real.zero_rpow hp0.ne']
    rw [lintegral_congr_ae h0, lintegral_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    change (∫⁻ t, ENNReal.ofReal (‖((f + g : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ) < ⊤
    have hae : ∀ᵐ t ∂μ, ENNReal.ofReal (‖((f + g : T →ₘ[μ] W) : T → W) t‖ ^ p) ≤
        ENNReal.ofReal (‖f t‖ ^ p) + ENNReal.ofReal (‖g t‖ ^ p) := by
      filter_upwards [AEEqFun.coeFn_add f g] with t ht
      have h1 : ‖((f + g : T →ₘ[μ] W) : T → W) t‖ ^ p ≤ ‖f t‖ ^ p + ‖g t‖ ^ p := by
        rw [ht, Pi.add_apply]
        exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le).trans
          (rpow_add_le_of_le_one hp0 hp1 (norm_nonneg _) (norm_nonneg _))
      exact (ENNReal.ofReal_le_ofReal h1).trans_eq
        (ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) p)
          (Real.rpow_nonneg (norm_nonneg _) p))
    refine (lintegral_mono_ae hae).trans_lt ?_
    rw [lintegral_add_left' (aemeasurable_ofReal_norm_rpow μ hp0 f)]
    exact ENNReal.add_lt_top.2 ⟨hf, hg⟩
  smul_mem' c {f} hf := by
    change (∫⁻ t, ENNReal.ofReal (‖((c • f : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ) < ⊤
    have hae : ∀ᵐ t ∂μ, ENNReal.ofReal (‖((c • f : T →ₘ[μ] W) : T → W) t‖ ^ p) =
        ENNReal.ofReal (‖c‖ ^ p) * ENNReal.ofReal (‖f t‖ ^ p) := by
      filter_upwards [AEEqFun.coeFn_smul c f] with t ht
      rw [ht, Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg c) p)]
    rw [lintegral_congr_ae hae,
      lintegral_const_mul'' _ (aemeasurable_ofReal_norm_rpow μ hp0 f)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

/-- Membership characterization for `riedrichLpSubmodule`. -/
@[simp, grind =]
theorem mem_riedrichLpSubmodule_iff {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {p : ℝ} {hp0 : 0 < p} {hp1 : p ≤ 1} {f : T →ₘ[μ] W} :
    f ∈ riedrichLpSubmodule 𝕜 μ W hp0 hp1 ↔
      ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ p) ∂μ < ⊤ :=
  Iff.rfl

/-- `riedrichLpSubmodule` coincides with the Musielak modular space of `orliczSemimodular`
associated to `orliczPow p`. -/
theorem riedrichLpSubmodule_eq_modularSubmodule (𝕜 : Type*) [RCLike 𝕜] {T : Type*}
    [MeasurableSpace T] (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    riedrichLpSubmodule 𝕜 μ W hp0 hp1 =
      modularSubmodule
        (orliczSemimodular 𝕜 μ W (orliczPow p) (isOrliczFunction_orliczPow hp0 hp1)) := by
  let ρ := orliczSemimodular 𝕜 μ W (orliczPow p) (isOrliczFunction_orliczPow hp0 hp1)
  have h_ray : (modularSubmodule ρ : Set (T →ₘ[μ] W)) = finiteRaySet ρ :=
    modularSubmodule_eq_finiteRay_of_isSConvex hp0
      (isSConvexSemimodular_orlicz 𝕜 μ W (orliczPow p) (isOrliczFunction_orliczPow hp0 hp1))
  ext f
  change f ∈ riedrichLpSubmodule 𝕜 μ W hp0 hp1 ↔ f ∈ (modularSubmodule ρ : Set (T →ₘ[μ] W))
  rw [h_ray, mem_riedrichLpSubmodule_iff]
  constructor
  · intro hf
    refine ⟨1, one_pos, ?_⟩
    have h1 : ((1 : ℝ) : 𝕜) • f = f := by simp
    rw [h1]
    refine hf.trans_eq' (lintegral_congr_ae ?_)
    exact Eventually.of_forall fun t ↦ by
      simp [orliczPow_apply]
  · rintro ⟨r, hr, hrf⟩
    have hae : ∀ᵐ t ∂μ, ENNReal.ofReal (orliczPow p ‖(((r : 𝕜) • f : T →ₘ[μ] W) : T → W) t‖) =
        ENNReal.ofReal (r ^ p) * ENNReal.ofReal (‖f t‖ ^ p) := by
      filter_upwards [AEEqFun.coeFn_smul (r : 𝕜) f] with t ht
      rw [ht, Pi.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
      simp only [orliczPow_apply, max_eq_left (mul_nonneg hr.le (norm_nonneg _))]
      rw [Real.mul_rpow hr.le (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le p)]
    have hmul : ENNReal.ofReal (r ^ p) * ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ p) ∂μ < ⊤ := by
      rw [← lintegral_const_mul'' _ (aemeasurable_ofReal_norm_rpow μ hp0 f),
        ← lintegral_congr_ae hae]
      exact hrf
    have hr_pos : 0 < ENNReal.ofReal (r ^ p) :=
      ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr p)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hr_pos.ne'] at hmul
    exact lt_irrefl ⊤ hmul

/-- The $p$-homogeneous `SNorm` `f ↦ (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ p) ∂μ).toReal` on
`riedrichLpSubmodule 𝕜 μ W hp0 hp1` (`0 < p ≤ 1`). -/
noncomputable def riedrichLpSNorm (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    SNorm p 𝕜 (riedrichLpSubmodule 𝕜 μ W hp0 hp1) where
  toFun f := (∫⁻ t, ENNReal.ofReal (‖(f : T →ₘ[μ] W) t‖ ^ p) ∂μ).toReal
  nonneg _ := ENNReal.toReal_nonneg
  eq_zero_iff f := by
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left f.2.ne,
      lintegral_eq_zero_iff' (aemeasurable_ofReal_norm_rpow μ hp0 f.1)]
    constructor
    · intro hf0
      ext1
      apply AEEqFun.ext
      filter_upwards [hf0, AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t ht h0
      rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at ht
      rw [Submodule.coe_zero, h0, Pi.zero_apply]
      by_contra hne
      exact not_lt_of_ge ht (Real.rpow_pos_of_pos (norm_pos_iff.2 hne) p)
    · rintro rfl
      filter_upwards [AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t ht
      simp [ht, Real.zero_rpow hp0.ne']
  map_smul' c f := by
    have hae : ∀ᵐ t ∂μ, ENNReal.ofReal (‖((c • f.1 : T →ₘ[μ] W) : T → W) t‖ ^ p) =
        ENNReal.ofReal (‖c‖ ^ p) * ENNReal.ofReal (‖(f.1 : T → W) t‖ ^ p) := by
      filter_upwards [AEEqFun.coeFn_smul c f.1] with t ht
      rw [ht, Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg c) p)]
    change (∫⁻ t, ENNReal.ofReal (‖((c • f.1 : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ).toReal = _
    rw [lintegral_congr_ae hae,
      lintegral_const_mul'' _ (aemeasurable_ofReal_norm_rpow μ hp0 f.1),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg c) p)]
  add_le f g := by
    have hae : ∀ᵐ t ∂μ, ENNReal.ofReal (‖((f.1 + g.1 : T →ₘ[μ] W) : T → W) t‖ ^ p) ≤
        ENNReal.ofReal (‖(f.1 : T → W) t‖ ^ p) + ENNReal.ofReal (‖(g.1 : T → W) t‖ ^ p) := by
      filter_upwards [AEEqFun.coeFn_add f.1 g.1] with t ht
      have h1 : ‖((f.1 + g.1 : T →ₘ[μ] W) : T → W) t‖ ^ p ≤
          ‖(f.1 : T → W) t‖ ^ p + ‖(g.1 : T → W) t‖ ^ p := by
        rw [ht, Pi.add_apply]
        exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le).trans
          (rpow_add_le_of_le_one hp0 hp1 (norm_nonneg _) (norm_nonneg _))
      exact (ENNReal.ofReal_le_ofReal h1).trans_eq
        (ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) p)
          (Real.rpow_nonneg (norm_nonneg _) p))
    have hle := (lintegral_mono_ae hae).trans_eq
      (lintegral_add_left' (aemeasurable_ofReal_norm_rpow μ hp0 f.1) _)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f.2.ne, g.2.ne⟩) hle
    rwa [ENNReal.toReal_add f.2.ne g.2.ne] at htr

@[simp, grind =]
theorem riedrichLpSNorm_apply {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (f : riedrichLpSubmodule 𝕜 μ W hp0 hp1) :
    riedrichLpSNorm 𝕜 μ W hp0 hp1 f =
      (∫⁻ t, ENNReal.ofReal (‖(f : T →ₘ[μ] W) t‖ ^ p) ∂μ).toReal :=
  rfl

/-- The $p$-homogeneous $F$-norm `f ↦ (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ p) ∂μ).toReal` on
`riedrichLpSubmodule 𝕜 μ W hp0 hp1` (`0 < p ≤ 1`). -/
noncomputable def riedrichLpFNorm (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    FNorm 𝕜 (riedrichLpSubmodule 𝕜 μ W hp0 hp1) :=
  (riedrichLpSNorm 𝕜 μ W hp0 hp1).toFNorm hp0

@[simp, grind =]
theorem riedrichLpFNorm_apply {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (f : riedrichLpSubmodule 𝕜 μ W hp0 hp1) :
    riedrichLpFNorm 𝕜 μ W hp0 hp1 f =
      (∫⁻ t, ENNReal.ofReal (‖(f : T →ₘ[μ] W) t‖ ^ p) ∂μ).toReal :=
  rfl

/-- Completeness (`IsFrechetFSpace`) of Riedrich $L^p(T, \mu; W)$ for `0 < p ≤ 1` when `W` is a
Banach space. -/
theorem isFrechetFSpace_riedrichLp (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsFrechetFSpace (riedrichLpFNorm 𝕜 μ W hp0 hp1) := by
  rw [isFrechetFSpace_iff]
  let N := riedrichLpFNorm 𝕜 μ W hp0 hp1
  let B : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hB_pos : ∀ k, 0 < B k := fun k ↦ pow_pos (by norm_num) k
  refine Metric.complete_of_convergent_controlled_sequences B hB_pos fun u hu ↦ ?_
  let f : ℕ → T →ₘ[μ] W := fun k ↦ (u k).val.1
  have h_step_meas : ∀ k,
      AEMeasurable (fun t ↦ ENNReal.ofReal (‖(f (k + 1) : T → W) t - (f k : T → W) t‖ ^ p)) μ := by
    intro k
    have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal ((max r 0) ^ p)) :=
      ENNReal.continuous_ofReal.comp
        ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp0.le)
    have hEq : (fun t ↦ ENNReal.ofReal (‖(f (k + 1) : T → W) t - (f k : T → W) t‖ ^ p)) =
        fun t ↦ ENNReal.ofReal ((max ‖(f (k + 1) : T → W) t - (f k : T → W) t‖ 0) ^ p) := by
      ext t; rw [max_eq_left (norm_nonneg _)]
    rw [hEq]
    exact hcont.measurable.comp_aemeasurable
      (((f (k + 1)).aestronglyMeasurable.sub (f k).aestronglyMeasurable).norm.aemeasurable)
  have h_step_le : ∀ k,
      (∫⁻ t, ENNReal.ofReal (‖(f (k + 1) : T → W) t - (f k : T → W) t‖ ^ p) ∂μ) ≤
        ENNReal.ofReal (B k) := by
    intro k
    have hdist : N ((u (k + 1)).val - (u k).val) < B k := hu k (k + 1) k (Nat.le_succ k) le_rfl
    have hfin : (∫⁻ t, ENNReal.ofReal (‖((f (k + 1) - f k : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ) <
        ⊤ := ((u (k + 1)).val - (u k).val).2
    have hlt_enn : (∫⁻ t, ENNReal.ofReal (‖((f (k + 1) - f k : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ) <
        ENNReal.ofReal (B k) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).2 hdist
    have hae : ∀ᵐ t ∂μ,
        ENNReal.ofReal (‖(f (k + 1) : T → W) t - (f k : T → W) t‖ ^ p) =
          ENNReal.ofReal (‖((f (k + 1) - f k : T →ₘ[μ] W) : T → W) t‖ ^ p) := by
      filter_upwards [AEEqFun.coeFn_sub (f (k + 1)) (f k)] with t ht
      rw [ht, Pi.sub_apply]
    rw [lintegral_congr_ae hae]
    exact hlt_enn.le
  have h_tsum_lt :
      (∫⁻ t, (∑' k : ℕ, ENNReal.ofReal
        (‖(f (k + 1) : T → W) t - (f k : T → W) t‖ ^ p)) ∂μ) < ⊤ := by
    rw [lintegral_tsum h_step_meas]
    have hsum_B : Summable B := summable_geometric_two
    have hB_enn : (∑' k : ℕ, ENNReal.ofReal (B k)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hB_pos k).le) hsum_B]
      exact ENNReal.ofReal_lt_top
    exact (CompleteLattice.summable.tsum_le_tsum h_step_le CompleteLattice.summable).trans_lt hB_enn
  have h_ae_fin : ∀ᵐ t ∂μ,
      (∑' k : ℕ, ENNReal.ofReal (‖(f (k + 1) : T → W) t - (f k : T → W) t‖ ^ p)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum h_step_meas) h_tsum_lt.ne
  have h_ae_cauchy : ∀ᵐ t ∂μ, CauchySeq (fun n ↦ (f n : T → W) t) := by
    filter_upwards [h_ae_fin] with t ht_fin
    let a : ℕ → ℝ := fun k ↦ ‖(f (k + 1) : T → W) t - (f k : T → W) t‖
    have ha_nn : ∀ k, 0 ≤ a k := fun _ ↦ norm_nonneg _
    have h_sum_p : Summable (fun k ↦ a k ^ p) := by
      refine summable_of_sum_le (fun k ↦ Real.rpow_nonneg (ha_nn k) p) (c := (∑' k : ℕ,
        ENNReal.ofReal (a k ^ p)).toReal) fun s ↦ ?_
      have hle_s : (∑ k ∈ s, ENNReal.ofReal (a k ^ p)) ≤ ∑' k : ℕ, ENNReal.ofReal (a k ^ p) :=
        sum_le_tsum s
      have htr := ENNReal.toReal_mono ht_fin.ne hle_s
      rwa [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Real.rpow_nonneg (ha_nn k) p),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha_nn k) p)] at htr
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h_sum_p.tendsto_atTop_zero (Iio_mem_nhds zero_lt_one))
    have h_le_shift : ∀ j : ℕ, a (j + K) ≤ a (j + K) ^ p := by
      intro j
      have hlt1 : a (j + K) ^ p < 1 := hK (j + K) (Nat.le_add_left K j)
      have ha_le1 : a (j + K) ≤ 1 := by
        by_contra! hgt1
        exact not_le_of_gt hlt1 (Real.one_le_rpow hgt1.le hp0.le)
      rcases eq_or_lt_of_le (ha_nn (j + K)) with h0 | hpos
      · simp [← h0, Real.zero_rpow hp0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos ha_le1 hp1
    have h_sum_a_shift : Summable (fun j ↦ a (j + K)) :=
      Summable.of_nonneg_of_le (fun j ↦ ha_nn (j + K)) h_le_shift
        ((summable_nat_add_iff K).2 h_sum_p)
    have h_sum_a : Summable a := (summable_nat_add_iff K).1 h_sum_a_shift
    exact cauchySeq_of_summable_dist (by
      refine h_sum_a.congr fun k ↦ ?_
      rw [dist_eq_norm, norm_sub_rev])
  let g_raw : T → W := fun t ↦ limUnder atTop (fun n ↦ (f n : T → W) t)
  have hg_tend : ∀ᵐ t ∂μ, Tendsto (fun n ↦ (f n : T → W) t) atTop (𝓝 (g_raw t)) := by
    filter_upwards [h_ae_cauchy] with t ht
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete ht
    dsimp [g_raw]
    rwa [hw.limUnder_eq]
  have hg_aesm : AEStronglyMeasurable g_raw μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (f n).aestronglyMeasurable) hg_tend
  let g_ae : T →ₘ[μ] W := AEEqFun.mk g_raw hg_aesm
  have hg_ae_tend : ∀ᵐ t ∂μ, Tendsto (fun n ↦ (f n : T → W) t) atTop (𝓝 ((g_ae : T → W) t)) := by
    filter_upwards [hg_tend, AEEqFun.coeFn_mk g_raw hg_aesm] with t ht hmk
    rwa [hmk]
  have h_fatou : ∀ (M m : ℕ), M ≤ m →
      (∫⁻ t, ENNReal.ofReal (‖((f m - g_ae : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ) ≤
        ENNReal.ofReal (B M) := by
    intro M m hm
    have hall_sub : ∀ᵐ t ∂μ, ∀ n : ℕ,
        ((f m - f n : T →ₘ[μ] W) : T → W) t = (f m : T → W) t - (f n : T → W) t := by
      rw [ae_all_iff]; intro n; exact AEEqFun.coeFn_sub (f m) (f n)
    have hae_liminf : ∀ᵐ t ∂μ,
        ENNReal.ofReal (‖((f m - g_ae : T →ₘ[μ] W) : T → W) t‖ ^ p) =
          atTop.liminf (fun n ↦
            ENNReal.ofReal (‖((f m - f n : T →ₘ[μ] W) : T → W) t‖ ^ p)) := by
      filter_upwards [hg_ae_tend, AEEqFun.coeFn_sub (f m) g_ae, hall_sub] with t ht hmg hmn
      have hcont : Continuous (fun w : W ↦ ENNReal.ofReal (‖(f m : T → W) t - w‖ ^ p)) := by
        have hc2 : Continuous (fun w : W ↦ (max ‖(f m : T → W) t - w‖ 0) ^ p) :=
          ((continuous_const.sub continuous_id).norm.max continuous_const).rpow_const
            fun _ ↦ Or.inr hp0.le
        refine (ENNReal.continuous_ofReal.comp hc2).congr fun w ↦ ?_
        dsimp; rw [max_eq_left (norm_nonneg _)]
      have hlim := (hcont.tendsto ((g_ae : T → W) t)).comp ht
      have hlim' : Tendsto (fun n ↦ ENNReal.ofReal (‖((f m - f n : T →ₘ[μ] W) : T → W) t‖ ^ p))
          atTop (𝓝 (ENNReal.ofReal (‖((f m - g_ae : T →ₘ[μ] W) : T → W) t‖ ^ p))) := by
        rw [hmg, Pi.sub_apply]
        exact hlim.congr fun n ↦ by dsimp; rw [hmn n]
      exact hlim'.liminf_eq.symm
    calc
      (∫⁻ t, ENNReal.ofReal (‖((f m - g_ae : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ)
        = ∫⁻ t, atTop.liminf (fun n ↦
            ENNReal.ofReal (‖((f m - f n : T →ₘ[μ] W) : T → W) t‖ ^ p)) ∂μ :=
          lintegral_congr_ae hae_liminf
      _ ≤ atTop.liminf (fun n ↦
            ∫⁻ t, ENNReal.ofReal (‖((f m - f n : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ) :=
          lintegral_liminf_le' fun n ↦ aemeasurable_ofReal_norm_rpow μ hp0 (f m - f n)
      _ ≤ ENNReal.ofReal (B M) := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
          have h_ev : ∀ᶠ n in atTop,
              (∫⁻ t, ENNReal.ofReal (‖((f m - f n : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ) ≤
                ENNReal.ofReal (B M) := by
            filter_upwards [eventually_ge_atTop M] with n hn
            have hdist : N ((u m).val - (u n).val) < B M := hu M m n hm hn
            have hfin : (∫⁻ t, ENNReal.ofReal
                (‖((f m - f n : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ) < ⊤ :=
              ((u m).val - (u n).val).2
            exact ((ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).2 hdist).le
          obtain ⟨n, hn1, hn2⟩ := (hb.and h_ev).exists
          exact hn1.trans hn2
  have hf0_sub_mem : f 0 - g_ae ∈ riedrichLpSubmodule 𝕜 μ W hp0 hp1 :=
    (h_fatou 0 0 le_rfl).trans_lt ENNReal.ofReal_lt_top
  have hg_mem : g_ae ∈ riedrichLpSubmodule 𝕜 μ W hp0 hp1 := by
    have heq : g_ae = f 0 - (f 0 - g_ae) := by abel
    rw [heq]
    exact (riedrichLpSubmodule 𝕜 μ W hp0 hp1).sub_mem (u 0).val.2 hf0_sub_mem
  refine ⟨WithFNorm.ofVal ⟨g_ae, hg_mem⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).eventually (Iio_mem_nhds hε))
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [WithFNorm.dist_eq]
  have hle_enn := h_fatou M m hm
  have hfin_m : (∫⁻ t, ENNReal.ofReal (‖((f m - g_ae : T →ₘ[μ] W) : T → W) t‖ ^ p) ∂μ) < ⊤ :=
    hle_enn.trans_lt ENNReal.ofReal_lt_top
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_ofReal (hB_pos M).le] at htr
  exact htr.trans_lt (hM M le_rfl)

/-- For `0 < p ≤ 1`, Riedrich $L^p(T, \mu; W)$ satisfies `IsFAdmissible 𝕜 μ W`. -/
theorem isFAdmissible_riedrichLp (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsFAdmissible 𝕜 μ W (riedrichLpSubmodule 𝕜 μ W hp0 hp1)
      (riedrichLpFNorm 𝕜 μ W hp0 hp1) := by
  have h_ind_int : ∀ {A : Set T} (hA : MeasurableSet A) (w : W),
      (∫⁻ t, ENNReal.ofReal (‖(aeIndicator μ A hA w : T → W) t‖ ^ p) ∂μ) =
        ENNReal.ofReal (‖w‖ ^ p) * μ A := by
    intro A hA w
    have hae : ∀ᵐ t ∂μ, ENNReal.ofReal (‖(aeIndicator μ A hA w : T → W) t‖ ^ p) =
        A.indicator (fun _ ↦ ENNReal.ofReal (‖w‖ ^ p)) t := by
      filter_upwards [aeIndicator_coeFn μ A hA w] with t ht
      by_cases hmem : t ∈ A <;> simp [ht, hmem, Real.zero_rpow hp0.ne']
    rw [lintegral_congr_ae hae, lintegral_indicator hA, setLIntegral_const]
  refine
    { simple_le := ?_
      solid := ?_
      tendsto_indicator_of_norm := ?_
      tendsto_indicator_iff_measure := ?_
      tendsto_of_ae_tendsto := ?_ }
  · rw [simpleFiniteSupport_def, Submodule.span_le]
    rintro g ⟨A, hA, hμA, w, rfl⟩
    rw [SetLike.mem_coe, mem_riedrichLpSubmodule_iff, h_ind_int hA w]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμA
  · intro f g hfg
    have hae : ∀ᵐ t ∂μ, ENNReal.ofReal (‖f t‖ ^ p) ≤ ENNReal.ofReal (‖(g : T →ₘ[μ] W) t‖ ^ p) := by
      filter_upwards [hfg] with t ht
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ht hp0.le)
    have hle := lintegral_mono_ae hae
    exact ⟨hle.trans_lt g.2, ENNReal.toReal_mono g.2.ne hle⟩
  · intro A hA hμA w hw
    have h_eq : ∀ n, riedrichLpFNorm 𝕜 μ W hp0 hp1 ⟨aeIndicator μ A hA (w n),
        (by
          rw [mem_riedrichLpSubmodule_iff, h_ind_int hA (w n)]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμA)⟩ =
        ‖w n‖ ^ p * (μ A).toReal := by
      intro n
      rw [riedrichLpFNorm_apply, Subtype.coe_mk, h_ind_int hA (w n), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) p)]
    simp_rw [h_eq]
    have h_pow : Tendsto (fun n ↦ ‖w n‖ ^ p) atTop (𝓝 0) := by
      have hcont : Tendsto (fun u : ℝ ↦ u ^ p) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hp0.ne'] using
          (Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto
      exact hcont.comp hw
    simpa [zero_mul] using h_pow.mul_const (μ A).toReal
  · intro A hA hμA w hw
    have hw_pos : 0 < ‖w‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 hw) p
    have h_eq : ∀ n, riedrichLpFNorm 𝕜 μ W hp0 hp1 ⟨aeIndicator μ (A n) (hA n) w,
        (by
          rw [mem_riedrichLpSubmodule_iff, h_ind_int (hA n) w]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμA n))⟩ =
        ‖w‖ ^ p * (μ (A n)).toReal := by
      intro n
      rw [riedrichLpFNorm_apply, Subtype.coe_mk, h_ind_int (hA n) w, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hw_pos.le]
    simp_rw [h_eq]
    constructor
    · intro h_tend
      have h_toReal : Tendsto (fun n ↦ (μ (A n)).toReal) atTop (𝓝 0) := by
        simpa [inv_mul_cancel_left₀ hw_pos.ne'] using h_tend.const_mul (‖w‖ ^ p)⁻¹
      have h_ofReal := ENNReal.tendsto_ofReal h_toReal
      rw [ENNReal.ofReal_zero] at h_ofReal
      exact h_ofReal.congr fun n ↦ ENNReal.ofReal_toReal (hμA n).ne
    · intro hμ_tend
      have h_toReal : Tendsto (fun n ↦ (μ (A n)).toReal) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ (μ (A n)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hμ_tend
        rwa [ENNReal.toReal_zero] at h1
      simpa [mul_zero] using h_toReal.const_mul (‖w‖ ^ p)
  · intro f fn hae hdom
    let bound : T → ℝ≥0∞ :=
      fun t ↦ ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (‖(f.1 : T → W) t‖ ^ p)
    have h_bound_ne_top : (∫⁻ t, bound t ∂μ) ≠ ⊤ := by
      dsimp [bound]
      rw [lintegral_const_mul'' _ (aemeasurable_ofReal_norm_rpow μ hp0 f.1)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.2.ne
    have h_meas : ∀ n,
        AEMeasurable (fun t ↦ ENNReal.ofReal (‖((fn n - f).1 : T → W) t‖ ^ p)) μ :=
      fun n ↦ aemeasurable_ofReal_norm_rpow μ hp0 (fn n - f).1
    have h_dom_n : ∀ n,
        (fun t ↦ ENNReal.ofReal (‖((fn n - f).1 : T → W) t‖ ^ p)) ≤ᵐ[μ] bound := by
      intro n
      filter_upwards [AEEqFun.coeFn_sub (fn n).1 f.1, hdom n] with t hsub hd
      dsimp [bound]
      have h1 : ‖((fn n - f).1 : T → W) t‖ ≤ 2 * ‖(f.1 : T → W) t‖ := by
        rw [Submodule.coe_sub, hsub, Pi.sub_apply]
        calc
          ‖((fn n).1 : T → W) t - (f.1 : T → W) t‖
            ≤ ‖((fn n).1 : T → W) t‖ + ‖(f.1 : T → W) t‖ := norm_sub_le _ _
          _ ≤ ‖(f.1 : T → W) t‖ + ‖(f.1 : T → W) t‖ := add_le_add hd le_rfl
          _ = 2 * ‖(f.1 : T → W) t‖ := by ring
      have hrp : ‖((fn n - f).1 : T → W) t‖ ^ p ≤ 2 ^ p * ‖(f.1 : T → W) t‖ ^ p :=
        (Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le).trans_eq
          (Real.mul_rpow zero_le_two (norm_nonneg _))
      exact (ENNReal.ofReal_le_ofReal hrp).trans_eq
        (ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two p))
    have h_lim_ae : ∀ᵐ t ∂μ,
        Tendsto (fun n ↦ ENNReal.ofReal (‖((fn n - f).1 : T → W) t‖ ^ p)) atTop (𝓝 0) := by
      have hall_sub : ∀ᵐ t ∂μ, ∀ n : ℕ,
          ((fn n - f).1 : T → W) t = ((fn n).1 : T → W) t - (f.1 : T → W) t := by
        rw [ae_all_iff]; intro n; exact AEEqFun.coeFn_sub (fn n).1 f.1
      filter_upwards [hae, hall_sub] with t ht hsub
      have h_diff0 : Tendsto (fun n ↦ ‖((fn n - f).1 : T → W) t‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ ((fn n).1 : T → W) t - (f.1 : T → W) t) atTop (𝓝 0) := by
          simpa using ht.sub_const ((f.1 : T → W) t)
        simpa using (h1.congr fun n ↦ (hsub n).symm).norm
      have h_rpow0 : Tendsto (fun u : ℝ ↦ ENNReal.ofReal (u ^ p)) (𝓝 0) (𝓝 0) := by
        have hc : Tendsto (fun u : ℝ ↦ u ^ p) (𝓝 0) (𝓝 0) := by
          simpa [Real.zero_rpow hp0.ne'] using
            (Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto
        simpa using ENNReal.tendsto_ofReal hc
      exact h_rpow0.comp h_diff0
    have h_lint_zero : Tendsto
        (fun n ↦ ∫⁻ t, ENNReal.ofReal (‖((fn n - f).1 : T → W) t‖ ^ p) ∂μ) atTop (𝓝 0) := by
      simpa using tendsto_lintegral_of_dominated_convergence' bound h_meas h_dom_n
        h_bound_ne_top h_lim_ae
    change Tendsto
      (fun n ↦ (∫⁻ t, ENNReal.ofReal (‖((fn n - f).1 : T → W) t‖ ^ p) ∂μ).toReal) atTop (𝓝 0)
    have h1 : Tendsto
        (fun n ↦ (∫⁻ t, ENNReal.ofReal (‖((fn n - f).1 : T → W) t‖ ^ p) ∂μ).toReal)
        atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_lint_zero
    rwa [ENNReal.toReal_zero] at h1

/-- For `0 < p ≤ 1`, $\sigma$-finite `μ`, and Banach codomain `W`, Riedrich $L^p(T, \mu; W)$ is
Klee admissible. -/
theorem isAdmissibleSpace_riedrichLp (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SigmaFinite μ] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [CompleteSpace W] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsAdmissibleSpace 𝕜 (WithFNorm (riedrichLpFNorm 𝕜 μ W hp0 hp1)) :=
  isAdmissibleSpace_of_isFAdmissible (isFAdmissible_riedrichLp 𝕜 μ W hp0 hp1)

/-! #### Concrete Non-Locally-Convex Fréchet Witness: $L^{1/2}([0, 1])$ -/

/-- Lebesgue measure restricted to `[0, 1] ⊆ ℝ`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc 0 1)

instance instIsFiniteMeasureUnitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := by
  unfold unitIntervalMeasure
  have : Fact (volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
  infer_instance

/-- Concrete `L^{1/2}([0, 1]; ℝ)` submodule inside `ℝ →ₘ[unitIntervalMeasure] ℝ`. -/
noncomputable abbrev riedrichHalfSubmodule :
    Submodule ℝ (ℝ →ₘ[unitIntervalMeasure] ℝ) :=
  riedrichLpSubmodule ℝ unitIntervalMeasure ℝ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)

/-- Concrete `1/2`-homogeneous $F$-norm `f ↦ ∫_0^1 |f(t)|^{1/2} dt` on `riedrichHalfSubmodule`. -/
noncomputable abbrev riedrichHalfFNorm : FNorm ℝ riedrichHalfSubmodule :=
  riedrichLpFNorm ℝ unitIntervalMeasure ℝ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)

private lemma riedrichHalfFNorm_aeIndicator {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc 0 1) {c : ℝ} (hc : 0 ≤ c) :
    riedrichHalfFNorm ((isFAdmissible_riedrichLp ℝ unitIntervalMeasure ℝ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)).indicatorX A hA
        (measure_lt_top unitIntervalMeasure A) c) =
      c ^ (1 / 2 : ℝ) * (volume A).toReal := by
  have h_ae : ∀ᵐ t ∂unitIntervalMeasure,
      ENNReal.ofReal (‖(aeIndicator unitIntervalMeasure A hA c : ℝ → ℝ) t‖ ^ (1 / 2 : ℝ)) =
        A.indicator (fun _ ↦ ENNReal.ofReal (c ^ (1 / 2 : ℝ))) t := by
    filter_upwards [aeIndicator_coeFn unitIntervalMeasure A hA c] with t ht
    by_cases hmem : t ∈ A
    · simp [ht, hmem, Real.norm_eq_abs, abs_of_nonneg hc]
    · simp [ht, hmem]
  change (∫⁻ t, ENNReal.ofReal
      (‖(aeIndicator unitIntervalMeasure A hA c : ℝ → ℝ) t‖ ^ (1 / 2 : ℝ))
      ∂unitIntervalMeasure).toReal = c ^ (1 / 2 : ℝ) * (volume A).toReal
  rw [lintegral_congr_ae h_ae, lintegral_indicator hA, setLIntegral_const,
    unitIntervalMeasure, Measure.restrict_apply hA, Set.inter_eq_self_of_subset_left hsub,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc _)]

/-- The closed ball of radius `1 / 2` in `WithFNorm riedrichHalfFNorm` is not convex:
`χ_{[0, 1/2)}` and `χ_{[1/2, 1]}` both have $F$-norm `1 / 2`, whereas their midpoint
`(1 / 2) χ_{[0, 1]}` has $F$-norm `(1 / 2) ^ (1 / 2) > 1 / 2`. -/
theorem not_convex_closedBall_riedrichHalf :
    ¬ Convex ℝ (Metric.closedBall (0 : WithFNorm riedrichHalfFNorm) (1 / 2)) := by
  intro hconv
  let hAdm := isFAdmissible_riedrichLp ℝ unitIntervalMeasure ℝ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hA₁ : MeasurableSet (Set.Ico (0 : ℝ) (1 / 2)) := measurableSet_Ico
  have hA₂ : MeasurableSet (Set.Icc (1 / 2 : ℝ) 1) := measurableSet_Icc
  have hsub₁ : Set.Ico (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 :=
    fun x hx ↦ ⟨hx.1, hx.2.le.trans (by norm_num)⟩
  have hsub₂ : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc 0 1 :=
    fun x hx ↦ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1, hx.2⟩
  let x₁ : WithFNorm riedrichHalfFNorm :=
    WithFNorm.ofVal (hAdm.indicatorX (Set.Ico 0 (1 / 2)) hA₁
      (measure_lt_top unitIntervalMeasure _) 1)
  let x₂ : WithFNorm riedrichHalfFNorm :=
    WithFNorm.ofVal (hAdm.indicatorX (Set.Icc (1 / 2) 1) hA₂
      (measure_lt_top unitIntervalMeasure _) 1)
  have hx₁ : x₁ ∈ Metric.closedBall (0 : WithFNorm riedrichHalfFNorm) (1 / 2) := by
    rw [Metric.mem_closedBall, WithFNorm.dist_zero_right]
    change riedrichHalfFNorm
      (hAdm.indicatorX (Set.Ico 0 (1 / 2)) hA₁ (measure_lt_top unitIntervalMeasure _) 1) ≤ 1 / 2
    rw [riedrichHalfFNorm_aeIndicator hA₁ hsub₁ zero_le_one, Real.volume_Ico]
    norm_num
  have hx₂ : x₂ ∈ Metric.closedBall (0 : WithFNorm riedrichHalfFNorm) (1 / 2) := by
    rw [Metric.mem_closedBall, WithFNorm.dist_zero_right]
    change riedrichHalfFNorm
      (hAdm.indicatorX (Set.Icc (1 / 2) 1) hA₂ (measure_lt_top unitIntervalMeasure _) 1) ≤ 1 / 2
    rw [riedrichHalfFNorm_aeIndicator hA₂ hsub₂ zero_le_one, Real.volume_Icc]
    norm_num
  have hmid := hconv hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [Metric.mem_closedBall, WithFNorm.dist_zero_right] at hmid
  have hmid_eq : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂).val =
      hAdm.indicatorX (Set.Icc 0 1) measurableSet_Icc
        (measure_lt_top unitIntervalMeasure _) (1 / 2) := by
    ext1
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_add
        ((1 / 2 : ℝ) • aeIndicator unitIntervalMeasure (Set.Ico 0 (1 / 2)) hA₁ (1 : ℝ))
        ((1 / 2 : ℝ) • aeIndicator unitIntervalMeasure (Set.Icc (1 / 2) 1) hA₂ (1 : ℝ)),
      AEEqFun.coeFn_smul (1 / 2 : ℝ)
        (aeIndicator unitIntervalMeasure (Set.Ico 0 (1 / 2)) hA₁ (1 : ℝ)),
      AEEqFun.coeFn_smul (1 / 2 : ℝ)
        (aeIndicator unitIntervalMeasure (Set.Icc (1 / 2) 1) hA₂ (1 : ℝ)),
      aeIndicator_coeFn unitIntervalMeasure (Set.Ico 0 (1 / 2)) hA₁ (1 : ℝ),
      aeIndicator_coeFn unitIntervalMeasure (Set.Icc (1 / 2) 1) hA₂ (1 : ℝ),
      aeIndicator_coeFn unitIntervalMeasure (Set.Icc 0 1) measurableSet_Icc (1 / 2 : ℝ)]
      with t hadd hsm1 hsm2 hind1 hind2 hind_all
    change (((1 / 2 : ℝ) • aeIndicator unitIntervalMeasure (Set.Ico 0 (1 / 2)) hA₁ (1 : ℝ) +
        (1 / 2 : ℝ) • aeIndicator unitIntervalMeasure (Set.Icc (1 / 2) 1) hA₂ (1 : ℝ) :
          ℝ →ₘ[unitIntervalMeasure] ℝ) : ℝ → ℝ) t =
      (aeIndicator unitIntervalMeasure (Set.Icc 0 1) measurableSet_Icc (1 / 2 : ℝ) : ℝ → ℝ) t
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, hind1, hind2, hind_all]
    by_cases ht0 : 0 ≤ t
    · by_cases ht1 : t ≤ 1
      · rcases lt_or_ge t (1 / 2) with hlt | hge
        · have h1 : t ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨ht0, hlt⟩
          have h2 : t ∉ Set.Icc (1 / 2 : ℝ) 1 := fun h ↦ not_lt_of_ge h.1 hlt
          have hall : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem hall]
          norm_num
        · have h1 : t ∉ Set.Ico (0 : ℝ) (1 / 2) := fun h ↦ not_lt_of_ge hge h.2
          have h2 : t ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hge, ht1⟩
          have hall : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
          rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hall]
          norm_num
      · have h1 : t ∉ Set.Ico (0 : ℝ) (1 / 2) :=
          fun h ↦ ht1 (h.2.le.trans (by norm_num))
        have h2 : t ∉ Set.Icc (1 / 2 : ℝ) 1 := fun h ↦ ht1 h.2
        have hall : t ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ ht1 h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hall]
        norm_num
    · have h1 : t ∉ Set.Ico (0 : ℝ) (1 / 2) := fun h ↦ ht0 h.1
      have h2 : t ∉ Set.Icc (1 / 2 : ℝ) 1 :=
        fun h ↦ ht0 ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans h.1)
      have hall : t ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ ht0 h.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hall]
      norm_num
  rw [hmid_eq, riedrichHalfFNorm_aeIndicator measurableSet_Icc Subset.rfl (by norm_num),
    Real.volume_Icc] at hmid
  have h1 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 2 := by simpa using hmid
  have hlt : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    have hpow := Real.rpow_lt_rpow_of_exponent_gt
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using hpow
  linarith

/-- `WithFNorm riedrichHalfFNorm` (`L^{1/2}([0, 1])`) is not locally convex: no convex zero
neighborhood fits inside the unit $F$-norm ball. -/
theorem not_locallyConvexSpace_riedrichHalf :
    ¬ LocallyConvexSpace ℝ (WithFNorm riedrichHalfFNorm) := by
  intro hLC
  let E := WithFNorm riedrichHalfFNorm
  let hAdm := isFAdmissible_riedrichLp ℝ unitIntervalMeasure ℝ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hball1 : Metric.ball (0 : E) 1 ∈ 𝓝 (0 : E) := Metric.ball_mem_nhds 0 one_pos
  obtain ⟨S, ⟨hS_nhds, hS_conv⟩, hS_sub⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.1 hball1
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hS_nhds
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / δ ^ 2)
  let n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt : 4 / δ ^ 2 < n := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
  let I : Fin n → Set ℝ := fun j ↦ Set.Ico ((j : ℝ) / n) (((j : ℕ) + 1 : ℝ) / n)
  have hI_meas : ∀ j, MeasurableSet (I j) := fun _ ↦ measurableSet_Ico
  have hI_sub : ∀ j : Fin n, I j ⊆ Set.Icc 0 1 := by
    intro j x hx
    refine ⟨(div_nonneg (Nat.cast_nonneg j.1) hn_pos.le).trans hx.1, hx.2.le.trans ?_⟩
    rw [div_le_one hn_pos]
    exact_mod_cast j.is_lt
  let g : Fin n → E := fun j ↦
    WithFNorm.ofVal (hAdm.indicatorX (I j) (hI_meas j)
      (measure_lt_top unitIntervalMeasure _) (4 * (n : ℝ)))
  have hg_mem_S : ∀ j : Fin n, g j ∈ S := by
    intro j
    apply hδ_sub
    rw [Metric.mem_ball, WithFNorm.dist_zero_right]
    change riedrichHalfFNorm
      (hAdm.indicatorX (I j) (hI_meas j) (measure_lt_top unitIntervalMeasure _) (4 * (n : ℝ))) < δ
    rw [riedrichHalfFNorm_aeIndicator (hI_meas j) (hI_sub j) (by positivity),
      Real.volume_Ico]
    have hdiff : (((j : ℕ) + 1 : ℝ) / n) - ((j : ℝ) / n) = 1 / (n : ℝ) := by ring
    rw [hdiff, ENNReal.toReal_ofReal (by positivity)]
    have h4 : (4 * (n : ℝ)) ^ (1 / 2 : ℝ) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hn_pos.le]
      have h4_sqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        have hsq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        calc
          (4 : ℝ) ^ (1 / 2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [hsq]
          _ = (2 : ℝ) ^ ((2 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul zero_le_two 2 (1 / 2)).symm
          _ = 2 := by norm_num
      rw [h4_sqrt]
    rw [h4]
    have hprod_sq : (2 * (n : ℝ) ^ (1 / 2 : ℝ) * (1 / (n : ℝ))) ^ 2 = 4 / (n : ℝ) := by
      have hnsq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num
      calc
        (2 * (n : ℝ) ^ (1 / 2 : ℝ) * (1 / (n : ℝ))) ^ 2
          = 4 * ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
        _ = 4 * (n : ℝ) / (n : ℝ) ^ 2 := by rw [hnsq]
        _ = 4 / (n : ℝ) := by field_simp [hn_pos.ne']
    have hlt_sq : (2 * (n : ℝ) ^ (1 / 2 : ℝ) * (1 / (n : ℝ))) ^ 2 < δ ^ 2 := by
      rw [hprod_sq, div_lt_iff₀ hn_pos]
      have hmul := (div_lt_iff₀ (sq_pos_of_pos hδ)).1 hn_gt
      linarith
    nlinarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
  have hsum_mem : (∑ j : Fin n, ((n : ℝ)⁻¹) • g j) ∈ S := by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.succ_pos m⟩⟩
    refine hS_conv.sum_mem (t := Finset.univ) (fun _ _ ↦ inv_nonneg.2 hn_pos.le) ?_
      (fun j _ ↦ hg_mem_S j)
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_lt1 : (∑ j : Fin n, ((n : ℝ)⁻¹) • g j) ∈ Metric.ball (0 : E) 1 := hS_sub hsum_mem
  rw [Metric.mem_ball, WithFNorm.dist_zero_right] at hsum_lt1
  have hsum_eq : (∑ j : Fin n, ((n : ℝ)⁻¹) • g j).val =
      hAdm.indicatorX (Set.Ico 0 1) measurableSet_Ico
        (measure_lt_top unitIntervalMeasure _) 4 := by
    ext1
    have hval_sum : ∀ (s : Finset (Fin n)),
        (((∑ j ∈ s, ((n : ℝ)⁻¹) • g j).val : riedrichHalfSubmodule) :
          ℝ →ₘ[unitIntervalMeasure] ℝ) =
        ∑ j ∈ s, ((n : ℝ)⁻¹) • aeIndicator unitIntervalMeasure (I j) (hI_meas j) (4 * (n : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, WithFNorm.val_add, Submodule.coe_add, ih]
        rfl
    rw [hval_sum Finset.univ]
    have hsm_ind : ∀ j : Fin n,
        ((n : ℝ)⁻¹) • aeIndicator unitIntervalMeasure (I j) (hI_meas j) (4 * (n : ℝ)) =
          aeIndicator unitIntervalMeasure (I j) (hI_meas j) 4 := by
      intro j
      rw [← aeIndicator_smul]
      congr 1
      rw [smul_eq_mul]
      field_simp [hn_pos.ne']
    simp_rw [hsm_ind]
    apply AEEqFun.ext
    have hcoe_sum : ∀ (s : Finset (Fin n)),
        ((∑ j ∈ s, aeIndicator unitIntervalMeasure (I j) (hI_meas j) (4 : ℝ) :
          ℝ →ₘ[unitIntervalMeasure] ℝ) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
        fun t ↦ ∑ j ∈ s, (I j).indicator (fun _ ↦ (4 : ℝ)) t := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [AEEqFun.coeFn_zero (α := ℝ) (β := ℝ) (μ := unitIntervalMeasure)]
          with t ht
        simp [ht]
      | @insert a s ha ih =>
        filter_upwards [AEEqFun.coeFn_add
            (aeIndicator unitIntervalMeasure (I a) (hI_meas a) (4 : ℝ))
            (∑ j ∈ s, aeIndicator unitIntervalMeasure (I j) (hI_meas j) (4 : ℝ)),
          aeIndicator_coeFn unitIntervalMeasure (I a) (hI_meas a) (4 : ℝ), ih]
          with t hadd ha_ind hs_ind
        rw [Finset.sum_insert ha, hadd, Pi.add_apply, ha_ind, hs_ind, Finset.sum_insert ha]
    filter_upwards [hcoe_sum Finset.univ,
      aeIndicator_coeFn unitIntervalMeasure (Set.Ico 0 1) measurableSet_Ico (4 : ℝ)]
      with t hsum_t hind_t
    change ((∑ j : Fin n, aeIndicator unitIntervalMeasure (I j) (hI_meas j) (4 : ℝ) :
        ℝ →ₘ[unitIntervalMeasure] ℝ) : ℝ → ℝ) t =
      (aeIndicator unitIntervalMeasure (Set.Ico 0 1) measurableSet_Ico (4 : ℝ) : ℝ → ℝ) t
    rw [hsum_t, hind_t]
    by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have ht0 : 0 ≤ t * n := mul_nonneg ht.1 hn_pos.le
      let k : ℕ := ⌊t * (n : ℝ)⌋₊
      have hk_le : (k : ℝ) ≤ t * n := Nat.floor_le ht0
      have hk_lt_real : t * n < (k : ℝ) + 1 := Nat.lt_floor_add_one (t * n)
      have hk_lt_n : k < n := by
        by_contra! hge
        have : (n : ℝ) ≤ t * n := (Nat.cast_le.2 hge).trans hk_le
        have : 1 ≤ t := by nlinarith
        linarith [ht.2]
      let j₀ : Fin n := ⟨k, hk_lt_n⟩
      rw [Finset.sum_eq_single j₀]
      · have hmem_j₀ : t ∈ I j₀ := by
          refine ⟨(div_le_iff₀ hn_pos).2 hk_le, (lt_div_iff₀ hn_pos).2 hk_lt_real⟩
        simp [hmem_j₀]
      · intro j _ hj
        have hnot : t ∉ I j := by
          intro htj
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
          · have hle1 : ((j : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            have h1 : t < (k : ℝ) / n :=
              htj.2.trans_le (div_le_div_of_nonneg_right hle1 hn_pos.le)
            linarith [(div_le_iff₀ hn_pos).2 hk_le]
          · have hle1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            have h1 : ((k : ℝ) + 1) / n ≤ t :=
              (div_le_div_of_nonneg_right hle1 hn_pos.le).trans htj.1
            linarith [(lt_div_iff₀ hn_pos).2 hk_lt_real]
        simp [hnot]
      · intro hj₀
        exact False.elim (hj₀ (Finset.mem_univ j₀))
    · rw [Set.indicator_of_notMem ht]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : t ∉ I j := fun htj ↦ ht
        ⟨(div_nonneg (Nat.cast_nonneg j.1) hn_pos.le).trans htj.1,
          htj.2.trans_le ((div_le_one hn_pos).2 (by exact_mod_cast j.is_lt))⟩
      simp [hnot]
  rw [hsum_eq, riedrichHalfFNorm_aeIndicator measurableSet_Ico
    (fun x hx ↦ ⟨hx.1, hx.2.le⟩) (by norm_num), Real.volume_Ico] at hsum_lt1
  have h4_sqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    have hsq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    calc
      (4 : ℝ) ^ (1 / 2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [hsq]
      _ = (2 : ℝ) ^ ((2 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul zero_le_two 2 (1 / 2)).symm
      _ = 2 := by norm_num
  rw [h4_sqrt] at hsum_lt1
  norm_num at hsum_lt1

/-- Combined non-vacuity and sharpness witness on `([0, 1], Lebesgue)` at `p = 1 / 2`:
`riedrichHalfFNorm` is a complete Fréchet $F$-space, is $F$-admissible, is Klee admissible,
and is genuinely not locally convex. -/
theorem riedrichHalf_frechet_admissible_not_locallyConvex :
    IsFrechetFSpace riedrichHalfFNorm ∧
      IsFAdmissible ℝ unitIntervalMeasure ℝ riedrichHalfSubmodule riedrichHalfFNorm ∧
      IsAdmissibleSpace ℝ (WithFNorm riedrichHalfFNorm) ∧
      ¬ LocallyConvexSpace ℝ (WithFNorm riedrichHalfFNorm) :=
  ⟨isFrechetFSpace_riedrichLp ℝ unitIntervalMeasure ℝ (by norm_num) (by norm_num),
    isFAdmissible_riedrichLp ℝ unitIntervalMeasure ℝ (by norm_num) (by norm_num),
    isAdmissibleSpace_riedrichLp ℝ unitIntervalMeasure ℝ (by norm_num) (by norm_num),
    not_locallyConvexSpace_riedrichHalf⟩

end RiedrichLp

end Papers.arxiv_2112_00349
