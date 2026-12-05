module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachScale
public import Papers.arxiv_2107_11875.Series

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Generalized Lipschitz Integral and Matrix Operators on Weighted $L^p$ Scales

This file formalizes Section 8 of `arXiv:2107.11875v2`, establishing generalized
Lipschitz membership $\mathcal{GL}_q(\mathfrak{B})$ and diagonal blow-up on exponentially weighted
$L^p$ Banach scales ($p > 1$).

## Source correspondence

- **Example 1** ($B_\alpha = L^p(\mathbb{R}, e^{-\alpha|x|}\,dx)$): `weightedLebesgueMeasure`,
  `weightedLpScale`.
- **Condition 27**: `IsExpPolyIntegralKernelBound`, `IsExpPolyIntegralKernel`.
- **Remark 28** (diagonal growth and $B_\alpha$-unboundedness):
  `weightedIntegralOp_unbounded_diagonal`.
- **Proposition 29 and Remark 30**: `weightedIntegralRaw`, `weightedIntegralLipConst`,
  `weightedIntegralOp`, `weightedIntegralOp_hasGeneralizedLipschitzConst_sharp` ($q = 1/\delta$),
  `weightedIntegralOp_hasGeneralizedLipschitzConst_subquadratic` ($q = (p - 1)/\delta$),
  `weightedIntegralOp_hasGeneralizedLipschitzConst_paper` ($q = (p - 1)/(p\delta)$), and
  `weightedIntegralOp_exponent_bounds`.
- **Example 2** ($B_\alpha = \ell^p(\mathbb{Z}, e^{-\alpha|k|})$): `weightedIntMeasure`,
  `weightedSeqLpScale`, `IsExpPolyMatrixBound`, `IsExpPolyMatrix`, `weightedMatrixRaw`,
  `weightedMatrixLipConst`, `weightedMatrixOp`,
  `weightedMatrixOp_hasGeneralizedLipschitzConst_sharp` ($q = 1/\delta$),
  `weightedMatrixOp_hasGeneralizedLipschitzConst_subquadratic` ($q = (p - 1)/\delta$),
  `weightedMatrixOp_hasGeneralizedLipschitzConst_paper` ($q = (p - 1)/(p\delta)$), and
  `weightedMatrixOp_diagonal_unbounded`.

## Formalization notes

- In Proposition 29, bounding $\int_{\mathbb{R}} (1 + |y|)^{\theta\delta}
  e^{-(\theta/p)(\beta - \alpha)|y|}\,dy \le C (\beta - \alpha)^{-\theta\delta}$ and taking
  the $1/\theta$-th power in Hölder's inequality yields $(\beta - \alpha)^{-\delta}$ (not
  $(\beta - \alpha)^{-\theta\delta}$), and taking the $p$-th root of $\|Au\|_{B_\beta}^p$
  therefore gives the sharp generalized Lipschitz exponent $q = 1/\delta$
  (`weightedIntegralOp_hasGeneralizedLipschitzConst_sharp`,
  `weightedMatrixOp_hasGeneralizedLipschitzConst_sharp`). Because $p > 1$ implies
  $0 < (p - 1)/(p\delta) < 1/\delta$, the paper's stated exponent $q = (p - 1)/(p\delta)$
  still holds unconditionally via exponent monotonicity `HasGeneralizedLipschitzConst.mono_exp`
  (`weightedIntegralOp_hasGeneralizedLipschitzConst_paper`,
  `weightedMatrixOp_hasGeneralizedLipschitzConst_paper`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2107_11875

/-! ### 1. Weighted Measure Scales and Unified Exponential-Polynomial Kernel Calculus -/

lemma fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩

/-- Exponentially weighted measure `μ₀.withDensity (fun x ↦ ENNReal.ofReal (exp (-α * w x)))`. -/
noncomputable abbrev expWeightedMeasure {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) (w : X → ℝ) (α : ℝ) : Measure X :=
  μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-α * w x)))

lemma expWeightedMeasure_mono {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {α β : ℝ} (h : α ≤ β) :
    expWeightedMeasure μ₀ w β ≤ expWeightedMeasure μ₀ w α :=
  withDensity_mono (Eventually.of_forall fun x ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (hw x))))

lemma ae_expWeightedMeasure_eq {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {w : X → ℝ} (hwm : Measurable w) (α : ℝ) :
    ae (expWeightedMeasure μ₀ w α) = ae μ₀ := by
  ext s
  change (∀ᵐ x ∂expWeightedMeasure μ₀ w α, x ∈ s) ↔ ∀ᵐ x ∂μ₀, x ∈ s
  rw [expWeightedMeasure, ae_withDensity_iff (by fun_prop)]
  exact eventually_congr (Eventually.of_forall fun x ↦
    imp_iff_right (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

lemma weightedLp_ext_ae {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {w : X → ℝ} (hwm : Measurable w) {p α : ℝ}
    {u v : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α)}
    (h : (u : X → ℝ) =ᵐ[μ₀] (v : X → ℝ)) : u = v := by
  rw [Lp.ext_iff, ae_expWeightedMeasure_eq hwm α]; exact h

/-- Contractive continuous linear embedding between exponentially weighted `L^p` spaces. -/
@[expose] noncomputable def expWeightedLpEmbed {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hwm : Measurable w)
    {p α β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (h : α ≤ β) :
    MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α) →L[ℝ]
      MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w β) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).mono_measure (expWeightedMeasure_mono hw h)).toLp u
      map_add' := fun u v ↦ weightedLp_ext_ae hwm <| by
        have h1 := ((Lp.memLp (u + v)).mono_measure (expWeightedMeasure_mono hw h)).coeFn_toLp
        have h2 := ((Lp.memLp u).mono_measure (expWeightedMeasure_mono hw h)).coeFn_toLp
        have h3 := ((Lp.memLp v).mono_measure (expWeightedMeasure_mono hw h)).coeFn_toLp
        have hadd := Lp.coeFn_add u v
        have hadd' := Lp.coeFn_add
          (((Lp.memLp u).mono_measure (expWeightedMeasure_mono hw h)).toLp u)
          (((Lp.memLp v).mono_measure (expWeightedMeasure_mono hw h)).toLp v)
        rw [ae_expWeightedMeasure_eq hwm α] at hadd
        rw [ae_expWeightedMeasure_eq hwm β] at h1 h2 h3 hadd'
        exact h1.trans (hadd.trans (hadd'.trans (h2.add h3)).symm)
      map_smul' := fun c u ↦ weightedLp_ext_ae hwm <| by
        have h1 := ((Lp.memLp (c • u)).mono_measure (expWeightedMeasure_mono hw h)).coeFn_toLp
        have h2 := ((Lp.memLp u).mono_measure (expWeightedMeasure_mono hw h)).coeFn_toLp
        have hsm := Lp.coeFn_smul c u
        have hsm' := Lp.coeFn_smul c
          (((Lp.memLp u).mono_measure (expWeightedMeasure_mono hw h)).toLp u)
        rw [ae_expWeightedMeasure_eq hwm α] at hsm
        rw [ae_expWeightedMeasure_eq hwm β] at h1 h2 hsm'
        exact h1.trans (hsm.trans (hsm'.trans (h2.mono fun _ hx ↦ by simp [hx])).symm) }
    1 fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae ((Lp.memLp u).mono_measure (expWeightedMeasure_mono hw h)).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_mono_measure _ (expWeightedMeasure_mono hw h))

lemma expWeightedLpEmbed_ae {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hwm : Measurable w)
    {p α β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (h : α ≤ β)
    (u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α)) :
    (expWeightedLpEmbed hw hwm h u : X → ℝ) =ᵐ[μ₀] (u : X → ℝ) := by
  rw [← ae_expWeightedMeasure_eq hwm β]
  exact ((Lp.memLp u).mono_measure (expWeightedMeasure_mono hw h)).coeFn_toLp

/-- General exponentially weighted `L^p(μ₀, e^{-α w})` Banach scale on `[a, b]`. -/
@[expose] noncomputable def expWeightedLpScale {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hwm : Measurable w)
    (a b p : ℝ) (hp : 1 ≤ p) : NormedSpace.BanachScale a b :=
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  { space := fun α ↦ MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α.1)
    normedAddCommGroup := fun _ ↦ inferInstance
    normedSpace := fun _ ↦ inferInstance
    completeSpace := fun _ ↦ inferInstance
    embed := fun h ↦ expWeightedLpEmbed hw hwm (Subtype.coe_le_coe.mpr h)
    embed_refl := fun _ ↦ ContinuousLinearMap.ext fun u ↦
      weightedLp_ext_ae hwm (expWeightedLpEmbed_ae hw hwm (le_refl _) u)
    embed_comp := fun {α β γ} h₁ h₂ ↦ ContinuousLinearMap.ext fun u ↦ weightedLp_ext_ae hwm <|
      (expWeightedLpEmbed_ae hw hwm (Subtype.coe_le_coe.mpr h₂) _).trans
        ((expWeightedLpEmbed_ae hw hwm (Subtype.coe_le_coe.mpr h₁) u).trans
          (expWeightedLpEmbed_ae hw hwm (Subtype.coe_le_coe.mpr (h₁.trans h₂)) u).symm)
    embed_injective := fun {α β} h u v huv ↦ weightedLp_ext_ae hwm <| by
      have h1 : (expWeightedLpEmbed hw hwm (Subtype.coe_le_coe.mpr h) u : X → ℝ) =ᵐ[μ₀]
          expWeightedLpEmbed hw hwm (Subtype.coe_le_coe.mpr h) v := by rw [huv]
      exact (expWeightedLpEmbed_ae hw hwm (Subtype.coe_le_coe.mpr h) u).symm.trans
        (h1.trans (expWeightedLpEmbed_ae hw hwm (Subtype.coe_le_coe.mpr h) v))
    norm_embed_le := fun {α β} h u ↦
      ((expWeightedLpEmbed hw hwm (Subtype.coe_le_coe.mpr h)).le_opNorm u).trans
        (mul_le_of_le_one_left (norm_nonneg u) (LinearMap.mkContinuous_norm_le _ zero_le_one _)) }

@[simp]
theorem expWeightedLpScale_space {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hwm : Measurable w)
    (a b p : ℝ) (hp : 1 ≤ p) (α : Set.Icc a b) :
    (expWeightedLpScale μ₀ hw hwm a b p hp).space α =
      MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α.1) := rfl

private noncomputable def expWeightedLinearOp {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {w : X → ℝ} (hwm : Measurable w) {p α β C : ℝ}
    (hFact : Fact (1 ≤ ENNReal.ofReal p)) (T_raw : (X → ℝ) → (X → ℝ))
    (hMem : ∀ u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α),
      MemLp (T_raw u) (ENNReal.ofReal p) (expWeightedMeasure μ₀ w β))
    (hAdd : ∀ u v : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α),
      T_raw (u + v : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α)) =ᵐ[μ₀]
        T_raw u + T_raw v)
    (hSmul : ∀ (c : ℝ) (u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α)),
      T_raw (c • u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α)) =ᵐ[μ₀]
        c • T_raw u)
    (hBound : ∀ u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α),
      ‖(hMem u).toLp (T_raw u)‖ ≤ C * ‖u‖) :
    MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α) →L[ℝ]
      MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w β) :=
  let := hFact
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hMem u).toLp (T_raw u)
      map_add' := fun u v ↦ weightedLp_ext_ae hwm <| by
        have h1 := (hMem (u + v)).coeFn_toLp; have h2 := (hMem u).coeFn_toLp
        have h3 := (hMem v).coeFn_toLp
        have hadd := Lp.coeFn_add ((hMem u).toLp (T_raw u)) ((hMem v).toLp (T_raw v))
        rw [ae_expWeightedMeasure_eq hwm β] at h1 h2 h3 hadd
        exact h1.trans ((hAdd u v).trans (hadd.trans (h2.add h3)).symm)
      map_smul' := fun c u ↦ weightedLp_ext_ae hwm <| by
        have h1 := (hMem (c • u)).coeFn_toLp; have h2 := (hMem u).coeFn_toLp
        have hsm := Lp.coeFn_smul c ((hMem u).toLp (T_raw u))
        rw [ae_expWeightedMeasure_eq hwm β] at h1 h2 hsm
        exact h1.trans ((hSmul c u).trans (hsm.trans (h2.mono fun _ hx ↦ by simp [hx])).symm) }
    C hBound

private lemma memLp_expWeightedMeasure_iff {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {w : X → ℝ} (hwm : Measurable w) {p α : ℝ} (hp : 1 ≤ p)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ₀) :
    MemLp f (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α) ↔
      Integrable (fun x ↦ |f x| ^ p * Real.exp (-α * w x)) μ₀ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hf' : AEStronglyMeasurable f (expWeightedMeasure μ₀ w α) := by
    rwa [AEStronglyMeasurable, ae_expWeightedMeasure_eq hwm]
  rw [← integrable_norm_rpow_iff hf' (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp_pos.le,
    integrable_withDensity_iff (by fun_prop) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma norm_rpow_expWeightedLp_eq_integral {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {w : X → ℝ} (hwm : Measurable w) {p α : ℝ} (hp : 1 ≤ p)
    (u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (expWeightedMeasure μ₀ w α)) :
    ‖u‖ ^ p = ∫ x, |u x| ^ p * Real.exp (-α * w x) ∂μ₀ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hwd : expWeightedMeasure μ₀ w α =
      μ₀.withDensity (fun x ↦ ((Real.exp (-α * w x)).toNNReal : ℝ≥0∞)) :=
    withDensity_congr_ae (Eventually.of_forall fun _ ↦
      (ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le).trans
        (by congr 1; ext; simp [(Real.exp_pos _).le]))
  have hint_wd :
      (∫ x, ‖(u : X → ℝ) x‖ ^ p ∂expWeightedMeasure μ₀ w α) =
        ∫ x, ‖(u : X → ℝ) x‖ ^ p ∂
          (μ₀.withDensity fun x ↦ ((Real.exp (-α * w x)).toNNReal : ℝ≥0∞)) := by
    congr 1
  rw [Lp.norm_def,
    (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp_pos.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ hp_pos.ne',
    Real.rpow_one, hint_wd, integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le]
  simp only [Real.norm_eq_abs, smul_eq_mul, mul_comm]

private lemma holderConjugate_ennreal_ofReal {θ p : ℝ} (hθp : θ.HolderConjugate p) :
    ENNReal.HolderConjugate (ENNReal.ofReal θ) (ENNReal.ofReal p) where
  inv_add_inv_eq_inv := by
    have hθ : 0 < θ := hθp.pos
    have hp : 0 < p := hθp.symm.pos
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos hθ, ← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hθ.le) (inv_nonneg.mpr hp.le),
      hθp.inv_add_inv_eq_one, ENNReal.ofReal_one]

private lemma exp_kernel_split {p β βStar : ℝ} (hβ0 : 0 ≤ β) (hp : 0 < p) (x y : ℝ) :
    Real.exp (-(βStar / p) * |x - y|) * Real.exp (-(β / p) * |x|) ≤
      Real.exp (-((βStar - β) / p) * |x - y|) * Real.exp (-(β / p) * |y|) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have htri : |y| ≤ |x - y| + |x| := by
    calc |y| = |(y - x) + x| := by ring_nf
      _ ≤ |y - x| + |x| := abs_add_le _ _
      _ = |x - y| + |x| := by rw [abs_sub_comm]
  have hmul : (β / p) * |y| ≤ (β / p) * (|x - y| + |x|) :=
    mul_le_mul_of_nonneg_left htri (div_nonneg hβ0 hp.le)
  have hring : -((βStar - β) / p) * |x - y| = -(βStar / p) * |x - y| + (β / p) * |x - y| := by
    ring
  linarith

/-- Unified Hölder–Tonelli estimate for integral/series operators with exponential-polynomial
kernels on `(X, μ₀)` equipped with coordinate map `ι : X → ℝ`. -/
private lemma expPolyKernel_core {X : Type*} [MeasurableSpace X] {μ₀ : Measure X} [SigmaFinite μ₀]
    {ι : X → ℝ} (hι : Measurable ι)
    {a b p δ βStar C_K C_conv α β : ℝ} {K : X → X → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hδ : 0 < δ) (hCK : 0 < C_K) (hCconv : 0 < C_conv)
    (hKmeas : Measurable (Function.uncurry K))
    (hKbound : ∀ x y : X,
      |K x y| ≤ C_K * Real.exp (-(βStar / p) * |ι x - ι y|) * (1 + |ι y|) ^ δ)
    (ha : a ≤ α) (hαβ : α < β) (hb : β ≤ b) (hβStar : β ≤ βStar)
    (hconv_int_y : ∀ x : X,
      Integrable (fun y : X ↦ Real.exp (-((βStar - β) / p) * |ι x - ι y|)) μ₀)
    (hconv_int_x : ∀ y : X,
      Integrable (fun x : X ↦ Real.exp (-((βStar - β) / p) * |ι x - ι y|)) μ₀)
    (hconv_le_y : ∀ x : X,
      (∫ y : X, Real.exp (-((βStar - β) / p) * |ι x - ι y|) ∂μ₀) ≤ C_conv)
    (hconv_le_x : ∀ y : X,
      (∫ x : X, Real.exp (-((βStar - β) / p) * |ι x - ι y|) ∂μ₀) ≤ C_conv)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : MeasureTheory.Lp ℝ (ENNReal.ofReal p)
      (expWeightedMeasure μ₀ (fun x ↦ |ι x|) α)) :
    (∀ x : X, Integrable (fun y : X ↦ K x y * u y) μ₀) ∧
      AEStronglyMeasurable (fun x : X ↦ ∫ y : X, K x y * u y ∂μ₀) μ₀ ∧
      Integrable (fun x : X ↦ |∫ y : X, K x y * u y ∂μ₀| ^ p * Real.exp (-β * |ι x|)) μ₀ ∧
      (∫ x : X, |∫ y : X, K x y * u y ∂μ₀| ^ p * Real.exp (-β * |ι x|) ∂μ₀) ≤
        ((C_K * (max ((b - a) / (p * δ)) 1 * (p * δ)) ^ δ * C_conv) / (β - α) ^ δ) ^ p *
          ‖u‖ ^ p := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  have hβ0 : 0 ≤ β := ha0.trans (ha.trans hαβ.le)
  have hβα_pos : 0 < β - α := sub_pos.mpr hαβ
  have hβα_le : β - α ≤ b - a := by linarith
  set ε : ℝ := (βStar - β) / p
  have hε0 : 0 ≤ ε := div_nonneg (sub_nonneg.mpr hβStar) hp_pos.le
  set θ : ℝ := p / (p - 1)
  have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hθ_pos : 0 < θ := div_pos hp_pos hp_sub_pos
  have hθp_conj : θ.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨(lt_div_iff₀ hp_sub_pos).mpr (by linarith), ?_⟩
    dsimp only [θ]; field_simp [hp_pos.ne', hp_sub_pos.ne']; ring
  have : ENNReal.HolderConjugate (ENNReal.ofReal θ) (ENNReal.ofReal p) :=
    holderConjugate_ennreal_ofReal hθp_conj
  have hwm : Measurable (fun x : X ↦ |ι x|) := hι.norm
  have hu_ae : AEStronglyMeasurable (u : X → ℝ) μ₀ := by
    have h := Lp.aestronglyMeasurable u
    rwa [AEStronglyMeasurable, ae_expWeightedMeasure_eq hwm] at h
  have hu_int : Integrable (fun y : X ↦ |u y| ^ p * Real.exp (-α * |ι y|)) μ₀ :=
    (memLp_expWeightedMeasure_iff hwm hp1.le hu_ae).mp (Lp.memLp u)
  set M_sup : ℝ := max ((b - a) / (p * δ)) 1 * (p * δ)
  have hM_sup_pos : 0 < M_sup :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (mul_pos hp_pos hδ)
  have hsup_pt (y : X) :
      (1 + |ι y|) ^ (θ * δ) * Real.exp (-((θ / p) * (β - α)) * |ι y|) ≤
        (M_sup / (β - α)) ^ (θ * δ) := by
    have hc_pos : 0 < (θ / p) * (β - α) := mul_pos (div_pos hθ_pos hp_pos) hβα_pos
    refine (one_add_rpow_mul_exp_neg_le_div (mul_pos hθ_pos hδ) hc_pos
      (mul_le_mul_of_nonneg_left hβα_le (div_nonneg hθ_pos.le hp_pos.le)) (abs_nonneg _)).trans
      (le_of_eq ?_)
    have hratio : ((θ / p) * (b - a)) / (θ * δ) = (b - a) / (p * δ) := by
      field_simp [hθ_pos.ne', hp_pos.ne', hδ.ne']
    have hscale : (θ * δ) / ((θ / p) * (β - α)) = (p * δ) / (β - α) := by
      dsimp only [θ]; field_simp [hp_pos.ne', hp_sub_pos.ne', hδ.ne', hβα_pos.ne']
    rw [← Real.div_rpow (by positivity) hc_pos.le,
      show max (((θ / p) * (b - a)) / (θ * δ)) 1 * (θ * δ) / ((θ / p) * (β - α)) =
        M_sup / (β - α) by rw [hratio, mul_div_assoc, hscale, ← mul_div_assoc]]
  let F : X → X → ℝ := fun x y ↦
    Real.exp (-(ε / θ) * |ι x - ι y|) * (1 + |ι y|) ^ δ * Real.exp (-((β - α) / p) * |ι y|)
  let G : X → X → ℝ := fun x y ↦
    Real.exp (-(ε / p) * |ι x - ι y|) * |u y| * Real.exp (-(α / p) * |ι y|)
  have hF_nonneg (x y : X) : 0 ≤ F x y := by dsimp only [F]; positivity
  have hG_nonneg (x y : X) : 0 ≤ G x y := by dsimp only [G]; positivity
  have hF_meas (x : X) : Measurable (F x) :=
    (((hι.const_sub (ι x)).norm.const_mul _).exp.mul
      ((hι.norm.const_add 1).pow_const δ)).mul ((hι.norm.const_mul _).exp)
  have hG_ae (x : X) : AEStronglyMeasurable (G x) μ₀ :=
    (((hι.const_sub (ι x)).norm.const_mul _).exp.aestronglyMeasurable.mul hu_ae.norm).mul
      ((hι.norm.const_mul _).exp.aestronglyMeasurable)
  have hF_rpow (x y : X) :
      F x y ^ θ = Real.exp (-ε * |ι x - ι y|) *
        ((1 + |ι y|) ^ (θ * δ) * Real.exp (-((θ / p) * (β - α)) * |ι y|)) := by
    dsimp only [F]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.exp_mul, ← Real.rpow_mul (by positivity) δ θ, ← Real.exp_mul,
      show -(ε / θ) * |ι x - ι y| * θ = -ε * |ι x - ι y| by field_simp [hθ_pos.ne'],
      show -((β - α) / p) * |ι y| * θ = -((θ / p) * (β - α)) * |ι y| by ring,
      mul_comm δ θ, mul_assoc]
  have hG_rpow (x y : X) :
      G x y ^ p = Real.exp (-ε * |ι x - ι y|) * (|u y| ^ p * Real.exp (-α * |ι y|)) := by
    dsimp only [G]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.exp_mul, ← Real.exp_mul,
      show -(ε / p) * |ι x - ι y| * p = -ε * |ι x - ι y| by field_simp [hp_pos.ne'],
      show -(α / p) * |ι y| * p = -α * |ι y| by field_simp [hp_pos.ne'], mul_assoc]
  have hpt_bound (x y : X) :
      |K x y * u y| * Real.exp (-(β / p) * |ι x|) ≤ C_K * (F x y * G x y) := by
    calc |K x y * u y| * Real.exp (-(β / p) * |ι x|)
        = |K x y| * |u y| * Real.exp (-(β / p) * |ι x|) := by rw [abs_mul]
      _ ≤ (C_K * Real.exp (-(βStar / p) * |ι x - ι y|) * (1 + |ι y|) ^ δ) *
            |u y| * Real.exp (-(β / p) * |ι x|) := by gcongr; exact hKbound x y
      _ = C_K * (Real.exp (-(βStar / p) * |ι x - ι y|) * Real.exp (-(β / p) * |ι x|)) *
            (1 + |ι y|) ^ δ * |u y| := by ring
      _ ≤ C_K * (Real.exp (-ε * |ι x - ι y|) * Real.exp (-(β / p) * |ι y|)) *
            (1 + |ι y|) ^ δ * |u y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (exp_kernel_split (βStar := βStar) hβ0 hp_pos (ι x) (ι y)) hCK.le) (by positivity))
            (abs_nonneg _)
      _ = C_K * (F x y * G x y) := by
          dsimp only [F, G, ε]
          have h1 : Real.exp (-((βStar - β) / p) * |ι x - ι y|) =
              Real.exp (-((βStar - β) / p / θ) * |ι x - ι y|) *
                Real.exp (-((βStar - β) / p / p) * |ι x - ι y|) := by
            rw [← Real.exp_add]; congr 1
            calc -((βStar - β) / p) * |ι x - ι y|
                = -((βStar - β) / p) * (θ⁻¹ + p⁻¹) * |ι x - ι y| := by
                  rw [hθp_conj.inv_add_inv_eq_one, mul_one]
              _ = -((βStar - β) / p / θ) * |ι x - ι y| +
                    -((βStar - β) / p / p) * |ι x - ι y| := by ring
          rw [h1, show Real.exp (-(β / p) * |ι y|) =
              Real.exp (-((β - α) / p) * |ι y|) * Real.exp (-(α / p) * |ι y|) by
            rw [← Real.exp_add]; congr 1; ring]; ring
  have hF_memLp (x : X) : MemLp (F x) (ENNReal.ofReal θ) μ₀ := by
    rw [← integrable_norm_rpow_iff (hF_meas x).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hθ_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hθ_pos.le]
    refine ((hconv_int_y x).const_mul ((M_sup / (β - α)) ^ (θ * δ))).mono'
      ((hF_meas x).norm.pow_const θ).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by dsimp only [F]; positivity),
      hF_rpow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hsup_pt y) (Real.exp_pos _).le
  have hG_memLp (x : X) : MemLp (G x) (ENNReal.ofReal p) μ₀ := by
    rw [← integrable_norm_rpow_iff (hG_ae x)
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
    refine hu_int.mono' ((hG_ae x).norm.aemeasurable.pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by dsimp only [G]; positivity),
      hG_rpow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε0) (abs_nonneg _)))
      (mul_nonneg (by positivity) (Real.exp_pos _).le)
  have hFG_int (x : X) : Integrable (fun y : X ↦ F x y * G x y) μ₀ :=
    (hF_memLp x).integrable_mul (hG_memLp x)
  have hKu_int (x : X) : Integrable (fun y : X ↦ K x y * u y) μ₀ := by
    refine ((hFG_int x).const_mul (C_K * Real.exp ((β / p) * |ι x|))).mono'
      ((hKmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hu_ae)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_right (hpt_bound x y) (Real.exp_pos ((β / p) * |ι x|)).le
    have hcancel : Real.exp (-(β / p) * |ι x|) * Real.exp ((β / p) * |ι x|) = 1 := by
      rw [← Real.exp_add]; simp
    linarith [show |K x y * u y| =
      |K x y * u y| * Real.exp (-(β / p) * |ι x|) * Real.exp ((β / p) * |ι x|) by
        rw [mul_assoc, hcancel, mul_one],
      show C_K * (F x y * G x y) * Real.exp ((β / p) * |ι x|) =
        C_K * Real.exp ((β / p) * |ι x|) * (F x y * G x y) by ring]
  let u₀ : X → ℝ := hu_ae.mk u
  have hu₀_ae : (u : X → ℝ) =ᵐ[μ₀] u₀ := hu_ae.ae_eq_mk
  have hAu_ae : AEStronglyMeasurable (fun x : X ↦ ∫ y : X, K x y * u y ∂μ₀) μ₀ :=
    ((hKmeas.mul (hu_ae.measurable_mk.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := μ₀)).aestronglyMeasurable.congr
      (Eventually.of_forall fun x ↦ integral_congr_ae (hu₀_ae.mono fun y hy ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair, u₀]; rw [hy]))
  have hF_rpow_int (x : X) :
      (∫ y : X, F x y ^ θ ∂μ₀) ^ (1 / θ) ≤ C_conv ^ (1 / θ) * (M_sup / (β - α)) ^ δ := by
    have hint_θ : Integrable (fun y : X ↦ F x y ^ θ) μ₀ :=
      ((hF_memLp x).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hθ_pos).ne'
        ENNReal.ofReal_ne_top).congr (Eventually.of_forall fun y ↦ by
          simp only [ENNReal.toReal_ofReal hθ_pos.le, Real.norm_of_nonneg (hF_nonneg x y)])
    have hF_int_le : ∫ y : X, F x y ^ θ ∂μ₀ ≤ C_conv * (M_sup / (β - α)) ^ (θ * δ) :=
      (integral_mono hint_θ ((hconv_int_y x).mul_const _) fun y ↦ by
        rw [hF_rpow]; exact mul_le_mul_of_nonneg_left (hsup_pt y) (Real.exp_pos _).le).trans
        (by rw [integral_mul_const]
            exact mul_le_mul_of_nonneg_right (hconv_le_y x) (by positivity))
    calc (∫ y : X, F x y ^ θ ∂μ₀) ^ (1 / θ)
        ≤ (C_conv * (M_sup / (β - α)) ^ (θ * δ)) ^ (1 / θ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hF_int_le (by positivity)
      _ = C_conv ^ (1 / θ) * (M_sup / (β - α)) ^ δ := by
          rw [Real.mul_rpow hCconv.le (by positivity), ← Real.rpow_mul (by positivity)]
          congr 2; field_simp [hθ_pos.ne']
  have hG_int_x (x : X) : Integrable (fun y : X ↦ G x y ^ p) μ₀ :=
    ((hG_memLp x).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top).congr (Eventually.of_forall fun y ↦ by
        simp only [ENNReal.toReal_ofReal hp_pos.le, Real.norm_of_nonneg (hG_nonneg x y)])
  have hpointwise_p (x : X) :
      |∫ y : X, K x y * u y ∂μ₀| ^ p * Real.exp (-β * |ι x|) ≤
        (C_K * C_conv ^ (1 / θ) * (M_sup / (β - α)) ^ δ) ^ p * (∫ y : X, G x y ^ p ∂μ₀) := by
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hθp_conj
      (Eventually.of_forall (hF_nonneg x)) (Eventually.of_forall (hG_nonneg x))
      (hF_memLp x) (hG_memLp x)
    have h1 : |∫ y : X, K x y * u y ∂μ₀| * Real.exp (-(β / p) * |ι x|) ≤
        C_K * C_conv ^ (1 / θ) * (M_sup / (β - α)) ^ δ * (∫ y : X, G x y ^ p ∂μ₀) ^ (1 / p) := by
      calc |∫ y : X, K x y * u y ∂μ₀| * Real.exp (-(β / p) * |ι x|)
          ≤ ∫ y : X, |K x y * u y| * Real.exp (-(β / p) * |ι x|) ∂μ₀ :=
            (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (Real.exp_pos _).le).trans_eq
              (integral_mul_const _ _).symm
        _ ≤ C_K * ∫ y : X, F x y * G x y ∂μ₀ :=
            (integral_mono ((hKu_int x).abs.mul_const _) ((hFG_int x).const_mul _)
              (hpt_bound x)).trans_eq (integral_const_mul _ _)
        _ ≤ C_K * ((C_conv ^ (1 / θ) * (M_sup / (β - α)) ^ δ) *
              (∫ y : X, G x y ^ p ∂μ₀) ^ (1 / p)) :=
            mul_le_mul_of_nonneg_left (hholder.trans
              (mul_le_mul_of_nonneg_right (hF_rpow_int x) (by positivity))) hCK.le
        _ = C_K * C_conv ^ (1 / θ) * (M_sup / (β - α)) ^ δ *
              (∫ y : X, G x y ^ p ∂μ₀) ^ (1 / p) := by ring
    have hrpow := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
    rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      show -(β / p) * |ι x| * p = -β * |ι x| by field_simp [hp_pos.ne']] at hrpow
    exact hrpow
  let Φ : X → X → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal (Real.exp (-ε * |ι x - ι y|)) *
      ENNReal.ofReal (|u₀ y| ^ p * Real.exp (-α * |ι y|))
  have hG_int_eq (x : X) : ENNReal.ofReal (∫ y : X, G x y ^ p ∂μ₀) = ∫⁻ y : X, Φ x y ∂μ₀ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hG_int_x x)
      (Eventually.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr_ae (hu₀_ae.mono fun y hy ↦ by
      dsimp only [Φ]; rw [hG_rpow, hy, ENNReal.ofReal_mul (Real.exp_pos _).le])
  have hG_int_ae : AEStronglyMeasurable (fun x : X ↦ ∫ y : X, G x y ^ p ∂μ₀) μ₀ := by
    have hprod_meas : StronglyMeasurable (Function.uncurry fun x y : X ↦
        Real.exp (-ε * |ι x - ι y|) * (|u₀ y| ^ p * Real.exp (-α * |ι y|))) := by fun_prop
    exact hprod_meas.integral_prod_right'.aestronglyMeasurable.congr
      (Eventually.of_forall fun x ↦ integral_congr_ae (hu₀_ae.mono fun y hy ↦ by
        dsimp only [Function.uncurry_apply_pair]; rw [hG_rpow, hy]))
  have hu₀_lintegral :
      ∫⁻ y : X, ENNReal.ofReal (|u₀ y| ^ p * Real.exp (-α * |ι y|)) ∂μ₀ =
        ENNReal.ofReal (‖u‖ ^ p) := by
    rw [norm_rpow_expWeightedLp_eq_integral hwm hp1.le u,
      ofReal_integral_eq_lintegral_ofReal hu_int (Eventually.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr_ae (hu₀_ae.mono fun y hy ↦ by simp only [hy])
  have htonelli :
      ∫⁻ x : X, ENNReal.ofReal (∫ y : X, G x y ^ p ∂μ₀) ∂μ₀ ≤
        ENNReal.ofReal (C_conv * ‖u‖ ^ p) := by
    simp_rw [hG_int_eq]
    rw [lintegral_lintegral_swap
      (by dsimp only [Φ]; fun_prop : Measurable (Function.uncurry Φ)).aemeasurable]
    have hinner (y : X) : ∫⁻ x : X, Φ x y ∂μ₀ ≤
        ENNReal.ofReal C_conv * ENNReal.ofReal (|u₀ y| ^ p * Real.exp (-α * |ι y|)) := by
      dsimp only [Φ]; rw [lintegral_mul_const _ (by fun_prop)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal (hconv_int_x y)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (hconv_le_x y)
    calc ∫⁻ y : X, ∫⁻ x : X, Φ x y ∂μ₀ ∂μ₀
        ≤ ∫⁻ y : X, ENNReal.ofReal C_conv *
            ENNReal.ofReal (|u₀ y| ^ p * Real.exp (-α * |ι y|)) ∂μ₀ := lintegral_mono hinner
      _ = ENNReal.ofReal (C_conv * ‖u‖ ^ p) := by
          rw [lintegral_const_mul _ (by fun_prop), hu₀_lintegral, ← ENNReal.ofReal_mul hCconv.le]
  have hG_outer_int : Integrable (fun x : X ↦ ∫ y : X, G x y ^ p ∂μ₀) μ₀ :=
    ⟨hG_int_ae, by
      rw [hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)]
      exact lt_of_le_of_lt htonelli ENNReal.ofReal_lt_top⟩
  have hG_outer_le : ∫ x : X, (∫ y : X, G x y ^ p ∂μ₀) ∂μ₀ ≤ C_conv * ‖u‖ ^ p := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCconv.le (by positivity)),
      ofReal_integral_eq_lintegral_ofReal hG_outer_int
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)]
    exact htonelli
  have hOut_int :
      Integrable (fun x : X ↦ |∫ y : X, K x y * u y ∂μ₀| ^ p * Real.exp (-β * |ι x|)) μ₀ :=
    ((hG_outer_int.const_mul ((C_K * C_conv ^ (1 / θ) * (M_sup / (β - α)) ^ δ) ^ p)).mono'
      ((hAu_ae.norm.aemeasurable.pow_const p).mul
        (hwm.const_mul (-β)).exp.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpointwise_p x))
  refine ⟨hKu_int, hAu_ae, hOut_int, ?_⟩
  have hC_exp : C_conv ^ (1 / θ * p) * C_conv = C_conv ^ p := by
    have hexp : 1 / θ * p + 1 = p := by
      calc 1 / θ * p + 1 = (θ⁻¹ + p⁻¹) * p := by field_simp [hp_pos.ne']
        _ = p := by rw [hθp_conj.inv_add_inv_eq_one, one_mul]
    calc C_conv ^ (1 / θ * p) * C_conv = C_conv ^ (1 / θ * p) * C_conv ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = C_conv ^ (1 / θ * p + 1) := (Real.rpow_add hCconv _ _).symm
      _ = C_conv ^ p := by rw [hexp]
  have hnum_nonneg : 0 ≤ C_K * M_sup ^ δ * C_conv :=
    mul_nonneg (mul_nonneg hCK.le (Real.rpow_nonneg hM_sup_pos.le _)) hCconv.le
  calc ∫ x : X, |∫ y : X, K x y * u y ∂μ₀| ^ p * Real.exp (-β * |ι x|) ∂μ₀
      ≤ (C_K * C_conv ^ (1 / θ) * (M_sup / (β - α)) ^ δ) ^ p * (C_conv * ‖u‖ ^ p) :=
        ((integral_mono hOut_int (hG_outer_int.const_mul _) hpointwise_p).trans_eq
          (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hG_outer_le (by positivity))
    _ = ((C_K * M_sup ^ δ * C_conv) / (β - α) ^ δ) ^ p * ‖u‖ ^ p := by
        rw [Real.mul_rpow (mul_nonneg hCK.le (Real.rpow_nonneg hCconv.le _))
            (Real.rpow_nonneg (div_nonneg hM_sup_pos.le hβα_pos.le) _),
          Real.mul_rpow hCK.le (Real.rpow_nonneg hCconv.le _), ← Real.rpow_mul hCconv.le,
          Real.div_rpow hM_sup_pos.le hβα_pos.le,
          Real.div_rpow (Real.rpow_nonneg hM_sup_pos.le _) (Real.rpow_nonneg hβα_pos.le _),
          Real.div_rpow hnum_nonneg (Real.rpow_nonneg hβα_pos.le _),
          Real.mul_rpow (mul_nonneg hCK.le (Real.rpow_nonneg hM_sup_pos.le _)) hCconv.le,
          Real.mul_rpow hCK.le (Real.rpow_nonneg hM_sup_pos.le _)]
        calc C_K ^ p * C_conv ^ (1 / θ * p) * ((M_sup ^ δ) ^ p / ((β - α) ^ δ) ^ p) *
                (C_conv * ‖u‖ ^ p)
            = C_K ^ p * (M_sup ^ δ) ^ p * (C_conv ^ (1 / θ * p) * C_conv) /
                ((β - α) ^ δ) ^ p * ‖u‖ ^ p := by ring
          _ = C_K ^ p * (M_sup ^ δ) ^ p * C_conv ^ p / ((β - α) ^ δ) ^ p * ‖u‖ ^ p := by rw [hC_exp]

/-! ### 2. Example 1: Integral Operators on Weighted $L^p(\mathbb{R}, e^{-\alpha|x|}\,dx)$ -/

private lemma integrable_exp_neg_mul_abs {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : ℝ ↦ Real.exp (-ε * |y|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
  exact ((integrableOn_exp_mul_Iic hε 0).congr_fun
    (fun y hy ↦ by rw [abs_of_nonpos hy]; ring_nf) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).congr_fun
      (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi)

private lemma integral_exp_neg_mul_abs {ε : ℝ} (hε : 0 < ε) :
    (∫ y : ℝ, Real.exp (-ε * |y|)) = 2 / ε := by
  have h1 : ∫ y : ℝ in Set.Iic (0 : ℝ), Real.exp (-ε * |y|) = 1 / ε := by
    have hcongr : (∫ y : ℝ in Set.Iic (0 : ℝ), Real.exp (-ε * |y|)) =
        ∫ y : ℝ in Set.Iic (0 : ℝ), Real.exp (ε * y) :=
      setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
        rw [abs_of_nonpos hy]; congr 1; ring
    rw [hcongr, integral_exp_mul_Iic hε 0]; simp
  have h2 : ∫ y : ℝ in Set.Ioi (0 : ℝ), Real.exp (-ε * |y|) = 1 / ε := by
    have hcongr : (∫ y : ℝ in Set.Ioi (0 : ℝ), Real.exp (-ε * |y|)) =
        ∫ y : ℝ in Set.Ioi (0 : ℝ), Real.exp (-ε * y) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [abs_of_pos hy]
    rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr hε) 0]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  rw [← integral_add_compl measurableSet_Iic (integrable_exp_neg_mul_abs hε), compl_Iic, h1, h2]
  ring

private lemma integrable_exp_neg_mul_abs_sub_right {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-ε * |x - y|)) :=
  (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
    (Homeomorph.subLeft x).measurableEmbedding |>.mpr (integrable_exp_neg_mul_abs hε)

private lemma integral_exp_neg_mul_abs_sub_right {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ y : ℝ, Real.exp (-ε * |x - y|)) = 2 / ε :=
  ((Measure.measurePreserving_sub_left volume x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding (fun z : ℝ ↦ Real.exp (-ε * |z|))).trans
    (integral_exp_neg_mul_abs hε)

/-- The exponentially weighted Lebesgue measure `e^{-\alpha |x|} dx` on `ℝ`. -/
noncomputable abbrev weightedLebesgueMeasure (α : ℝ) : Measure ℝ :=
  expWeightedMeasure volume (fun x ↦ |x|) α

theorem weightedLebesgueMeasure_def (α : ℝ) :
    weightedLebesgueMeasure α =
      volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-α * |x|))) := rfl

/-- Exponentially weighted Banach scale `B_\alpha = L^p(\mathbb{R}, e^{-\alpha|x|}\,dx)`
on `[a, b]` for `1 ≤ p`. -/
noncomputable abbrev weightedLpScale (a b p : ℝ) (hp : 1 ≤ p) : NormedSpace.BanachScale a b :=
  expWeightedLpScale volume (w := fun x : ℝ ↦ |x|) (fun _ ↦ abs_nonneg _) measurable_norm a b p hp

/-- Exponential-polynomial kernel bound on `[a, b]` (`b < βStar`, `0 < C_K`, `0 < δ`):
`K` is measurable and `|K(x, y)| ≤ C_K * exp(-(βStar / p) * |x - y|) * (1 + |y|)^δ` a.e. -/
@[expose] def IsExpPolyIntegralKernelBound (b p βStar C_K δ : ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  b < βStar ∧ 0 < C_K ∧ 0 < δ ∧ Measurable (Function.uncurry K) ∧
    ∀ᵐ x : ℝ, ∀ y : ℝ, |K x y| ≤ C_K * Real.exp (-(βStar / p) * |x - y|) * (1 + |y|) ^ δ

theorem isExpPolyIntegralKernelBound_def (b p βStar C_K δ : ℝ) (K : ℝ → ℝ → ℝ) :
    IsExpPolyIntegralKernelBound b p βStar C_K δ K =
      (b < βStar ∧ 0 < C_K ∧ 0 < δ ∧ Measurable (Function.uncurry K) ∧
        ∀ᵐ x : ℝ, ∀ y : ℝ,
          |K x y| ≤ C_K * Real.exp (-(βStar / p) * |x - y|) * (1 + |y|) ^ δ) := rfl

@[simp, grind =]
theorem isExpPolyIntegralKernelBound_iff (b p βStar C_K δ : ℝ) (K : ℝ → ℝ → ℝ) :
    IsExpPolyIntegralKernelBound b p βStar C_K δ K ↔
      b < βStar ∧ 0 < C_K ∧ 0 < δ ∧ Measurable (Function.uncurry K) ∧
        ∀ᵐ x : ℝ, ∀ y : ℝ,
          |K x y| ≤ C_K * Real.exp (-(βStar / p) * |x - y|) * (1 + |y|) ^ δ := Iff.rfl

/-- Existential exponential-polynomial bound for `K : ℝ → ℝ → ℝ` on `[a, b]`. -/
@[expose] def IsExpPolyIntegralKernel (b p δ : ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∃ βStar C_K, IsExpPolyIntegralKernelBound b p βStar C_K δ K

theorem isExpPolyIntegralKernel_def (b p δ : ℝ) (K : ℝ → ℝ → ℝ) :
    IsExpPolyIntegralKernel b p δ K = ∃ βStar C_K, IsExpPolyIntegralKernelBound b p βStar C_K δ K :=
  rfl

@[simp, grind =] theorem isExpPolyIntegralKernel_iff (b p δ : ℝ) (K : ℝ → ℝ → ℝ) :
    IsExpPolyIntegralKernel b p δ K ↔ ∃ βStar C_K, IsExpPolyIntegralKernelBound b p βStar C_K δ K :=
  Iff.rfl

/-- Pointwise integral operator `(Au)(x) = ∫ y, K x y * u y`. -/
@[expose] noncomputable def weightedIntegralRaw (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, K x y * u y

theorem weightedIntegralRaw_def (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    weightedIntegralRaw K u x = ∫ y : ℝ, K x y * u y := rfl

@[simp, grind =] theorem weightedIntegralRaw_apply (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    weightedIntegralRaw K u x = ∫ y : ℝ, K x y * u y := rfl

/-- Explicit generalized Lipschitz constant for `weightedIntegralOp`. -/
@[expose] noncomputable def weightedIntegralLipConst (a b p βStar C_K δ : ℝ) : ℝ :=
  C_K * (max ((b - a) / (p * δ)) 1 * (p * δ)) ^ δ * (2 * p / (βStar - b))

theorem weightedIntegralLipConst_def (a b p βStar C_K δ : ℝ) :
    weightedIntegralLipConst a b p βStar C_K δ =
      C_K * (max ((b - a) / (p * δ)) 1 * (p * δ)) ^ δ * (2 * p / (βStar - b)) := rfl

theorem weightedIntegralLipConst_pos {a b p βStar C_K δ : ℝ}
    (hp : 0 < p) (hδ : 0 < δ) (hCK : 0 < C_K) (hbβStar : b < βStar) :
    0 < weightedIntegralLipConst a b p βStar C_K δ := by
  rw [weightedIntegralLipConst_def]
  have h1 : 0 < max ((b - a) / (p * δ)) 1 * (p * δ) :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (mul_pos hp hδ)
  have h2 : 0 < 2 * p / (βStar - b) := div_pos (mul_pos zero_lt_two hp) (sub_pos.mpr hbβStar)
  positivity

private lemma le_of_rpow_p_le {p x y : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ p ≤ y ^ p) : x ≤ y := by
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hx p) h (one_div_nonneg.mpr hp.le)
  rwa [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one,
    ← Real.rpow_mul hy, mul_one_div_cancel hp.ne', Real.rpow_one] at hr

private lemma weightedIntegral_estimates {a b p βStar C_K δ : ℝ} {K : ℝ → ℝ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hK : IsExpPolyIntegralKernelBound b p βStar C_K δ K)
    {α β : Set.Icc a b} (h : α < β) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedLebesgueMeasure α.1)) :
    (∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * u y)) ∧
      ∃ hMem : MemLp (weightedIntegralRaw K u) (ENNReal.ofReal p) (weightedLebesgueMeasure β.1),
        ‖hMem.toLp (weightedIntegralRaw K u)‖ ≤
          (weightedIntegralLipConst a b p βStar C_K δ / ((β : ℝ) - (α : ℝ)) ^ δ) * ‖u‖ := by
  classical
  obtain ⟨hbβStar, hCK, hδ, hKmeas, hKae⟩ := hK
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  have hβα_pos : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr h
  let s : Set ℝ :=
    {x : ℝ | ∀ y : ℝ, |K x y| ≤ C_K * Real.exp (-(βStar / p) * |x - y|) * (1 + |y|) ^ δ}
  let N : Set ℝ := toMeasurable volume sᶜ
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume sᶜ
  have hN_ae : ∀ᵐ x : ℝ, x ∉ N := by
    rw [ae_iff]; simp only [Classical.not_not, Set.ofPred_mem_eq]; dsimp only [N]
    rw [measure_toMeasurable]; exact ae_iff.mp hKae
  let K' : ℝ → ℝ → ℝ := fun x y ↦ if x ∈ N then 0 else K x y
  have hK'meas : Measurable (Function.uncurry K') :=
    Measurable.ite (measurable_fst hN_meas) measurable_const hKmeas
  have hK'bound : ∀ x y : ℝ,
      |K' x y| ≤ C_K * Real.exp (-(βStar / p) * |x - y|) * (1 + |y|) ^ δ := by
    intro x y; dsimp only [K']; by_cases hx : x ∈ N
    · simp only [hx, ↓reduceIte, abs_zero]; positivity
    · simp only [hx, ↓reduceIte]
      exact (by by_contra hxs; exact hx (subset_toMeasurable volume sᶜ hxs) : x ∈ s) y
  have hε_pos : 0 < (βStar - (β : ℝ)) / p :=
    div_pos (sub_pos.mpr (lt_of_le_of_lt β.2.2 hbβStar)) hp_pos
  set C_conv : ℝ := 2 * p / (βStar - b)
  have hconv_le (z : ℝ) : (∫ w : ℝ, Real.exp (-((βStar - (β : ℝ)) / p) * |z - w|)) ≤ C_conv := by
    rw [integral_exp_neg_mul_abs_sub_right hε_pos z,
      show 2 / ((βStar - (β : ℝ)) / p) = 2 * p / (βStar - (β : ℝ)) by
        field_simp [hp_pos.ne', (sub_pos.mpr (lt_of_le_of_lt β.2.2 hbβStar)).ne']]
    exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two hp_pos.le)
      (sub_pos.mpr hbβStar) (sub_le_sub_left β.2.2 βStar)
  obtain ⟨hK'u_int, hK'u_ae, hK'u_int_p, hK'u_bound⟩ :=
    expPolyKernel_core (ι := fun x : ℝ ↦ x) measurable_id ha0 hp1 hδ hCK
      (div_pos (mul_pos zero_lt_two hp_pos) (sub_pos.mpr hbβStar)) hK'meas hK'bound
      α.2.1 h β.2.2 (β.2.2.trans hbβStar.le) (integrable_exp_neg_mul_abs_sub_right hε_pos)
      (fun y ↦ by simpa only [abs_sub_comm] using integrable_exp_neg_mul_abs_sub_right hε_pos y)
      hconv_le (fun y ↦ by simpa only [abs_sub_comm] using hconv_le y) u
  have hagree : ∀ᵐ x : ℝ, weightedIntegralRaw K u x = ∫ y : ℝ, K' x y * u y :=
    hN_ae.mono fun x hx ↦ by simp only [weightedIntegralRaw, K', hx, ↓reduceIte]
  have hKu_memLp :
      MemLp (weightedIntegralRaw K u) (ENNReal.ofReal p) (weightedLebesgueMeasure β.1) :=
    (memLp_expWeightedMeasure_iff measurable_norm hp1.le
      (hK'u_ae.congr (hagree.mono fun _ hx ↦ hx.symm))).mpr
      (hK'u_int_p.congr (hagree.mono fun x hx ↦ by simp only [Real.norm_eq_abs, hx]))
  refine ⟨hN_ae.mono fun x hx ↦ (hK'u_int x).congr
    (Eventually.of_forall fun y ↦ by
      dsimp only [K']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]), hKu_memLp, ?_⟩
  let Au := hKu_memLp.toLp (weightedIntegralRaw K u)
  have hAu_ae : (Au : ℝ → ℝ) =ᵐ[volume] weightedIntegralRaw K u := by
    rw [← ae_expWeightedMeasure_eq (w := fun x : ℝ ↦ |x|) measurable_norm β.1]
    exact hKu_memLp.coeFn_toLp
  have hL_pos := weightedIntegralLipConst_pos (a := a) hp_pos hδ hCK hbβStar
  have hnorm_p : ‖Au‖ ^ p ≤
      ((weightedIntegralLipConst a b p βStar C_K δ / ((β : ℝ) - (α : ℝ)) ^ δ) * ‖u‖) ^ p := by
    have h1 := norm_rpow_expWeightedLp_eq_integral (w := fun x : ℝ ↦ |x|) measurable_norm hp1.le Au
    have h2 : (∫ x : ℝ, |Au x| ^ p * Real.exp (-β.1 * |x|)) =
        ∫ x : ℝ, |∫ y : ℝ, K' x y * u y| ^ p * Real.exp (-β.1 * |x|) :=
      integral_congr_ae ((hAu_ae.and hagree).mono fun x ⟨hx1, hx2⟩ ↦ by simp only [hx1, hx2])
    rw [Real.mul_rpow (by positivity) (norm_nonneg u), h1, h2]; exact hK'u_bound
  exact le_of_rpow_p_le hp_pos (norm_nonneg _)
    (mul_nonneg (div_nonneg hL_pos.le (Real.rpow_nonneg hβα_pos.le _)) (norm_nonneg u)) hnorm_p

private noncomputable def weightedIntegralLpOp {a b p βStar C_K δ : ℝ} {K : ℝ → ℝ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hK : IsExpPolyIntegralKernelBound b p βStar C_K δ K)
    {α β : Set.Icc a b} (h : α < β) [Fact (1 ≤ ENNReal.ofReal p)] :
    MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedLebesgueMeasure α.1) →L[ℝ]
      MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedLebesgueMeasure β.1) :=
  expWeightedLinearOp (X := ℝ) (μ₀ := volume) measurable_norm
    (fact_one_le_ofReal hp1.le) (weightedIntegralRaw K)
    (fun u ↦ (weightedIntegral_estimates ha0 hp1 hK h u).2.1)
    (fun u v ↦ by
      have huv := Lp.coeFn_add u v
      rw [ae_expWeightedMeasure_eq measurable_norm α.1] at huv
      filter_upwards [(weightedIntegral_estimates ha0 hp1 hK h u).1,
        (weightedIntegral_estimates ha0 hp1 hK h v).1] with x hiu hiv
      simp only [Pi.add_apply, weightedIntegralRaw_apply]
      exact (integral_congr_ae (huv.mono fun y hy ↦ by
        simp only [Pi.add_apply] at hy; rw [hy, mul_add])).trans (integral_add hiu hiv))
    (fun c u ↦ by
      have hcu := Lp.coeFn_smul c u
      rw [ae_expWeightedMeasure_eq measurable_norm α.1] at hcu
      refine Eventually.of_forall fun x ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, weightedIntegralRaw_apply]
      exact (integral_congr_ae (hcu.mono fun y hy ↦ by
        simp only [Pi.smul_apply, smul_eq_mul] at hy; rw [hy]; ring)).trans
        (integral_const_mul c _))
    (fun u ↦ (weightedIntegral_estimates ha0 hp1 hK h u).2.2)

/-- The bounded linear integral operator `Au(x) = ∫ y, K x y * u y` mapping
`(weightedLpScale a b p hp1.le).space α →L[ℝ] (weightedLpScale a b p hp1.le).space β`
for `α < β` under `IsExpPolyIntegralKernelBound`. -/
noncomputable def weightedIntegralOp {a b p βStar C_K δ : ℝ} {K : ℝ → ℝ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hK : IsExpPolyIntegralKernelBound b p βStar C_K δ K)
    {α β : Set.Icc a b} (h : α < β) :
    (weightedLpScale a b p hp1.le).space α →L[ℝ] (weightedLpScale a b p hp1.le).space β :=
  let := fact_one_le_ofReal hp1.le
  weightedIntegralLpOp ha0 hp1 hK h

private lemma weightedIntegralLpOp_ae {a b p βStar C_K δ : ℝ} {K : ℝ → ℝ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hK : IsExpPolyIntegralKernelBound b p βStar C_K δ K)
    {α β : Set.Icc a b} (h : α < β) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedLebesgueMeasure α.1)) :
    (weightedIntegralLpOp ha0 hp1 hK h u : ℝ → ℝ) =ᵐ[volume] weightedIntegralRaw K u := by
  rw [← ae_expWeightedMeasure_eq (w := fun x : ℝ ↦ |x|) measurable_norm β.1]
  exact (weightedIntegral_estimates ha0 hp1 hK h u).2.1.coeFn_toLp

private lemma weightedIntegralLpOp_norm_sub_le {a b p βStar C_K δ : ℝ} {K : ℝ → ℝ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hK : IsExpPolyIntegralKernelBound b p βStar C_K δ K)
    {α β : Set.Icc a b} (h : α < β) [Fact (1 ≤ ENNReal.ofReal p)]
    (u v : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedLebesgueMeasure α.1)) :
    ‖weightedIntegralLpOp ha0 hp1 hK h u - weightedIntegralLpOp ha0 hp1 hK h v‖ ≤
      (weightedIntegralLipConst a b p βStar C_K δ / ((β : ℝ) - (α : ℝ)) ^ δ) * ‖u - v‖ := by
  rw [← map_sub]
  let w : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedLebesgueMeasure α.1) := u - v
  exact (weightedIntegral_estimates ha0 hp1 hK h w).2.2

private lemma weightedIntegralLpOp_isScaleCompatible {a b p βStar C_K δ : ℝ} {K : ℝ → ℝ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hK : IsExpPolyIntegralKernelBound b p βStar C_K δ K)
    {α α' β β' : Set.Icc a b} (hα : α ≤ α') (hβ : β ≤ β') (h₁ : α < β) (h₂ : α' < β')
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedLebesgueMeasure α.1)) :
    expWeightedLpEmbed (w := fun x : ℝ ↦ |x|) (fun _ ↦ abs_nonneg _) measurable_norm
      (Subtype.coe_le_coe.mpr hβ) (weightedIntegralLpOp ha0 hp1 hK h₁ u) =
      weightedIntegralLpOp ha0 hp1 hK h₂
        (expWeightedLpEmbed (w := fun x : ℝ ↦ |x|) (fun _ ↦ abs_nonneg _) measurable_norm
          (Subtype.coe_le_coe.mpr hα) u) := by
  refine weightedLp_ext_ae (w := fun x : ℝ ↦ |x|) measurable_norm ?_
  have h1 := (expWeightedLpEmbed_ae (w := fun x : ℝ ↦ |x|) (fun _ ↦ abs_nonneg _) measurable_norm
    (Subtype.coe_le_coe.mpr hβ) (weightedIntegralLpOp ha0 hp1 hK h₁ u)).trans
    (weightedIntegralLpOp_ae ha0 hp1 hK h₁ u)
  have hu_emb := expWeightedLpEmbed_ae (w := fun x : ℝ ↦ |x|) (fun _ ↦ abs_nonneg _) measurable_norm
    (Subtype.coe_le_coe.mpr hα) u
  have h2 := weightedIntegralLpOp_ae ha0 hp1 hK h₂
    (expWeightedLpEmbed (w := fun x : ℝ ↦ |x|) (fun _ ↦ abs_nonneg _) measurable_norm
      (Subtype.coe_le_coe.mpr hα) u)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, weightedIntegralRaw_apply, weightedIntegralRaw_apply]
  exact integral_congr_ae (hu_emb.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Sharp generalized Lipschitz estimate ($q = 1/\delta$) on
$B_\alpha = L^p(\mathbb{R}, e^{-\alpha|x|}\,dx)$ under `IsExpPolyIntegralKernelBound`. -/
theorem weightedIntegralOp_hasGeneralizedLipschitzConst_sharp {a b p βStar C_K δ : ℝ}
    {K : ℝ → ℝ → ℝ} (ha0 : 0 ≤ a) (hp1 : 1 < p)
    (hK : IsExpPolyIntegralKernelBound b p βStar C_K δ K) :
    NormedSpace.HasGeneralizedLipschitzConst
      (weightedLpScale a b p hp1.le) (weightedLpScale a b p hp1.le)
      (1 / δ) (weightedIntegralLipConst a b p βStar C_K δ)
      (fun h u ↦ weightedIntegralOp ha0 hp1 hK h u) := by
  let := fact_one_le_ofReal hp1.le
  have ⟨hbβStar, hCK, hδ, _⟩ := hK
  refine ⟨one_div_pos.mpr hδ,
    weightedIntegralLipConst_pos (lt_trans zero_lt_one hp1) hδ hCK hbβStar,
    fun hα hβ h₁ h₂ u ↦ weightedIntegralLpOp_isScaleCompatible ha0 hp1 hK hα hβ h₁ h₂ u,
    fun {α β} h u v ↦ ?_⟩
  rw [one_div_one_div]; exact weightedIntegralLpOp_norm_sub_le ha0 hp1 hK h u v

/-- Subquadratic generalized Lipschitz estimate ($q = (p - 1)/\delta$, $1 < p \le 2$) on
`weightedLpScale`, via `HasGeneralizedLipschitzConst.mono_exp`. -/
theorem weightedIntegralOp_hasGeneralizedLipschitzConst_subquadratic {a b p βStar C_K δ : ℝ}
    {K : ℝ → ℝ → ℝ} (ha0 : 0 ≤ a) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hK : IsExpPolyIntegralKernelBound b p βStar C_K δ K) :
    NormedSpace.HasGeneralizedLipschitzConst
      (weightedLpScale a b p hp1.le) (weightedLpScale a b p hp1.le)
      ((p - 1) / δ) (weightedIntegralLipConst a b p βStar C_K δ *
        max 1 ((b - a) ^ (1 / ((p - 1) / δ) - 1 / (1 / δ))))
      (fun h u ↦ weightedIntegralOp ha0 hp1 hK h u) :=
  (weightedIntegralOp_hasGeneralizedLipschitzConst_sharp ha0 hp1 hK).mono_exp
    (div_pos (sub_pos.mpr hp1) hK.2.2.1) (div_le_div_of_nonneg_right (by linarith) hK.2.2.1.le)

/-- Generalized Lipschitz estimate ($q = (p - 1)/(p\delta)$, $p > 1$) on `weightedLpScale`
via `HasGeneralizedLipschitzConst.mono_exp`. -/
theorem weightedIntegralOp_hasGeneralizedLipschitzConst_paper {a b p βStar C_K δ : ℝ}
    {K : ℝ → ℝ → ℝ} (ha0 : 0 ≤ a) (hp1 : 1 < p)
    (hK : IsExpPolyIntegralKernelBound b p βStar C_K δ K) :
    NormedSpace.HasGeneralizedLipschitzConst
      (weightedLpScale a b p hp1.le) (weightedLpScale a b p hp1.le)
      ((p - 1) / (p * δ)) (weightedIntegralLipConst a b p βStar C_K δ *
        max 1 ((b - a) ^ (1 / ((p - 1) / (p * δ)) - 1 / (1 / δ))))
      (fun h u ↦ weightedIntegralOp ha0 hp1 hK h u) :=
  (weightedIntegralOp_hasGeneralizedLipschitzConst_sharp ha0 hp1 hK).mono_exp
    (div_pos (sub_pos.mpr hp1) (mul_pos (lt_trans zero_lt_one hp1) hK.2.2.1))
    ((div_le_div_iff₀ (mul_pos (lt_trans zero_lt_one hp1) hK.2.2.1) hK.2.2.1).mpr
      (by nlinarith [hK.2.2.1]))

/-- Necessary upper bounds on `δ` when the Ovsyannikov exponent satisfies `q ≥ 1` or `q > 2`. -/
theorem weightedIntegralOp_exponent_bounds {p δ : ℝ} (hp1 : 1 < p) (hδ : 0 < δ) :
    (1 ≤ (p - 1) / (p * δ) → δ ≤ (p - 1) / p ∧ (p - 1) / p < 1) ∧
    (2 < (p - 1) / (p * δ) → δ < (p - 1) / (2 * p)) ∧
    (1 ≤ 1 / δ → δ ≤ 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  refine ⟨fun h ↦ ⟨?_, (div_lt_one hp0).mpr (by linarith)⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [le_div_iff₀ (mul_pos hp0 hδ), one_mul] at h; exact (le_div_iff₀ hp0).mpr (by linarith)
  · rw [lt_div_iff₀ (mul_pos hp0 hδ)] at h; exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  · exact (one_le_div hδ).mp h

/-- Diagonal blow-up and $B_\alpha$-unboundedness on $L^p(\mathbb{R}, e^{-\alpha|x|}\,dx)$
for every $\alpha \in \mathbb{R}$, given `b < βStar`, `1 < p`, and `δ > 0`. -/
theorem weightedIntegralOp_unbounded_diagonal {b p βStar δ : ℝ}
    (hbβStar : b < βStar) (hp1 : 1 < p) (hδ : 0 < δ) :
    ∃ K : ℝ → ℝ → ℝ,
      IsExpPolyIntegralKernelBound b p βStar 1 δ K ∧
      Tendsto (fun x : ℝ ↦ K x x) atTop atTop ∧
      ∀ (α C : ℝ), ∃ u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedLebesgueMeasure α),
        u ≠ 0 ∧
        MemLp (weightedIntegralRaw K u) (ENNReal.ofReal p) (weightedLebesgueMeasure α) ∧
        C * (eLpNorm (u : ℝ → ℝ) (ENNReal.ofReal p) (weightedLebesgueMeasure α)).toReal <
          (eLpNorm (weightedIntegralRaw K u) (ENNReal.ofReal p)
            (weightedLebesgueMeasure α)).toReal := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  let K : ℝ → ℝ → ℝ := fun x y ↦
    if |x - y| ≤ 1 then Real.exp (-(βStar / p) * |x - y|) * (1 + |y|) ^ δ else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have hexp_band {x y : ℝ} (hxy : |x - y| ≤ 1) :
      Real.exp (-|βStar / p|) ≤ Real.exp (-(βStar / p) * |x - y|) ∧
        Real.exp (-(βStar / p) * |x - y|) ≤ Real.exp (|βStar / p|) := by
    have habs_le : abs (-(βStar / p) * |x - y|) ≤ |βStar / p| := by
      rw [abs_mul, abs_neg, abs_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
    exact ⟨Real.exp_le_exp.mpr ((neg_le_neg habs_le).trans (neg_abs_le _)),
      Real.exp_le_exp.mpr ((le_abs_self _).trans habs_le)⟩
  refine ⟨K, ⟨hbβStar, zero_lt_one, hδ, hK_meas, Eventually.of_forall fun x y ↦ ?_⟩, ?_, ?_⟩
  · dsimp only [K]; split_ifs with hxy
    · rw [one_mul, abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  · rw [show (fun x : ℝ ↦ K x x) = fun x : ℝ ↦ (1 + |x|) ^ δ by ext x; simp [K]]
    exact (tendsto_rpow_atTop hδ).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_abs_atTop_atTop)
  · intro α C
    let c₀ : ℝ := Real.exp (-|βStar / p| - 2 * |α| / p)
    have ht : Tendsto (fun n : ℕ ↦ c₀ * (1 + (n : ℝ)) ^ δ) atTop atTop :=
      Tendsto.const_mul_atTop (Real.exp_pos _) ((tendsto_rpow_atTop hδ).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop))
    obtain ⟨n, hn⟩ := eventually_atTop.mp (ht.eventually_gt_atTop (max C 0))
    have hnC : C < c₀ * (1 + (n : ℝ)) ^ δ := lt_of_le_of_lt (le_max_left C 0) (hn n le_rfl)
    let I_n : Set ℝ := Set.Icc (n : ℝ) ((n : ℝ) + 1)
    let J_n : Set ℝ := Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 2)
    have hI_meas : MeasurableSet I_n := measurableSet_Icc
    have hJ_meas : MeasurableSet J_n := measurableSet_Icc
    have hI_vol : volume I_n = 1 := by simp [I_n, Real.volume_Icc]
    have hI_lt_top : volume I_n < ⊤ := by rw [hI_vol]; exact ENNReal.one_lt_top
    have hI_real : volume.real I_n = 1 := by simp [Measure.real, hI_vol]
    let f_n : ℝ → ℝ := I_n.indicator (fun _ ↦ (1 : ℝ))
    have hweight_bounds (z : ℝ) (hz : z ∈ I_n) :
        Real.exp (-|α|) * Real.exp (-α * (n : ℝ)) ≤ Real.exp (-α * |z|) ∧
          Real.exp (-α * |z|) ≤ Real.exp (|α|) * Real.exp (-α * (n : ℝ)) := by
      rw [abs_of_nonneg (le_trans (Nat.cast_nonneg n) hz.1), ← Real.exp_add, ← Real.exp_add]
      have hbounds := abs_le.mp (show |α * (z - (n : ℝ))| ≤ |α| by
        rw [abs_mul, abs_of_nonneg (by linarith [hz.1] : 0 ≤ z - (n : ℝ))]
        nlinarith [abs_nonneg α, hz.2])
      exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
    have hf_congr_eq : (fun z : ℝ ↦ |f_n z| ^ p * Real.exp (-α * |z|)) =
        I_n.indicator (fun z : ℝ ↦ Real.exp (-α * |z|)) := by
      ext z; dsimp only [f_n]; by_cases hz : z ∈ I_n <;> simp [hz, Real.zero_rpow hp_pos.ne']
    have hwm : Measurable (fun z : ℝ ↦ |z|) := measurable_norm
    have hf_memLp : MemLp f_n (ENNReal.ofReal p) (weightedLebesgueMeasure α) :=
      (memLp_expWeightedMeasure_iff hwm hp1.le
        (measurable_const.indicator hI_meas).aestronglyMeasurable).mpr (by
          rw [hf_congr_eq]
          exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator hI_meas)
    let u := hf_memLp.toLp f_n
    have hu_ae : (u : ℝ → ℝ) =ᵐ[volume] f_n := by
      rw [← ae_expWeightedMeasure_eq hwm α]; exact hf_memLp.coeFn_toLp
    have hu_norm_p : ‖u‖ ^ p = ∫ z : ℝ in I_n, Real.exp (-α * |z|) :=
      (norm_rpow_expWeightedLp_eq_integral hwm hp1.le u).trans (by
        rw [integral_congr_ae (hu_ae.mono fun z hz ↦ by rw [hz]), hf_congr_eq,
          integral_indicator hI_meas])
    have hI_exp_lower :
        Real.exp (-|α|) * Real.exp (-α * (n : ℝ)) ≤ ∫ z : ℝ in I_n, Real.exp (-α * |z|) :=
      ((setIntegral_const _).trans (by rw [hI_real, smul_eq_mul, one_mul])).symm.trans_le
        (setIntegral_mono_on (integrableOn_const (hs := hI_lt_top.ne))
          (Continuous.integrableOn_Icc (by fun_prop)) hI_meas fun z hz ↦ (hweight_bounds z hz).1)
    have hu_norm_upper : ‖u‖ ^ p ≤ Real.exp (|α|) * Real.exp (-α * (n : ℝ)) :=
      hu_norm_p.trans_le ((setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
        (integrableOn_const (hs := hI_lt_top.ne)) hI_meas
        fun z hz ↦ (hweight_bounds z hz).2).trans_eq
        ((setIntegral_const _).trans (by rw [hI_real, smul_eq_mul, one_mul])))
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have h0 : ‖u‖ ^ p = 0 := by rw [hu0, norm_zero, Real.zero_rpow hp_pos.ne']
      linarith [hu_norm_p ▸ hI_exp_lower,
        mul_pos (Real.exp_pos (-|α|)) (Real.exp_pos (-α * (n : ℝ)))]
    have hAu_eq_fn (x : ℝ) : weightedIntegralRaw K u x = ∫ y : ℝ in I_n, K x y := by
      rw [weightedIntegralRaw_apply, integral_congr_ae (hu_ae.mono fun y hy ↦ by rw [hy]),
        show (fun y : ℝ ↦ K x y * f_n y) = I_n.indicator (fun y : ℝ ↦ K x y) by
          ext y; dsimp only [f_n]; by_cases hy : y ∈ I_n <;> simp [hy],
        integral_indicator hI_meas]
    let M_u : ℝ := Real.exp (|βStar / p|) * (1 + ((n : ℝ) + 1)) ^ δ
    have hK_le_Mu {x y : ℝ} (hy : y ∈ I_n) : |K x y| ≤ M_u := by
      dsimp only [K, M_u]; split_ifs with hxy
      · rw [abs_of_nonneg (by positivity), abs_of_nonneg (le_trans (Nat.cast_nonneg n) hy.1)]
        exact mul_le_mul (hexp_band hxy).2
          (Real.rpow_le_rpow (by linarith [hy.1]) (by linarith [hy.2]) hδ.le)
          (Real.rpow_nonneg (by linarith [hy.1]) _) (Real.exp_pos _).le
      · rw [abs_zero]; positivity
    have hK_int_I (x : ℝ) : IntegrableOn (fun y : ℝ ↦ K x y) I_n :=
      IntegrableOn.of_bound hI_lt_top
        (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M_u
        ((ae_restrict_mem hI_meas).mono fun y hy ↦ by rw [Real.norm_eq_abs]; exact hK_le_Mu hy)
    have hAu_supp_and_bound (x : ℝ) :
        |weightedIntegralRaw K u x| ≤ J_n.indicator (fun _ ↦ M_u) x := by
      rw [hAu_eq_fn]; by_cases hxJ : x ∈ J_n
      · rw [Set.indicator_of_mem hxJ]
        exact abs_integral_le_integral_abs.trans
          ((setIntegral_mono_on (hK_int_I x).norm (integrableOn_const (hs := hI_lt_top.ne))
            hI_meas fun y hy ↦ by rw [Real.norm_eq_abs]; exact hK_le_Mu hy).trans_eq
            ((setIntegral_const M_u).trans (by rw [hI_real, smul_eq_mul, one_mul])))
      · rw [Set.indicator_of_notMem hxJ, setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
          dsimp only [K]; refine ite_eq_right_iff.mpr fun hxy ↦ False.elim ?_
          have hb := abs_le.mp hxy; exact hxJ ⟨by linarith [hy.1, hb.1], by linarith [hy.2, hb.2]⟩]
        simp
    have hprod : StronglyMeasurable (fun p : ℝ × ℝ ↦ I_n.indicator (fun y ↦ K p.1 y) p.2) := by
      convert (hK_meas.indicator (MeasurableSet.univ.prod hI_meas)).stronglyMeasurable using 1
      ext ⟨x, y⟩; simp [Set.indicator_apply]
    have hAu_ae_meas : AEStronglyMeasurable (weightedIntegralRaw K u) volume :=
      (hprod.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr
        (Eventually.of_forall fun x ↦ by simp only [integral_indicator hI_meas, hAu_eq_fn])
    have hAu_memLp :
        MemLp (weightedIntegralRaw K u) (ENNReal.ofReal p) (weightedLebesgueMeasure α) := by
      refine (memLp_expWeightedMeasure_iff hwm hp1.le hAu_ae_meas).mpr
        (((Continuous.integrableOn_Icc (by fun_prop : Continuous fun x : ℝ ↦
            M_u ^ p * Real.exp (-α * |x|))).integrable_indicator hJ_meas).mono'
          ((hAu_ae_meas.norm.aemeasurable.pow_const p).mul
            (hwm.const_mul (-α)).exp.aemeasurable).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_))
      rw [Real.norm_of_nonneg (by positivity)]
      have hbound := hAu_supp_and_bound x
      by_cases hxJ : x ∈ J_n
      · rw [Set.indicator_of_mem hxJ] at hbound ⊢
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) hbound hp_pos.le) (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hxJ] at hbound ⊢
        rw [abs_nonpos_iff.mp hbound, abs_zero, Real.zero_rpow hp_pos.ne', zero_mul]
    let L_diag : ℝ := Real.exp (-|βStar / p|) * (1 + (n : ℝ)) ^ δ
    have hAu_lower_on_I (x : ℝ) (hx : x ∈ I_n) : L_diag ≤ weightedIntegralRaw K u x := by
      rw [hAu_eq_fn]
      refine ((setIntegral_const L_diag).trans
        (by rw [hI_real, smul_eq_mul, one_mul])).symm.trans_le
        (setIntegral_mono_on (integrableOn_const (hs := hI_lt_top.ne)) (hK_int_I x) hI_meas
          fun y hy ↦ ?_)
      dsimp only [K, L_diag]
      have hxy : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h,
        abs_of_nonneg (le_trans (Nat.cast_nonneg n) hy.1)]
      exact mul_le_mul (hexp_band hxy).1
        (Real.rpow_le_rpow (by positivity) (by linarith [hy.1]) hδ.le)
        (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    refine ⟨u, hu_ne, hAu_memLp, ?_⟩
    let Au := hAu_memLp.toLp (weightedIntegralRaw K u)
    have hAu_coe : (Au : ℝ → ℝ) =ᵐ[volume] weightedIntegralRaw K u := by
      rw [← ae_expWeightedMeasure_eq hwm α]; exact hAu_memLp.coeFn_toLp
    have hAu_int_full := (memLp_expWeightedMeasure_iff hwm hp1.le hAu_ae_meas).mp hAu_memLp
    have hL_diag_nonneg : 0 ≤ L_diag := by dsimp only [L_diag]; positivity
    have hAu_norm_p : L_diag ^ p * (Real.exp (-|α|) * Real.exp (-α * (n : ℝ))) ≤ ‖Au‖ ^ p :=
      calc L_diag ^ p * (Real.exp (-|α|) * Real.exp (-α * (n : ℝ)))
          ≤ ∫ x : ℝ in I_n, L_diag ^ p * Real.exp (-α * |x|) :=
            (mul_le_mul_of_nonneg_left hI_exp_lower (Real.rpow_nonneg hL_diag_nonneg p)).trans_eq
              (integral_const_mul (μ := volume.restrict I_n) (L_diag ^ p)
                (fun x : ℝ ↦ Real.exp (-α * |x|))).symm
        _ ≤ ∫ x : ℝ in I_n, |weightedIntegralRaw K u x| ^ p * Real.exp (-α * |x|) :=
            setIntegral_mono_on ((Continuous.integrableOn_Icc (by fun_prop :
                Continuous fun x : ℝ ↦ Real.exp (-α * |x|))).const_mul (L_diag ^ p))
              hAu_int_full.integrableOn hI_meas fun x hx ↦ mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by positivity) ((hAu_lower_on_I x hx).trans (le_abs_self _))
                  hp_pos.le) (Real.exp_pos _).le
        _ ≤ ‖Au‖ ^ p :=
            (setIntegral_le_integral hAu_int_full
              (Eventually.of_forall fun _ ↦ by positivity)).trans_eq
              ((integral_congr_ae (hAu_coe.mono fun x hx ↦ by rw [hx])).symm.trans
                (norm_rpow_expWeightedLp_eq_integral hwm hp1.le Au).symm)
    have hexp_id :
        (c₀ * (1 + (n : ℝ)) ^ δ) ^ p * (Real.exp (|α|) * Real.exp (-α * (n : ℝ))) =
          L_diag ^ p * (Real.exp (-|α|) * Real.exp (-α * (n : ℝ))) := by
      dsimp only [c₀, L_diag]
      rw [Real.mul_rpow (Real.exp_pos _).le (by positivity),
        Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul, ← Real.exp_mul]
      calc Real.exp ((-|βStar / p| - 2 * |α| / p) * p) * ((1 + (n : ℝ)) ^ δ) ^ p *
              (Real.exp (|α|) * Real.exp (-α * (n : ℝ)))
          = (Real.exp ((-|βStar / p| - 2 * |α| / p) * p) * Real.exp (|α|)) *
              (((1 + (n : ℝ)) ^ δ) ^ p * Real.exp (-α * (n : ℝ))) := by ring
        _ = (Real.exp (-|βStar / p| * p) * Real.exp (-|α|)) *
              (((1 + (n : ℝ)) ^ δ) ^ p * Real.exp (-α * (n : ℝ))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; field_simp [hp_pos.ne']; ring
        _ = Real.exp (-|βStar / p| * p) * ((1 + (n : ℝ)) ^ δ) ^ p *
              (Real.exp (-|α|) * Real.exp (-α * (n : ℝ))) := by ring
    have hcoeff_p : ((c₀ * (1 + (n : ℝ)) ^ δ) * ‖u‖) ^ p ≤ ‖Au‖ ^ p := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg u)]
      exact (mul_le_mul_of_nonneg_left hu_norm_upper (by positivity)).trans
        (hexp_id.trans_le hAu_norm_p)
    have hlt := (mul_lt_mul_of_pos_right hnC (norm_pos_iff.mpr hu_ne)).trans_le
      (le_of_rpow_p_le hp_pos (by positivity) (norm_nonneg Au) hcoeff_p)
    rwa [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hAu_memLp.coeFn_toLp] at hlt

/-! ### 3. Example 2: Infinite Matrix Operators on Weighted $\ell^p(\mathbb{Z}, e^{-\alpha|k|})$ -/

private lemma measurable_int_abs : Measurable (fun k : ℤ ↦ |(k : ℝ)|) := measurable_of_countable _

private lemma summable_exp_neg_mul_abs_int {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℤ ↦ Real.exp (-ε * |(n : ℝ)|)) := by
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-ε)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hgeom.congr fun n ↦ ?_, hgeom.congr fun n ↦ ?_⟩
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_nat_mul]; congr 1; ring
  · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
      ← Real.exp_nat_mul]; congr 1; ring

private lemma tsum_exp_neg_mul_abs_int_le {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℤ, Real.exp (-ε * |(n : ℝ)|)) ≤ 2 / (1 - Real.exp (-ε)) := by
  let r : ℝ := Real.exp (-ε)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hpos : ∀ n : ℕ, Real.exp (-ε * |((n : ℤ) : ℝ)|) = r ^ n := fun n ↦ by
    dsimp only [r]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_nat_mul]
    congr 1; ring
  have hneg : ∀ n : ℕ, Real.exp (-ε * |(((-( (n : ℤ) + 1 )) : ℤ) : ℝ)|) = r ^ (n + 1) := by
    intro n; dsimp only [r]
    rw [show |(((-( (n : ℤ) + 1 )) : ℤ) : ℝ)| = (n : ℝ) + 1 by
        push_cast; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]; ring,
      ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [tsum_of_nat_of_neg_add_one (hgeom.congr fun n ↦ (hpos n).symm)
    (((summable_nat_add_iff 1).mpr hgeom).congr fun n ↦ (hneg n).symm)]
  simp_rw [hpos, hneg]
  have hle := Summable.tsum_le_tsum (fun n ↦ pow_le_pow_of_le_one hr0 hr1.le (Nat.le_add_right n 1))
    ((summable_nat_add_iff 1).mpr hgeom) hgeom
  rw [tsum_geometric_of_lt_one hr0 hr1] at hle ⊢
  change (1 - r)⁻¹ + ∑' n : ℕ, r ^ (n + 1) ≤ 2 / (1 - r)
  linarith [show (1 - r)⁻¹ + (1 - r)⁻¹ = 2 / (1 - r) by ring]

private lemma integral_count_eq_tsum_of_nonneg {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) :
    ∫ x, f x ∂Measure.count = ∑' x, f x := by
  have hint := integrable_count_iff.mpr (hf.congr fun x ↦ (Real.norm_of_nonneg (hf0 x)).symm)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hint.aestronglyMeasurable,
    lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg hf0 hf,
    ENNReal.toReal_ofReal (tsum_nonneg hf0)]

private lemma integral_count_eq_tsum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : α → ℝ} (hf : Integrable f Measure.count) : ∫ x, f x ∂Measure.count = ∑' x, f x := by
  have hsum : Summable f := summable_norm_iff.mp (integrable_count_iff.mp hf)
  have hpos : Summable (fun x ↦ max (f x) 0) := hsum.norm.of_nonneg_of_le
    (fun _ ↦ le_max_right _ _) (fun _ ↦ max_le (le_abs_self _) (abs_nonneg _))
  have hneg : Summable (fun x ↦ max (-f x) 0) := hsum.neg.norm.of_nonneg_of_le
    (fun _ ↦ le_max_right _ _) (fun _ ↦ max_le (le_abs_self _) (abs_nonneg _))
  have hdec : f = fun x ↦ max (f x) 0 - max (-f x) 0 := by
    ext x; rcases le_total 0 (f x) with hx | hx <;> simp [hx]
  conv_lhs => rw [hdec]
  rw [integral_sub
      (integrable_count_iff.mpr (hpos.congr fun _ ↦ (Real.norm_of_nonneg (le_max_right _ _)).symm))
      (integrable_count_iff.mpr (hneg.congr fun _ ↦ (Real.norm_of_nonneg (le_max_right _ _)).symm)),
    integral_count_eq_tsum_of_nonneg (fun _ ↦ le_max_right _ _) hpos,
    integral_count_eq_tsum_of_nonneg (fun _ ↦ le_max_right _ _) hneg, ← hpos.tsum_sub hneg, ← hdec]

private lemma count_ae_iff_forall {α : Type*} [MeasurableSpace α]
    {P : α → Prop} : (∀ᵐ x ∂Measure.count, P x) ↔ ∀ x, P x := by
  rw [ae_iff, Measure.count_eq_zero_iff]
  exact ⟨fun h x ↦ by by_contra hx; exact Set.notMem_empty x (h ▸ hx),
    fun h ↦ Set.eq_empty_of_forall_notMem fun x hx ↦ hx (h x)⟩

/-- The exponentially weighted counting measure `e^{-\alpha |k|}` on `ℤ`. -/
noncomputable abbrev weightedIntMeasure (α : ℝ) : Measure ℤ :=
  expWeightedMeasure Measure.count (fun k : ℤ ↦ |(k : ℝ)|) α

theorem weightedIntMeasure_def (α : ℝ) :
    weightedIntMeasure α =
      Measure.count.withDensity (fun k : ℤ ↦ ENNReal.ofReal (Real.exp (-α * |(k : ℝ)|))) := rfl

/-- The exponentially weighted sequence Banach scale
`B_\alpha = \ell^p(\mathbb{Z}, e^{-\alpha|k|})` on `[a, b]` for `1 ≤ p`. -/
noncomputable abbrev weightedSeqLpScale (a b p : ℝ) (hp : 1 ≤ p) : NormedSpace.BanachScale a b :=
  expWeightedLpScale Measure.count (w := fun k : ℤ ↦ |(k : ℝ)|)
    (fun _ ↦ abs_nonneg _) (measurable_of_countable _) a b p hp

/-- Quantitative exponential-polynomial matrix bound for `A : ℤ → ℤ → ℝ` on `[a, b]`:
there exist `βStar > b`, `C_A > 0`, and `δ > 0` such that
`|A k j| ≤ C_A * exp(-(βStar / p) * |k - j|) * (1 + |j|)^δ` for all `k, j ∈ ℤ`. -/
@[expose] def IsExpPolyMatrixBound (b p βStar C_A δ : ℝ) (A : ℤ → ℤ → ℝ) : Prop :=
  b < βStar ∧ 0 < C_A ∧ 0 < δ ∧
    ∀ k j : ℤ,
      |A k j| ≤ C_A * Real.exp (-(βStar / p) * |(k : ℝ) - (j : ℝ)|) * (1 + |(j : ℝ)|) ^ δ

theorem isExpPolyMatrixBound_def (b p βStar C_A δ : ℝ) (A : ℤ → ℤ → ℝ) :
    IsExpPolyMatrixBound b p βStar C_A δ A =
      (b < βStar ∧ 0 < C_A ∧ 0 < δ ∧
        ∀ k j : ℤ,
          |A k j| ≤ C_A * Real.exp (-(βStar / p) * |(k : ℝ) - (j : ℝ)|) * (1 + |(j : ℝ)|) ^ δ) :=
  rfl

@[simp, grind =]
theorem isExpPolyMatrixBound_iff (b p βStar C_A δ : ℝ) (A : ℤ → ℤ → ℝ) :
    IsExpPolyMatrixBound b p βStar C_A δ A ↔
      b < βStar ∧ 0 < C_A ∧ 0 < δ ∧
        ∀ k j : ℤ,
          |A k j| ≤ C_A * Real.exp (-(βStar / p) * |(k : ℝ) - (j : ℝ)|) * (1 + |(j : ℝ)|) ^ δ :=
  Iff.rfl

/-- Existential exponential-polynomial matrix condition for `A : ℤ → ℤ → ℝ`. -/
@[expose] def IsExpPolyMatrix (b p δ : ℝ) (A : ℤ → ℤ → ℝ) : Prop :=
  ∃ βStar C_A, IsExpPolyMatrixBound b p βStar C_A δ A

theorem isExpPolyMatrix_def (b p δ : ℝ) (A : ℤ → ℤ → ℝ) :
    IsExpPolyMatrix b p δ A = ∃ βStar C_A, IsExpPolyMatrixBound b p βStar C_A δ A := rfl

@[simp, grind =]
theorem isExpPolyMatrix_iff (b p δ : ℝ) (A : ℤ → ℤ → ℝ) :
    IsExpPolyMatrix b p δ A ↔ ∃ βStar C_A, IsExpPolyMatrixBound b p βStar C_A δ A := Iff.rfl

/-- Pointwise matrix-vector action `(Au)_k = ∑' j : ℤ, A k j * u j`. -/
@[expose] noncomputable def weightedMatrixRaw (A : ℤ → ℤ → ℝ) (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  ∑' j : ℤ, A k j * u j

theorem weightedMatrixRaw_def (A : ℤ → ℤ → ℝ) (u : ℤ → ℝ) (k : ℤ) :
    weightedMatrixRaw A u k = ∑' j : ℤ, A k j * u j := rfl

@[simp, grind =]
theorem weightedMatrixRaw_apply (A : ℤ → ℤ → ℝ) (u : ℤ → ℝ) (k : ℤ) :
    weightedMatrixRaw A u k = ∑' j : ℤ, A k j * u j := rfl

/-- Explicit generalized Lipschitz constant for the weighted infinite-matrix operator under
`IsExpPolyMatrixBound b p βStar C_A δ A`. -/
@[expose] noncomputable def weightedMatrixLipConst (a b p βStar C_A δ : ℝ) : ℝ :=
  C_A * (max ((b - a) / (p * δ)) 1 * (p * δ)) ^ δ * (2 / (1 - Real.exp (-((βStar - b) / p))))

theorem weightedMatrixLipConst_def (a b p βStar C_A δ : ℝ) :
    weightedMatrixLipConst a b p βStar C_A δ =
      C_A * (max ((b - a) / (p * δ)) 1 * (p * δ)) ^ δ *
        (2 / (1 - Real.exp (-((βStar - b) / p)))) := rfl

theorem weightedMatrixLipConst_pos {a b p βStar C_A δ : ℝ}
    (hp : 0 < p) (hδ : 0 < δ) (hCA : 0 < C_A) (hbβStar : b < βStar) :
    0 < weightedMatrixLipConst a b p βStar C_A δ := by
  rw [weightedMatrixLipConst_def]
  have h1 : 0 < max ((b - a) / (p * δ)) 1 * (p * δ) :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (mul_pos hp hδ)
  have h2 : 0 < 1 - Real.exp (-((βStar - b) / p)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (sub_pos.mpr hbβStar) hp)))
  positivity

private lemma weightedMatrix_estimates {a b p βStar C_A δ : ℝ} {A : ℤ → ℤ → ℝ}
    (hFact : Fact (1 ≤ ENNReal.ofReal p))
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hA : IsExpPolyMatrixBound b p βStar C_A δ A)
    {α β : Set.Icc a b} (h : α < β)
    (u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedIntMeasure α.1)) :
    (∀ k : ℤ, Summable (fun j : ℤ ↦ A k j * u j)) ∧
      ∃ hMem : MemLp (weightedMatrixRaw A u) (ENNReal.ofReal p) (weightedIntMeasure β.1),
        ‖hMem.toLp (weightedMatrixRaw A u)‖ ≤
          (weightedMatrixLipConst a b p βStar C_A δ / ((β : ℝ) - (α : ℝ)) ^ δ) * ‖u‖ := by
  let := hFact
  obtain ⟨hbβStar, hCA, hδ, hAbound⟩ := hA
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  have hβα_pos : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr h
  have hββStar : (β : ℝ) ≤ βStar := β.2.2.trans hbβStar.le
  set ε : ℝ := (βStar - (β : ℝ)) / p
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr (lt_of_le_of_lt β.2.2 hbβStar)) hp_pos
  set ε_b : ℝ := (βStar - b) / p
  have hεb_pos : 0 < ε_b := div_pos (sub_pos.mpr hbβStar) hp_pos
  have hεb_le : ε_b ≤ ε := div_le_div_of_nonneg_right (sub_le_sub_left β.2.2 βStar) hp_pos.le
  set C_conv : ℝ := 2 / (1 - Real.exp (-ε_b))
  have hdenom_b : 0 < 1 - Real.exp (-ε_b) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hεb_pos))
  have hCconv_pos : 0 < C_conv := div_pos zero_lt_two hdenom_b
  have hconv_int_y (k : ℤ) :
      Integrable (fun j : ℤ ↦ Real.exp (-ε * |(k : ℝ) - (j : ℝ)|)) Measure.count :=
    integrable_count_iff.mpr ((((Equiv.subLeft k).summable_iff).mpr
      (summable_exp_neg_mul_abs_int hε_pos)).congr fun j ↦ by
        simp [Real.norm_of_nonneg (Real.exp_pos _).le, Int.cast_sub])
  have hconv_le_y (k : ℤ) :
      (∫ j : ℤ, Real.exp (-ε * |(k : ℝ) - (j : ℝ)|) ∂Measure.count) ≤ C_conv := by
    rw [integral_count_eq_tsum (hconv_int_y k),
      show (∑' j : ℤ, Real.exp (-ε * |(k : ℝ) - (j : ℝ)|)) = ∑' n : ℤ, Real.exp (-ε * |(n : ℝ)|) by
        simpa [Equiv.subLeft_apply, Int.cast_sub] using
          (Equiv.subLeft k).tsum_eq (fun n : ℤ ↦ Real.exp (-ε * |(n : ℝ)|))]
    exact (tsum_exp_neg_mul_abs_int_le hε_pos).trans (div_le_div_of_nonneg_left zero_le_two hdenom_b
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hεb_le)) 1))
  obtain ⟨hAu_int, _, hAu_int_p, hAu_bound⟩ :=
    expPolyKernel_core (measurable_of_countable (Int.cast : ℤ → ℝ)) ha0 hp1 hδ hCA hCconv_pos
      (measurable_of_countable (Function.uncurry A)) hAbound α.2.1 h β.2.2 hββStar
      hconv_int_y (fun j ↦ by simpa only [abs_sub_comm] using hconv_int_y j)
      hconv_le_y (fun j ↦ by simpa only [abs_sub_comm] using hconv_le_y j) u
  have hAu_eq (k : ℤ) : (∫ j : ℤ, A k j * u j ∂Measure.count) = weightedMatrixRaw A u k :=
    integral_count_eq_tsum (hAu_int k)
  have hAu_memLp : MemLp (weightedMatrixRaw A u) (ENNReal.ofReal p) (weightedIntMeasure β.1) :=
    (memLp_expWeightedMeasure_iff measurable_int_abs hp1.le
      (measurable_of_countable (weightedMatrixRaw A u)).aestronglyMeasurable).mpr
      (by simp_rw [← hAu_eq]; exact hAu_int_p)
  refine ⟨fun k ↦ summable_norm_iff.mp (integrable_count_iff.mp (hAu_int k)), hAu_memLp, ?_⟩
  let Au := hAu_memLp.toLp (weightedMatrixRaw A u)
  have hAu_coe : ∀ k : ℤ, Au k = weightedMatrixRaw A u k := by
    rw [← count_ae_iff_forall, ← ae_expWeightedMeasure_eq measurable_int_abs β.1]
    exact hAu_memLp.coeFn_toLp
  have hL_pos := weightedMatrixLipConst_pos (a := a) hp_pos hδ hCA hbβStar
  have hnorm_p : ‖Au‖ ^ p ≤
      ((weightedMatrixLipConst a b p βStar C_A δ / ((β : ℝ) - (α : ℝ)) ^ δ) * ‖u‖) ^ p := by
    have h1 := norm_rpow_expWeightedLp_eq_integral measurable_int_abs hp1.le Au
    simp only [hAu_coe] at h1; rw [Real.mul_rpow (by positivity) (norm_nonneg u), h1]
    dsimp only [weightedMatrixLipConst, C_conv, ε_b]; simp_rw [← hAu_eq]; exact hAu_bound
  change ‖Au‖ ≤ _; exact le_of_rpow_p_le hp_pos (norm_nonneg Au) (by positivity) hnorm_p

private noncomputable def weightedMatrixLpOp {a b p βStar C_A δ : ℝ} {A : ℤ → ℤ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hA : IsExpPolyMatrixBound b p βStar C_A δ A)
    {α β : Set.Icc a b} (h : α < β) [Fact (1 ≤ ENNReal.ofReal p)] :
    MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedIntMeasure α.1) →L[ℝ]
      MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedIntMeasure β.1) :=
  expWeightedLinearOp (X := ℤ) (μ₀ := Measure.count) measurable_int_abs
    (fact_one_le_ofReal hp1.le) (weightedMatrixRaw A)
    (fun u ↦ (weightedMatrix_estimates (fact_one_le_ofReal hp1.le) ha0 hp1 hA h u).2.1)
    (fun u v ↦ by
      have huv := Lp.coeFn_add u v
      rw [ae_expWeightedMeasure_eq (w := fun k : ℤ ↦ |(k : ℝ)|) measurable_int_abs α.1] at huv
      have huv' := (count_ae_iff_forall (α := ℤ)).mp huv
      refine Eventually.of_forall fun k ↦ ?_
      simp only [Pi.add_apply, weightedMatrixRaw_apply, huv', mul_add]
      exact ((weightedMatrix_estimates (fact_one_le_ofReal hp1.le) ha0 hp1 hA h u).1 k).tsum_add
        ((weightedMatrix_estimates (fact_one_le_ofReal hp1.le) ha0 hp1 hA h v).1 k))
    (fun c u ↦ by
      let cu : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedIntMeasure α.1) := c • u
      have hcu : (cu : ℤ → ℝ) =ᵐ[Measure.count] c • (u : ℤ → ℝ) := by
        rw [← ae_expWeightedMeasure_eq (w := fun k : ℤ ↦ |(k : ℝ)|) measurable_int_abs α.1]
        exact Lp.coeFn_smul c u
      have hcu' := (count_ae_iff_forall (α := ℤ)).mp hcu
      refine Eventually.of_forall fun k ↦ ?_
      have hfun : (fun j : ℤ ↦ A k j * (cu : ℤ → ℝ) j) = fun j : ℤ ↦ c * (A k j * u j) := by
        ext j; rw [hcu' j]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      change ∑' j : ℤ, A k j * (cu : ℤ → ℝ) j = c * ∑' j : ℤ, A k j * u j
      rw [hfun, tsum_mul_left])
    (fun u ↦ (weightedMatrix_estimates (fact_one_le_ofReal hp1.le) ha0 hp1 hA h u).2.2)

/-- The bounded linear infinite-matrix operator `(Au)_k = ∑' j : ℤ, A k j * u j` mapping
`(weightedSeqLpScale a b p hp1.le).space α →L[ℝ] (weightedSeqLpScale a b p hp1.le).space β`
for `α < β`. -/
noncomputable def weightedMatrixOp {a b p βStar C_A δ : ℝ} {A : ℤ → ℤ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hA : IsExpPolyMatrixBound b p βStar C_A δ A)
    {α β : Set.Icc a b} (h : α < β) :
    (weightedSeqLpScale a b p hp1.le).space α →L[ℝ] (weightedSeqLpScale a b p hp1.le).space β :=
  let := fact_one_le_ofReal hp1.le
  weightedMatrixLpOp ha0 hp1 hA h

private lemma weightedMatrixLpOp_apply {a b p βStar C_A δ : ℝ} {A : ℤ → ℤ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hA : IsExpPolyMatrixBound b p βStar C_A δ A)
    {α β : Set.Icc a b} (h : α < β) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedIntMeasure α.1)) (k : ℤ) :
    (weightedMatrixLpOp ha0 hp1 hA h u : ℤ → ℝ) k = weightedMatrixRaw A u k := by
  revert k
  rw [← count_ae_iff_forall,
    ← ae_expWeightedMeasure_eq (w := fun k : ℤ ↦ |(k : ℝ)|) measurable_int_abs β.1]
  exact (weightedMatrix_estimates (fact_one_le_ofReal hp1.le) ha0 hp1 hA h u).2.1.coeFn_toLp

private lemma weightedMatrixLpOp_norm_sub_le {a b p βStar C_A δ : ℝ} {A : ℤ → ℤ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hA : IsExpPolyMatrixBound b p βStar C_A δ A)
    {α β : Set.Icc a b} (h : α < β) [Fact (1 ≤ ENNReal.ofReal p)]
    (u v : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedIntMeasure α.1)) :
    ‖weightedMatrixLpOp ha0 hp1 hA h u - weightedMatrixLpOp ha0 hp1 hA h v‖ ≤
      (weightedMatrixLipConst a b p βStar C_A δ / ((β : ℝ) - (α : ℝ)) ^ δ) * ‖u - v‖ := by
  rw [← map_sub]
  let w : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedIntMeasure α.1) := u - v
  have hcoe : weightedMatrixLpOp ha0 hp1 hA h w =
      (weightedMatrix_estimates (fact_one_le_ofReal hp1.le) ha0 hp1 hA h w).2.1.toLp
        (weightedMatrixRaw A w) := by
    refine weightedLp_ext_ae (w := fun k : ℤ ↦ |(k : ℝ)|) measurable_int_abs ?_
    have h2 := (weightedMatrix_estimates
      (fact_one_le_ofReal hp1.le) ha0 hp1 hA h w).2.1.coeFn_toLp
    rw [ae_expWeightedMeasure_eq (w := fun k : ℤ ↦ |(k : ℝ)|) measurable_int_abs β.1] at h2
    filter_upwards [h2] with k hk
    rw [weightedMatrixLpOp_apply, hk]
  change ‖weightedMatrixLpOp ha0 hp1 hA h w‖ ≤ _
  rw [hcoe]
  exact (weightedMatrix_estimates (fact_one_le_ofReal hp1.le) ha0 hp1 hA h w).2.2

private lemma weightedMatrixLpOp_isScaleCompatible {a b p βStar C_A δ : ℝ} {A : ℤ → ℤ → ℝ}
    (ha0 : 0 ≤ a) (hp1 : 1 < p) (hA : IsExpPolyMatrixBound b p βStar C_A δ A)
    {α α' β β' : Set.Icc a b} (hα : α ≤ α') (hβ : β ≤ β') (h₁ : α < β) (h₂ : α' < β')
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedIntMeasure α.1)) :
    expWeightedLpEmbed (w := fun k : ℤ ↦ |(k : ℝ)|) (fun _ ↦ abs_nonneg _) measurable_int_abs
      (Subtype.coe_le_coe.mpr hβ) (weightedMatrixLpOp ha0 hp1 hA h₁ u) =
      weightedMatrixLpOp ha0 hp1 hA h₂
        (expWeightedLpEmbed (w := fun k : ℤ ↦ |(k : ℝ)|) (fun _ ↦ abs_nonneg _) measurable_int_abs
          (Subtype.coe_le_coe.mpr hα) u) := by
  refine weightedLp_ext_ae (w := fun k : ℤ ↦ |(k : ℝ)|) measurable_int_abs ?_
  have h1 := expWeightedLpEmbed_ae (w := fun k : ℤ ↦ |(k : ℝ)|) (fun _ ↦ abs_nonneg _)
    measurable_int_abs (Subtype.coe_le_coe.mpr hβ) (weightedMatrixLpOp ha0 hp1 hA h₁ u)
  have hu_emb := (count_ae_iff_forall (α := ℤ)).mp (expWeightedLpEmbed_ae
    (w := fun k : ℤ ↦ |(k : ℝ)|) (fun _ ↦ abs_nonneg _) measurable_int_abs
    (Subtype.coe_le_coe.mpr hα) u)
  filter_upwards [h1] with k hk
  rw [hk, weightedMatrixLpOp_apply, weightedMatrixLpOp_apply]
  simp only [weightedMatrixRaw_apply, hu_emb]

/-- Sharp generalized Lipschitz estimate ($q = 1/\delta$) on
$B_\alpha = \ell^p(\mathbb{Z}, e^{-\alpha|k|})$ under `IsExpPolyMatrixBound`. -/
theorem weightedMatrixOp_hasGeneralizedLipschitzConst_sharp {a b p βStar C_A δ : ℝ}
    {A : ℤ → ℤ → ℝ} (ha0 : 0 ≤ a) (hp1 : 1 < p)
    (hA : IsExpPolyMatrixBound b p βStar C_A δ A) :
    NormedSpace.HasGeneralizedLipschitzConst
      (weightedSeqLpScale a b p hp1.le) (weightedSeqLpScale a b p hp1.le)
      (1 / δ) (weightedMatrixLipConst a b p βStar C_A δ)
      (fun h u ↦ weightedMatrixOp ha0 hp1 hA h u) := by
  let := fact_one_le_ofReal hp1.le
  have ⟨hbβStar, hCA, hδ, _⟩ := hA
  refine ⟨one_div_pos.mpr hδ, weightedMatrixLipConst_pos (lt_trans zero_lt_one hp1) hδ hCA hbβStar,
    fun hα hβ h₁ h₂ u ↦ weightedMatrixLpOp_isScaleCompatible ha0 hp1 hA hα hβ h₁ h₂ u,
    fun {α β} h u v ↦ ?_⟩
  rw [one_div_one_div]; exact weightedMatrixLpOp_norm_sub_le ha0 hp1 hA h u v

/-- Subquadratic generalized Lipschitz estimate ($q = (p - 1)/\delta$, $1 < p \le 2$) on
`weightedSeqLpScale`, via `HasGeneralizedLipschitzConst.mono_exp`. -/
theorem weightedMatrixOp_hasGeneralizedLipschitzConst_subquadratic {a b p βStar C_A δ : ℝ}
    {A : ℤ → ℤ → ℝ} (ha0 : 0 ≤ a) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hA : IsExpPolyMatrixBound b p βStar C_A δ A) :
    NormedSpace.HasGeneralizedLipschitzConst
      (weightedSeqLpScale a b p hp1.le) (weightedSeqLpScale a b p hp1.le)
      ((p - 1) / δ) (weightedMatrixLipConst a b p βStar C_A δ *
        max 1 ((b - a) ^ (1 / ((p - 1) / δ) - 1 / (1 / δ))))
      (fun h u ↦ weightedMatrixOp ha0 hp1 hA h u) :=
  (weightedMatrixOp_hasGeneralizedLipschitzConst_sharp ha0 hp1 hA).mono_exp
    (div_pos (sub_pos.mpr hp1) hA.2.2.1) (div_le_div_of_nonneg_right (by linarith) hA.2.2.1.le)

/-- Generalized Lipschitz estimate ($q = (p - 1)/(p\delta)$, $p > 1$) on `weightedSeqLpScale`
via `HasGeneralizedLipschitzConst.mono_exp`. -/
theorem weightedMatrixOp_hasGeneralizedLipschitzConst_paper {a b p βStar C_A δ : ℝ}
    {A : ℤ → ℤ → ℝ} (ha0 : 0 ≤ a) (hp1 : 1 < p)
    (hA : IsExpPolyMatrixBound b p βStar C_A δ A) :
    NormedSpace.HasGeneralizedLipschitzConst
      (weightedSeqLpScale a b p hp1.le) (weightedSeqLpScale a b p hp1.le)
      ((p - 1) / (p * δ)) (weightedMatrixLipConst a b p βStar C_A δ *
        max 1 ((b - a) ^ (1 / ((p - 1) / (p * δ)) - 1 / (1 / δ))))
      (fun h u ↦ weightedMatrixOp ha0 hp1 hA h u) :=
  (weightedMatrixOp_hasGeneralizedLipschitzConst_sharp ha0 hp1 hA).mono_exp
    (div_pos (sub_pos.mpr hp1) (mul_pos (lt_trans zero_lt_one hp1) hA.2.2.1))
    ((div_le_div_iff₀ (mul_pos (lt_trans zero_lt_one hp1) hA.2.2.1) hA.2.2.1).mpr
      (by nlinarith [hA.2.2.1]))

private lemma int_weightedLp_eq_of_ae {p α : ℝ}
    {u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedIntMeasure α)} {f : ℤ → ℝ}
    (h : (u : ℤ → ℝ) =ᵐ[weightedIntMeasure α] f) (k : ℤ) : u k = f k := by
  rw [ae_expWeightedMeasure_eq measurable_int_abs α] at h
  exact (count_ae_iff_forall (α := ℤ)).mp h k

/-- Diagonal blow-up and $\ell^p$-unboundedness on $B_\alpha = \ell^p(\mathbb{Z}, e^{-\alpha|k|})$
for every $\alpha \in \mathbb{R}$, given `b < βStar`, `1 < p`, and `δ > 0`. -/
theorem weightedMatrixOp_diagonal_unbounded {b p βStar δ : ℝ}
    (hbβStar : b < βStar) (hp1 : 1 < p) (hδ : 0 < δ) :
    ∃ A : ℤ → ℤ → ℝ,
      IsExpPolyMatrixBound b p βStar 1 δ A ∧
      Tendsto (fun k : ℤ ↦ A k k) atTop atTop ∧
      ∀ (α C : ℝ), ∃ u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedIntMeasure α),
        u ≠ 0 ∧
        MemLp (weightedMatrixRaw A u) (ENNReal.ofReal p) (weightedIntMeasure α) ∧
        C * (eLpNorm (u : ℤ → ℝ) (ENNReal.ofReal p) (weightedIntMeasure α)).toReal <
          (eLpNorm (weightedMatrixRaw A u) (ENNReal.ofReal p) (weightedIntMeasure α)).toReal := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  let A : ℤ → ℤ → ℝ := fun k j ↦ if k = j then (1 + |(j : ℝ)|) ^ δ else 0
  refine ⟨A, ⟨hbβStar, zero_lt_one, hδ, fun k j ↦ ?_⟩, ?_, ?_⟩
  · dsimp only [A]; split_ifs with hkj
    · subst hkj; simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + |(k : ℝ)|) ^ δ)]
    · rw [abs_zero]; positivity
  · rw [show (fun k : ℤ ↦ A k k) = fun k : ℤ ↦ (1 + |(k : ℝ)|) ^ δ by ext k; simp [A]]
    exact (tendsto_rpow_atTop hδ).comp (tendsto_atTop_add_const_left atTop 1
      (tendsto_abs_atTop_atTop.comp tendsto_intCast_atTop_atTop))
  · intro α C
    obtain ⟨n, hn⟩ := eventually_atTop.mp (((tendsto_rpow_atTop hδ).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)).eventually_gt_atTop
      (max C 0))
    have hnC : C < (1 + (n : ℝ)) ^ δ := lt_of_le_of_lt (le_max_left C 0) (hn n le_rfl)
    let e_n : ℤ → ℝ := Pi.single (n : ℤ) (1 : ℝ)
    have he_memLp : MemLp e_n (ENNReal.ofReal p) (weightedIntMeasure α) :=
      (memLp_expWeightedMeasure_iff measurable_int_abs hp1.le
        (measurable_of_countable e_n).aestronglyMeasurable).mpr (integrable_count_iff.mpr
          (summable_of_ne_finset_zero (s := {(n : ℤ)}) fun k hk ↦ by
            simp [e_n, Finset.notMem_singleton.mp hk, Real.zero_rpow hp_pos.ne']))
    let u := he_memLp.toLp e_n
    have hu_eq : ∀ k : ℤ, u k = e_n k := int_weightedLp_eq_of_ae he_memLp.coeFn_toLp
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have h0 := int_weightedLp_eq_of_ae
        (Lp.coeFn_zero ℝ (ENNReal.ofReal p) (weightedIntMeasure α)) (n : ℤ)
      rw [← hu0, hu_eq] at h0; simp [e_n] at h0
    have hAe_eq : weightedMatrixRaw A u = ((1 + (n : ℝ)) ^ δ) • e_n := by
      ext k; rw [weightedMatrixRaw_apply, Pi.smul_apply, smul_eq_mul,
        show (fun j : ℤ ↦ A k j * u j) = Pi.single (n : ℤ) (A k (n : ℤ) * 1) by
          ext j; rw [hu_eq]; by_cases hj : j = (n : ℤ) <;> simp [e_n, hj], tsum_pi_single]
      dsimp only [A, e_n]; by_cases hkn : k = (n : ℤ)
      · subst hkn; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      · simp [hkn]
    have hAu_memLp : MemLp (weightedMatrixRaw A u) (ENNReal.ofReal p) (weightedIntMeasure α) :=
      hAe_eq ▸ he_memLp.const_smul ((1 + (n : ℝ)) ^ δ)
    refine ⟨u, hu_ne, hAu_memLp, ?_⟩
    let Au := hAu_memLp.toLp (weightedMatrixRaw A u)
    have hAu_eq_smul : Au = ((1 + (n : ℝ)) ^ δ) • u :=
      weightedLp_ext_ae measurable_int_abs <| Eventually.of_forall fun k ↦ by
        rw [int_weightedLp_eq_of_ae hAu_memLp.coeFn_toLp k,
          int_weightedLp_eq_of_ae (Lp.coeFn_smul ((1 + (n : ℝ)) ^ δ) u) k,
          hAe_eq, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, hu_eq]
    have hfin : C * ‖u‖ < ‖Au‖ := by
      rw [hAu_eq_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_lt_mul_of_pos_right hnC (norm_pos_iff.mpr hu_ne)
    rwa [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hAu_memLp.coeFn_toLp] at hfin

end Papers.arxiv_2107_11875
