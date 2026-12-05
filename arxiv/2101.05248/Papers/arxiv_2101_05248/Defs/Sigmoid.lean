module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.PrimalDual.SaddlePointDynamics
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Sigmoid Calculus, Convex-Concave Payoffs, and von Neumann Solutions

Foundational analytic properties of the sigmoid/logit diffeomorphism
`ℝ ≃ₜ Set.Ioo (0 : ℝ) 1` and definitions of convex-concave, strictly
convex-concave, and von Neumann saddle-point solutions for Hidden
Convex-Concave (HCC) games.

## Main declarations

* **Sigmoid & Logit (`ℝ ≃ₜ Set.Ioo (0 : ℝ) 1`)**:
  `sigmoidDeriv`, `hasDerivAt_sigmoid_eq`,
  `deriv_sigmoid_eq`, `sigmoidDeriv_pos`,
  `sigmoidDeriv_nonneg`, `sigmoidDeriv_le_quarter`,
  `contDiff_sigmoidDeriv`, `hasDerivAt_sigmoidDeriv`,
  `lipschitzWith_sigmoid`, `lipschitzWith_sigmoidDeriv`,
  `sigmoid_div_one_sub`, `logit`,
  `logit_sigmoid`, `sigmoid_logit`,
  `hasDerivAt_logit`, `contDiffAt_logit`,
  `contDiffOn_logit`, `strictMonoOn_logit`,
  `sigmoidHomeomorph`.
* **Convex-Concave & von Neumann Solutions**:
  `IsConvexConcave`, `IsStrictlyConvexConcave`,
  `vonNeumannSolutions`,
  `mem_vonNeumannSolutions_iff_isSaddlePointOn`,
  `mem_vonNeumannSolutions_iff_gradient_eq_zero`.

## Source correspondence

Anchored to `arXiv:2101.05248v1`:

* Section 2 (`contents/preliminaries.tex`):
  `IsConvexConcave`, `IsStrictlyConvexConcave`,
  `vonNeumannSolutions`.
* `contents/preliminaries.tex`, `appendix/convex.tex`:
  `sigmoidDeriv`, `logit`,
  `sigmoidHomeomorph`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2101_05248

/-! ### 1. Sigmoid and Logit Calculus -/

section Sigmoid

/-- Derivative of the standard sigmoid function: `σ'(x) = σ(x) * (1 - σ(x))`. -/
noncomputable def sigmoidDeriv (x : ℝ) : ℝ :=
  Real.sigmoid x * (1 - Real.sigmoid x)

/-- Defining equality for `sigmoidDeriv`. -/
theorem sigmoidDeriv_def (x : ℝ) :
    sigmoidDeriv x = Real.sigmoid x * (1 - Real.sigmoid x) :=
  rfl

@[simp, grind =]
theorem sigmoidDeriv_apply (x : ℝ) :
    sigmoidDeriv x = Real.sigmoid x * (1 - Real.sigmoid x) :=
  rfl

/-- `HasDerivAt` for `Real.sigmoid` expressed in terms of `sigmoidDeriv`. -/
theorem hasDerivAt_sigmoid_eq (x : ℝ) :
    HasDerivAt Real.sigmoid (sigmoidDeriv x) x :=
  Real.hasDerivAt_sigmoid x

/-- `deriv Real.sigmoid x = sigmoidDeriv x` for every `x : ℝ`. -/
@[simp, grind =]
theorem deriv_sigmoid_eq (x : ℝ) : deriv Real.sigmoid x = sigmoidDeriv x :=
  (hasDerivAt_sigmoid_eq x).deriv

/-- `sigmoidDeriv` is strictly positive everywhere on `ℝ`. -/
theorem sigmoidDeriv_pos (x : ℝ) : 0 < sigmoidDeriv x :=
  mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x))

/-- `sigmoidDeriv` is nonnegative everywhere on `ℝ`. -/
theorem sigmoidDeriv_nonneg (x : ℝ) : 0 ≤ sigmoidDeriv x :=
  (sigmoidDeriv_pos x).le

/-- Uniform upper bound `sigmoidDeriv x ≤ 1 / 4` for all `x : ℝ`. -/
theorem sigmoidDeriv_le_quarter (x : ℝ) : sigmoidDeriv x ≤ 1 / 4 := by
  rw [sigmoidDeriv_apply]
  nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

/-- `sigmoidDeriv` is real-analytic (`C^ω`) and hence `C^n` for every order `n`. -/
@[fun_prop]
theorem contDiff_sigmoidDeriv {n : WithTop ℕ∞} : ContDiff ℝ n sigmoidDeriv :=
  (contDiff_sigmoid.of_le le_top).mul
    (contDiff_const.sub (contDiff_sigmoid.of_le le_top))

/-- Derivative formula `sigmoidDeriv'(x) = sigmoidDeriv(x) * (1 - 2 * σ(x))`. -/
theorem hasDerivAt_sigmoidDeriv (x : ℝ) :
    HasDerivAt sigmoidDeriv (sigmoidDeriv x * (1 - 2 * Real.sigmoid x)) x := by
  have h1 := Real.hasDerivAt_sigmoid x
  have hm := h1.mul (h1.const_sub 1)
  refine hm.congr_deriv ?_
  rw [sigmoidDeriv_apply]
  ring

/-- `Real.sigmoid` is `(1 / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sigmoid : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg]
  · exact deriv_sigmoid_eq x ▸ sigmoidDeriv_le_quarter x
  · rw [deriv_sigmoid_eq]
    exact sigmoidDeriv_nonneg x

/-- `sigmoidDeriv` is `(1 / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sigmoidDeriv : LipschitzWith (1 / 4 : ℝ≥0) sigmoidDeriv := by
  refine lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_sigmoidDeriv (n := 1)).differentiable one_ne_zero) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hasDerivAt_sigmoidDeriv x).deriv, Real.norm_eq_abs,
    abs_mul, abs_of_pos (sigmoidDeriv_pos x)]
  have h0 := Real.sigmoid_pos x
  have h1 := Real.sigmoid_lt_one x
  have habs : |1 - 2 * Real.sigmoid x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    sigmoidDeriv x * |1 - 2 * Real.sigmoid x| ≤ sigmoidDeriv x * 1 :=
      mul_le_mul_of_nonneg_left habs (sigmoidDeriv_nonneg x)
    _ = sigmoidDeriv x := mul_one _
    _ ≤ 1 / 4 := sigmoidDeriv_le_quarter x

/-- Quotient identity `σ(x) / (1 - σ(x)) = exp x` for `x : ℝ`. -/
theorem sigmoid_div_one_sub (x : ℝ) : Real.sigmoid x / (1 - Real.sigmoid x) = Real.exp x := by
  have h1 : 0 < 1 + Real.exp (-x) := by positivity
  have hsub : 1 - Real.sigmoid x = Real.exp (-x) / (1 + Real.exp (-x)) := by
    rw [Real.sigmoid_def]
    field_simp
    ring
  rw [hsub, Real.sigmoid_def, Real.exp_neg]
  field_simp

/-- The logit function `logit p = log (p / (1 - p))`, inverse to `Real.sigmoid` on `(0, 1)`. -/
noncomputable def logit (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

/-- Defining equality for `logit`. -/
theorem logit_def (p : ℝ) : logit p = Real.log (p / (1 - p)) :=
  rfl

@[simp, grind =]
theorem logit_apply (p : ℝ) : logit p = Real.log (p / (1 - p)) :=
  rfl

/-- `logit` is a left inverse to `Real.sigmoid` on `ℝ`. -/
theorem logit_sigmoid (x : ℝ) : logit (Real.sigmoid x) = x := by
  rw [logit_apply, sigmoid_div_one_sub, Real.log_exp]

/-- `Real.sigmoid` is a left inverse to `logit` on `Set.Ioo 0 1`. -/
theorem sigmoid_logit {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sigmoid (logit p) = p := by
  have hpos : 0 < p / (1 - p) := div_pos hp.1 (sub_pos.mpr hp.2)
  rw [Real.sigmoid_def, Real.exp_neg, logit_apply, Real.exp_log hpos]
  have hp0 : p ≠ 0 := hp.1.ne'
  have hp1 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  field_simp
  ring

/-- Derivative of `logit` on `(0, 1)`: `HasDerivAt logit (p * (1 - p))⁻¹ p`. -/
theorem hasDerivAt_logit {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt logit (p * (1 - p))⁻¹ p := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have hp1 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hdiv : p / (1 - p) ≠ 0 := div_ne_zero hp0 hp1
  have hquot : HasDerivAt (fun x ↦ x / (1 - x))
      ((1 * (1 - p) - p * (-1)) / (1 - p) ^ 2) p :=
    (hasDerivAt_id' p).div ((hasDerivAt_id' p).const_sub 1) hp1
  have hlog := (Real.hasDerivAt_log hdiv).comp p hquot
  refine hlog.congr_deriv ?_
  field_simp
  ring

/-- `logit` is `C^n` at every `p ∈ Set.Ioo 0 1`. -/
theorem contDiffAt_logit {n : WithTop ℕ∞} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ n logit p := by
  have hp1 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hdiv : p / (1 - p) ≠ 0 := div_ne_zero hp.1.ne' hp1
  have hquot : ContDiffAt ℝ n (fun x ↦ x / (1 - x)) p :=
    contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) hp1
  exact (Real.contDiffAt_log.mpr hdiv).comp p hquot

/-- `logit` is `C^n` on `Set.Ioo 0 1`. -/
theorem contDiffOn_logit {n : WithTop ℕ∞} : ContDiffOn ℝ n logit (Set.Ioo (0 : ℝ) 1) :=
  fun _ hp ↦ (contDiffAt_logit hp).contDiffWithinAt

/-- `logit` is strictly increasing on `Set.Ioo 0 1`. -/
theorem strictMonoOn_logit : StrictMonoOn logit (Set.Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [logit_apply, logit_apply]
  refine Real.log_lt_log (div_pos ha.1 (sub_pos.mpr ha.2)) ?_
  rw [div_lt_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]
  nlinarith

/-- Homeomorphism `ℝ ≃ₜ Set.Ioo (0 : ℝ) 1` induced by `Real.sigmoid` and `logit`. -/
noncomputable def sigmoidHomeomorph : ℝ ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨Real.sigmoid x, Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩
  invFun p := logit p.1
  left_inv x := logit_sigmoid x
  right_inv p := Subtype.ext (sigmoid_logit p.2)
  continuous_toFun := continuous_sigmoid.subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (contDiffAt_logit (n := 0) p.2).continuousAt.comp continuousAt_subtype_val

@[simp, grind =]
theorem sigmoidHomeomorph_apply (x : ℝ) :
    (sigmoidHomeomorph x : ℝ) = Real.sigmoid x :=
  rfl

@[simp, grind =]
theorem sigmoidHomeomorph_symm_apply (p : Set.Ioo (0 : ℝ) 1) :
    sigmoidHomeomorph.symm p = logit p.1 :=
  rfl

end Sigmoid

/-! ### 2. Convex-Concave Functions and von Neumann Solutions -/

section ConvexConcave

/-- A two-argument function `L : E₁ → E₂ → ℝ` is **convex-concave** if `x ↦ L x y` is convex
on `Set.univ` for every `y : E₂` and `y ↦ L x y` is concave on `Set.univ` for every `x : E₁`. -/
abbrev IsConvexConcave {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (L : E₁ → E₂ → ℝ) : Prop :=
  Optimization.IsConvexConcave L

/-- Defining equality for `IsConvexConcave`. -/
theorem isConvexConcave_def {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (L : E₁ → E₂ → ℝ) :
    IsConvexConcave L =
      ((∀ y : E₂, ConvexOn ℝ Set.univ (fun x ↦ L x y)) ∧
        (∀ x : E₁, ConcaveOn ℝ Set.univ (fun y ↦ L x y))) :=
  Optimization.isConvexConcave_def L

/-- Equivalence characterization for `IsConvexConcave`. -/
theorem isConvexConcave_iff {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {L : E₁ → E₂ → ℝ} :
    IsConvexConcave L ↔
      (∀ y : E₂, ConvexOn ℝ Set.univ (fun x ↦ L x y)) ∧
        (∀ x : E₁, ConcaveOn ℝ Set.univ (fun y ↦ L x y)) :=
  Optimization.isConvexConcave_iff

/-- A two-argument function `L : E₁ → E₂ → ℝ` is **strictly convex-concave** if it is
convex-concave and at every `(x, y)` either `x' ↦ L x' y` is strictly convex on `Set.univ` or
`y' ↦ L x y'` is strictly concave on `Set.univ`. -/
def IsStrictlyConvexConcave {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (L : E₁ → E₂ → ℝ) : Prop :=
  IsConvexConcave L ∧
    ∀ x : E₁, ∀ y : E₂,
      StrictConvexOn ℝ Set.univ (fun x' ↦ L x' y) ∨
        StrictConcaveOn ℝ Set.univ (fun y' ↦ L x y')

/-- Defining equality for `IsStrictlyConvexConcave`. -/
theorem isStrictlyConvexConcave_def {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (L : E₁ → E₂ → ℝ) :
    IsStrictlyConvexConcave L =
      (IsConvexConcave L ∧
        ∀ x : E₁, ∀ y : E₂,
          StrictConvexOn ℝ Set.univ (fun x' ↦ L x' y) ∨
            StrictConcaveOn ℝ Set.univ (fun y' ↦ L x y')) :=
  rfl

@[simp, grind =]
theorem isStrictlyConvexConcave_iff {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {L : E₁ → E₂ → ℝ} :
    IsStrictlyConvexConcave L ↔
      IsConvexConcave L ∧
        ∀ x : E₁, ∀ y : E₂,
          StrictConvexOn ℝ Set.univ (fun x' ↦ L x' y) ∨
            StrictConcaveOn ℝ Set.univ (fun y' ↦ L x y') :=
  Iff.rfl

/-- Every strictly convex-concave function is convex-concave. -/
theorem IsStrictlyConvexConcave.isConvexConcave {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] {L : E₁ → E₂ → ℝ}
    (h : IsStrictlyConvexConcave L) : IsConvexConcave L :=
  h.1

/-- The set of **von Neumann solutions** (unconstrained global saddle points) of `L : E₁ → E₂ → ℝ`:
`{(p, q) | ∀ x y, L p y ≤ L p q ∧ L p q ≤ L x q}`. -/
def vonNeumannSolutions {E₁ E₂ : Type*} (L : E₁ → E₂ → ℝ) : Set (E₁ × E₂) :=
  {pq | ∀ x y, L pq.1 y ≤ L pq.1 pq.2 ∧ L pq.1 pq.2 ≤ L x pq.2}

/-- Defining equality for `vonNeumannSolutions`. -/
theorem vonNeumannSolutions_def {E₁ E₂ : Type*} (L : E₁ → E₂ → ℝ) :
    vonNeumannSolutions L = {pq | ∀ x y, L pq.1 y ≤ L pq.1 pq.2 ∧ L pq.1 pq.2 ≤ L x pq.2} :=
  rfl

@[simp, grind =]
theorem mem_vonNeumannSolutions_iff {E₁ E₂ : Type*} {L : E₁ → E₂ → ℝ} {pq : E₁ × E₂} :
    pq ∈ vonNeumannSolutions L ↔ ∀ x y, L pq.1 y ≤ L pq.1 pq.2 ∧ L pq.1 pq.2 ≤ L x pq.2 :=
  Iff.rfl

/-- Membership in `vonNeumannSolutions L` is equivalent to Mathlib's
`IsSaddlePointOn Set.univ Set.univ L`. -/
theorem mem_vonNeumannSolutions_iff_isSaddlePointOn {E₁ E₂ : Type*} {L : E₁ → E₂ → ℝ}
    {p : E₁} {q : E₂} :
    (p, q) ∈ vonNeumannSolutions L ↔ IsSaddlePointOn Set.univ Set.univ L p q := by
  rw [mem_vonNeumannSolutions_iff, IsSaddlePointOn]
  exact ⟨fun h x _ y _ ↦ (h x y).1.trans (h x y).2,
    fun h x y ↦ ⟨h p (mem_univ _) y (mem_univ _), h x (mem_univ _) q (mem_univ _)⟩⟩

private lemma isMaxOn_univ_iff_gradient_eq_zero_of_concaveOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x₀ : E} (hf : ConcaveOn ℝ Set.univ f) (hd : DifferentiableAt ℝ f x₀) :
    (∀ y : E, f y ≤ f x₀) ↔ gradient f x₀ = 0 := by
  have hline : ∀ y : E,
      HasDerivAt (fun t : ℝ ↦ f (x₀ + t • (y - x₀))) ⟪gradient f x₀, y - x₀⟫_ℝ 0 := fun y ↦ by
    have hg : HasDerivAt (fun t : ℝ ↦ x₀ + t • (y - x₀)) (y - x₀) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x₀)).const_add x₀
    have hf0 : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • (y - x₀)) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    simpa only [Function.comp_def, inner_gradient_left] using hf0.comp_hasDerivAt 0 hg
  refine ⟨fun hmax ↦ ?_, fun hgrad y ↦ ?_⟩
  · have hle : ∀ y : E, ⟪gradient f x₀, y - x₀⟫_ℝ ≤ 0 := fun y ↦ by
      have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hline y).hasDerivWithinAt
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [slope_def_field, zero_smul, add_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax _)) ht.1.le
    have hself := hle (x₀ + gradient f x₀)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hself
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (gradient f x₀)])
      (norm_nonneg _))
  · have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hline y).hasDerivWithinAt
    rw [hgrad, inner_zero_left] at htend
    have hle_zero : f y - f x₀ ≤ 0 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv := hf.2 (mem_univ x₀) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      have heq : (1 - t) • x₀ + t • y = x₀ + t • (y - x₀) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq] at hconv
      rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff₀ ht.1]
      simp only [smul_eq_mul] at hconv
      linarith
    linarith

private lemma isMinOn_univ_iff_gradient_eq_zero_of_convexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x₀ : E} (hf : ConvexOn ℝ Set.univ f) (hd : DifferentiableAt ℝ f x₀) :
    (∀ x : E, f x₀ ≤ f x) ↔ gradient f x₀ = 0 := by
  have hiff : (∀ x : E, f x₀ ≤ f x) ↔ ∀ x : E, (-f) x ≤ (-f) x₀ :=
    ⟨fun h x ↦ neg_le_neg (h x), fun h x ↦ neg_le_neg_iff.mp (h x)⟩
  rw [hiff, isMaxOn_univ_iff_gradient_eq_zero_of_concaveOn hf.neg hd.neg,
    TauCeti.gradient_neg, neg_eq_zero]

/-- **First-order saddle-point characterization**: for a convex-concave function `L : E₁ → E₂ → ℝ`
that is differentiable in each coordinate at `(p, q)`, `(p, q)` is a von Neumann solution if and
only if both partial gradients vanish at `(p, q)`. -/
theorem mem_vonNeumannSolutions_iff_gradient_eq_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {L : E₁ → E₂ → ℝ} (hL : IsConvexConcave L) {p : E₁} {q : E₂}
    (hp : DifferentiableAt ℝ (fun x ↦ L x q) p)
    (hq : DifferentiableAt ℝ (fun y ↦ L p y) q) :
    (p, q) ∈ vonNeumannSolutions L ↔
      gradient (fun x ↦ L x q) p = 0 ∧ gradient (fun y ↦ L p y) q = 0 := by
  have h1 := isMinOn_univ_iff_gradient_eq_zero_of_convexOn (hL.1 q) hp
  have h2 := isMaxOn_univ_iff_gradient_eq_zero_of_concaveOn (hL.2 p) hq
  rw [← h1, ← h2, mem_vonNeumannSolutions_iff]
  exact ⟨fun h ↦ ⟨fun x ↦ (h x q).2, fun y ↦ (h p y).1⟩,
    fun ⟨hx, hy⟩ x y ↦ ⟨hy y, hx x⟩⟩

end ConvexConcave

end Papers.arxiv_2101_05248
