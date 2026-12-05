/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng, Christopher Felder, "On the
   geometry of the multiplier space of $\ell_A^p$", arXiv:2111.02558v1,
   https://arxiv.org/abs/2111.02558v1, DOI: https://doi.org/10.1515/conop-2022-0126. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnalyticSequenceOperators
public import PaperLib.Analysis.Normed.UpperWeakParallelogram

public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Shared Definitions for Cheng--Felder (`arXiv:2111.02558`)

This module establishes the core definitions, notation, and basic API for the formalization of
Raymond Cheng and Christopher Felder, *On the geometry of the multiplier space of $\ell_A^p$*:

* `Papers.«arxiv-2111.02558».ellpA`: alias for the canonical analytic sequence space
  `Complex.AnalyticEllpSpace`.
* `Papers.«arxiv-2111.02558».conjPow`, `funcConjPow`, `pairing`, `IsPInner`: signed conjugate
  powers, the coefficient pairing $\langle f, g \rangle = \sum_{k=0}^\infty f_k g_k$, and
  $p$-inner functions.
* `Papers.«arxiv-2111.02558».IsMultiplier`, `MultiplierSpace` ($\mathscr{M}_p$): multipliers of
  $\ell^p_A$ with closed-graph operator norm, Banach space structure, $\ell^1_A$ embedding,
  monomials, forward shift, and difference quotients $Q_w$.
* `Papers.«arxiv-2111.02558».FunctionalSeq` ($\mathscr{S}_p$): coefficient-series functionals in
  $\mathscr{M}_p^*$ paired against $\mathscr{M}_p$.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open Complex (AnalyticEllpSpace)
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2111_02558

/-! ### Section 1: $\ell^p_A$, Signed Conjugate Powers, Pairing, and $p$-Inner Functions -/

/-- The analytic sequence space $\ell^p_A$ on the open unit disc. -/
abbrev ellpA := Complex.AnalyticEllpSpace

/-- The signed conjugate power $\alpha^{\langle s \rangle} = |\alpha|^s e^{-i\theta}$ (equal to
`|\alpha|^{s-1} \overline{\alpha}` with `0^{\langle s \rangle} = 0`). -/
def conjPow (s : ℝ) (α : ℂ) : ℂ := RCLike.conjPow s α

theorem conjPow_def (s : ℝ) (α : ℂ) : conjPow s α = RCLike.conjPow s α := by rfl

@[simp, grind =] theorem conjPow_eq_rpow_mul_conj (s : ℝ) (α : ℂ) :
    conjPow s α = ((‖α‖ ^ (s - 1) : ℝ) : ℂ) * starRingEnd ℂ α :=
  RCLike.conjPow_eq_rpow_mul_conj α

/-- Coefficient pairing $\langle f, g \rangle = \sum_{k=0}^\infty f_k g_k$ on `ellpA`. -/
def pairing {p q : ℝ≥0∞} (f : ellpA p) (g : ellpA q) : ℂ :=
  ∑' k : ℕ, f.coeff k * g.coeff k

theorem pairing_def {p q : ℝ≥0∞} (f : ellpA p) (g : ellpA q) :
    pairing f g = ∑' k : ℕ, f.coeff k * g.coeff k := by rfl

/-- Membership of the coefficient sequence `(f.coeff k)^{\langle s \rangle}` in $\ell^\infty$. -/
theorem funcConjPow_memℓp {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : ℝ) (hs : 0 < s) (f : ellpA p) :
    Memℓp (fun k : ℕ ↦ conjPow s (f.coeff k)) ∞ :=
  memℓp_infty ⟨‖f‖ ^ s, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [conjPow_def, RCLike.norm_conjPow hs]
    exact Real.rpow_le_rpow (norm_nonneg _) (f.norm_coeff_le k) hs.le⟩

/-- The analytic function $f^{\langle s \rangle}(z) = \sum_{k=0}^\infty f_k^{\langle s \rangle} z^k$
defined on `Metric.ball (0 : ℂ) 1` for `f : ellpA p` and `s > 0`. -/
def funcConjPow {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : ℝ) (hs : 0 < s) (f : ellpA p) : ellpA ∞ :=
  AnalyticEllpSpace.ofCoeff (fun k : ℕ ↦ conjPow s (f.coeff k)) (funcConjPow_memℓp s hs f)

theorem funcConjPow_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : ℝ) (hs : 0 < s) (f : ellpA p) :
    funcConjPow s hs f =
      AnalyticEllpSpace.ofCoeff (fun k : ℕ ↦ conjPow s (f.coeff k)) (funcConjPow_memℓp s hs f) := by
  rfl

@[simp, grind =] theorem coeff_funcConjPow {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : ℝ) (hs : 0 < s)
    (f : ellpA p) (k : ℕ) : (funcConjPow s hs f).coeff k = conjPow s (f.coeff k) := by
  change (AnalyticEllpSpace.ofCoeff (fun n : ℕ ↦ conjPow s (f.coeff n)) _).coeff k = _
  exact AnalyticEllpSpace.coeff_ofCoeff _ _ k

/-- A function $f \in \ell^p_A$ is $p$-inner ($1 < p < \infty$) if $f \ne 0$ and
$f \perp_p z^k f$ for all positive integers $k \ge 1$. -/
def IsPInner (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ellpA p) : Prop :=
  f ≠ 0 ∧
    ∀ k : ℕ, 0 < k → NormedSpace.IsBirkhoffOrthogonal ℂ f (AnalyticEllpSpace.forwardShiftPow k f)

@[simp] theorem isPInner_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ellpA p} :
    IsPInner p f ↔
      f ≠ 0 ∧
        ∀ k : ℕ, 0 < k →
          NormedSpace.IsBirkhoffOrthogonal ℂ f (AnalyticEllpSpace.forwardShiftPow k f) :=
  Iff.rfl

theorem isPInner_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ellpA p) :
    IsPInner p f =
      (f ≠ 0 ∧ ∀ k : ℕ, 0 < k →
        NormedSpace.IsBirkhoffOrthogonal ℂ f (AnalyticEllpSpace.forwardShiftPow k f)) := by
  rfl

/-! ### Section 2: Multipliers $\mathscr{M}_p$, Closed Graph Theorem, and Normed Structure -/

/-- A function $\phi : \mathbb{C} \to \mathbb{C}$ is a multiplier of $\ell^p_A$ if it is
holomorphic on `Metric.ball (0 : ℂ) 1` and $\phi f \in \ell^p_A$ for every $f \in \ell^p_A$. -/
def IsMultiplier (p : ℝ≥0∞) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
    ∀ f : ellpA p, ∃ g : ellpA p, ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = φ z * f z

@[simp] theorem isMultiplier_iff {p : ℝ≥0∞} {φ : ℂ → ℂ} :
    IsMultiplier p φ ↔
      DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
        ∀ f : ellpA p, ∃ g : ellpA p, ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = φ z * f z :=
  Iff.rfl

/-- The multiplier space $\mathscr{M}_p$ of $\ell^p_A$, consisting of holomorphic multipliers on
`Metric.ball (0 : ℂ) 1` normalized to `0` outside. -/
structure MultiplierSpace (p : ℝ≥0∞) where
  /-- The underlying function `ℂ → ℂ`, normalized to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Verification that `toFun` is holomorphic on `Metric.ball (0 : ℂ) 1` and multiplies `ellpA p`
  into itself. -/
  isMultiplier_toFun : IsMultiplier p toFun
  /-- Normalization to `0` outside the open unit disc. -/
  eq_zero_of_notMem' : ∀ z ∉ Metric.ball (0 : ℂ) 1, toFun z = 0

namespace MultiplierSpace

/-- `FunLike` coercion of `MultiplierSpace p` to functions `ℂ → ℂ`. -/
instance instFunLike {p : ℝ≥0∞} : FunLike (MultiplierSpace p) ℂ ℂ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by
    cases φ; cases ψ
    simp only at h
    subst h
    rfl

theorem coe_def {p : ℝ≥0∞} (φ : MultiplierSpace p) : (φ : ℂ → ℂ) = φ.toFun := by rfl

theorem eq_zero_of_notMem {p : ℝ≥0∞} (φ : MultiplierSpace p) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : φ z = 0 :=
  φ.eq_zero_of_notMem' z hz

@[ext] theorem ext {p : ℝ≥0∞} {φ ψ : MultiplierSpace p}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = ψ z) : φ = ψ :=
  DFunLike.ext φ ψ fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact h z hz
    · rw [φ.eq_zero_of_notMem hz, ψ.eq_zero_of_notMem hz]

theorem differentiableOn {p : ℝ≥0∞} (φ : MultiplierSpace p) :
    DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
  φ.isMultiplier_toFun.1

theorem analyticOnNhd {p : ℝ≥0∞} (φ : MultiplierSpace p) :
    AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) 1) :=
  φ.differentiableOn.analyticOnNhd isOpen_ball

theorem continuousOn {p : ℝ≥0∞} (φ : MultiplierSpace p) :
    ContinuousOn φ (Metric.ball (0 : ℂ) 1) :=
  φ.differentiableOn.continuousOn

/-- Construct a `MultiplierSpace p` element from any `IsMultiplier p φ` function (normalizing to
`0` outside `Metric.ball (0 : ℂ) 1`). -/
def ofMultiplier {p : ℝ≥0∞} (φ : ℂ → ℂ) (hφ : IsMultiplier p φ) : MultiplierSpace p where
  toFun := (Metric.ball (0 : ℂ) 1).indicator φ
  isMultiplier_toFun := isMultiplier_iff.mpr
    ⟨hφ.1.congr (fun _ hz ↦ indicator_of_mem hz φ),
      fun f ↦ by
        obtain ⟨g, hg⟩ := hφ.2 f
        exact ⟨g, fun z hz ↦ by rw [indicator_of_mem hz φ, hg z hz]⟩⟩
  eq_zero_of_notMem' z hz := indicator_of_notMem hz φ

theorem ofMultiplier_def {p : ℝ≥0∞} (φ : ℂ → ℂ) (hφ : IsMultiplier p φ) (z : ℂ) :
    ofMultiplier φ hφ z = (Metric.ball (0 : ℂ) 1).indicator φ z := by rfl

@[simp, grind =] theorem ofMultiplier_apply_of_mem {p : ℝ≥0∞} (φ : ℂ → ℂ) (hφ : IsMultiplier p φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ofMultiplier φ hφ z = φ z := by
  rw [ofMultiplier_def, indicator_of_mem hz]

@[simp, grind =] theorem ofMultiplier_apply_of_notMem {p : ℝ≥0∞} (φ : ℂ → ℂ)
    (hφ : IsMultiplier p φ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofMultiplier φ hφ z = 0 := by
  rw [ofMultiplier_def, indicator_of_notMem hz]

section BasicCoeffAndMul

variable {p : ℝ≥0∞}

/-- Multiplication of `f : ellpA p` by a multiplier `φ : MultiplierSpace p`, yielding an element
of `ellpA p`. -/
def mul (φ : MultiplierSpace p) (f : ellpA p) : ellpA p :=
  Classical.choose (φ.isMultiplier_toFun.2 f)

@[simp, grind =] theorem mul_apply_of_mem (φ : MultiplierSpace p) (f : ellpA p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : φ.mul f z = φ z * f z :=
  Classical.choose_spec (φ.isMultiplier_toFun.2 f) z hz

@[simp, grind =] theorem mul_apply_of_notMem (φ : MultiplierSpace p) (f : ellpA p) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : φ.mul f z = 0 :=
  (φ.mul f).eq_zero_of_notMem hz

@[simp, grind =] theorem mul_apply (φ : MultiplierSpace p) (f : ellpA p) (z : ℂ) :
    φ.mul f z = φ z * f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact φ.mul_apply_of_mem f hz
  · rw [φ.mul_apply_of_notMem f hz, φ.eq_zero_of_notMem hz, zero_mul]

/-- The inclusion $\mathscr{M}_p \hookrightarrow \ell^p_A$ obtained by multiplying the constant
function `1` (`AnalyticEllpSpace.monomial p 0`). -/
def toEllpA (φ : MultiplierSpace p) : ellpA p :=
  φ.mul (AnalyticEllpSpace.monomial p 0)

theorem toEllpA_def (φ : MultiplierSpace p) :
    φ.toEllpA = φ.mul (AnalyticEllpSpace.monomial p 0) := by rfl

@[simp, grind =] theorem toEllpA_apply_of_mem (φ : MultiplierSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : φ.toEllpA z = φ z := by
  rw [toEllpA_def, φ.mul_apply_of_mem _ hz, AnalyticEllpSpace.monomial_apply_of_mem p 0 hz,
    pow_zero, mul_one]

@[simp, grind =] theorem toEllpA_apply (φ : MultiplierSpace p) (z : ℂ) : φ.toEllpA z = φ z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact φ.toEllpA_apply_of_mem hz
  · rw [(φ.toEllpA).eq_zero_of_notMem hz, φ.eq_zero_of_notMem hz]

theorem toEllpA_injective : Function.Injective (toEllpA (p := p)) := fun φ ψ h ↦
  ext fun z hz ↦ by
    have hz' := congrArg (fun g : ellpA p ↦ g z) h
    simpa [toEllpA_apply_of_mem, hz] using hz'

/-- `n`-th Taylor coefficient of `φ : MultiplierSpace p`. -/
def coeff (φ : MultiplierSpace p) (n : ℕ) : ℂ := φ.toEllpA.coeff n

theorem coeff_def (φ : MultiplierSpace p) (n : ℕ) : φ.coeff n = φ.toEllpA.coeff n := by rfl

@[simp, grind =] theorem coeff_toEllpA (φ : MultiplierSpace p) (n : ℕ) :
    φ.toEllpA.coeff n = φ.coeff n := by rfl

@[ext] theorem ext_coeff {φ ψ : MultiplierSpace p} (h : ∀ n : ℕ, φ.coeff n = ψ.coeff n) :
    φ = ψ :=
  toEllpA_injective (AnalyticEllpSpace.ext_coeff h)

theorem hasSum_coeff_mul_pow (φ : MultiplierSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : HasSum (fun n : ℕ ↦ φ.coeff n * z ^ n) (φ z) := by
  simpa [coeff_toEllpA, toEllpA_apply_of_mem φ hz] using φ.toEllpA.hasSum_coeff_mul_pow hz

theorem apply_of_mem (φ : MultiplierSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    φ z = ∑' n : ℕ, φ.coeff n * z ^ n :=
  (φ.hasSum_coeff_mul_pow hz).tsum_eq.symm

@[simp, grind =] theorem apply_zero (φ : MultiplierSpace p) : φ 0 = φ.coeff 0 := by
  rw [← φ.toEllpA_apply 0, φ.toEllpA.apply_zero, coeff_toEllpA]

end BasicCoeffAndMul

section AlgebraInstances

variable {p : ℝ≥0∞}

/-- Zero multiplier `0 ∈ MultiplierSpace p`. -/
instance instZero : Zero (MultiplierSpace p) where
  zero := ⟨0, isMultiplier_iff.mpr ⟨differentiableOn_const 0, fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩,
    fun _ _ ↦ rfl⟩

/-- Unit multiplier `1 ∈ MultiplierSpace p`. -/
instance instOne : One (MultiplierSpace p) where
  one :=
    ⟨(Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ 1),
      isMultiplier_iff.mpr
        ⟨(differentiableOn_const 1).congr (fun _ hz ↦ indicator_of_mem hz (fun _ ↦ 1)),
          fun f ↦ ⟨f, fun z hz ↦ by rw [indicator_of_mem hz (fun _ ↦ 1), one_mul]⟩⟩,
      fun z hz ↦ indicator_of_notMem hz (fun _ ↦ 1)⟩

/-- Pointwise sum of multipliers in `MultiplierSpace p`. -/
instance instAdd : Add (MultiplierSpace p) where
  add φ ψ :=
    ⟨φ.toFun + ψ.toFun,
      isMultiplier_iff.mpr
        ⟨φ.differentiableOn.add ψ.differentiableOn, fun f ↦ by
          obtain ⟨g₁, hg₁⟩ := φ.isMultiplier_toFun.2 f
          obtain ⟨g₂, hg₂⟩ := ψ.isMultiplier_toFun.2 f
          exact ⟨g₁ + g₂, fun z hz ↦ by
            simp only [AnalyticEllpSpace.add_apply, Pi.add_apply]
            rw [hg₁ z hz, hg₂ z hz, add_mul]⟩⟩,
      fun z hz ↦ by
        change φ z + ψ z = 0
        rw [φ.eq_zero_of_notMem hz, ψ.eq_zero_of_notMem hz, zero_add]⟩

/-- Pointwise negation of a multiplier in `MultiplierSpace p`. -/
instance instNeg : Neg (MultiplierSpace p) where
  neg φ :=
    ⟨-φ.toFun,
      isMultiplier_iff.mpr
        ⟨φ.differentiableOn.neg, fun f ↦ by
          obtain ⟨g, hg⟩ := φ.isMultiplier_toFun.2 f
          exact ⟨-g, fun z hz ↦ by
            simp only [AnalyticEllpSpace.neg_apply, Pi.neg_apply]
            rw [hg z hz, neg_mul]⟩⟩,
      fun z hz ↦ by
        change -φ z = 0
        rw [φ.eq_zero_of_notMem hz, neg_zero]⟩

/-- Pointwise difference of multipliers in `MultiplierSpace p`. -/
instance instSub : Sub (MultiplierSpace p) where
  sub φ ψ :=
    ⟨φ.toFun - ψ.toFun,
      isMultiplier_iff.mpr
        ⟨φ.differentiableOn.sub ψ.differentiableOn, fun f ↦ by
          obtain ⟨g₁, hg₁⟩ := φ.isMultiplier_toFun.2 f
          obtain ⟨g₂, hg₂⟩ := ψ.isMultiplier_toFun.2 f
          exact ⟨g₁ - g₂, fun z hz ↦ by
            simp only [AnalyticEllpSpace.sub_apply, Pi.sub_apply]
            rw [hg₁ z hz, hg₂ z hz, sub_mul]⟩⟩,
      fun z hz ↦ by
        change φ z - ψ z = 0
        rw [φ.eq_zero_of_notMem hz, ψ.eq_zero_of_notMem hz, sub_zero]⟩

/-- Scalar multiplication by `ℂ` on `MultiplierSpace p`. -/
instance instSMulComplex : SMul ℂ (MultiplierSpace p) where
  smul c φ :=
    ⟨c • φ.toFun,
      isMultiplier_iff.mpr
        ⟨φ.differentiableOn.const_smul c, fun f ↦ by
          obtain ⟨g, hg⟩ := φ.isMultiplier_toFun.2 f
          exact ⟨c • g, fun z hz ↦ by
            simp only [AnalyticEllpSpace.smul_apply, Pi.smul_apply, smul_eq_mul]
            rw [hg z hz, mul_assoc]⟩⟩,
      fun z hz ↦ by
        change c * φ z = 0
        rw [φ.eq_zero_of_notMem hz, mul_zero]⟩

/-- Scalar multiplication by `ℝ` on `MultiplierSpace p`. -/
instance instSMulReal : SMul ℝ (MultiplierSpace p) where smul r φ := (r : ℂ) • φ

/-- Scalar multiplication by `ℕ` on `MultiplierSpace p`. -/
instance instSMulNat : SMul ℕ (MultiplierSpace p) where smul n φ := (n : ℂ) • φ

/-- Scalar multiplication by `ℤ` on `MultiplierSpace p`. -/
instance instSMulInt : SMul ℤ (MultiplierSpace p) where smul k φ := (k : ℂ) • φ

/-- Pointwise product of multipliers in `MultiplierSpace p`. -/
instance instMul : Mul (MultiplierSpace p) where
  mul φ ψ :=
    ⟨φ.toFun * ψ.toFun,
      isMultiplier_iff.mpr
        ⟨DifferentiableOn.mul φ.differentiableOn ψ.differentiableOn, fun f ↦ by
          obtain ⟨g₂, hg₂⟩ := ψ.isMultiplier_toFun.2 f
          obtain ⟨g₁, hg₁⟩ := φ.isMultiplier_toFun.2 g₂
          exact ⟨g₁, fun z hz ↦ by
            simp only [Pi.mul_apply]
            rw [hg₁ z hz, hg₂ z hz, mul_assoc]⟩⟩,
      fun z hz ↦ by
        change φ z * ψ z = 0
        rw [φ.eq_zero_of_notMem hz, zero_mul]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : MultiplierSpace p) z = 0 := by rfl
@[simp, grind =] theorem one_apply_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 : MultiplierSpace p) z = 1 := by
  change (Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ 1) z = 1
  exact indicator_of_mem hz (fun _ ↦ 1)
@[simp, grind =] theorem one_apply_of_notMem {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    (1 : MultiplierSpace p) z = 0 := by
  change (Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ 1) z = 0
  exact indicator_of_notMem hz (fun _ ↦ 1)
@[simp, grind =] theorem add_apply (φ ψ : MultiplierSpace p) (z : ℂ) :
    (φ + ψ) z = φ z + ψ z := by rfl
@[simp, grind =] theorem neg_apply (φ : MultiplierSpace p) (z : ℂ) : (-φ) z = -φ z := by rfl
@[simp, grind =] theorem sub_apply (φ ψ : MultiplierSpace p) (z : ℂ) :
    (φ - ψ) z = φ z - ψ z := by rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (φ : MultiplierSpace p) (z : ℂ) :
    (c • φ) z = c * φ z := by rfl
@[simp, grind =] theorem real_smul_apply (r : ℝ) (φ : MultiplierSpace p) (z : ℂ) :
    (r • φ) z = (r : ℂ) * φ z := by rfl
@[simp, grind =] theorem hMul_apply (φ ψ : MultiplierSpace p) (z : ℂ) :
    (φ * ψ) z = φ z * ψ z := by rfl

/-- Additive commutative group structure on `MultiplierSpace p`. -/
instance instAddCommGroup : AddCommGroup (MultiplierSpace p) :=
  Function.Injective.addCommGroup (fun φ : MultiplierSpace p ↦ (φ : ℂ → ℂ))
    DFunLike.coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun φ n ↦ funext fun z ↦ by
      change (n : ℂ) * φ z = n • φ z
      rw [nsmul_eq_mul])
    (fun φ k ↦ funext fun z ↦ by
      change (k : ℂ) * φ z = k • φ z
      rw [zsmul_eq_mul])

/-- Complex vector space structure on `MultiplierSpace p`. -/
instance instModule : Module ℂ (MultiplierSpace p) :=
  Function.Injective.module ℂ
    ⟨⟨(fun φ : MultiplierSpace p ↦ (φ : ℂ → ℂ)), rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- Real vector space structure on `MultiplierSpace p`. -/
instance instModuleReal : Module ℝ (MultiplierSpace p) :=
  Function.Injective.module ℝ
    ⟨⟨(fun φ : MultiplierSpace p ↦ (φ : ℂ → ℂ)), rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun r φ ↦ funext fun z ↦ by
      change (r : ℂ) * φ z = r • φ z
      rw [Complex.real_smul])

/-- Scalar tower `ℝ → ℂ → MultiplierSpace p`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (MultiplierSpace p) where
  smul_assoc r c φ := ext fun z _ ↦ by
    change ((r : ℂ) * c) * φ z = (r : ℂ) * (c * φ z)
    rw [mul_assoc]

end AlgebraInstances

section AlgebraicCoeffAndMul

variable {p : ℝ≥0∞}

@[simp, grind =] theorem toEllpA_zero : toEllpA (0 : MultiplierSpace p) = 0 :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [toEllpA_apply_of_mem _ hz]
@[simp, grind =] theorem toEllpA_one :
    toEllpA (1 : MultiplierSpace p) = AnalyticEllpSpace.monomial p 0 :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [toEllpA_apply_of_mem _ hz, hz]
@[simp, grind =] theorem toEllpA_add (φ ψ : MultiplierSpace p) :
    toEllpA (φ + ψ) = toEllpA φ + toEllpA ψ :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [toEllpA_apply_of_mem _ hz]
@[simp, grind =] theorem toEllpA_neg (φ : MultiplierSpace p) : toEllpA (-φ) = -toEllpA φ :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [toEllpA_apply_of_mem _ hz]
@[simp, grind =] theorem toEllpA_sub (φ ψ : MultiplierSpace p) :
    toEllpA (φ - ψ) = toEllpA φ - toEllpA ψ :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [toEllpA_apply_of_mem _ hz]
@[simp, grind =] theorem toEllpA_smul (c : ℂ) (φ : MultiplierSpace p) :
    toEllpA (c • φ) = c • toEllpA φ :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [toEllpA_apply_of_mem _ hz]
@[simp, grind =] theorem toEllpA_real_smul (r : ℝ) (φ : MultiplierSpace p) :
    toEllpA (r • φ) = r • toEllpA φ :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [toEllpA_apply_of_mem _ hz]

@[simp, grind =] theorem coeff_zero (n : ℕ) : (0 : MultiplierSpace p).coeff n = 0 := by
  rw [← coeff_toEllpA, toEllpA_zero, AnalyticEllpSpace.coeff_zero]
@[simp, grind =] theorem coeff_one (n : ℕ) :
    (1 : MultiplierSpace p).coeff n = if n = 0 then 1 else 0 := by
  rw [← coeff_toEllpA, toEllpA_one, AnalyticEllpSpace.coeff_monomial]
@[simp, grind =] theorem coeff_add (φ ψ : MultiplierSpace p) (n : ℕ) :
    (φ + ψ).coeff n = φ.coeff n + ψ.coeff n := by
  rw [← coeff_toEllpA, toEllpA_add, AnalyticEllpSpace.coeff_add, coeff_toEllpA, coeff_toEllpA]
@[simp, grind =] theorem coeff_neg (φ : MultiplierSpace p) (n : ℕ) :
    (-φ).coeff n = -φ.coeff n := by
  rw [← coeff_toEllpA, toEllpA_neg, AnalyticEllpSpace.coeff_neg, coeff_toEllpA]
@[simp, grind =] theorem coeff_sub (φ ψ : MultiplierSpace p) (n : ℕ) :
    (φ - ψ).coeff n = φ.coeff n - ψ.coeff n := by
  rw [← coeff_toEllpA, toEllpA_sub, AnalyticEllpSpace.coeff_sub, coeff_toEllpA, coeff_toEllpA]
@[simp, grind =] theorem coeff_smul (c : ℂ) (φ : MultiplierSpace p) (n : ℕ) :
    (c • φ).coeff n = c * φ.coeff n := by
  rw [← coeff_toEllpA, toEllpA_smul, AnalyticEllpSpace.coeff_smul, coeff_toEllpA]
@[simp, grind =] theorem coeff_real_smul (r : ℝ) (φ : MultiplierSpace p) (n : ℕ) :
    (r • φ).coeff n = (r : ℂ) * φ.coeff n := by
  rw [← coeff_toEllpA, toEllpA_real_smul, AnalyticEllpSpace.coeff_real_smul, coeff_toEllpA]

@[simp] theorem mul_zero_left (f : ellpA p) : (0 : MultiplierSpace p).mul f = 0 :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [mul_apply_of_mem _ _ hz]
@[simp] theorem mul_one_left (f : ellpA p) : (1 : MultiplierSpace p).mul f = f :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [mul_apply_of_mem _ _ hz, one_apply_of_mem hz]
@[simp] theorem mul_zero_right (φ : MultiplierSpace p) : φ.mul 0 = 0 :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [mul_apply_of_mem _ _ hz]
theorem mul_add_right (φ : MultiplierSpace p) (f g : ellpA p) :
    φ.mul (f + g) = φ.mul f + φ.mul g :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [mul_apply_of_mem _ _ hz, mul_add]
theorem mul_smul_right (φ : MultiplierSpace p) (c : ℂ) (f : ellpA p) :
    φ.mul (c • f) = c • φ.mul f :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [mul_apply_of_mem _ _ hz, mul_left_comm]
@[simp] theorem mul_add_left (φ ψ : MultiplierSpace p) (f : ellpA p) :
    (φ + ψ).mul f = φ.mul f + ψ.mul f :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [mul_apply_of_mem _ _ hz, add_mul]
@[simp] theorem mul_neg_left (φ : MultiplierSpace p) (f : ellpA p) :
    (-φ).mul f = -φ.mul f :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [mul_apply_of_mem _ _ hz]
@[simp] theorem mul_sub_left (φ ψ : MultiplierSpace p) (f : ellpA p) :
    (φ - ψ).mul f = φ.mul f - ψ.mul f :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [mul_apply_of_mem _ _ hz, sub_mul]
@[simp] theorem mul_smul_left (c : ℂ) (φ : MultiplierSpace p) (f : ellpA p) :
    (c • φ).mul f = c • φ.mul f :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [mul_apply_of_mem _ _ hz, mul_assoc]
@[simp] theorem mul_mul_assoc (φ ψ : MultiplierSpace p) (f : ellpA p) :
    (φ * ψ).mul f = φ.mul (ψ.mul f) :=
  AnalyticEllpSpace.ext fun z hz ↦ by simp [mul_apply_of_mem _ _ hz, mul_assoc]

end AlgebraicCoeffAndMul

section ClosedGraphAndNorm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The bounded multiplication operator `M_φ : ellpA p →L[ℂ] ellpA p` obtained from the closed
graph theorem (`ContinuousLinearMap.ofSeqClosedGraph`). -/
def mulCLM (φ : MultiplierSpace p) : ellpA p →L[ℂ] ellpA p :=
  ContinuousLinearMap.ofSeqClosedGraph (g :=
    { toFun := φ.mul
      map_add' := φ.mul_add_right
      map_smul' := φ.mul_smul_right })
    fun u x y hux huy ↦ AnalyticEllpSpace.ext fun z hz ↦ by
      have hev : ∀ v : ellpA p,
          Tendsto (AnalyticEllpSpace.evalCLM p hz) (𝓝 v)
            (𝓝 (AnalyticEllpSpace.evalCLM p hz v)) :=
        fun v ↦ (AnalyticEllpSpace.evalCLM p hz).continuous.tendsto v
      have hx : Tendsto (fun n : ℕ ↦ u n z) atTop (𝓝 (x z)) := by
        simpa [Function.comp_def, AnalyticEllpSpace.evalCLM_apply] using (hev x).comp hux
      have hy : Tendsto (fun n : ℕ ↦ (φ.mul (u n)) z) atTop (𝓝 (y z)) := by
        simpa [Function.comp_def, AnalyticEllpSpace.evalCLM_apply] using (hev y).comp huy
      have hmul : Tendsto (fun n : ℕ ↦ φ z * u n z) atTop (𝓝 (φ z * x z)) :=
        tendsto_const_nhds.mul hx
      have hmul' : Tendsto (fun n : ℕ ↦ (φ.mul (u n)) z) atTop (𝓝 (φ z * x z)) :=
        hmul.congr fun n ↦ (φ.mul_apply_of_mem (u n) hz).symm
      change y z = φ.mul x z
      exact (tendsto_nhds_unique hy hmul').trans (φ.mul_apply_of_mem x hz).symm

theorem mulCLM_def (φ : MultiplierSpace p) :
    (mulCLM φ : ellpA p → ellpA p) = φ.mul := by rfl

@[simp, grind =] theorem mulCLM_apply (φ : MultiplierSpace p) (f : ellpA p) :
    mulCLM φ f = φ.mul f := by rfl

@[simp] theorem mulCLM_zero : mulCLM (0 : MultiplierSpace p) = 0 :=
  ContinuousLinearMap.ext fun _ ↦ mul_zero_left _
@[simp] theorem mulCLM_one :
    mulCLM (1 : MultiplierSpace p) = ContinuousLinearMap.id ℂ (ellpA p) :=
  ContinuousLinearMap.ext fun _ ↦ mul_one_left _
@[simp] theorem mulCLM_add (φ ψ : MultiplierSpace p) :
    mulCLM (φ + ψ) = mulCLM φ + mulCLM ψ :=
  ContinuousLinearMap.ext fun _ ↦ mul_add_left _ _ _
@[simp] theorem mulCLM_neg (φ : MultiplierSpace p) : mulCLM (-φ) = -mulCLM φ :=
  ContinuousLinearMap.ext fun _ ↦ mul_neg_left _ _
@[simp] theorem mulCLM_sub (φ ψ : MultiplierSpace p) :
    mulCLM (φ - ψ) = mulCLM φ - mulCLM ψ :=
  ContinuousLinearMap.ext fun _ ↦ mul_sub_left _ _ _
@[simp] theorem mulCLM_smul (c : ℂ) (φ : MultiplierSpace p) : mulCLM (c • φ) = c • mulCLM φ :=
  ContinuousLinearMap.ext fun _ ↦ mul_smul_left _ _ _
@[simp] theorem mulCLM_mul (φ ψ : MultiplierSpace p) :
    mulCLM (φ * ψ) = (mulCLM φ).comp (mulCLM ψ) :=
  ContinuousLinearMap.ext fun _ ↦ mul_mul_assoc _ _ _

theorem mulCLM_injective : Function.Injective (mulCLM (p := p)) := fun φ ψ h ↦
  toEllpA_injective <| by
    simpa [toEllpA_def, mulCLM_apply] using congrArg (fun T : ellpA p →L[ℂ] ellpA p ↦
      T (AnalyticEllpSpace.monomial p 0)) h

/-- Multiplier norm `‖φ‖_{ℳ_p} = ‖mulCLM φ‖`. -/
instance instNorm : Norm (MultiplierSpace p) where norm φ := ‖mulCLM φ‖

theorem norm_def (φ : MultiplierSpace p) : ‖φ‖ = ‖mulCLM φ‖ := by rfl

/-- Diamond-free `NormedAddCommGroup` structure on `MultiplierSpace p`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MultiplierSpace p) where
  toAddCommGroup := instAddCommGroup
  toNorm := instNorm
  dist φ ψ := dist (mulCLM φ) (mulCLM ψ)
  edist φ ψ := edist (mulCLM φ) (mulCLM ψ)
  dist_self φ := dist_self _
  dist_comm φ ψ := dist_comm _ _
  dist_triangle φ ψ χ := dist_triangle _ _ _
  edist_dist φ ψ := edist_dist _ _
  eq_of_dist_eq_zero h := mulCLM_injective (eq_of_dist_eq_zero h)
  dist_eq φ ψ := by
    change dist (mulCLM φ) (mulCLM ψ) = ‖mulCLM (-φ + ψ)‖
    rw [mulCLM_add, mulCLM_neg]
    exact dist_eq_norm_neg_add (mulCLM φ) (mulCLM ψ)

/-- Diamond-free `NormedSpace ℂ` structure on `MultiplierSpace p`. -/
instance instNormedSpace : NormedSpace ℂ (MultiplierSpace p) where
  toModule := instModule
  norm_smul_le c φ := by
    change ‖mulCLM (c • φ)‖ ≤ ‖c‖ * ‖mulCLM φ‖
    rw [mulCLM_smul]
    exact norm_smul_le c (mulCLM φ)

/-- Real normed vector space structure on `MultiplierSpace p`. -/
instance instNormedSpaceReal : NormedSpace ℝ (MultiplierSpace p) :=
  NormedSpace.restrictScalars ℝ ℂ (MultiplierSpace p)

theorem mul_norm_le (φ : MultiplierSpace p) (f : ellpA p) : ‖φ.mul f‖ ≤ ‖φ‖ * ‖f‖ :=
  (mulCLM φ).le_opNorm f

theorem norm_le_of_bound {φ : MultiplierSpace p} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : ellpA p, ‖φ.mul f‖ ≤ C * ‖f‖) : ‖φ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound (mulCLM φ) hC h

theorem norm_eq_sSup (φ : MultiplierSpace p) :
    ‖φ‖ = sSup ((fun f : ellpA p ↦ ‖φ.mul f‖) '' Metric.closedBall (0 : ellpA p) 1) := by
  have hne : ((fun f : ellpA p ↦ ‖φ.mul f‖) '' Metric.closedBall (0 : ellpA p) 1).Nonempty :=
    ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  have hbdd :
      BddAbove ((fun f : ellpA p ↦ ‖φ.mul f‖) '' Metric.closedBall (0 : ellpA p) 1) := by
    refine ⟨‖φ‖, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact (φ.mul_norm_le f).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hf))
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [norm_def, ← ContinuousLinearMap.sSup_unit_ball_eq_norm (mulCLM φ)]
    refine csSup_le_csSup hbdd ⟨0, 0, Metric.mem_ball_self zero_lt_one, by simp⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, Metric.ball_subset_closedBall hf, by simp⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (φ.mul_norm_le f).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hf))

theorem norm_toEllpA_le (φ : MultiplierSpace p) : ‖φ.toEllpA‖ ≤ ‖φ‖ := by
  simpa [toEllpA_def, AnalyticEllpSpace.norm_monomial] using
    φ.mul_norm_le (AnalyticEllpSpace.monomial p 0)

theorem norm_coeff_le (φ : MultiplierSpace p) (n : ℕ) : ‖φ.coeff n‖ ≤ ‖φ‖ :=
  (φ.toEllpA.norm_coeff_le n).trans φ.norm_toEllpA_le

@[simp] theorem norm_one : ‖(1 : MultiplierSpace p)‖ = 1 := by
  rw [norm_def, mulCLM_one, ContinuousLinearMap.norm_id]

/-- Isometric linear embedding `mulCLM` into `ellpA p →L[ℂ] ellpA p`. -/
def mulCLMLI : MultiplierSpace p →ₗᵢ[ℂ] (ellpA p →L[ℂ] ellpA p) where
  toFun := mulCLM
  map_add' := mulCLM_add
  map_smul' := mulCLM_smul
  norm_map' _ := rfl

/-- `MultiplierSpace p` is a Banach space for `1 ≤ p`. -/
instance instCompleteSpace : CompleteSpace (MultiplierSpace p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcau : CauchySeq (fun n : ℕ ↦ mulCLM (u n)) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcau
  let ψ : ellpA p := T (AnalyticEllpSpace.monomial p 0)
  have hψ : IsMultiplier p ψ := by
    refine isMultiplier_iff.mpr ⟨ψ.differentiableOn, fun f ↦ ⟨T f, fun z hz ↦ ?_⟩⟩
    have hev : ∀ v : ellpA p,
        Tendsto (AnalyticEllpSpace.evalCLM p hz) (𝓝 v)
          (𝓝 (AnalyticEllpSpace.evalCLM p hz v)) :=
      fun v ↦ (AnalyticEllpSpace.evalCLM p hz).continuous.tendsto v
    have hTf : Tendsto (fun n : ℕ ↦ ((mulCLM (u n)) f) z) atTop (𝓝 ((T f) z)) := by
      simpa [Function.comp_def, AnalyticEllpSpace.evalCLM_apply] using
        (hev (T f)).comp
          (((ContinuousLinearMap.apply ℂ (ellpA p) f).continuous.tendsto T).comp hT)
    have hT0 : Tendsto (fun n : ℕ ↦ u n z) atTop (𝓝 (ψ z)) := by
      have h := (hev ψ).comp
        (((ContinuousLinearMap.apply ℂ (ellpA p)
          (AnalyticEllpSpace.monomial p 0)).continuous.tendsto T).comp hT)
      simp only [Function.comp_def, AnalyticEllpSpace.evalCLM_apply,
        ContinuousLinearMap.apply_apply, mulCLM_apply, ← toEllpA_def] at h
      exact h.congr fun n ↦ toEllpA_apply_of_mem _ hz
    have hmul : Tendsto (fun n : ℕ ↦ u n z * f z) atTop (𝓝 (ψ z * f z)) :=
      hT0.mul_const (f z)
    have hTf' : Tendsto (fun n : ℕ ↦ u n z * f z) atTop (𝓝 ((T f) z)) :=
      hTf.congr fun n ↦ by rw [mulCLM_apply, (u n).mul_apply_of_mem f hz]
    exact tendsto_nhds_unique hTf' hmul
  let Φ : MultiplierSpace p := ofMultiplier ψ hψ
  have hΦ : mulCLM Φ = T := by
    refine ContinuousLinearMap.ext fun f ↦ AnalyticEllpSpace.ext fun z hz ↦ ?_
    rw [mulCLM_apply, Φ.mul_apply_of_mem f hz, ofMultiplier_apply_of_mem _ _ hz]
    have hev : ∀ v : ellpA p,
        Tendsto (AnalyticEllpSpace.evalCLM p hz) (𝓝 v)
          (𝓝 (AnalyticEllpSpace.evalCLM p hz v)) :=
      fun v ↦ (AnalyticEllpSpace.evalCLM p hz).continuous.tendsto v
    have hTf : Tendsto (fun n : ℕ ↦ ((mulCLM (u n)) f) z) atTop (𝓝 ((T f) z)) := by
      simpa [Function.comp_def, AnalyticEllpSpace.evalCLM_apply] using
        (hev (T f)).comp
          (((ContinuousLinearMap.apply ℂ (ellpA p) f).continuous.tendsto T).comp hT)
    have hT0 : Tendsto (fun n : ℕ ↦ u n z) atTop (𝓝 (ψ z)) := by
      have h := (hev ψ).comp
        (((ContinuousLinearMap.apply ℂ (ellpA p)
          (AnalyticEllpSpace.monomial p 0)).continuous.tendsto T).comp hT)
      simp only [Function.comp_def, AnalyticEllpSpace.evalCLM_apply,
        ContinuousLinearMap.apply_apply, mulCLM_apply, ← toEllpA_def] at h
      exact h.congr fun n ↦ toEllpA_apply_of_mem _ hz
    have hmul : Tendsto (fun n : ℕ ↦ u n z * f z) atTop (𝓝 (ψ z * f z)) :=
      hT0.mul_const (f z)
    have hTf' : Tendsto (fun n : ℕ ↦ u n z * f z) atTop (𝓝 ((T f) z)) :=
      hTf.congr fun n ↦ by rw [mulCLM_apply, (u n).mul_apply_of_mem f hz]
    exact (tendsto_nhds_unique hTf' hmul).symm
  refine ⟨Φ, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [norm_def, mulCLM_sub, hΦ, ← tendsto_iff_norm_sub_tendsto_zero] using hT

end ClosedGraphAndNorm

section EllOneAndShifts

/-- Embedding of $\ell^1_A$ into $\mathscr{M}_p$ via Cauchy-product multiplication. -/
def ofEllOne (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ellpA 1) : MultiplierSpace p where
  toFun := a
  isMultiplier_toFun := isMultiplier_iff.mpr
    ⟨a.differentiableOn, fun f ↦ ⟨AnalyticEllpSpace.mulOfEllOne a f, fun _ hz ↦
      AnalyticEllpSpace.mulOfEllOne_apply_of_mem a f hz⟩⟩
  eq_zero_of_notMem' _ hz := a.eq_zero_of_notMem hz

theorem ofEllOne_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ellpA 1) : (ofEllOne p a : ℂ → ℂ) = a := by
  rfl

@[simp, grind =] theorem ofEllOne_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : ellpA 1) (z : ℂ) :
    ofEllOne p a z = a z := by rfl

@[simp] theorem mul_ofEllOne {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : ellpA 1) (f : ellpA p) :
    (ofEllOne p a).mul f = AnalyticEllpSpace.mulOfEllOne a f :=
  AnalyticEllpSpace.ext fun z hz ↦ by
    simp [mul_apply_of_mem _ _ hz, AnalyticEllpSpace.mulOfEllOne_apply_of_mem _ _ hz]

@[simp, grind =] theorem coeff_ofEllOne {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : ellpA 1) (n : ℕ) :
    (ofEllOne p a).coeff n = a.coeff n := by
  have h := congrArg (fun g : ellpA p ↦ g.coeff n)
    (show (ofEllOne p a).toEllpA = AnalyticEllpSpace.inclusionCLM (Fact.out : (1 : ℝ≥0∞) ≤ p) a by
      exact AnalyticEllpSpace.ext fun z hz ↦ by
        rw [toEllpA_apply_of_mem _ hz, ofEllOne_apply, AnalyticEllpSpace.inclusionCLM_apply])
  simpa [coeff_toEllpA, AnalyticEllpSpace.coeff_inclusionCLM] using h

theorem norm_ofEllOne_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : ellpA 1) : ‖ofEllOne p a‖ ≤ ‖a‖ :=
  norm_le_of_bound (norm_nonneg a) fun f ↦ by
    rw [mul_ofEllOne]
    exact AnalyticEllpSpace.norm_mulOfEllOne_le a f

/-- Continuous linear map embedding `ellpA 1 →L[ℂ] MultiplierSpace p`. -/
def ofEllOneCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] : ellpA 1 →L[ℂ] MultiplierSpace p :=
  LinearMap.mkContinuous
    { toFun := ofEllOne p
      map_add' := fun _ _ ↦ ext fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ ext fun _ _ ↦ by simp }
    1 fun a ↦ by
      change ‖ofEllOne p a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      exact norm_ofEllOne_le a

@[simp, grind =] theorem ofEllOneCLM_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : ellpA 1) :
    ofEllOneCLM p a = ofEllOne p a := by rfl

/-- The monomial multiplier `z ↦ z ^ k` in `MultiplierSpace p`. -/
def monomial (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) : MultiplierSpace p :=
  ofEllOne p (AnalyticEllpSpace.monomial 1 k)

theorem monomial_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    monomial p k = ofEllOne p (AnalyticEllpSpace.monomial 1 k) := by rfl

@[simp, grind =] theorem monomial_apply_of_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : monomial p k z = z ^ k := by
  rw [monomial_def, ofEllOne_apply, AnalyticEllpSpace.monomial_apply_of_mem _ _ hz]

@[simp, grind =] theorem monomial_apply_of_notMem {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : monomial p k z = 0 := by
  rw [monomial_def, ofEllOne_apply, AnalyticEllpSpace.monomial_apply_of_notMem _ _ hz]

@[simp, grind =] theorem coeff_monomial {p : ℝ≥0∞} [Fact (1 ≤ p)] (k n : ℕ) :
    (monomial p k).coeff n = if n = k then 1 else 0 := by
  rw [monomial_def, coeff_ofEllOne, AnalyticEllpSpace.coeff_monomial]

@[simp] theorem monomial_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] : monomial p 0 = 1 :=
  ext fun z hz ↦ by simp [hz]

@[simp] theorem mul_monomial {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (f : ellpA p) :
    (monomial p k).mul f = AnalyticEllpSpace.forwardShiftPow k f := by
  rw [monomial_def, mul_ofEllOne, AnalyticEllpSpace.mulOfEllOne_monomial_left]

@[simp, grind =] theorem norm_monomial {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) : ‖monomial p k‖ = 1 := by
  refine le_antisymm ?_ ?_
  · calc ‖monomial p k‖ ≤ ‖AnalyticEllpSpace.monomial 1 k‖ := norm_ofEllOne_le _
      _ = 1 := AnalyticEllpSpace.norm_monomial k
  · have h := (monomial p k).mul_norm_le (AnalyticEllpSpace.monomial p 0)
    rw [mul_monomial, AnalyticEllpSpace.forwardShiftPow_monomial, AnalyticEllpSpace.norm_monomial,
      AnalyticEllpSpace.norm_monomial, mul_one] at h
    exact h

@[simp] theorem monomial_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) : monomial p k ≠ 0 := by
  rw [← norm_pos_iff, norm_monomial]; exact zero_lt_one

/-- `MultiplierSpace p` is nontrivial for `1 ≤ p`. -/
instance instNontrivial {p : ℝ≥0∞} [Fact (1 ≤ p)] : Nontrivial (MultiplierSpace p) :=
  ⟨⟨monomial p 0, 0, monomial_ne_zero 0⟩⟩

/-- Isometric forward shift `(S φ)(z) = z * φ z` on `MultiplierSpace p`. -/
def forwardShiftMul (p : ℝ≥0∞) [Fact (1 ≤ p)] : MultiplierSpace p →ₗᵢ[ℂ] MultiplierSpace p where
  toFun φ := monomial p 1 * φ
  map_add' φ ψ := ext fun z _ ↦ by simp [mul_add]
  map_smul' c φ := ext fun z _ ↦ by simp [mul_left_comm]
  norm_map' φ := by
    have hmul :
        ∀ f : ellpA p, (monomial p 1 * φ).mul f = AnalyticEllpSpace.forwardShift (φ.mul f) :=
      fun f ↦ AnalyticEllpSpace.ext fun z hz ↦ by
        simp only [mul_apply_of_mem _ _ hz, hMul_apply, monomial_apply_of_mem _ hz,
          AnalyticEllpSpace.forwardShift_apply_of_mem _ hz]
        ring
    refine le_antisymm ?_ ?_
    · refine norm_le_of_bound (norm_nonneg φ) fun f ↦ ?_
      change ‖(monomial p 1 * φ).mul f‖ ≤ ‖φ‖ * ‖f‖
      rw [hmul, AnalyticEllpSpace.forwardShift.norm_map]
      exact φ.mul_norm_le f
    · refine norm_le_of_bound (norm_nonneg _) fun f ↦ ?_
      change ‖φ.mul f‖ ≤ ‖monomial p 1 * φ‖ * ‖f‖
      rw [← AnalyticEllpSpace.forwardShift.norm_map (φ.mul f), ← hmul]
      exact (monomial p 1 * φ).mul_norm_le f

@[simp, grind =] theorem forwardShiftMul_apply_of_mem {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : MultiplierSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    forwardShiftMul p φ z = z * φ z := by
  change (monomial p 1 * φ) z = z * φ z
  simp [hz]

@[simp, grind =] theorem coeff_forwardShiftMul_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : MultiplierSpace p) : (forwardShiftMul p φ).coeff 0 = 0 := by
  have h := congrArg (fun g : ellpA p ↦ g.coeff 0)
    (show (forwardShiftMul p φ).toEllpA = AnalyticEllpSpace.forwardShift φ.toEllpA from
      AnalyticEllpSpace.ext fun z hz ↦ by
        rw [toEllpA_apply_of_mem _ hz, forwardShiftMul_apply_of_mem _ hz,
          AnalyticEllpSpace.forwardShift_apply_of_mem _ hz, toEllpA_apply_of_mem _ hz])
  simpa [coeff_toEllpA, AnalyticEllpSpace.coeff_forwardShift_zero] using h

@[simp, grind =] theorem coeff_forwardShiftMul_succ {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : MultiplierSpace p) (n : ℕ) : (forwardShiftMul p φ).coeff (n + 1) = φ.coeff n := by
  have h := congrArg (fun g : ellpA p ↦ g.coeff (n + 1))
    (show (forwardShiftMul p φ).toEllpA = AnalyticEllpSpace.forwardShift φ.toEllpA from
      AnalyticEllpSpace.ext fun z hz ↦ by
        rw [toEllpA_apply_of_mem _ hz, forwardShiftMul_apply_of_mem _ hz,
          AnalyticEllpSpace.forwardShift_apply_of_mem _ hz, toEllpA_apply_of_mem _ hz])
  simpa [coeff_toEllpA, AnalyticEllpSpace.coeff_forwardShift_succ] using h

/-- Isometric `k`-th forward shift `(S^k φ)(z) = z ^ k * φ z` on `MultiplierSpace p`. -/
def forwardShiftPowMul (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    MultiplierSpace p →ₗᵢ[ℂ] MultiplierSpace p where
  toFun φ := monomial p k * φ
  map_add' φ ψ := ext fun z _ ↦ by simp [mul_add]
  map_smul' c φ := ext fun z _ ↦ by simp [mul_left_comm]
  norm_map' φ := by
    have hmul :
        ∀ f : ellpA p,
          (monomial p k * φ).mul f = AnalyticEllpSpace.forwardShiftPow k (φ.mul f) :=
      fun f ↦ AnalyticEllpSpace.ext fun z hz ↦ by
        simp only [mul_apply_of_mem _ _ hz, hMul_apply, monomial_apply_of_mem _ hz,
          AnalyticEllpSpace.forwardShiftPow_apply_of_mem _ _ hz]
        ring
    refine le_antisymm ?_ ?_
    · refine norm_le_of_bound (norm_nonneg φ) fun f ↦ ?_
      change ‖(monomial p k * φ).mul f‖ ≤ ‖φ‖ * ‖f‖
      rw [hmul, (AnalyticEllpSpace.forwardShiftPow k).norm_map]
      exact φ.mul_norm_le f
    · refine norm_le_of_bound (norm_nonneg _) fun f ↦ ?_
      change ‖φ.mul f‖ ≤ ‖monomial p k * φ‖ * ‖f‖
      rw [← (AnalyticEllpSpace.forwardShiftPow k).norm_map (φ.mul f), ← hmul]
      exact (monomial p k * φ).mul_norm_le f

@[simp, grind =] theorem forwardShiftPowMul_apply_of_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (φ : MultiplierSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    forwardShiftPowMul p k φ z = z ^ k * φ z := by
  change (monomial p k * φ) z = z ^ k * φ z
  simp [hz]

@[simp, grind =] theorem coeff_forwardShiftPowMul {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (φ : MultiplierSpace p) (n : ℕ) :
    (forwardShiftPowMul p k φ).coeff n = if k ≤ n then φ.coeff (n - k) else 0 := by
  have h := congrArg (fun g : ellpA p ↦ g.coeff n)
    (show (forwardShiftPowMul p k φ).toEllpA = AnalyticEllpSpace.forwardShiftPow k φ.toEllpA from
      AnalyticEllpSpace.ext fun z hz ↦ by
        rw [toEllpA_apply_of_mem _ hz, forwardShiftPowMul_apply_of_mem _ _ hz,
          AnalyticEllpSpace.forwardShiftPow_apply_of_mem _ _ hz, toEllpA_apply_of_mem _ hz])
  simpa [coeff_toEllpA, AnalyticEllpSpace.coeff_forwardShiftPow] using h

@[simp] theorem forwardShiftPowMul_monomial {p : ℝ≥0∞} [Fact (1 ≤ p)] (k m : ℕ) :
    forwardShiftPowMul p k (monomial p m) = monomial p (m + k) :=
  ext_coeff fun n ↦ by
    simp only [coeff_forwardShiftPowMul, coeff_monomial]
    split_ifs <;> first | rfl | omega

end EllOneAndShifts

section DiffQuotMultiplier

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Difference quotient `(Q_w φ)(z) = (φ z - φ w) / (z - w)` as a multiplier in
`MultiplierSpace p`, defined via `AnalyticEllpSpace.diffQuotCLM p hw φ.toEllpA`. -/
def diffQuotMultiplier {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (φ : MultiplierSpace p) :
    MultiplierSpace p :=
  ofMultiplier (AnalyticEllpSpace.diffQuotCLM p hw φ.toEllpA) <| isMultiplier_iff.mpr
    ⟨(AnalyticEllpSpace.diffQuotCLM p hw φ.toEllpA).differentiableOn, fun f ↦
      ⟨AnalyticEllpSpace.diffQuotCLM p hw (φ.mul f) -
          φ w • AnalyticEllpSpace.diffQuotCLM p hw f,
        fun z hz ↦ by
        simp only [AnalyticEllpSpace.sub_apply, AnalyticEllpSpace.smul_apply,
          AnalyticEllpSpace.diffQuotCLM_apply_of_mem hw _ hz]
        by_cases hzw : z = w
        · have hf_diff : DifferentiableAt ℂ f w :=
            f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)
          have hφ_diff : DifferentiableAt ℂ φ w :=
            φ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)
          have hderiv_φf : deriv (φ.mul f) w = deriv φ w * f w + φ w * deriv f w := by
            have hcongr : (φ.mul f : ℂ → ℂ) =ᶠ[𝓝 w] ⇑φ * ⇑f := by
              filter_upwards [isOpen_ball.mem_nhds hw] with u hu
              exact φ.mul_apply_of_mem f hu
            rw [hcongr.deriv_eq, deriv_mul hφ_diff hf_diff]
          have hderiv_φ : deriv φ.toEllpA w = deriv φ w :=
            Filter.EventuallyEq.deriv_eq <| by
              filter_upwards [isOpen_ball.mem_nhds hw] with u hu
              exact φ.toEllpA_apply_of_mem hu
          subst hzw
          rw [dslope_same, dslope_same, dslope_same, hderiv_φf, hderiv_φ]
          ring
        · rw [dslope_of_ne _ hzw, dslope_of_ne _ hzw, dslope_of_ne _ hzw,
            slope_def_field, slope_def_field, slope_def_field,
            φ.toEllpA_apply_of_mem hz, φ.toEllpA_apply_of_mem hw,
            φ.mul_apply_of_mem f hz, φ.mul_apply_of_mem f hw]
          have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
          field_simp [hzw']
          ring⟩⟩

@[simp, grind =] theorem diffQuotMultiplier_apply_of_mem {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (φ : MultiplierSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diffQuotMultiplier hw φ z = AnalyticEllpSpace.diffQuotCLM p hw φ.toEllpA z := by
  rw [diffQuotMultiplier, ofMultiplier_apply_of_mem _ _ hz]

theorem diffQuotMultiplier_apply_of_ne {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (φ : MultiplierSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hzw : z ≠ w) :
    diffQuotMultiplier hw φ z = (φ z - φ w) / (z - w) := by
  rw [diffQuotMultiplier_apply_of_mem hw φ hz,
    AnalyticEllpSpace.diffQuotCLM_apply_of_ne hw _ hz hzw,
    φ.toEllpA_apply_of_mem hz, φ.toEllpA_apply_of_mem hw]

@[simp, grind =] theorem coeff_diffQuotMultiplier {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (φ : MultiplierSpace p) (j : ℕ) :
    (diffQuotMultiplier hw φ).coeff j = ∑' n : ℕ, φ.coeff (j + 1 + n) * w ^ n := by
  have h : (diffQuotMultiplier hw φ).toEllpA = AnalyticEllpSpace.diffQuotCLM p hw φ.toEllpA :=
    AnalyticEllpSpace.ext fun z hz ↦ by
      rw [toEllpA_apply_of_mem _ hz, diffQuotMultiplier_apply_of_mem hw φ hz]
  rw [coeff_def, h, AnalyticEllpSpace.coeff_diffQuotCLM hw]
  simp_rw [coeff_toEllpA]

/-- Sharp norm bound `‖Q_w φ‖_{ℳ_p} ≤ (1 - ‖w‖)⁻¹ * (‖φ‖_{ℳ_p} + ‖φ w‖)` for difference quotients
of multipliers (repairing the missing modulus on `φ w` in the source). -/
theorem norm_diffQuotMultiplier_le {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (φ : MultiplierSpace p) :
    ‖diffQuotMultiplier hw φ‖ ≤ (1 - ‖w‖)⁻¹ * (‖φ‖ + ‖φ w‖) := by
  have hw_nn : 0 ≤ (1 - ‖w‖)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (mem_ball_zero_iff.mp hw).le)
  refine norm_le_of_bound (mul_nonneg hw_nn (add_nonneg (norm_nonneg _) (norm_nonneg _))) fun f ↦ ?_
  have hmul : (diffQuotMultiplier hw φ).mul f =
      AnalyticEllpSpace.diffQuotCLM p hw (φ.mul f) -
        φ w • AnalyticEllpSpace.diffQuotCLM p hw f :=
    AnalyticEllpSpace.ext fun z hz ↦ by
      simp only [mul_apply_of_mem _ _ hz, diffQuotMultiplier_apply_of_mem hw φ hz,
        AnalyticEllpSpace.sub_apply, AnalyticEllpSpace.smul_apply,
        AnalyticEllpSpace.diffQuotCLM_apply_of_mem hw _ hz]
      by_cases hzw : z = w
      · have hf_diff : DifferentiableAt ℂ f w :=
          f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)
        have hφ_diff : DifferentiableAt ℂ φ w :=
          φ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)
        have hcongr : (φ.mul f : ℂ → ℂ) =ᶠ[𝓝 w] ⇑φ * ⇑f := by
          filter_upwards [isOpen_ball.mem_nhds hw] with u hu
          exact φ.mul_apply_of_mem f hu
        have hderiv_φ : deriv φ.toEllpA w = deriv φ w :=
          Filter.EventuallyEq.deriv_eq <| by
            filter_upwards [isOpen_ball.mem_nhds hw] with u hu
            exact φ.toEllpA_apply_of_mem hu
        subst hzw
        rw [dslope_same, dslope_same, dslope_same, hcongr.deriv_eq, deriv_mul hφ_diff hf_diff,
          hderiv_φ]
        ring
      · rw [dslope_of_ne _ hzw, dslope_of_ne _ hzw, dslope_of_ne _ hzw,
          slope_def_field, slope_def_field, slope_def_field,
          φ.toEllpA_apply_of_mem hz, φ.toEllpA_apply_of_mem hw,
          φ.mul_apply_of_mem f hz, φ.mul_apply_of_mem f hw]
        have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
        field_simp [hzw']
        ring
  rw [hmul]
  have hQ := AnalyticEllpSpace.norm_diffQuotCLM_le p hw
  calc
    ‖AnalyticEllpSpace.diffQuotCLM p hw (φ.mul f) - φ w • AnalyticEllpSpace.diffQuotCLM p hw f‖
      ≤ ‖AnalyticEllpSpace.diffQuotCLM p hw (φ.mul f)‖ +
          ‖φ w • AnalyticEllpSpace.diffQuotCLM p hw f‖ := norm_sub_le _ _
    _ ≤ (1 - ‖w‖)⁻¹ * ‖φ.mul f‖ + ‖φ w‖ * ((1 - ‖w‖)⁻¹ * ‖f‖) := by
      refine add_le_add ?_ ?_
      · exact ((AnalyticEllpSpace.diffQuotCLM p hw).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left
          (((AnalyticEllpSpace.diffQuotCLM p hw).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))
          (norm_nonneg _)
    _ ≤ (1 - ‖w‖)⁻¹ * (‖φ‖ * ‖f‖) + ‖φ w‖ * ((1 - ‖w‖)⁻¹ * ‖f‖) := by
      gcongr; exact φ.mul_norm_le f
    _ = (1 - ‖w‖)⁻¹ * (‖φ‖ + ‖φ w‖) * ‖f‖ := by ring

end DiffQuotMultiplier

end MultiplierSpace

/-! ### Section 3: Functional Sequences $\mathscr{S}_p \subseteq \mathscr{M}_p^*$ -/

/-- The subspace $\mathscr{S}_p \subseteq \mathscr{M}_p^*$ of coefficient sequences `coeff : ℕ → ℂ`
whose formal pairing $\sum_{k=0}^\infty \lambda_k \phi_k$ converges to `toDual φ` for all
`φ : MultiplierSpace p`. -/
structure FunctionalSeq (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- The sequence of coefficients `λ_k = λ(z^k)`. -/
  coeff : ℕ → ℂ
  /-- The associated bounded linear functional on `MultiplierSpace p`. -/
  toDual : StrongDual ℂ (MultiplierSpace p)
  /-- Series pairing identity `∑_{k=0}^{N-1} λ_k φ_k → toDual φ` for every `φ ∈ ℳ_p`. -/
  tendsto_pairing : ∀ φ : MultiplierSpace p,
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, coeff k * φ.coeff k) atTop (𝓝 (toDual φ))

namespace FunctionalSeq

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[simp] theorem toDual_monomial (L : FunctionalSeq p) (k : ℕ) :
    L.toDual (MultiplierSpace.monomial p k) = L.coeff k := by
  have h1 := L.tendsto_pairing (MultiplierSpace.monomial p k)
  have h2 : ∀ᶠ N in atTop, ∑ m ∈ Finset.range N,
      L.coeff m * (MultiplierSpace.monomial p k).coeff m = L.coeff k := by
    refine Filter.eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [MultiplierSpace.coeff_monomial, hmk]
    · intro hk; exact absurd (Finset.mem_range.mpr (by omega)) hk
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))

theorem toDual_injective : Function.Injective (toDual (p := p)) := by
  intro L₁ L₂ h
  have hc : L₁.coeff = L₂.coeff := funext fun k ↦ by
    rw [← L₁.toDual_monomial k, ← L₂.toDual_monomial k, h]
  cases L₁; cases L₂
  simp only at h hc
  subst hc h
  rfl

/-- `FunLike` coercion of `FunctionalSeq p` to `MultiplierSpace p → ℂ`. -/
instance instFunLike : FunLike (FunctionalSeq p) (MultiplierSpace p) ℂ where
  coe L := L.toDual
  coe_injective _ _ h := toDual_injective (ContinuousLinearMap.ext (congrFun h))

@[ext] theorem ext {L₁ L₂ : FunctionalSeq p} (h : ∀ φ : MultiplierSpace p, L₁ φ = L₂ φ) :
    L₁ = L₂ :=
  DFunLike.ext L₁ L₂ h

theorem ext_coeff {L₁ L₂ : FunctionalSeq p} (h : ∀ k : ℕ, L₁.coeff k = L₂.coeff k) :
    L₁ = L₂ := by
  ext φ
  exact tendsto_nhds_unique (L₁.tendsto_pairing φ)
    ((L₂.tendsto_pairing φ).congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ by rw [h k])

theorem apply_def (L : FunctionalSeq p) (φ : MultiplierSpace p) : L φ = L.toDual φ := by rfl

@[simp, grind =] theorem apply_monomial (L : FunctionalSeq p) (k : ℕ) :
    L (MultiplierSpace.monomial p k) = L.coeff k :=
  L.toDual_monomial k

/-- Zero functional in `FunctionalSeq p`. -/
instance instZero : Zero (FunctionalSeq p) where
  zero := ⟨0, 0, fun _ ↦ by simp⟩

/-- Sum of functionals in `FunctionalSeq p`. -/
instance instAdd : Add (FunctionalSeq p) where
  add L₁ L₂ :=
    ⟨L₁.coeff + L₂.coeff, L₁.toDual + L₂.toDual, fun φ ↦ by
      have h := (L₁.tendsto_pairing φ).add (L₂.tendsto_pairing φ)
      refine h.congr fun N ↦ ?_
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩

/-- Negation of a functional in `FunctionalSeq p`. -/
instance instNeg : Neg (FunctionalSeq p) where
  neg L :=
    ⟨-L.coeff, -L.toDual, fun φ ↦ by
      have h := (L.tendsto_pairing φ).neg
      refine h.congr fun N ↦ ?_
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]⟩

/-- Difference of functionals in `FunctionalSeq p`. -/
instance instSub : Sub (FunctionalSeq p) where
  sub L₁ L₂ :=
    ⟨L₁.coeff - L₂.coeff, L₁.toDual - L₂.toDual, fun φ ↦ by
      have h := (L₁.tendsto_pairing φ).sub (L₂.tendsto_pairing φ)
      refine h.congr fun N ↦ ?_
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]⟩

/-- Scalar multiplication by `ℂ` on `FunctionalSeq p`. -/
instance instSMulComplex : SMul ℂ (FunctionalSeq p) where
  smul c L :=
    ⟨c • L.coeff, c • L.toDual, fun φ ↦ by
      have h := tendsto_const_nhds (x := c) |>.mul (L.tendsto_pairing φ)
      refine h.congr fun N ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]⟩

/-- Scalar multiplication by `ℝ` on `FunctionalSeq p`. -/
instance instSMulReal : SMul ℝ (FunctionalSeq p) where smul r L := (r : ℂ) • L

/-- Scalar multiplication by `ℕ` on `FunctionalSeq p`. -/
instance instSMulNat : SMul ℕ (FunctionalSeq p) where smul n L := (n : ℂ) • L

/-- Scalar multiplication by `ℤ` on `FunctionalSeq p`. -/
instance instSMulInt : SMul ℤ (FunctionalSeq p) where smul k L := (k : ℂ) • L

@[simp, grind =] theorem toDual_zero : (0 : FunctionalSeq p).toDual = 0 := by rfl
@[simp, grind =] theorem toDual_add (L₁ L₂ : FunctionalSeq p) :
    (L₁ + L₂).toDual = L₁.toDual + L₂.toDual := by rfl
@[simp, grind =] theorem toDual_neg (L : FunctionalSeq p) : (-L).toDual = -L.toDual := by rfl
@[simp, grind =] theorem toDual_sub (L₁ L₂ : FunctionalSeq p) :
    (L₁ - L₂).toDual = L₁.toDual - L₂.toDual := by rfl
@[simp, grind =] theorem toDual_smul (c : ℂ) (L : FunctionalSeq p) :
    (c • L).toDual = c • L.toDual := by rfl
@[simp, grind =] theorem toDual_real_smul (r : ℝ) (L : FunctionalSeq p) :
    (r • L).toDual = (r : ℂ) • L.toDual := by rfl

@[simp, grind =] theorem coeff_zero (k : ℕ) : (0 : FunctionalSeq p).coeff k = 0 := by rfl
@[simp, grind =] theorem coeff_add (L₁ L₂ : FunctionalSeq p) (k : ℕ) :
    (L₁ + L₂).coeff k = L₁.coeff k + L₂.coeff k := by rfl
@[simp, grind =] theorem coeff_neg (L : FunctionalSeq p) (k : ℕ) :
    (-L).coeff k = -L.coeff k := by rfl
@[simp, grind =] theorem coeff_sub (L₁ L₂ : FunctionalSeq p) (k : ℕ) :
    (L₁ - L₂).coeff k = L₁.coeff k - L₂.coeff k := by rfl
@[simp, grind =] theorem coeff_smul (c : ℂ) (L : FunctionalSeq p) (k : ℕ) :
    (c • L).coeff k = c * L.coeff k := by rfl
@[simp, grind =] theorem coeff_real_smul (r : ℝ) (L : FunctionalSeq p) (k : ℕ) :
    (r • L).coeff k = (r : ℂ) * L.coeff k := by rfl

/-- Additive commutative group structure on `FunctionalSeq p`. -/
instance instAddCommGroup : AddCommGroup (FunctionalSeq p) :=
  Function.Injective.addCommGroup (toDual (p := p)) toDual_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun L n ↦ ContinuousLinearMap.ext fun φ ↦ by
      change ((n : ℂ) • L.toDual) φ = (n • L.toDual) φ
      simp [nsmul_eq_mul])
    (fun L k ↦ ContinuousLinearMap.ext fun φ ↦ by
      change ((k : ℂ) • L.toDual) φ = (k • L.toDual) φ
      simp [zsmul_eq_mul])

/-- Complex vector space structure on `FunctionalSeq p`. -/
instance instModule : Module ℂ (FunctionalSeq p) :=
  Function.Injective.module ℂ ⟨⟨toDual, rfl⟩, fun _ _ ↦ rfl⟩ toDual_injective (fun _ _ ↦ rfl)

/-- Real vector space structure on `FunctionalSeq p`. -/
instance instModuleReal : Module ℝ (FunctionalSeq p) :=
  Function.Injective.module ℝ ⟨⟨toDual, rfl⟩, fun _ _ ↦ rfl⟩ toDual_injective
    (fun r L ↦ ContinuousLinearMap.ext fun φ ↦ by
      change ((r : ℂ) • L.toDual) φ = (r • L.toDual) φ
      simp [Complex.real_smul])

/-- Scalar tower `ℝ → ℂ → FunctionalSeq p`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (FunctionalSeq p) where
  smul_assoc r c L := ext fun φ ↦ by
    change ((r : ℂ) * c) * L φ = (r : ℂ) * (c * L φ)
    rw [mul_assoc]

/-- Dual operator norm `‖L‖_{ℳ_p^*}` on `FunctionalSeq p`. -/
instance instNorm : Norm (FunctionalSeq p) where norm L := ‖L.toDual‖

theorem norm_def (L : FunctionalSeq p) : ‖L‖ = ‖L.toDual‖ := by rfl

/-- Diamond-free `NormedAddCommGroup` structure on `FunctionalSeq p`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FunctionalSeq p) where
  toAddCommGroup := instAddCommGroup
  toNorm := instNorm
  dist L₁ L₂ := dist L₁.toDual L₂.toDual
  edist L₁ L₂ := edist L₁.toDual L₂.toDual
  dist_self _ := dist_self _
  dist_comm L₁ L₂ := dist_comm _ _
  dist_triangle L₁ L₂ L₃ := dist_triangle _ _ _
  edist_dist L₁ L₂ := edist_dist _ _
  eq_of_dist_eq_zero h := toDual_injective (eq_of_dist_eq_zero h)
  dist_eq L₁ L₂ := dist_eq_norm_neg_add L₁.toDual L₂.toDual

/-- Diamond-free `NormedSpace ℂ` structure on `FunctionalSeq p`. -/
instance instNormedSpace : NormedSpace ℂ (FunctionalSeq p) where
  toModule := instModule
  norm_smul_le c L := norm_smul_le c L.toDual

/-- Real normed vector space structure on `FunctionalSeq p`. -/
instance instNormedSpaceReal : NormedSpace ℝ (FunctionalSeq p) :=
  NormedSpace.restrictScalars ℝ ℂ (FunctionalSeq p)

/-- Isometric embedding `FunctionalSeq p →ₗᵢ[ℂ] StrongDual ℂ (MultiplierSpace p)`. -/
def toDualLI :
    FunctionalSeq p →ₗᵢ[ℂ] StrongDual ℂ (MultiplierSpace p) where
  toFun := toDual
  map_add' := toDual_add
  map_smul' := toDual_smul
  norm_map' _ := rfl

theorem norm_coeff_le (L : FunctionalSeq p) (k : ℕ) : ‖L.coeff k‖ ≤ ‖L‖ := by
  rw [← L.toDual_monomial k, norm_def]
  simpa [MultiplierSpace.norm_monomial] using L.toDual.le_opNorm (MultiplierSpace.monomial p k)

/-- View `L ∈ FunctionalSeq p` as an analytic function in `ellpA ∞` on `Metric.ball (0 : ℂ) 1`. -/
def toAnalytic (L : FunctionalSeq p) : ellpA ∞ :=
  AnalyticEllpSpace.ofCoeff L.coeff
    (memℓp_infty ⟨‖L‖, by rintro _ ⟨k, rfl⟩; exact L.norm_coeff_le k⟩)

@[simp, grind =] theorem coeff_toAnalytic (L : FunctionalSeq p) (k : ℕ) :
    L.toAnalytic.coeff k = L.coeff k := by
  change (AnalyticEllpSpace.ofCoeff L.coeff _).coeff k = L.coeff k
  exact AnalyticEllpSpace.coeff_ofCoeff _ _ k

theorem toAnalytic_apply_of_mem (L : FunctionalSeq p) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : L.toAnalytic w = ∑' k : ℕ, L.coeff k * w ^ k := by
  rw [L.toAnalytic.apply_of_mem hw]
  simp_rw [coeff_toAnalytic]

/-- Construct a `FunctionalSeq p` from a sequence `a : ℕ → ℂ`, a convergent limit pairing on all
multipliers, and a uniform operator bound `‖s‖ ≤ C * ‖φ‖`. -/
def ofBound (a : ℕ → ℂ) (C : ℝ) (_hC : 0 ≤ C)
    (h : ∀ φ : MultiplierSpace p, ∃ s : ℂ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k * φ.coeff k) atTop (𝓝 s) ∧
        ‖s‖ ≤ C * ‖φ‖) : FunctionalSeq p :=
  let val (φ : MultiplierSpace p) : ℂ := Classical.choose (h φ)
  have hval : ∀ φ : MultiplierSpace p,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k * φ.coeff k) atTop (𝓝 (val φ)) ∧
        ‖val φ‖ ≤ C * ‖φ‖ := fun φ ↦ Classical.choose_spec (h φ)
  { coeff := a
    toDual := LinearMap.mkContinuous
      { toFun := val
        map_add' := fun φ ψ ↦ by
          have hadd :
              Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k * (φ + ψ).coeff k)
                atTop (𝓝 (val φ + val ψ)) :=
            ((hval φ).1.add (hval ψ).1).congr fun N ↦ by
              simp only [MultiplierSpace.coeff_add, mul_add, Finset.sum_add_distrib]
          exact tendsto_nhds_unique (hval (φ + ψ)).1 hadd
        map_smul' := fun c φ ↦ by
          have hsmul :
              Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k * (c • φ).coeff k)
                atTop (𝓝 (c * val φ)) :=
            ((tendsto_const_nhds (x := c)).mul (hval φ).1).congr fun N ↦ by
              simp only [MultiplierSpace.coeff_smul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
          exact tendsto_nhds_unique (hval (c • φ)).1 hsmul }
      C fun φ ↦ (hval φ).2
    tendsto_pairing := fun φ ↦ (hval φ).1 }

/-- Construct a `FunctionalSeq p` from an unconditionally summable pairing bounded by `C * ‖φ‖`. -/
def ofSummable (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ φ : MultiplierSpace p, Summable (fun k : ℕ ↦ a k * φ.coeff k))
    (hb : ∀ φ : MultiplierSpace p, ‖∑' k : ℕ, a k * φ.coeff k‖ ≤ C * ‖φ‖) : FunctionalSeq p :=
  ofBound a C hC fun φ ↦
    ⟨∑' k : ℕ, a k * φ.coeff k, (hs φ).hasSum.tendsto_sum_nat, hb φ⟩

end FunctionalSeq

end Papers.arxiv_2111_02558
