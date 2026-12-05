module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Touraj Nikazad and Mahdi Mirzapour,
"A string averaging method based on strictly quasi-nonexpansive operators with generalized
relaxation", arXiv:2104.14832 (v1), https://arxiv.org/abs/2104.14832 (J. Nonlinear Convex
Anal. 22(4), 801-817, 2021). Original paper copyright (c) 2021 Touraj Nikazad and Mahdi
Mirzapour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.Paracontraction
public import PaperLib.Optimization.MonotoneOperator.Cutter
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Shared Definitions for Generalized-Relaxation String Averaging

Core operator classes and algorithmic schemes from Sections 2–3 of Touraj Nikazad and Mahdi
Mirzapour, *A string averaging method based on strictly quasi-nonexpansive operators with
generalized relaxation* (`arXiv:2104.14832v1`), instantiated on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers inside `namespace Papers.arxiv_2104_14832`.
-/

@[expose] public section

namespace Papers.arxiv_2104_14832

open Filter Matrix Topology
open scoped InnerProductSpace NNReal

/-- Strict quasi-nonexpansiveness on a set `C`. -/
def IsStrictlyQuasiNonexpansiveOn {H : Type*} [NormedAddCommGroup H]
    (C : Set H) (T : H → H) : Prop :=
  ∀ x ∈ C \ fixedPointsOn C T, ∀ z ∈ fixedPointsOn C T, ‖T x - z‖ < ‖x - z‖

/-- Pointwise characterization of `IsStrictlyQuasiNonexpansiveOn`. -/
theorem isStrictlyQuasiNonexpansiveOn_iff {H : Type*} [NormedAddCommGroup H]
    {C : Set H} {T : H → H} :
    IsStrictlyQuasiNonexpansiveOn C T ↔
      ∀ x ∈ C \ fixedPointsOn C T, ∀ z ∈ fixedPointsOn C T, ‖T x - z‖ < ‖x - z‖ :=
  Iff.rfl

/-- Global strict quasi-nonexpansiveness on a normed additive commutative group, instantiated on
the canonical `IsStrictlyQuasiNonexpansiveOn Set.univ` carrier. -/
public abbrev IsStrictlyQuasiNonexpansive {H : Type*} [NormedAddCommGroup H]
    (T : H → H) : Prop :=
  IsStrictlyQuasiNonexpansiveOn Set.univ T

/-- Pointwise strict-norm characterization of `IsStrictlyQuasiNonexpansive`. -/
theorem isStrictlyQuasiNonexpansive_iff {H : Type*} [NormedAddCommGroup H] {T : H → H} :
    IsStrictlyQuasiNonexpansive T ↔
      ∀ x ∉ Function.fixedPoints T, ∀ z ∈ Function.fixedPoints T, ‖T x - z‖ < ‖x - z‖ := by
  simp only [IsStrictlyQuasiNonexpansive, isStrictlyQuasiNonexpansiveOn_iff, fixedPointsOn_univ,
    Set.mem_sdiff, Set.mem_univ, true_and]

/-- Every $\alpha$-strongly quasi-nonexpansive operator with $\alpha > 0$ on a normed additive
commutative group is strictly quasi-nonexpansive. -/
theorem IsStronglyQuasiNonexpansive.isStrictlyQuasiNonexpansive {H : Type*} [NormedAddCommGroup H]
    {α : ℝ} {T : H → H} (hT : MonotoneOperator.IsStronglyQuasiNonexpansive α T) (hα : 0 < α) :
    IsStrictlyQuasiNonexpansive T := by
  rw [isStrictlyQuasiNonexpansive_iff]
  intro x hx z hz
  have hne : x - T x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hpos : 0 < α * ‖x - T x‖ ^ 2 := mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have hsq : ‖T x - z‖ ^ 2 < ‖x - z‖ ^ 2 := by linarith [hT x z hz]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (x - z)) hsq

/-- Cutter property on a real inner product space, instantiated on the canonical
`MonotoneOperator.IsCutter` carrier. -/
public abbrev IsCutter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H → H) : Prop :=
  MonotoneOperator.IsCutter T

/-- Pointwise inner-product characterization $\langle x - T(x), z - T(x) \rangle \le 0$ of
`IsCutter`. -/
theorem isCutter_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} :
    IsCutter T ↔ ∀ x, ∀ z ∈ Function.fixedPoints T, ⟪x - T x, z - T x⟫_ℝ ≤ 0 := by
  rw [IsCutter, MonotoneOperator.isCutter_iff]
  exact forall₂_congr fun x z ↦ forall_congr' fun _ ↦ by rw [real_inner_comm]

/-- Sequential demiclosedness at `0` ($x_k \rightharpoonup y$ and $T(x_k) \to 0$ imply
$T(y) = 0$), instantiated on `MonotoneOperator.IsWeaklyDemiclosedAtZero (fun x ↦ x - T x)`. -/
public abbrev IsDemiclosedAtZero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H → H) : Prop :=
  MonotoneOperator.IsWeaklyDemiclosedAtZero (fun x ↦ x - T x)

/-- Sequential characterization of `IsDemiclosedAtZero`. -/
theorem isDemiclosedAtZero_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H → H} :
    IsDemiclosedAtZero T ↔
      ∀ (x : ℕ → H) (y : H),
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H y)) →
        Tendsto (fun k ↦ T (x k)) atTop (𝓝 0) →
        T y = 0 := by
  rw [IsDemiclosedAtZero, MonotoneOperator.isWeaklyDemiclosedAtZero_iff]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  simp only [sub_sub_cancel, Function.mem_fixedPoints_iff, sub_eq_self]

/-- An operator $T : H \to H$ is *paracontracting* if it is continuous and strictly
quasi-nonexpansive. -/
def IsParacontracting {H : Type*} [NormedAddCommGroup H] (T : H → H) : Prop :=
  Continuous T ∧ IsStrictlyQuasiNonexpansive T

/-- Definitional equality for `IsParacontracting`. -/
theorem isParacontracting_def {H : Type*} [NormedAddCommGroup H] (T : H → H) :
    IsParacontracting T = (Continuous T ∧ IsStrictlyQuasiNonexpansive T) := rfl

@[simp, grind =]
theorem isParacontracting_iff {H : Type*} [NormedAddCommGroup H] {T : H → H} :
    IsParacontracting T ↔ Continuous T ∧ IsStrictlyQuasiNonexpansive T := Iff.rfl

/-- A step-size function $\sigma : H \to \mathbb{R}$ and parameter $\lambda \in \mathbb{R}$
define an *extrapolation* if $1 \le \lambda \sigma(x)$ for every $x \in H$. -/
def IsExtrapolation {H : Type*} (σ : H → ℝ) (lam : ℝ) : Prop := ∀ x : H, 1 ≤ lam * σ x

/-- Definitional equality for `IsExtrapolation`. -/
theorem isExtrapolation_def {H : Type*} (σ : H → ℝ) (lam : ℝ) :
    IsExtrapolation σ lam = (∀ x : H, 1 ≤ lam * σ x) := rfl

@[simp, grind =]
theorem isExtrapolation_iff {H : Type*} {σ : H → ℝ} {lam : ℝ} :
    IsExtrapolation σ lam ↔ ∀ x : H, 1 ≤ lam * σ x := Iff.rfl

/-- Generalized relaxation $T_{\sigma, \lambda}(x) = x + \lambda \sigma(x) (T(x) - x)$. -/
def genRelax {H : Type*} [AddCommGroup H] [Module ℝ H]
    (σ : H → ℝ) (lam : ℝ) (T : H → H) (x : H) : H :=
  x + (lam * σ x) • (T x - x)

/-- Definitional equality for `genRelax`. -/
theorem genRelax_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (σ : H → ℝ) (lam : ℝ) (T : H → H) :
    genRelax σ lam T = fun x ↦ x + (lam * σ x) • (T x - x) := rfl

@[simp, grind =]
theorem genRelax_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (σ : H → ℝ) (lam : ℝ) (T : H → H) (x : H) :
    genRelax σ lam T x = x + (lam * σ x) • (T x - x) := rfl

/-- Sequential composition of $T : \iota \to H \to H$ along $s = [i_1, \dots, i_m]$, applying
$T_{i_1}$ first and $T_{i_m}$ last. -/
def stringCompOp {H ι : Type*} (T : ι → H → H) (s : List ι) (x : H) : H :=
  s.foldl (fun y i ↦ T i y) x

/-- Definitional equality for `stringCompOp`. -/
theorem stringCompOp_def {H ι : Type*} (T : ι → H → H) (s : List ι) (x : H) :
    stringCompOp T s x = s.foldl (fun y i ↦ T i y) x := rfl

@[simp, grind =]
theorem stringCompOp_nil {H ι : Type*} (T : ι → H → H) (x : H) :
    stringCompOp T [] x = x := rfl

@[simp, grind =]
theorem stringCompOp_cons {H ι : Type*} (T : ι → H → H) (i : ι) (s : List ι) (x : H) :
    stringCompOp T (i :: s) x = stringCompOp T s (T i x) := rfl

/-- Weighted linear combination $T(x) = \sum_t \omega_t U_t(x)$ of a finite family of operators
$U : \tau \to H \to H$ with scalar weights $\omega : \tau \to \mathbb{R}$. -/
def weightedAvgOp {H τ : Type*} [Fintype τ] [AddCommGroup H] [Module ℝ H]
    (ω : τ → ℝ) (U : τ → H → H) (x : H) : H :=
  ∑ t, ω t • U t x

/-- Definitional equality for `weightedAvgOp`. -/
theorem weightedAvgOp_def {H τ : Type*} [Fintype τ] [AddCommGroup H] [Module ℝ H]
    (ω : τ → ℝ) (U : τ → H → H) :
    weightedAvgOp ω U = fun x ↦ ∑ t, ω t • U t x := rfl

@[simp, grind =]
theorem weightedAvgOp_apply {H τ : Type*} [Fintype τ] [AddCommGroup H] [Module ℝ H]
    (ω : τ → ℝ) (U : τ → H → H) (x : H) :
    weightedAvgOp ω U x = ∑ t, ω t • U t x := rfl

/-- String-averaging operator $T(x) = \sum_t \omega_t U_t(x)$ formed by averaging
$U_t = \mathrm{stringCompOp}(T, \mathrm{strings}(t))$ with weights $\omega_t$. -/
def stringAvgOp {H ι τ : Type*} [Fintype τ] [AddCommGroup H] [Module ℝ H]
    (T : ι → H → H) (strings : τ → List ι) (ω : τ → ℝ) (x : H) : H :=
  weightedAvgOp ω (fun t ↦ stringCompOp T (strings t)) x

/-- Definitional equality identifying `stringAvgOp` as `weightedAvgOp` of `stringCompOp`. -/
theorem stringAvgOp_def {H ι τ : Type*} [Fintype τ] [AddCommGroup H] [Module ℝ H]
    (T : ι → H → H) (strings : τ → List ι) (ω : τ → ℝ) :
    stringAvgOp T strings ω = weightedAvgOp ω (fun t ↦ stringCompOp T (strings t)) := rfl

@[simp, grind =]
theorem stringAvgOp_apply {H ι τ : Type*} [Fintype τ] [AddCommGroup H] [Module ℝ H]
    (T : ι → H → H) (strings : τ → List ι) (ω : τ → ℝ) (x : H) :
    stringAvgOp T strings ω x = ∑ t, ω t • stringCompOp T (strings t) x := rfl

/-- Relaxed block operator $T_B(x) = (1 - \lambda) x + \lambda \sum_{i \in B} \omega_i L_i(x)$. -/
def seqBlockOp {H J : Type*} [AddCommGroup H] [Module ℝ H]
    (B : Finset J) (lam : ℝ) (ω : J → ℝ) (L : J → H → H) (x : H) : H :=
  (1 - lam) • x + lam • ∑ i ∈ B, ω i • L i x

/-- Definitional equality for `seqBlockOp`. -/
theorem seqBlockOp_def {H J : Type*} [AddCommGroup H] [Module ℝ H]
    (B : Finset J) (lam : ℝ) (ω : J → ℝ) (L : J → H → H) :
    seqBlockOp B lam ω L = fun x ↦ (1 - lam) • x + lam • ∑ i ∈ B, ω i • L i x := rfl

@[simp, grind =]
theorem seqBlockOp_apply {H J : Type*} [AddCommGroup H] [Module ℝ H]
    (B : Finset J) (lam : ℝ) (ω : J → ℝ) (L : J → H → H) (x : H) :
    seqBlockOp B lam ω L x = (1 - lam) • x + lam • ∑ i ∈ B, ω i • L i x := rfl

/-- Iterative sequence $x_{k+1} = T_{\sigma, \lambda_k}(x_k)$ generated by generalized relaxation.
-/
def genRelaxIter {H : Type*} [AddCommGroup H] [Module ℝ H]
    (σ : H → ℝ) (lam : ℕ → ℝ) (T : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => genRelax σ (lam k) T (genRelaxIter σ lam T x₀ k)

/-- Stepwise definitional equation for `genRelaxIter`. -/
theorem genRelaxIter_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (σ : H → ℝ) (lam : ℕ → ℝ) (T : H → H) (x₀ : H) :
    ∀ k : ℕ, genRelaxIter σ lam T x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => genRelax σ (lam m) T (genRelaxIter σ lam T x₀ m)
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem genRelaxIter_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (σ : H → ℝ) (lam : ℕ → ℝ) (T : H → H) (x₀ : H) :
    genRelaxIter σ lam T x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem genRelaxIter_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (σ : H → ℝ) (lam : ℕ → ℝ) (T : H → H) (x₀ : H) (k : ℕ) :
    genRelaxIter σ lam T x₀ (k + 1) = genRelax σ (lam k) T (genRelaxIter σ lam T x₀ k) := rfl

/-- Adaptive maximum step-size function $\sigma_{\max} : H \to \mathbb{R}$, equal to $1$ on
$\mathrm{Fix}(\sum_t \omega_t U_t)$ and
$\frac{\sum_t \omega_t \|U_t(x) - x\|^2}{\|\sum_t \omega_t U_t(x) - x\|^2}$ outside it. -/
noncomputable def maxStepSize {H τ : Type*} [Fintype τ] [NormedAddCommGroup H] [Module ℝ H]
    (ω : τ → ℝ) (U : τ → H → H) (x : H) : ℝ := by
  classical exact
    if x ∈ Function.fixedPoints (weightedAvgOp ω U) then 1
    else (∑ t, ω t * ‖U t x - x‖ ^ 2) / ‖weightedAvgOp ω U x - x‖ ^ 2

/-- Definitional equality for `maxStepSize`. -/
theorem maxStepSize_def {H τ : Type*} [Fintype τ] [NormedAddCommGroup H] [Module ℝ H]
    (ω : τ → ℝ) (U : τ → H → H) (x : H) :
    maxStepSize ω U x = by
      classical exact
        if x ∈ Function.fixedPoints (weightedAvgOp ω U) then 1
        else (∑ t, ω t * ‖U t x - x‖ ^ 2) / ‖weightedAvgOp ω U x - x‖ ^ 2 := rfl

end Papers.arxiv_2104_14832
