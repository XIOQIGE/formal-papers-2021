module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Foundational Operators, Positive-Definite Kernels, and Reproducing Kernel Hilbert Spaces

This module formalizes the foundational definitions, linear operators, motivating transfer-function
example, positive-definite (and Mercer) kernels, scalar reproducing kernel Hilbert space (RKHS)
existence and uniqueness (Moore–Aronszajn theorem), and kernel integrability and BIBO stability
predicates from Sections II, III, IV-A, and IV-C of Mohammad Khosravi and Roy S. Smith,
*"Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain"*
(`arXiv:2111.00409v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.setIndicatorENNReal`: the `[0, ∞]`-valued convex indicator function
  `δ_C` of a set `C`.
* `Papers.arxiv_2111_00409.dcGainDT` and `Papers.arxiv_2111_00409.dcGainCT`: the discrete- and
  continuous-time steady-state (DC) gain operators `ℓ₀`.
* `Papers.arxiv_2111_00409.convOpDT`, `Papers.arxiv_2111_00409.convOpCT`, and
  `Papers.arxiv_2111_00409.measuredOutput`: the discrete- and continuous-time causal input
  convolution operators `L_t^u` and the additive noisy output model `y_t = L_t^u(g) + w_t`.
* `Papers.arxiv_2111_00409.exampleTransferFun`: the continuous-time transfer function
  `G(s) = (s + 2) / (s² + s + 2)` from the motivating identification example, with `G(0) = 1` and
  steady-state gain errors `15%` and `22%` for the direct (`0.85`) and indirect (`1.22`) estimates.
* `Papers.arxiv_2111_00409.kernelSection`, `Papers.arxiv_2111_00409.IsMercerKernel`,
  `Papers.arxiv_2111_00409.rkhsSection`, `Papers.arxiv_2111_00409.rkhsScalarKernel`,
  `Papers.arxiv_2111_00409.scalarKernelMatrix`, `Papers.arxiv_2111_00409.ScalarRKHS`,
  `Papers.arxiv_2111_00409.exists_rkhs_of_isMercerKernel`, and
  `Papers.arxiv_2111_00409.rkhsEquivOfScalarKernelEq`: positive-definite kernels
  (`IsMercerKernel` captures symmetry, non-vanishing, and finite-sample PSD; measurability and
  continuity on `ℝ₊` are attached explicitly where needed), scalar RKHS sections and reproducing
  property, and existence and function-preserving isometric uniqueness of the RKHS associated with
  any such kernel via `TauCeti.positiveDefiniteKernelOperator`,
  `RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq`.
* `Papers.arxiv_2111_00409.IsIntegrableKernelDT`,
  `Papers.arxiv_2111_00409.IsIntegrableKernelCT`, `Papers.arxiv_2111_00409.IsStableKernelDT`,
  `Papers.arxiv_2111_00409.IsStableKernelCT`,
  `Papers.arxiv_2111_00409.IsNonzeroIntegralKernelDT`, and
  `Papers.arxiv_2111_00409.IsNonzeroIntegralKernelCT`: integrable kernels, BIBO-stable kernels,
  and non-zero row-sum / row-integral assumptions in discrete and continuous time.

## Source correspondence

* `sec_02_Notation_and_Preliminaries.tex`, lines 14–20 (the `v2` revision fixes `when \Tbb=\Zbb_+`
  to `when \Tbb=\Rbb_+` on line 20): `setIndicatorENNReal`, `convOpDT`, `convOpCT`.
* `sec_03_Problem.tex`,
  `\label{eqn:sys_example}`: `dcGainDT`, `dcGainCT`, `measuredOutput`, `exampleTransferFun`,
  `exampleTransferFun_zero`, `exampleDirectEstimate_error`, `exampleIndirectEstimate_error`.
* `sec_04_MainOptimization.tex`,
  lines 53–65, `\label{ass:kernel_nonzero_integral}`:
  `kernelSection`, `IsMercerKernel`, `rkhsSection`, `rkhsScalarKernel`, `ScalarRKHS`,
  `exists_rkhs_of_isMercerKernel`, `rkhsEquivOfScalarKernelEq`, `IsIntegrableKernelDT`,
  `IsIntegrableKernelCT`, `IsStableKernelDT`, `IsStableKernelCT`, `IsNonzeroIntegralKernelDT`,
  `IsNonzeroIntegralKernelCT`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00409

open scoped InnerProductSpace RealInnerProductSpace BigOperators Matrix
open MeasureTheory

/-! ### Section 1: Convex Set Indicator, Steady-State Gain, Causal Convolution, and Example -/

section OperatorsAndExample

/-- The convex indicator function `δ_C : Y → [0, ∞]` of a subset `C ⊆ Y`, taking the value `0` on
`C` and `⊤` (`+∞`) outside `C`. -/
noncomputable def setIndicatorENNReal {Y : Type*} (C : Set Y) (y : Y) : ENNReal := by
  classical
  exact if y ∈ C then 0 else ⊤

/-- Definitional expansion of `setIndicatorENNReal` under a decidability instance. -/
theorem setIndicatorENNReal_def {Y : Type*} (C : Set Y) (y : Y) [Decidable (y ∈ C)] :
    setIndicatorENNReal C y = if y ∈ C then 0 else ⊤ := by
  unfold setIndicatorENNReal; split_ifs <;> rfl

@[simp, grind =]
theorem setIndicatorENNReal_of_mem {Y : Type*} {C : Set Y} {y : Y} (hy : y ∈ C) :
    setIndicatorENNReal C y = 0 := by
  unfold setIndicatorENNReal; simp [hy]

@[simp, grind =]
theorem setIndicatorENNReal_of_notMem {Y : Type*} {C : Set Y} {y : Y} (hy : y ∉ C) :
    setIndicatorENNReal C y = ⊤ := by
  unfold setIndicatorENNReal; simp [hy]

/-- The convex indicator function `δ_C(y)` vanishes if and only if `y ∈ C`. -/
@[simp, grind =]
theorem setIndicatorENNReal_eq_zero_iff {Y : Type*} {C : Set Y} {y : Y} :
    setIndicatorENNReal C y = 0 ↔ y ∈ C := by
  unfold setIndicatorENNReal; split_ifs with h <;> simp [h]

/-- The convex indicator function `δ_C(y)` equals `⊤` if and only if `y ∉ C`. -/
@[simp, grind =]
theorem setIndicatorENNReal_eq_top_iff {Y : Type*} {C : Set Y} {y : Y} :
    setIndicatorENNReal C y = ⊤ ↔ y ∉ C := by
  unfold setIndicatorENNReal; split_ifs with h <;> simp [h]

/-- The discrete-time steady-state (DC) gain operator `ℓ₀(g) = ∑_{t ∈ ℕ} g_t`. -/
noncomputable def dcGainDT (g : ℕ → ℝ) : ℝ :=
  ∑' t : ℕ, g t

/-- Definitional expansion of `dcGainDT`. -/
theorem dcGainDT_def (g : ℕ → ℝ) :
    dcGainDT g = ∑' t : ℕ, g t := by rfl

@[simp, grind =]
theorem dcGainDT_zero : dcGainDT 0 = 0 := by
  simp [dcGainDT]

/-- Linearity of `dcGainDT` with respect to addition of summable impulse responses. -/
theorem dcGainDT_add {g₁ g₂ : ℕ → ℝ} (h₁ : Summable g₁) (h₂ : Summable g₂) :
    dcGainDT (g₁ + g₂) = dcGainDT g₁ + dcGainDT g₂ :=
  h₁.tsum_add h₂

/-- Linearity of `dcGainDT` with respect to scalar multiplication. -/
theorem dcGainDT_smul (c : ℝ) (g : ℕ → ℝ) :
    dcGainDT (c • g) = c * dcGainDT g := by
  simp [dcGainDT, Pi.smul_apply, smul_eq_mul, tsum_mul_left]

/-- For an absolutely summable discrete-time impulse response `g ∈ ℓ¹(ℕ)`,
`|dcGainDT g| ≤ ∑' t : ℕ, |g t|`. -/
theorem abs_dcGainDT_le {g : ℕ → ℝ} (hg : Summable fun t ↦ |g t|) :
    |dcGainDT g| ≤ ∑' t : ℕ, |g t| := by
  simpa [dcGainDT] using norm_tsum_le_tsum_norm (f := g) (by simpa using hg)

/-- The continuous-time steady-state (DC) gain operator `ℓ₀(g) = ∫_{t ∈ [0, ∞)} g(t) dt`. -/
noncomputable def dcGainCT (g : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), g t

/-- Definitional expansion of `dcGainCT`. -/
theorem dcGainCT_def (g : ℝ → ℝ) :
    dcGainCT g = ∫ t in Set.Ici (0 : ℝ), g t := by rfl

@[simp, grind =]
theorem dcGainCT_zero : dcGainCT 0 = 0 := by
  simp [dcGainCT]

/-- Linearity of `dcGainCT` with respect to addition of integrable impulse responses on `[0, ∞)`. -/
theorem dcGainCT_add {g₁ g₂ : ℝ → ℝ}
    (h₁ : IntegrableOn g₁ (Set.Ici (0 : ℝ))) (h₂ : IntegrableOn g₂ (Set.Ici (0 : ℝ))) :
    dcGainCT (g₁ + g₂) = dcGainCT g₁ + dcGainCT g₂ :=
  integral_add h₁ h₂

/-- Linearity of `dcGainCT` with respect to scalar multiplication. -/
theorem dcGainCT_smul (c : ℝ) (g : ℝ → ℝ) :
    dcGainCT (c • g) = c * dcGainCT g := by
  simpa [dcGainCT, Pi.smul_apply, smul_eq_mul] using
    (integral_const_mul c g (μ := volume.restrict (Set.Ici (0 : ℝ))))

/-- Triangle inequality `|dcGainCT g| ≤ ∫_{t ∈ [0, ∞)} |g(t)| dt`. -/
theorem abs_dcGainCT_le (g : ℝ → ℝ) :
    |dcGainCT g| ≤ ∫ t in Set.Ici (0 : ℝ), |g t| := by
  simpa [dcGainCT] using
    (norm_integral_le_integral_norm (f := g) (μ := volume.restrict (Set.Ici (0 : ℝ))))

/-- The discrete-time causal input convolution operator
`L_t^u(g) = ∑_{s ∈ ℕ} g_s u_{t - s}`. -/
noncomputable def convOpDT (u : ℤ → ℝ) (t : ℤ) (g : ℕ → ℝ) : ℝ :=
  ∑' s : ℕ, g s * u (t - s)

/-- Definitional expansion of `convOpDT`. -/
theorem convOpDT_def (u : ℤ → ℝ) (t : ℤ) (g : ℕ → ℝ) :
    convOpDT u t g = ∑' s : ℕ, g s * u (t - s) := by rfl

@[simp, grind =]
theorem convOpDT_zero (u : ℤ → ℝ) (t : ℤ) :
    convOpDT u t 0 = 0 := by
  simp [convOpDT]

/-- Linearity of `convOpDT` with respect to addition of impulse responses. -/
theorem convOpDT_add (u : ℤ → ℝ) (t : ℤ) {g₁ g₂ : ℕ → ℝ}
    (h₁ : Summable fun s : ℕ ↦ g₁ s * u (t - s))
    (h₂ : Summable fun s : ℕ ↦ g₂ s * u (t - s)) :
    convOpDT u t (g₁ + g₂) = convOpDT u t g₁ + convOpDT u t g₂ := by
  unfold convOpDT
  have hadd : (fun s : ℕ ↦ (g₁ + g₂) s * u (t - s)) =
      (fun s : ℕ ↦ g₁ s * u (t - s) + g₂ s * u (t - s)) := by
    ext s; simp [add_mul]
  rw [hadd]
  exact h₁.tsum_add h₂

/-- Linearity of `convOpDT` with respect to scalar multiplication. -/
theorem convOpDT_smul (u : ℤ → ℝ) (t : ℤ) (c : ℝ) (g : ℕ → ℝ) :
    convOpDT u t (c • g) = c * convOpDT u t g := by
  unfold convOpDT
  have hsmul : (fun s : ℕ ↦ (c • g) s * u (t - s)) =
      (fun s : ℕ ↦ c * (g s * u (t - s))) := by
    ext s; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hsmul, tsum_mul_left]

/-- When the discrete-time system is initially at rest (`u τ = 0` for all `τ < 0`), the causal
convolution `convOpDT u (n : ℤ) g` at time `n : ℕ` reduces to the finite sum over `{0, …, n}`. -/
theorem convOpDT_eq_sum_range {u : ℤ → ℝ} (hu : ∀ τ < 0, u τ = 0) (n : ℕ) (g : ℕ → ℝ) :
    convOpDT u (n : ℤ) g = ∑ s ∈ Finset.range (n + 1), g s * u ((n : ℤ) - s) := by
  rw [convOpDT, tsum_eq_sum (s := Finset.range (n + 1))]
  intro s hs
  have hlt : (n : ℤ) - (s : ℤ) < 0 := by
    rw [Finset.mem_range, not_lt] at hs
    omega
  rw [hu _ hlt, mul_zero]

/-- If the discrete-time input signal `u` is uniformly bounded (`|u τ| ≤ M`) and `g ∈ ℓ¹(ℕ)`, then
the convolution series `s ↦ g s * u (t - s)` is absolutely summable. -/
theorem summable_abs_convOpDT {u : ℤ → ℝ} {M : ℝ} (hu : ∀ τ : ℤ, |u τ| ≤ M)
    (t : ℤ) {g : ℕ → ℝ} (hg : Summable fun s : ℕ ↦ |g s|) :
    Summable fun s : ℕ ↦ |g s * u (t - s)| := by
  refine Summable.of_nonneg_of_le (fun s ↦ abs_nonneg _) (fun s ↦ ?_) (hg.mul_left M)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hu (t - s)) (abs_nonneg (g s))

/-- If the discrete-time input signal `u` is uniformly bounded (`|u τ| ≤ M`) and `g ∈ ℓ¹(ℕ)`, then
the convolution series `s ↦ g s * u (t - s)` is summable. -/
theorem summable_convOpDT {u : ℤ → ℝ} {M : ℝ} (hu : ∀ τ : ℤ, |u τ| ≤ M)
    (t : ℤ) {g : ℕ → ℝ} (hg : Summable fun s : ℕ ↦ |g s|) :
    Summable fun s : ℕ ↦ g s * u (t - s) := by
  refine Summable.of_norm_bounded (hg.mul_left M) fun s ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hu (t - s)) (abs_nonneg (g s))

/-- `ℓ¹`-`ℓ^∞` bound for the discrete-time causal convolution operator: if `|u τ| ≤ M` for all
`τ ∈ ℤ` and `g ∈ ℓ¹(ℕ)`, then `|convOpDT u t g| ≤ M * ∑' s : ℕ, |g s|`. -/
theorem abs_convOpDT_le {u : ℤ → ℝ} {M : ℝ} (hu : ∀ τ : ℤ, |u τ| ≤ M)
    (t : ℤ) {g : ℕ → ℝ} (hg : Summable fun s : ℕ ↦ |g s|) :
    |convOpDT u t g| ≤ M * ∑' s : ℕ, |g s| := by
  have hsum_abs : Summable fun s : ℕ ↦ |g s * u (t - s)| := summable_abs_convOpDT hu t hg
  calc
    |convOpDT u t g| ≤ ∑' s : ℕ, |g s * u (t - s)| := by
      simpa [convOpDT] using
        norm_tsum_le_tsum_norm (f := fun s : ℕ ↦ g s * u (t - s)) (by simpa using hsum_abs)
    _ ≤ ∑' s : ℕ, M * |g s| := by
      refine hsum_abs.tsum_le_tsum (fun s ↦ ?_) (hg.mul_left M)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hu (t - s)) (abs_nonneg (g s))
    _ = M * ∑' s : ℕ, |g s| := tsum_mul_left

/-- The continuous-time causal input convolution operator
`L_t^u(g) = ∫_{s ∈ [0, ∞)} g(s) u(t - s) ds`. -/
noncomputable def convOpCT (u : ℝ → ℝ) (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ici (0 : ℝ), g s * u (t - s)

/-- Definitional expansion of `convOpCT`. -/
theorem convOpCT_def (u : ℝ → ℝ) (t : ℝ) (g : ℝ → ℝ) :
    convOpCT u t g = ∫ s in Set.Ici (0 : ℝ), g s * u (t - s) := by rfl

@[simp, grind =]
theorem convOpCT_zero (u : ℝ → ℝ) (t : ℝ) :
    convOpCT u t 0 = 0 := by
  simp [convOpCT]

/-- Linearity of `convOpCT` with respect to addition of impulse responses. -/
theorem convOpCT_add (u : ℝ → ℝ) (t : ℝ) {g₁ g₂ : ℝ → ℝ}
    (h₁ : IntegrableOn (fun s ↦ g₁ s * u (t - s)) (Set.Ici (0 : ℝ)))
    (h₂ : IntegrableOn (fun s ↦ g₂ s * u (t - s)) (Set.Ici (0 : ℝ))) :
    convOpCT u t (g₁ + g₂) = convOpCT u t g₁ + convOpCT u t g₂ := by
  unfold convOpCT
  have hadd : (fun s : ℝ ↦ (g₁ + g₂) s * u (t - s)) =
      (fun s : ℝ ↦ g₁ s * u (t - s) + g₂ s * u (t - s)) := by
    ext s; simp [add_mul]
  rw [hadd]
  exact integral_add h₁ h₂

/-- Linearity of `convOpCT` with respect to scalar multiplication. -/
theorem convOpCT_smul (u : ℝ → ℝ) (t : ℝ) (c : ℝ) (g : ℝ → ℝ) :
    convOpCT u t (c • g) = c * convOpCT u t g := by
  unfold convOpCT
  have hsmul : (fun s : ℝ ↦ (c • g) s * u (t - s)) =
      (fun s : ℝ ↦ c * (g s * u (t - s))) := by
    ext s; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hsmul, integral_const_mul]

/-- The additive noisy output measurement model `y_t = L_t^u(g) + w_t`. -/
def measuredOutput {G : Type*} (L : G → ℝ) (g : G) (w : ℝ) : ℝ :=
  L g + w

/-- Definitional expansion of `measuredOutput`. -/
theorem measuredOutput_def {G : Type*} (L : G → ℝ) (g : G) (w : ℝ) :
    measuredOutput L g w = L g + w := by rfl

@[simp, grind =]
theorem measuredOutput_zero_noise {G : Type*} (L : G → ℝ) (g : G) :
    measuredOutput L g 0 = L g :=
  add_zero (L g)

/-- The transfer function `G(s) = (s + 2) / (s² + s + 2)` of the continuous-time system in the
motivating identification example. -/
noncomputable def exampleTransferFun (s : ℝ) : ℝ :=
  (s + 2) / (s ^ 2 + s + 2)

/-- Definitional expansion of `exampleTransferFun`. -/
theorem exampleTransferFun_def (s : ℝ) :
    exampleTransferFun s = (s + 2) / (s ^ 2 + s + 2) := by rfl

/-- The denominator `s² + s + 2 = (s + 1/2)² + 7/4` of `exampleTransferFun` is strictly positive
for all `s ∈ ℝ`. -/
theorem exampleTransferFun_denom_pos (s : ℝ) :
    0 < s ^ 2 + s + 2 := by
  have hsq : s ^ 2 + s + 2 = (s + 1 / 2) ^ 2 + 7 / 4 := by ring
  rw [hsq]
  positivity

/-- The steady-state (DC) gain `G(0)` of the motivating example system equals `1`. -/
@[simp, grind =]
theorem exampleTransferFun_zero :
    exampleTransferFun 0 = 1 := by
  unfold exampleTransferFun
  norm_num

/-- The direct continuous-time identification estimate with steady-state value `0.85` has an
absolute steady-state gain error of `15 / 100` (`15%`). -/
theorem exampleDirectEstimate_error :
    |(85 / 100 : ℝ) - exampleTransferFun 0| = 15 / 100 := by
  rw [exampleTransferFun_zero]
  norm_num

/-- The indirect discrete-to-continuous identification estimate with steady-state value `1.22` has
an absolute steady-state gain error of `22 / 100` (`22%`). -/
theorem exampleIndirectEstimate_error :
    |(122 / 100 : ℝ) - exampleTransferFun 0| = 22 / 100 := by
  rw [exampleTransferFun_zero]
  norm_num

end OperatorsAndExample

/-! ### Section 2: Mercer Kernels, Scalar RKHS API, and Moore–Aronszajn Existence & Uniqueness -/

section MercerAndRKHS

/-- The section `k_t = k(t, ·) : X → ℝ` of a kernel `k : X → X → ℝ` at `t ∈ X`. -/
def kernelSection {X : Type*} (k : X → X → ℝ) (t : X) : X → ℝ :=
  fun s ↦ k t s

/-- Definitional expansion of `kernelSection`. -/
theorem kernelSection_def {X : Type*} (k : X → X → ℝ) (t : X) :
    kernelSection k t = fun s ↦ k t s := by rfl

@[simp, grind =]
theorem kernelSection_apply {X : Type*} (k : X → X → ℝ) (t s : X) :
    kernelSection k t s = k t s := by rfl

/-- A kernel `k : X → X → ℝ` is a positive-definite kernel (termed a *Mercer kernel* in `v1` and
when continuous on `ℝ₊` in `v2`) if it is symmetric, non-zero, and positive semidefinite on all
finite point tuples. Measurability or continuity on `ℝ₊` is attached explicitly where used. -/
structure IsMercerKernel {X : Type*} (k : X → X → ℝ) : Prop where
  /-- Symmetry: `k(s, t) = k(t, s)` for all `s, t ∈ X`. -/
  symm : ∀ s t : X, k s t = k t s
  /-- Non-zero condition: `k` does not vanish identically on `X × X`. -/
  ne_zero : ∃ s t : X, k s t ≠ 0
  /-- Finite-sample positive semidefiniteness: `∑_i ∑_j a_i k(t_i, t_j) a_j ≥ 0`. -/
  posSemidef : ∀ (m : ℕ) (t : Fin m → X) (a : Fin m → ℝ),
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, a i * k (t i) (t j) * a j

/-- Characterization of `IsMercerKernel` as a conjunction of symmetry, non-vanishing, and finite
positive semidefiniteness. -/
@[simp, grind =]
theorem isMercerKernel_iff {X : Type*} (k : X → X → ℝ) :
    IsMercerKernel k ↔
      (∀ s t : X, k s t = k t s) ∧
        (∃ s t : X, k s t ≠ 0) ∧
        (∀ (m : ℕ) (t : Fin m → X) (a : Fin m → ℝ),
          0 ≤ ∑ i : Fin m, ∑ j : Fin m, a i * k (t i) (t j) * a j) :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Every Mercer kernel has non-negative diagonal entries `k(t, t) ≥ 0`. -/
theorem IsMercerKernel.diag_nonneg {X : Type*} {k : X → X → ℝ}
    (hk : IsMercerKernel k) (t : X) :
    0 ≤ k t t := by
  simpa using hk.posSemidef 1 (fun _ ↦ t) (fun _ ↦ 1)

/-- Any non-zero infinite matrix `k : Matrix X X ℝ` satisfying Mathlib's `Matrix.PosSemidef k` is a
Mercer kernel in the sense of `IsMercerKernel`. -/
theorem isMercerKernel_of_posSemidef {X : Type*} {k : Matrix X X ℝ}
    (hk : k.PosSemidef) (hne : ∃ s t : X, k s t ≠ 0) :
    IsMercerKernel k where
  symm s t := by
    simpa using (congrFun (congrFun hk.isHermitian.eq s) t).symm
  ne_zero := hne
  posSemidef m t a := by
    have hsub := (hk.submatrix t).dotProduct_mulVec_nonneg a
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hsub

section ScalarRKHSAPI

variable (H : Type*) {X : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- The scalar kernel section element `k_t ∈ H` at `t ∈ X` in a scalar reproducing kernel Hilbert
space `H` over `X`, defined via Mathlib's `RKHS.kerFun H t 1`. -/
noncomputable def rkhsSection (t : X) : H :=
  RKHS.kerFun H t (1 : ℝ)

/-- Definitional expansion of `rkhsSection`. -/
theorem rkhsSection_def (t : X) :
    rkhsSection H t = RKHS.kerFun H t (1 : ℝ) := by rfl

/-- The scalar reproducing kernel `k(s, t) : ℝ` of a scalar reproducing kernel Hilbert space `H`
over `X`, defined via Mathlib's `RKHS.kernel H s t 1`. -/
noncomputable def rkhsScalarKernel (s t : X) : ℝ :=
  RKHS.kernel H s t (1 : ℝ)

/-- Definitional expansion of `rkhsScalarKernel`. -/
theorem rkhsScalarKernel_def (s t : X) :
    rkhsScalarKernel H s t = RKHS.kernel H s t (1 : ℝ) := by rfl

variable {H}

/-- The reproducing property `⟪g, k_t⟫_H = g(t)` on the right for a scalar RKHS `H`. -/
@[simp, grind =]
theorem inner_rkhsSection (g : H) (t : X) :
    ⟪g, rkhsSection H t⟫_ℝ = g t := by
  simp [rkhsSection]

/-- The reproducing property `⟪k_t, g⟫_H = g(t)` on the left for a scalar RKHS `H`. -/
@[simp, grind =]
theorem rkhsSection_inner (t : X) (g : H) :
    ⟪rkhsSection H t, g⟫_ℝ = g t := by
  rw [real_inner_comm, inner_rkhsSection]

/-- Evaluating the section vector `rkhsSection H t` at `s ∈ X` yields `rkhsScalarKernel H s t`. -/
@[simp, grind =]
theorem rkhsSection_apply (t s : X) :
    (rkhsSection H t : X → ℝ) s = rkhsScalarKernel H s t := by
  simp [rkhsSection, rkhsScalarKernel]

/-- The inner product of two kernel sections satisfies
`⟪rkhsSection H s, rkhsSection H t⟫_H = rkhsScalarKernel H t s`. -/
theorem inner_rkhsSection_rkhsSection (s t : X) :
    ⟪rkhsSection H s, rkhsSection H t⟫_ℝ = rkhsScalarKernel H t s := by
  rw [inner_rkhsSection, rkhsSection_apply]

/-- The scalar reproducing kernel of a real RKHS is symmetric:
`rkhsScalarKernel H s t = rkhsScalarKernel H t s`. -/
theorem rkhsScalarKernel_symm (s t : X) :
    rkhsScalarKernel H s t = rkhsScalarKernel H t s := by
  rw [← inner_rkhsSection_rkhsSection (s := t) (t := s), real_inner_comm,
    inner_rkhsSection_rkhsSection]

/-- Squared norm of the difference of two kernel sections in a scalar RKHS:
`‖k_s - k_t‖_H² = k(s, s) - 2 k(s, t) + k(t, t)`. -/
theorem norm_rkhsSection_sub_sq (s t : X) :
    ‖rkhsSection H s - rkhsSection H t‖ ^ 2 =
      rkhsScalarKernel H s s - 2 * rkhsScalarKernel H s t + rkhsScalarKernel H t t := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_rkhsSection_rkhsSection, inner_rkhsSection_rkhsSection, inner_rkhsSection_rkhsSection,
    rkhsScalarKernel_symm t s]

/-- Squared norm of a single kernel section in a scalar RKHS: `‖k_t‖_H² = k(t, t)`. -/
theorem norm_rkhsSection_sq (t : X) :
    ‖rkhsSection H t‖ ^ 2 = rkhsScalarKernel H t t := by
  rw [← real_inner_self_eq_norm_sq, inner_rkhsSection_rkhsSection]

/-- Pointwise evaluation bound `|g(t)| ≤ ‖g‖_H * √(k(t, t))` in a scalar RKHS. -/
theorem abs_apply_le_norm_mul_sqrt (g : H) (t : X) :
    |g t| ≤ ‖g‖ * Real.sqrt (rkhsScalarKernel H t t) := by
  have hcs := abs_real_inner_le_norm g (rkhsSection H t)
  rw [inner_rkhsSection] at hcs
  have hsec : ‖rkhsSection H t‖ = Real.sqrt (rkhsScalarKernel H t t) := by
    rw [← norm_rkhsSection_sq, Real.sqrt_sq (norm_nonneg _)]
  rwa [hsec] at hcs

/-- For any finite linear combination `∑ i, a_i • k_{t_i}` of kernel sections in `H`, the squared
Hilbert-space norm equals the quadratic form `∑_i ∑_j a_i k(t_i, t_j) a_j`. -/
theorem norm_sum_smul_rkhsSection_sq (m : ℕ) (t : Fin m → X) (a : Fin m → ℝ) :
    ‖∑ i : Fin m, a i • rkhsSection H (t i)‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, a i * rkhsScalarKernel H (t i) (t j) * a j := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_rkhsSection_rkhsSection,
    rkhsScalarKernel_symm (t j) (t i)]
  ring

/-- The scalar reproducing kernel `rkhsScalarKernel H` of any real RKHS is positive semidefinite on
all finite point tuples. -/
theorem posSemidef_rkhsScalarKernel (m : ℕ) (t : Fin m → X) (a : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, a i * rkhsScalarKernel H (t i) (t j) * a j := by
  rw [← norm_sum_smul_rkhsSection_sq]
  exact sq_nonneg _

/-- If the scalar reproducing kernel of a real RKHS `H` is not identically zero, then it satisfies
`IsMercerKernel`. -/
theorem isMercerKernel_rkhsScalarKernel
    (hne : ∃ s t : X, rkhsScalarKernel H s t ≠ 0) :
    IsMercerKernel (rkhsScalarKernel H) where
  symm := rkhsScalarKernel_symm
  ne_zero := hne
  posSemidef := posSemidef_rkhsScalarKernel

end ScalarRKHSAPI

/-- Operator-valued `(ℝ →L[ℝ] ℝ)` matrix lift of a scalar kernel `k : X → X → ℝ`, defined via
`TauCeti.positiveDefiniteKernelOperator k`. -/
noncomputable abbrev scalarKernelMatrix {X : Type*} (k : X → X → ℝ) :
    Matrix X X (ℝ →L[ℝ] ℝ) :=
  TauCeti.positiveDefiniteKernelOperator k

/-- Every Mercer kernel `k : X → X → ℝ` is positive semidefinite as a kernel matrix
`Matrix.PosSemidef k`. -/
theorem IsMercerKernel.posSemidef_matrix {X : Type*} {k : X → X → ℝ}
    (hk : IsMercerKernel k) :
    Matrix.PosSemidef k := by
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun a b ↦ by simpa using hk.symm a b, fun {ι} _ v x ↦ ?_⟩
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hsum :
      (∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
          x (e i) * k (v (e i)) (v (e j)) * x (e j)) =
        ∑ i : ι, ∑ j : ι, star (x i) * k (v i) (v j) * x j := by
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    simp
  rw [← hsum]
  exact hk.posSemidef (Fintype.card ι) (fun i ↦ v (e i)) (fun i ↦ x (e i))

/-- Every Mercer kernel `k : X → X → ℝ` induces a positive-semidefinite operator matrix
`TauCeti.positiveDefiniteKernelOperator k`. -/
theorem posSemidef_scalarKernelMatrix {X : Type*} {k : X → X → ℝ}
    (hk : IsMercerKernel k) :
    (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
  TauCeti.posSemidef_positiveDefiniteKernelOperator hk.posSemidef_matrix

/-- Typeclass bridge providing `Fact (scalarKernelMatrix k).PosSemidef` from
`Fact (IsMercerKernel k)`. -/
instance instFactPosSemidefScalarKernelMatrix {X : Type*} (k : X → X → ℝ)
    [hk : Fact (IsMercerKernel k)] :
    Fact (scalarKernelMatrix k).PosSemidef :=
  ⟨posSemidef_scalarKernelMatrix hk.out⟩

/-- The canonical reproducing kernel Hilbert space `ℋ_k` associated with a scalar kernel
`k : X → X → ℝ` whose operator lift `TauCeti.positiveDefiniteKernelOperator k` is positive
semidefinite, defined via Mathlib's `RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator k)`. -/
abbrev ScalarRKHS {X : Type*} (k : X → X → ℝ) [Fact (scalarKernelMatrix k).PosSemidef] :=
  RKHS.OfKernel (scalarKernelMatrix k)

/-- The scalar reproducing kernel of `ScalarRKHS k` equals `k` pointwise everywhere on `X × X`. -/
@[simp]
theorem rkhsScalarKernel_scalarRKHS {X : Type*} (k : X → X → ℝ)
    [Fact (scalarKernelMatrix k).PosSemidef] (s t : X) :
    rkhsScalarKernel (ScalarRKHS k) s t = k s t := by
  simp [rkhsScalarKernel, ScalarRKHS]

/-- Every section vector `rkhsSection (ScalarRKHS k) t ∈ ScalarRKHS k` of a symmetric
positive-semidefinite kernel `k` coerces as a function on `X` to `kernelSection k t`. -/
theorem coe_rkhsSection_scalarRKHS {X : Type*} (k : X → X → ℝ)
    [Fact (scalarKernelMatrix k).PosSemidef] (hsym : ∀ s t : X, k s t = k t s) (t : X) :
    ((rkhsSection (ScalarRKHS k) t : ScalarRKHS k) : X → ℝ) = kernelSection k t := by
  ext s
  rw [rkhsSection_apply, rkhsScalarKernel_scalarRKHS, kernelSection_apply, hsym s t]

private lemma rkhsKernel_eq_of_rkhsScalarKernel_eq {X : Type*} {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [RKHS ℝ H' X ℝ]
    (h : rkhsScalarKernel H = rkhsScalarKernel H') :
    RKHS.kernel H = RKHS.kernel H' := by
  ext s t
  exact congrFun (congrFun h s) t

/-- Uniqueness of the scalar RKHS with a given kernel: any two complete real scalar RKHSs `H` and
`H'` over `X` having the same scalar reproducing kernel (`rkhsScalarKernel H = rkhsScalarKernel H'`)
are canonically linearly isometrically isomorphic via a map preserving underlying functions on
`X → ℝ`. -/
noncomputable def rkhsEquivOfScalarKernelEq {X : Type*} {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [RKHS ℝ H' X ℝ]
    (h : rkhsScalarKernel H = rkhsScalarKernel H') :
    H ≃ₗᵢ[ℝ] H' :=
  RKHS.equiv (rkhsKernel_eq_of_rkhsScalarKernel_eq h)

/-- The canonical isometric isomorphism `rkhsEquivOfScalarKernelEq` preserves pointwise function
evaluation everywhere on `X`. -/
@[simp, grind =]
theorem coe_rkhsEquivOfScalarKernelEq {X : Type*} {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [RKHS ℝ H' X ℝ]
    (h : rkhsScalarKernel H = rkhsScalarKernel H') (g : H) :
    ((rkhsEquivOfScalarKernelEq h g : H') : X → ℝ) = (g : X → ℝ) :=
  RKHS.coe_equiv (rkhsKernel_eq_of_rkhsScalarKernel_eq h) g

universe u in
/-- Moore–Aronszajn existence and uniqueness theorem for Mercer kernels: given any Mercer kernel
`k : X → X → ℝ`, there exists a complete real scalar RKHS `H` over `X` whose reproducing kernel
equals `k`, such that for every `t ∈ X`:
(i) `rkhsSection H t ∈ H` represents the section `kernelSection k t`, and
(ii) `⟪g, rkhsSection H t⟫_ℝ = g t` for all `g ∈ H`;
moreover, any other complete real scalar RKHS `H'` over `X` with `rkhsScalarKernel H' = k` is
linearly isometrically isomorphic to `H` via a function-preserving isomorphism. -/
theorem exists_rkhs_of_isMercerKernel {X : Type u} {k : X → X → ℝ}
    (hk : IsMercerKernel k) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ),
      rkhsScalarKernel H = k ∧
        (∀ t : X, ((rkhsSection H t : H) : X → ℝ) = kernelSection k t) ∧
        (∀ (t : X) (g : H), ⟪g, rkhsSection H t⟫_ℝ = g t) ∧
        (∀ (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
          [CompleteSpace H'] [RKHS ℝ H' X ℝ],
          rkhsScalarKernel H' = k →
            ∃ e : H ≃ₗᵢ[ℝ] H', ∀ g : H, ((e g : H') : X → ℝ) = (g : X → ℝ)) := by
  obtain ⟨H, _, _, _, _, hker⟩ :=
    ((TauCeti.posSemidef_feature_rkhs_tfae (𝕜 := ℝ) k).out 1 4).mp hk.posSemidef_matrix
  have hker_eq : rkhsScalarKernel H = k := by
    ext s t
    exact hker s t
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hker_eq, ?_, ?_, ?_⟩
  · intro t
    ext s
    rw [rkhsSection_apply, hker_eq, kernelSection_apply, hk.symm s t]
  · intro t g
    exact inner_rkhsSection g t
  · intro H' _ _ _ _ hH'
    have heq : RKHS.kernel H = RKHS.kernel H' := by
      ext s t
      simpa [rkhsScalarKernel] using congrFun (congrFun (hker_eq.trans hH'.symm) s) t
    obtain ⟨e, he⟩ :=
      (RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (𝕜 := ℝ)
        (H₁ := H) (H₂ := H')).mpr heq
    exact ⟨e, fun g ↦ funext fun x ↦ he g x⟩

end MercerAndRKHS

/-! ### Section 3: Integrable Kernels, BIBO-Stable Kernels, and Standing Kernel Assumptions -/

section IntegrableAndStablePredicates

/-- A discrete-time kernel `k : ℕ → ℕ → ℝ` is integrable if `∑_{(s, t) ∈ ℕ × ℕ} |k(s, t)| < ∞`. -/
def IsIntegrableKernelDT (k : ℕ → ℕ → ℝ) : Prop :=
  Summable (Function.uncurry fun s t : ℕ ↦ |k s t|)

/-- Definitional expansion of `IsIntegrableKernelDT`. -/
@[simp, grind =]
theorem isIntegrableKernelDT_iff (k : ℕ → ℕ → ℝ) :
    IsIntegrableKernelDT k ↔ Summable (Function.uncurry fun s t : ℕ ↦ |k s t|) := by rfl

/-- For an integrable discrete-time kernel `k`, every row `s ↦ |k(t, s)|` is summable. -/
theorem IsIntegrableKernelDT.summable_abs_row {k : ℕ → ℕ → ℝ}
    (hk : IsIntegrableKernelDT k) (t : ℕ) :
    Summable fun s : ℕ ↦ |k t s| :=
  hk.prod_factor t

/-- For an integrable discrete-time kernel `k`, every row `s ↦ k(t, s)` is summable. -/
theorem IsIntegrableKernelDT.summable_row {k : ℕ → ℕ → ℝ}
    (hk : IsIntegrableKernelDT k) (t : ℕ) :
    Summable fun s : ℕ ↦ k t s :=
  Summable.of_norm (by simpa using hk.summable_abs_row t)

/-- For an integrable discrete-time kernel `k`, the sequence of row `ℓ¹`-norms
`t ↦ ∑' s : ℕ, |k(t, s)|` is summable. -/
theorem IsIntegrableKernelDT.summable_tsum_abs_row {k : ℕ → ℕ → ℝ}
    (hk : IsIntegrableKernelDT k) :
    Summable fun t : ℕ ↦ ∑' s : ℕ, |k t s| :=
  hk.prod

/-- A discrete-time kernel `k : ℕ → ℕ → ℝ` satisfies the BIBO stability kernel condition if every
row is absolutely summable and for every bounded sequence `u ∈ ℓ^∞(ℕ)` (`|u s| ≤ M`), the sequence
`t ↦ |∑_{s ∈ ℕ} u_s k(t, s)|` is summable over `ℕ`. -/
def IsStableKernelDT (k : ℕ → ℕ → ℝ) : Prop :=
  (∀ t : ℕ, Summable fun s : ℕ ↦ |k t s|) ∧
    ∀ (u : ℕ → ℝ) (M : ℝ), (∀ s : ℕ, |u s| ≤ M) →
      Summable fun t : ℕ ↦ |∑' s : ℕ, u s * k t s|

/-- Definitional expansion of `IsStableKernelDT`. -/
@[simp, grind =]
theorem isStableKernelDT_iff (k : ℕ → ℕ → ℝ) :
    IsStableKernelDT k ↔
      (∀ t : ℕ, Summable fun s : ℕ ↦ |k t s|) ∧
        ∀ (u : ℕ → ℝ) (M : ℝ), (∀ s : ℕ, |u s| ≤ M) →
          Summable fun t : ℕ ↦ |∑' s : ℕ, u s * k t s| := by rfl

/-- Discrete-time standing kernel assumption: `k : ℕ → ℕ → ℝ` is an integrable Mercer kernel for
which there exists `τ ∈ ℕ` with `∑_{s ∈ ℕ} k(τ, s) ≠ 0`. -/
def IsNonzeroIntegralKernelDT (k : ℕ → ℕ → ℝ) : Prop :=
  IsMercerKernel k ∧ IsIntegrableKernelDT k ∧ ∃ τ : ℕ, (∑' s : ℕ, k τ s) ≠ 0

/-- Definitional expansion of `IsNonzeroIntegralKernelDT`. -/
@[simp, grind =]
theorem isNonzeroIntegralKernelDT_iff (k : ℕ → ℕ → ℝ) :
    IsNonzeroIntegralKernelDT k ↔
      IsMercerKernel k ∧ IsIntegrableKernelDT k ∧ ∃ τ : ℕ, (∑' s : ℕ, k τ s) ≠ 0 := by rfl

/-- A continuous-time kernel `k : ℝ → ℝ → ℝ` is integrable on `[0, ∞) × [0, ∞)` if
`(s, t) ↦ k(s, t)` is Bochner integrable (equivalently `|k(s, t)|` is integrable with finite
Lebesgue integral) on `Set.Ici 0 ×ˢ Set.Ici 0`. -/
def IsIntegrableKernelCT (k : ℝ → ℝ → ℝ) : Prop :=
  IntegrableOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) volume

/-- Definitional expansion of `IsIntegrableKernelCT`. -/
@[simp, grind =]
theorem isIntegrableKernelCT_iff (k : ℝ → ℝ → ℝ) :
    IsIntegrableKernelCT k ↔
      IntegrableOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) volume := by rfl

/-- If `k : ℝ → ℝ → ℝ` satisfies `IsIntegrableKernelCT k`, then `(s, t) ↦ |k(s, t)|` is integrable
on `[0, ∞) × [0, ∞)`. -/
theorem IsIntegrableKernelCT.abs {k : ℝ → ℝ → ℝ} (hk : IsIntegrableKernelCT k) :
    IntegrableOn (Function.uncurry fun s t : ℝ ↦ |k s t|)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) volume :=
  hk.norm

/-- A continuous-time kernel `k : ℝ → ℝ → ℝ` satisfies the BIBO stability kernel condition on
`[0, ∞)` if every section `s ↦ k(t, s)` (`t ≥ 0`) is integrable on `[0, ∞)` and for every
measurable uniformly bounded signal `u` on `[0, ∞)`, `t ↦ ∫_{s ∈ [0, ∞)} u(s) k(t, s) ds` is
integrable on `[0, ∞)`. -/
def IsStableKernelCT (k : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun s ↦ k t s) (Set.Ici (0 : ℝ))) ∧
    ∀ (u : ℝ → ℝ) (M : ℝ),
      AEStronglyMeasurable u (volume.restrict (Set.Ici (0 : ℝ))) →
      (∀ s ∈ Set.Ici (0 : ℝ), |u s| ≤ M) →
      IntegrableOn (fun t ↦ ∫ s in Set.Ici (0 : ℝ), u s * k t s) (Set.Ici (0 : ℝ))

/-- Definitional expansion of `IsStableKernelCT`. -/
@[simp, grind =]
theorem isStableKernelCT_iff (k : ℝ → ℝ → ℝ) :
    IsStableKernelCT k ↔
      (∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun s ↦ k t s) (Set.Ici (0 : ℝ))) ∧
        ∀ (u : ℝ → ℝ) (M : ℝ),
          AEStronglyMeasurable u (volume.restrict (Set.Ici (0 : ℝ))) →
          (∀ s ∈ Set.Ici (0 : ℝ), |u s| ≤ M) →
          IntegrableOn (fun t ↦ ∫ s in Set.Ici (0 : ℝ), u s * k t s) (Set.Ici (0 : ℝ)) := by rfl

/-- Continuous-time standing kernel assumption: `k : ℝ → ℝ → ℝ` is a Mercer kernel that is
continuous on `[0, ∞) × [0, ∞)` and integrable on `[0, ∞) × [0, ∞)`, for which there exists
`τ ∈ [0, ∞)` with `∫_{s ∈ [0, ∞)} k(τ, s) ds ≠ 0`. -/
def IsNonzeroIntegralKernelCT (k : ℝ → ℝ → ℝ) : Prop :=
  IsMercerKernel k ∧
    ContinuousOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
    IsIntegrableKernelCT k ∧
    ∃ τ ∈ Set.Ici (0 : ℝ), (∫ s in Set.Ici (0 : ℝ), k τ s) ≠ 0

/-- Definitional expansion of `IsNonzeroIntegralKernelCT`. -/
@[simp, grind =]
theorem isNonzeroIntegralKernelCT_iff (k : ℝ → ℝ → ℝ) :
    IsNonzeroIntegralKernelCT k ↔
      IsMercerKernel k ∧
        ContinuousOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
        IsIntegrableKernelCT k ∧
        ∃ τ ∈ Set.Ici (0 : ℝ), (∫ s in Set.Ici (0 : ℝ), k τ s) ≠ 0 := by rfl

end IntegrableAndStablePredicates

end Papers.arxiv_2111_00409

