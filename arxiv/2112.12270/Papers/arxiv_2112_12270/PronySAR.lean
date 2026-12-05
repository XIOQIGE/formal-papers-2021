module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka,
   "High-resolution, quantitative signal subspace imaging for synthetic aperture radar",
   arXiv:2112.12270, https://arxiv.org/abs/2112.12270. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.Prony.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Prony Rearrangement and Quantitative Signal Subspace SAR Imaging

Formalization of the Prony-based data rearrangement, Born outer-product factorization, and
regularized signal subspace imaging functionals for synthetic aperture radar (SAR), together with
the exact single-target subspace decomposition and complex reflectivity recovery theorem, following
Kim and Tsogka (`arXiv:2112.12270`).

## Main declarations

All declarations live in `Papers.arxiv_2112_12270`:

* Frequency grids and Prony data matrices: `uniformFreq`, `centeredFreq`, `sarDataMatrix`,
  `pronyBlock`, `pronyBlockOfMatrix`, `pronyMatrix`.
* Born forward model and outer-product factorization: `sphericalGreen`, `bornSingleTargetData`,
  `bornMultiTargetData`, `targetPhase`, `targetSingularValue`, `uVec`, `vVec`,
  `pronyBlock_bornSingleTarget`, `pronyBlock_bornMultiTarget`.
* SVD structure and regularized imaging functionals: `regSingularDiagInv`, `svdLeftUnitary`,
  `svdRightUnitary`, `svdSingularValues`, `rankOne_svd_singularValues`, `rankOne_svd_regInv_left`,
  `rankOne_svd_regInv_right_mulVec`, `illuminationA`, `illuminationB`, `imagingFunctionalF`,
  `imagingFunctionalR`, `imagingFunctionalFOfData`, `imagingFunctionalROfData`.
* Subspace decomposition and quantitative reflectivity recovery: `phiFactor`,
  `imagingFunctionalF_eq_sum_phi_of_svd`, `imagingFunctionalFOfData_eq_sum_phi`,
  `imagingFunctionalFOfData_at_target`, `inv_imagingFunctionalFOfData_at_target`,
  `inv_imagingFunctionalR_target_of_svd`, `inv_imagingFunctionalROfData_target`.

## Source correspondence

Corresponds to `KimTsogka2021-arxiv.tex`:
* `\label{sec:sar}`: `uniformFreq`, `sarDataMatrix`.
* `\label{sec:prony}`: `pronyBlock`, `pronyBlockOfMatrix_sarDataMatrix`,
  `sphericalGreen`, `bornSingleTargetData`, `bornMultiTargetData`, `uVec`, `vVec`,
  `sum_norm_sq_uVec`, `sum_norm_sq_vVec`, `pronyBlock_bornSingleTarget`,
  `pronyBlock_bornMultiTarget`.
* `\label{sec:method}`: `pronyMatrix`,
  `regSingularDiagInv`, `illuminationA`, `illuminationB`, `imagingFunctionalF`,
  `imagingFunctionalR`, `imagingFunctionalFOfData`, `imagingFunctionalROfData`.
* `\label{sec:resolution}`: `phiFactor`, `imagingFunctionalF_eq_sum_phi_of_svd`,
  `imagingFunctionalFOfData_eq_sum_phi`, `imagingFunctionalFOfData_at_target`,
  `inv_imagingFunctionalR_target_of_svd`, `inv_imagingFunctionalROfData_target`.

## Formalization Notes

* In `\label{eq:sigma-plus}` (`KimTsogka2021-arxiv.tex`, `arXiv:2112.12270`), the regularized
  pseudoinverse for `P` targets is written as
  `\frac{1}{\sigma_1} \mathrm{diag}(1, \sigma_2 / \sigma_1, \dots, \sigma_P / \sigma_1,`
  `1/\epsilon, \dots, 1/\epsilon)`.
  Multiplying `\sigma_k / \sigma_1` by `1 / \sigma_1` yields `\sigma_k / \sigma_1^2`, whereas
  inverting the first `P` singular values (matching `\sigma_n \mapsto \epsilon \sigma_1` on the
  noise subspace in `\label{sec:results}`) requires `\sigma_1 / \sigma_k`, so the `k`-th diagonal
  entry of `\Sigma_n^+` is `1 / \sigma_k` for `k ≤ P` and `1 / (\epsilon \sigma_1)` for `k > P`.
  `regSingularDiagInv` formalizes the exact pseudoinverse `1 / \sigma_k` for `k < P`
  (zero-indexed), agreeing identically with
  `(1 / \sigma_1) \mathrm{diag}(1, 1/\epsilon, \dots, 1/\epsilon)` for `P = 1`.
  See `sigma_plus_typo_counterexample` for a two-target witness.
-/

@[expose] public section

open scoped Matrix ComplexConjugate
open PaperLib

namespace Papers.arxiv_2112_12270

/-! ### 1. Frequency sampling, SAR data matrix, and Prony rearrangement -/

section FrequencyAndProny

/-- Uniform frequency grid `ω m = ω₁ + m * Δω` (0-indexed, `m = 0, ..., 2 * M - 2`). -/
def uniformFreq (ω₁ Δω : ℝ) (m : ℕ) : ℝ := ω₁ + (m : ℝ) * Δω

/-- Definitional unfolding of `uniformFreq`. -/
theorem uniformFreq_def (ω₁ Δω : ℝ) (m : ℕ) : uniformFreq ω₁ Δω m = ω₁ + (m : ℝ) * Δω := rfl

/-- Evaluation of `uniformFreq`. -/
@[simp, grind =] theorem uniformFreq_apply (ω₁ Δω : ℝ) (m : ℕ) :
    uniformFreq ω₁ Δω m = ω₁ + (m : ℝ) * Δω := rfl

/-- At index `0`, `uniformFreq ω₁ Δω 0` equals `ω₁`. -/
theorem uniformFreq_zero (ω₁ Δω : ℝ) : uniformFreq ω₁ Δω 0 = ω₁ := by simp [uniformFreq]

/-- Additive shift property `uniformFreq ω₁ Δω (j + k) = uniformFreq ω₁ Δω j + k * Δω`. -/
theorem uniformFreq_add (ω₁ Δω : ℝ) (j k : ℕ) :
    uniformFreq ω₁ Δω (j + k) = uniformFreq ω₁ Δω j + (k : ℝ) * Δω := by
  simp only [uniformFreq, Nat.cast_add]; ring

/-- Centered bandwidth frequency grid `ω m = ω₀ * (1 + β * (m / (M - 1) - 1 / 2))`. -/
noncomputable def centeredFreq (ω₀ β : ℝ) (M m : ℕ) : ℝ :=
  ω₀ * (1 + β * ((m : ℝ) / ((M : ℝ) - 1) - 1 / 2))

/-- Definitional unfolding of `centeredFreq`. -/
theorem centeredFreq_def (ω₀ β : ℝ) (M m : ℕ) :
    centeredFreq ω₀ β M m = ω₀ * (1 + β * ((m : ℝ) / ((M : ℝ) - 1) - 1 / 2)) := rfl

/-- Evaluation of `centeredFreq`. -/
@[simp, grind =] theorem centeredFreq_apply (ω₀ β : ℝ) (M m : ℕ) :
    centeredFreq ω₀ β M m = ω₀ * (1 + β * ((m : ℝ) / ((M : ℝ) - 1) - 1 / 2)) := rfl

/-- `centeredFreq` equals `uniformFreq` with start `ω₀ * (1 - β / 2)` and step
`ω₀ * β / (M - 1)`. -/
theorem centeredFreq_eq_uniformFreq (ω₀ β : ℝ) (M m : ℕ) :
    centeredFreq ω₀ β M m =
      uniformFreq (ω₀ * (1 - β / 2)) (ω₀ * β / ((M : ℝ) - 1)) m := by
  simp only [centeredFreq, uniformFreq]; ring

/-- The `(2 * M - 1) × N` SAR frequency-domain measurement matrix whose `n`-th column stores
`d n 0, ..., d n (2 * M - 2)`. -/
def sarDataMatrix (M N : ℕ) (d : Fin N → ℕ → ℂ) : Matrix (Fin (2 * M - 1)) (Fin N) ℂ :=
  Matrix.of fun m n ↦ d n m.val

/-- Definitional unfolding of `sarDataMatrix`. -/
theorem sarDataMatrix_def (M N : ℕ) (d : Fin N → ℕ → ℂ) :
    sarDataMatrix M N d = Matrix.of fun m n ↦ d n m.val := rfl

/-- Entry formula for `sarDataMatrix`. -/
@[simp, grind =] theorem sarDataMatrix_apply (M N : ℕ) (d : Fin N → ℕ → ℂ)
    (m : Fin (2 * M - 1)) (n : Fin N) : sarDataMatrix M N d m n = d n m.val := rfl

/-- The `M × M` Hankel-type Prony rearrangement `Dₙ` of `d : ℕ → ℂ`. -/
def pronyBlock (M : ℕ) (d : ℕ → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  NumericalAnalysis.hankelMatrix M d

/-- Definitional unfolding of `pronyBlock`. -/
theorem pronyBlock_def (M : ℕ) (d : ℕ → ℂ) :
    pronyBlock M d = NumericalAnalysis.hankelMatrix M d := rfl

/-- Entry formula for `pronyBlock`: `(r, s)`-entry equals `d (r.val + s.val)`. -/
@[simp, grind =] theorem pronyBlock_apply (M : ℕ) (d : ℕ → ℂ) (r s : Fin M) :
    pronyBlock M d r s = d (r.val + s.val) := by
  rw [pronyBlock_def, NumericalAnalysis.hankelMatrix_def]; rfl

/-- Every Prony block `pronyBlock M d` is complex symmetric (`Dₙᵀ = Dₙ`). -/
theorem isSymm_pronyBlock (M : ℕ) (d : ℕ → ℂ) : (pronyBlock M d).IsSymm :=
  NumericalAnalysis.isSymm_hankelMatrix M d

/-- Additivity of `pronyBlock` in the data sequence. -/
theorem pronyBlock_add (M : ℕ) (d₁ d₂ : ℕ → ℂ) :
    pronyBlock M (d₁ + d₂) = pronyBlock M d₁ + pronyBlock M d₂ := by ext r s; simp

/-- Scalar homogeneity of `pronyBlock` in the data sequence. -/
theorem pronyBlock_smul (M : ℕ) (c : ℂ) (d : ℕ → ℂ) :
    pronyBlock M (c • d) = c • pronyBlock M d := by ext r s; simp

/-- Linearity of `pronyBlock` over finite sums of data sequences. -/
theorem pronyBlock_sum {ι : Type*} (s : Finset ι) (M : ℕ) (f : ι → ℕ → ℂ) :
    pronyBlock M (fun m ↦ ∑ i ∈ s, f i m) = ∑ i ∈ s, pronyBlock M (f i) := by
  ext r t; simp [Matrix.sum_apply]

/-- When `0 < M`, `pronyBlock M d` depends only on the `2 * M - 1` samples `m < 2 * M - 1`. -/
theorem pronyBlock_congr_lt {M : ℕ} (hM : 0 < M) {d₁ d₂ : ℕ → ℂ}
    (hd : ∀ m, m < 2 * M - 1 → d₁ m = d₂ m) : pronyBlock M d₁ = pronyBlock M d₂ := by
  ext r s; simp only [pronyBlock_apply]; apply hd; have := r.isLt; have := s.isLt; omega

/-- Extracts the `n`-th `M × M` Prony block from a `(2 * M - 1) × N` SAR data matrix `Dmat`. -/
def pronyBlockOfMatrix (M N : ℕ) (Dmat : Matrix (Fin (2 * M - 1)) (Fin N) ℂ) (n : Fin N) :
    Matrix (Fin M) (Fin M) ℂ :=
  pronyBlock M (fun m ↦ if hm : m < 2 * M - 1 then Dmat ⟨m, hm⟩ n else 0)

/-- Definitional unfolding of `pronyBlockOfMatrix`. -/
theorem pronyBlockOfMatrix_def (M N : ℕ) (Dmat : Matrix (Fin (2 * M - 1)) (Fin N) ℂ)
    (n : Fin N) : pronyBlockOfMatrix M N Dmat n =
      pronyBlock M (fun m ↦ if hm : m < 2 * M - 1 then Dmat ⟨m, hm⟩ n else 0) := rfl

/-- Extracting the `n`-th Prony block from `sarDataMatrix M N d` recovers `pronyBlock M (d n)`. -/
theorem pronyBlockOfMatrix_sarDataMatrix {M N : ℕ} (hM : 0 < M) (d : Fin N → ℕ → ℂ)
    (n : Fin N) : pronyBlockOfMatrix M N (sarDataMatrix M N d) n = pronyBlock M (d n) := by
  rw [pronyBlockOfMatrix_def]; exact pronyBlock_congr_lt hM fun m hm ↦ by simp [hm]

/-- The `MN × MN` block-diagonal Prony matrix formed from `N` per-location `M × M` blocks. -/
def pronyMatrix {M N : ℕ} (D : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ := Matrix.blockDiagonal D

/-- Definitional unfolding of `pronyMatrix`. -/
theorem pronyMatrix_def {M N : ℕ} (D : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    pronyMatrix D = Matrix.blockDiagonal D := rfl

/-- Diagonal block entry of `pronyMatrix`. -/
@[simp] theorem pronyMatrix_apply_eq {M N : ℕ} (D : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (r s : Fin M) (n : Fin N) : pronyMatrix D (r, n) (s, n) = D n r s :=
  Matrix.blockDiagonal_apply_eq D r s n

/-- Off-diagonal block entries of `pronyMatrix` vanish. -/
theorem pronyMatrix_apply_ne {M N : ℕ} (D : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (r s : Fin M) {n n' : Fin N} (hn : n ≠ n') : pronyMatrix D (r, n) (s, n') = 0 :=
  Matrix.blockDiagonal_apply_ne D r s hn

/-- Conjugate transpose of `pronyMatrix` acts blockwise. -/
@[simp] theorem pronyMatrix_conjTranspose {M N : ℕ} (D : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    (pronyMatrix D)ᴴ = pronyMatrix fun n ↦ (D n)ᴴ := Matrix.blockDiagonal_conjTranspose D

/-- Multiplication of `pronyMatrix` blocks acts blockwise. -/
@[simp] theorem pronyMatrix_mul {M N : ℕ} (D₁ D₂ : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    pronyMatrix D₁ * pronyMatrix D₂ = pronyMatrix fun n ↦ D₁ n * D₂ n :=
  (Matrix.blockDiagonal_mul D₁ D₂).symm

end FrequencyAndProny

/-! ### 2. Born approximation and outer-product factorization -/

section BornModel

/-- Homogeneous 3D free-space spherical wave Green's factor
`exp (i * ω * ‖x - y₀‖ / c) / (4 * π * ‖x - y₀‖)`. -/
noncomputable def sphericalGreen (ω c : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * ((ω * ‖x - y₀‖ / c : ℝ) : ℂ)) / ((4 * Real.pi * ‖x - y₀‖ : ℝ) : ℂ)

/-- Definitional unfolding of `sphericalGreen`. -/
theorem sphericalGreen_def (ω c : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    sphericalGreen ω c x y₀ = Complex.exp (Complex.I * ((ω * ‖x - y₀‖ / c : ℝ) : ℂ)) /
      ((4 * Real.pi * ‖x - y₀‖ : ℝ) : ℂ) := rfl

/-- Single-target Born scattered SAR frequency response at antenna location `x` and target `y₀`. -/
noncomputable def bornSingleTargetData (ω : ℕ → ℝ) (c : ℝ) (ρ₀ : ℂ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) (m : ℕ) : ℂ :=
  ρ₀ * Complex.exp (Complex.I * ((2 * ω m * ‖x - y₀‖ / c : ℝ) : ℂ)) /
    (((4 * Real.pi * ‖x - y₀‖ : ℝ) : ℂ) ^ 2)

/-- Definitional unfolding of `bornSingleTargetData`. -/
theorem bornSingleTargetData_def (ω : ℕ → ℝ) (c : ℝ) (ρ₀ : ℂ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) (m : ℕ) :
    bornSingleTargetData ω c ρ₀ x y₀ m =
      ρ₀ * Complex.exp (Complex.I * ((2 * ω m * ‖x - y₀‖ / c : ℝ) : ℂ)) /
        (((4 * Real.pi * ‖x - y₀‖ : ℝ) : ℂ) ^ 2) := rfl

/-- Expresses `bornSingleTargetData` as `ρ₀` times the product of the incident and scattered
spherical Green's factors. -/
theorem bornSingleTargetData_eq_mul_sphericalGreen (ω : ℕ → ℝ) (c : ℝ) (ρ₀ : ℂ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) (m : ℕ) :
    bornSingleTargetData ω c ρ₀ x y₀ m =
      ρ₀ * sphericalGreen (ω m) c x y₀ * sphericalGreen (ω m) c x y₀ := by
  rw [bornSingleTargetData_def, sphericalGreen_def]
  have hexp :
      Complex.exp (Complex.I * ((ω m * ‖x - y₀‖ / c : ℝ) : ℂ)) ^ 2 =
        Complex.exp (Complex.I * ((2 * ω m * ‖x - y₀‖ / c : ℝ) : ℂ)) := by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_assoc ρ₀, div_mul_div_comm, ← sq, ← sq, hexp, mul_div_assoc']

/-- Multi-target Born scattered SAR frequency response for `P` non-interacting point targets. -/
noncomputable def bornMultiTargetData {P : ℕ} (ω : ℕ → ℝ) (c : ℝ) (ρ : Fin P → ℂ)
    (y : Fin P → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (m : ℕ) : ℂ :=
  ∑ p : Fin P, bornSingleTargetData ω c (ρ p) x (y p) m

/-- Definitional unfolding of `bornMultiTargetData`. -/
theorem bornMultiTargetData_def {P : ℕ} (ω : ℕ → ℝ) (c : ℝ) (ρ : Fin P → ℂ)
    (y : Fin P → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (m : ℕ) :
    bornMultiTargetData ω c ρ y x m =
      ∑ p : Fin P, bornSingleTargetData ω c (ρ p) x (y p) m := rfl

/-- Evaluation of `bornMultiTargetData` as a finite sum over targets. -/
theorem bornMultiTargetData_apply {P : ℕ} (ω : ℕ → ℝ) (c : ℝ) (ρ : Fin P → ℂ)
    (y : Fin P → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (m : ℕ) :
    bornMultiTargetData ω c ρ y x m =
      ∑ p : Fin P, bornSingleTargetData ω c (ρ p) x (y p) m := rfl

/-- For `P = 1`, `bornMultiTargetData` reduces to `bornSingleTargetData`. -/
theorem bornMultiTargetData_one (ω : ℕ → ℝ) (c : ℝ) (ρ : Fin 1 → ℂ)
    (y : Fin 1 → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (m : ℕ) :
    bornMultiTargetData ω c ρ y x m = bornSingleTargetData ω c (ρ 0) x (y 0) m := by
  simp [bornMultiTargetData]

/-- Canonical complex phase angle `θ₀ = Complex.arg ρ₀` of a reflectivity `ρ₀ : ℂ`. -/
noncomputable def targetPhase (ρ₀ : ℂ) : ℝ := Complex.arg ρ₀

/-- Definitional unfolding of `targetPhase`. -/
theorem targetPhase_def (ρ₀ : ℂ) : targetPhase ρ₀ = Complex.arg ρ₀ := rfl

/-- Polar factorization `ρ₀ = ‖ρ₀‖ * exp (i * targetPhase ρ₀)` for any `ρ₀ : ℂ`. -/
theorem polar_repr_targetPhase (ρ₀ : ℂ) :
    ρ₀ = (‖ρ₀‖ : ℂ) * Complex.exp (Complex.I * (targetPhase ρ₀ : ℂ)) := by
  rw [targetPhase_def, mul_comm Complex.I (Complex.arg ρ₀ : ℂ), Complex.norm_mul_exp_arg_mul_I]

/-- Single-target Prony block singular value `σ₀ = M * ‖ρ₀‖ / (4 * π * ‖x - y₀‖) ^ 2`. -/
noncomputable def targetSingularValue (M : ℕ) (ρ₀ : ℂ) (x y₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (M : ℝ) * ‖ρ₀‖ / (4 * Real.pi * ‖x - y₀‖) ^ 2

/-- Definitional unfolding of `targetSingularValue`. -/
theorem targetSingularValue_def (M : ℕ) (ρ₀ : ℂ) (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    targetSingularValue M ρ₀ x y₀ = (M : ℝ) * ‖ρ₀‖ / (4 * Real.pi * ‖x - y₀‖) ^ 2 := rfl

/-- `targetSingularValue` is always nonnegative. -/
theorem targetSingularValue_nonneg (M : ℕ) (ρ₀ : ℂ) (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ targetSingularValue M ρ₀ x y₀ := by rw [targetSingularValue_def]; positivity

/-- `targetSingularValue` is strictly positive whenever `0 < M`, `ρ₀ ≠ 0`, and `x ≠ y₀`. -/
theorem targetSingularValue_pos {M : ℕ} (hM : 0 < M) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    {x y₀ : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ y₀) : 0 < targetSingularValue M ρ₀ x y₀ := by
  rw [targetSingularValue_def]
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hnorm : 0 < ‖ρ₀‖ := norm_pos_iff.mpr hρ₀
  have hdist : 0 < ‖x - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  positivity

/-- Left unit singular vector `u₀⁽ⁿ⁾ ∈ ℂ^M` of the single-target Born Prony block. -/
noncomputable def uVec (ω₁ Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) (M : ℕ) :
    Fin M → ℂ :=
  fun j ↦ (Complex.exp (Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) / ((Real.sqrt M : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ‖x - y₀‖ / c : ℝ) : ℂ))

/-- Definitional unfolding of `uVec`. -/
theorem uVec_def (ω₁ Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) (M : ℕ) :
    uVec ω₁ Δω c θ₀ x y₀ M =
      fun j ↦ (Complex.exp (Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) / ((Real.sqrt M : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ‖x - y₀‖ / c : ℝ) : ℂ)) := rfl

/-- Entry formula for `uVec`. -/
@[simp, grind =] theorem uVec_apply (ω₁ Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3))
    (M : ℕ) (j : Fin M) :
    uVec ω₁ Δω c θ₀ x y₀ M j =
      (Complex.exp (Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) / ((Real.sqrt M : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ‖x - y₀‖ / c : ℝ) : ℂ)) := rfl

/-- Right unit singular vector `v₀⁽ⁿ⁾ ∈ ℂ^M` of the single-target Born Prony block. -/
noncomputable def vVec (Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) (M : ℕ) :
    Fin M → ℂ :=
  fun k ↦ (Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) / ((Real.sqrt M : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ‖x - y₀‖ / c : ℝ) : ℂ))

/-- Definitional unfolding of `vVec`. -/
theorem vVec_def (Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) (M : ℕ) :
    vVec Δω c θ₀ x y₀ M =
      fun k ↦ (Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) / ((Real.sqrt M : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ‖x - y₀‖ / c : ℝ) : ℂ)) := rfl

/-- Entry formula for `vVec`. -/
@[simp, grind =] theorem vVec_apply (Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3))
    (M : ℕ) (k : Fin M) :
    vVec Δω c θ₀ x y₀ M k =
      (Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) / ((Real.sqrt M : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ‖x - y₀‖ / c : ℝ) : ℂ)) := rfl

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (r : ℂ) = Complex.I * ((-r : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

private lemma star_exp_I_mul_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma star_exp_neg_I_mul_ofReal (r : ℝ) :
    star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_neg]

private lemma star_mul_self_eq_norm_sq {M : ℕ} (w : Fin M → ℂ) :
    star w ⬝ᵥ w = ((∑ j : Fin M, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

/-- Sum of squared entry moduli of `uVec` equals `1` for `0 < M`. -/
theorem sum_norm_sq_uVec {M : ℕ} (hM : 0 < M) (ω₁ Δω c θ₀ : ℝ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin M, ‖uVec ω₁ Δω c θ₀ x y₀ M j‖ ^ 2 = 1 := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hterm : ∀ j : Fin M, ‖uVec ω₁ Δω c θ₀ x y₀ M j‖ ^ 2 = (M : ℝ)⁻¹ := fun j ↦ by
    rw [uVec_apply, norm_mul, norm_div, Complex.norm_exp_I_mul_ofReal,
      Complex.norm_exp_I_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg M),
      mul_one, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hM']

/-- `uVec` has unit Hermitian self-dot-product `star u ⬝ᵥ u = 1` for `0 < M`. -/
theorem star_uVec_dotProduct_uVec {M : ℕ} (hM : 0 < M) (ω₁ Δω c θ₀ : ℝ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    star (uVec ω₁ Δω c θ₀ x y₀ M) ⬝ᵥ uVec ω₁ Δω c θ₀ x y₀ M = 1 := by
  rw [star_mul_self_eq_norm_sq, sum_norm_sq_uVec hM, Complex.ofReal_one]

/-- `uVec` has Euclidean norm `1` in `EuclideanSpace ℂ (Fin M)` for `0 < M`. -/
theorem norm_toLp_uVec {M : ℕ} (hM : 0 < M) (ω₁ Δω c θ₀ : ℝ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (uVec ω₁ Δω c θ₀ x y₀ M)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (uVec ω₁ Δω c θ₀ x y₀ M)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simpa using sum_norm_sq_uVec hM ω₁ Δω c θ₀ x y₀
  nlinarith [norm_nonneg (WithLp.toLp 2 (uVec ω₁ Δω c θ₀ x y₀ M))]

/-- Sum of squared entry moduli of `vVec` equals `1` for `0 < M`. -/
theorem sum_norm_sq_vVec {M : ℕ} (hM : 0 < M) (Δω c θ₀ : ℝ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin M, ‖vVec Δω c θ₀ x y₀ M k‖ ^ 2 = 1 := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hterm : ∀ k : Fin M, ‖vVec Δω c θ₀ x y₀ M k‖ ^ 2 = (M : ℝ)⁻¹ := fun k ↦ by
    rw [vVec_apply, norm_mul, norm_div, norm_exp_neg_I_mul_ofReal, norm_exp_neg_I_mul_ofReal,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg M), mul_one, one_div, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg M)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hM']

/-- `vVec` has unit Hermitian self-dot-product `star v ⬝ᵥ v = 1` for `0 < M`. -/
theorem star_vVec_dotProduct_vVec {M : ℕ} (hM : 0 < M) (Δω c θ₀ : ℝ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    star (vVec Δω c θ₀ x y₀ M) ⬝ᵥ vVec Δω c θ₀ x y₀ M = 1 := by
  rw [star_mul_self_eq_norm_sq, sum_norm_sq_vVec hM, Complex.ofReal_one]

/-- `vVec` has Euclidean norm `1` in `EuclideanSpace ℂ (Fin M)` for `0 < M`. -/
theorem norm_toLp_vVec {M : ℕ} (hM : 0 < M) (Δω c θ₀ : ℝ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (vVec Δω c θ₀ x y₀ M)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (vVec Δω c θ₀ x y₀ M)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simpa using sum_norm_sq_vVec hM Δω c θ₀ x y₀
  nlinarith [norm_nonneg (WithLp.toLp 2 (vVec Δω c θ₀ x y₀ M))]

/-- Rank-one outer-product factorization of the single-target Born Prony block under uniform
frequency sampling `uniformFreq ω₁ Δω`. -/
theorem pronyBlock_bornSingleTarget {M : ℕ} (ω₁ Δω c θ₀ : ℝ) {ρ₀ : ℂ}
    (hρ₀ : ρ₀ = (‖ρ₀‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ x y₀) =
      (targetSingularValue M ρ₀ x y₀ : ℂ) •
        Matrix.vecMulVec (uVec ω₁ Δω c θ₀ x y₀ M) (star (vVec Δω c θ₀ x y₀ M)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · ext r; exact Fin.elim0 r
  have hsqrt_ne : ((Real.sqrt M : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hM))
  have hsqrt : ((Real.sqrt M : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = (M : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M)]; simp
  ext j k
  rw [pronyBlock_apply, bornSingleTargetData_def, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, uVec_apply, vVec_apply, smul_eq_mul, star_mul, star_div₀,
    star_exp_neg_I_mul_ofReal, star_exp_neg_I_mul_ofReal, Complex.star_def, Complex.conj_ofReal,
    targetSingularValue_def]
  have hphase : Complex.exp (Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ₀ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hfreq : Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ‖x - y₀‖ / c : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * (k.val : ℝ) * Δω * ‖x - y₀‖ / c : ℝ) : ℂ)) = Complex.exp
        (Complex.I * ((2 * uniformFreq ω₁ Δω (j.val + k.val) * ‖x - y₀‖ / c : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, uniformFreq_add]; congr 1; push_cast; ring
  conv_lhs => rw [hρ₀, ← hphase, ← hfreq]
  push_cast; rw [← hsqrt]; field_simp [hsqrt_ne]

/-- Multi-target Born outer-product sum representation of the Prony block matrix for `P`
non-interacting point targets. -/
theorem pronyBlock_bornMultiTarget {M P : ℕ} (ω₁ Δω c : ℝ) {ρ : Fin P → ℂ} {θ : Fin P → ℝ}
    (hρ : ∀ p, ρ p = (‖ρ p‖ : ℂ) * Complex.exp (Complex.I * (θ p : ℂ)))
    (y : Fin P → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    pronyBlock M (bornMultiTargetData (uniformFreq ω₁ Δω) c ρ y x) =
      ∑ p : Fin P,
        (targetSingularValue M (ρ p) x (y p) : ℂ) •
          Matrix.vecMulVec (uVec ω₁ Δω c (θ p) x (y p) M) (star (vVec Δω c (θ p) x (y p) M)) := by
  have hsum : bornMultiTargetData (uniformFreq ω₁ Δω) c ρ y x =
      fun m ↦ ∑ p : Fin P, bornSingleTargetData (uniformFreq ω₁ Δω) c (ρ p) x (y p) m := rfl
  rw [hsum, pronyBlock_sum]
  exact Finset.sum_congr rfl fun p _ ↦ pronyBlock_bornSingleTarget ω₁ Δω c (θ p) (hρ p) x (y p)

end BornModel

/-! ### 3. SVD structure, regularized pseudoinverse, and imaging functionals -/

section SubspaceAndSVD

/-- Regularized SVD diagonal pseudoinverse entries `Σₙ⁺`: `1 / σ i` on the `P`-dimensional signal
subspace (`i.val < P`) and `1 / (ε * σ 0)` on the regularized noise subspace (`P ≤ i.val`). -/
noncomputable def regSingularDiagInv (ε : ℝ) (P : ℕ) {M : ℕ} (σ : Fin M → ℝ) : Fin M → ℂ :=
  fun i ↦ if i.val < P then ((σ i)⁻¹ : ℂ)
    else ((ε * σ ⟨0, Nat.zero_lt_of_lt i.isLt⟩)⁻¹ : ℂ)

/-- Definitional unfolding of `regSingularDiagInv`. -/
theorem regSingularDiagInv_def (ε : ℝ) (P : ℕ) {M : ℕ} (σ : Fin M → ℝ) :
    regSingularDiagInv ε P σ = fun i ↦ if i.val < P then ((σ i)⁻¹ : ℂ)
      else ((ε * σ ⟨0, Nat.zero_lt_of_lt i.isLt⟩)⁻¹ : ℂ) := rfl

/-- Signal-subspace entries (`i.val < P`) of `regSingularDiagInv` equal `1 / σ i`. -/
@[simp] theorem regSingularDiagInv_lt {ε : ℝ} {P M : ℕ} {σ : Fin M → ℝ} {i : Fin M}
    (hi : i.val < P) : regSingularDiagInv ε P σ i = ((σ i)⁻¹ : ℂ) := by
  simp [regSingularDiagInv, hi]

/-- Noise-subspace entries (`P ≤ i.val`) of `regSingularDiagInv` equal `1 / (ε * σ 0)`. -/
@[simp] theorem regSingularDiagInv_ge {ε : ℝ} {P M : ℕ} {σ : Fin M → ℝ} {i : Fin M}
    (hi : P ≤ i.val) :
    regSingularDiagInv ε P σ i = ((ε * σ ⟨0, Nat.zero_lt_of_lt i.isLt⟩)⁻¹ : ℂ) := by
  simp [regSingularDiagInv, Nat.not_lt_of_ge hi]

/-- Two-target sharpness witness for the typographical discrepancy in `\label{eq:sigma-plus}`:
for `σ = ![2, 1]` (`P = 2`), `(1 / σ₀) * (σ₁ / σ₀)` gives `1 / 4` instead of `1 / σ₁ = 1`,
whereas `regSingularDiagInv ε 2 σ 1 * σ 1 = 1`. -/
theorem sigma_plus_typo_counterexample (ε : ℝ) :
    ((![(2 : ℝ), 1] 0)⁻¹ * (![(2 : ℝ), 1] 1 / ![(2 : ℝ), 1] 0)) * ![(2 : ℝ), 1] 1 = 1 / 4 ∧
      regSingularDiagInv ε 2 ![(2 : ℝ), 1] 1 * (![(2 : ℝ), 1] 1 : ℂ) = 1 := by
  refine ⟨by norm_num, ?_⟩
  rw [regSingularDiagInv_lt (by decide : (1 : Fin 2).val < 2)]; norm_num

/-- Canonical left unitary SVD factor `U` of `A : Matrix (Fin M) (Fin M) ℂ`. -/
noncomputable def svdLeftUnitary {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    Matrix.unitaryGroup (Fin M) ℂ :=
  (Matrix.exists_unitary_mul_diagonal_mul_unitary A).choose

/-- Canonical right unitary SVD factor `V` of `A`, oriented so `A = U * diagonal σ * Vᴴ`. -/
noncomputable def svdRightUnitary {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    Matrix.unitaryGroup (Fin M) ℂ :=
  star (Matrix.exists_unitary_mul_diagonal_mul_unitary A).choose_spec.choose

/-- Nonincreasing nonnegative singular values `σ : Fin M → ℝ` of `A`. -/
noncomputable def svdSingularValues {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) : Fin M → ℝ :=
  fun i ↦ (Matrix.toEuclideanLin A).singularValues i.val

/-- Every square complex matrix decomposes as `U * diagonal σ * Vᴴ` via its canonical SVD. -/
theorem svd_eq_mul_diagonal_mul_conjTranspose {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    A = (svdLeftUnitary A : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal (fun i ↦ (svdSingularValues A i : ℂ)) *
        (svdRightUnitary A : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
  have h := (Matrix.exists_unitary_mul_diagonal_mul_unitary A).choose_spec.choose_spec
  change A = (svdLeftUnitary A : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i : Fin M ↦ (svdSingularValues A i : ℂ)) *
      (svdRightUnitary A : Matrix (Fin M) (Fin M) ℂ)ᴴ
  have hstar : ((svdRightUnitary A : Matrix (Fin M) (Fin M) ℂ)ᴴ) =
      ((Matrix.exists_unitary_mul_diagonal_mul_unitary A).choose_spec.choose :
        Matrix (Fin M) (Fin M) ℂ) := by
    rw [svdRightUnitary, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  rw [hstar]; exact h

/-- Singular values returned by `svdSingularValues` are nonnegative. -/
theorem svdSingularValues_nonneg {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (i : Fin M) :
    0 ≤ svdSingularValues A i := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin A) i.val

/-- Singular values returned by `svdSingularValues` are antitone (`σ i ≥ σ j` for `i ≤ j`). -/
theorem svdSingularValues_antitone {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    Antitone (svdSingularValues A) :=
  fun _ _ hij ↦ LinearMap.singularValues_antitone (Matrix.toEuclideanLin A) hij

private lemma vecMulVec_conjTranspose_star {M : ℕ} (u v : Fin M → ℂ) :
    (Matrix.vecMulVec u (star v))ᴴ = Matrix.vecMulVec v (star u) := by
  ext r s; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma trace_vecMulVec_star {M : ℕ} (u : Fin M → ℂ) :
    Matrix.trace (Matrix.vecMulVec u (star u)) = star u ⬝ᵥ u := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
    mul_comm]

private lemma rankOne_mul_conjTranspose {M : ℕ} (s : ℂ) (u v : Fin M → ℂ)
    (hv : star v ⬝ᵥ v = 1) :
    (s • Matrix.vecMulVec u (star v)) * (s • Matrix.vecMulVec u (star v))ᴴ =
      (s * star s) • Matrix.vecMulVec u (star u) := by
  have hconj : (s • Matrix.vecMulVec u (star v))ᴴ = star s • Matrix.vecMulVec v (star u) := by
    ext r t; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [hconj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.vecMulVec_mul_vecMulVec, hv,
    one_smul]

private lemma unitary_mul_conjTranspose_self {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ) :
    (U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 :=
  Unitary.mul_star_self_of_mem U.2

private lemma unitary_conjTranspose_mul_self {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ) :
    (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 :=
  Unitary.star_mul_self_of_mem U.2

private lemma star_col_dotProduct_col {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ)
    (j k : Fin M) :
    star ((U : Matrix (Fin M) (Fin M) ℂ).col j) ⬝ᵥ (U : Matrix (Fin M) (Fin M) ℂ).col k =
      if j = k then 1 else 0 := by
  have h := congrFun (congrFun (unitary_conjTranspose_mul_self U) j) k
  simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply,
    Matrix.one_apply] using h

private lemma mul_single_diagonal_mul_conjTranspose {M : ℕ}
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (idx : Fin M) (c : ℂ) :
    (U : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal (fun k ↦ if k = idx then c else 0) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ =
      c • Matrix.vecMulVec ((U : Matrix (Fin M) (Fin M) ℂ).col idx)
        (star ((V : Matrix (Fin M) (Fin M) ℂ).col idx)) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply, Pi.star_apply, smul_eq_mul,
    mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma diagonal_eq_add_single {M : ℕ} {ε σ₀ : ℝ} {σ : Fin M → ℝ} (hM : 0 < M)
    (hσ0 : σ ⟨0, hM⟩ = σ₀) :
    Matrix.diagonal (regSingularDiagInv ε 1 σ) =
      ((ε * σ₀)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) +
        Matrix.diagonal
          (fun i ↦ if i = ⟨0, hM⟩ then (σ₀⁻¹ : ℂ) - ((ε * σ₀)⁻¹ : ℂ) else 0) := by
  ext i j; by_cases hij : i = j
  · subst j; by_cases hi0 : i = ⟨0, hM⟩
    · subst hi0; have hlt : (⟨0, hM⟩ : Fin M).val < 1 := Nat.zero_lt_one; simp [hlt, hσ0]
    · have hge : 1 ≤ i.val := by have hval : i.val ≠ 0 := fun hv ↦ hi0 (Fin.ext hv); omega
      simp [regSingularDiagInv_ge hge, hσ0, hi0]
  · simp [hij]

/-- For any unitary SVD `U * diagonal σ * Vᴴ` of a rank-one outer product
`σ₀ • vecMulVec u (star v)` (with `0 ≤ σ₀`, unit vectors `u, v`, and `σ` nonnegative and
antitone), `σ 0 = σ₀` and all remaining singular values vanish. -/
theorem rankOne_svd_singularValues {M : ℕ} (hM : 0 < M) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀)
    {u v : Fin M → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    {U V : Matrix.unitaryGroup (Fin M) ℂ} {σ : Fin M → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hD : (σ₀ : ℂ) • Matrix.vecMulVec u (star v) =
      (U : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    σ ⟨0, hM⟩ = σ₀ ∧ ∀ i : Fin M, i.val ≠ 0 → σ i = 0 := by
  classical
  let D : Matrix (Fin M) (Fin M) ℂ := (σ₀ : ℂ) • Matrix.vecMulVec u (star v)
  have hrankD : D.rank ≤ 1 := by
    dsimp [D]; rw [← Matrix.smul_vecMulVec]
    exact Matrix.rank_vecMulVec_le ((σ₀ : ℂ) • u) (star v)
  have hUdet : IsUnit (U : Matrix (Fin M) (Fin M) ℂ).det := Matrix.UnitaryGroup.det_isUnit U
  have hVdet : IsUnit (V : Matrix (Fin M) (Fin M) ℂ)ᴴ.det := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.det_isUnit (star V)
  have hrank_diag : (Matrix.diagonal (fun i ↦ (σ i : ℂ))).rank = D.rank := by
    have hD' : D = (U : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ := hD
    rw [hD', Matrix.rank_mul_eq_left_of_isUnit_det _ _ hVdet,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hUdet]
  have hcard : Fintype.card {i : Fin M // (σ i : ℂ) ≠ 0} ≤ 1 := by
    rw [← Matrix.rank_diagonal]; exact hrank_diag.symm ▸ hrankD
  have htail : ∀ i : Fin M, i.val ≠ 0 → σ i = 0 := by
    intro i hi0; by_contra hne
    have h0pos : 0 < σ ⟨0, hM⟩ :=
      lt_of_lt_of_le (lt_of_le_of_ne (hσ_nonneg i) (Ne.symm hne))
        (hσ_anti (Nat.zero_le i.val))
    let a : {j : Fin M // (σ j : ℂ) ≠ 0} := ⟨⟨0, hM⟩, Complex.ofReal_ne_zero.mpr h0pos.ne'⟩
    let b : {j : Fin M // (σ j : ℂ) ≠ 0} := ⟨i, Complex.ofReal_ne_zero.mpr hne⟩
    have hab : a ≠ b := fun h ↦ hi0 (congrArg (fun t ↦ t.1.val) h).symm
    have htwo : 2 ≤ Fintype.card {j : Fin M // (σ j : ℂ) ≠ 0} := by
      have hsub : ({a, b} : Finset _).card ≤ Finset.univ.card := Finset.card_le_univ _
      rw [Finset.card_pair hab, Finset.card_univ] at hsub; exact hsub
    omega
  have hdiag_single : Matrix.diagonal (fun i ↦ (σ i : ℂ)) =
      Matrix.diagonal (fun i ↦ if i = ⟨0, hM⟩ then (σ ⟨0, hM⟩ : ℂ) else 0) := by
    ext i j; by_cases hij : i = j
    · subst j; by_cases hi0 : i = ⟨0, hM⟩
      · subst hi0; simp
      · simp [hi0, htail i (fun h ↦ hi0 (Fin.ext h))]
    · simp [hij]
  have hD_single : D = (σ ⟨0, hM⟩ : ℂ) •
      Matrix.vecMulVec ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)
        (star ((V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)) := by
    change D = _ at hD; rw [hD, hdiag_single, mul_single_diagonal_mul_conjTranspose]
  have htr_lhs : Matrix.trace (D * Dᴴ) = (σ₀ : ℂ) ^ 2 := by
    change Matrix.trace (((σ₀ : ℂ) • Matrix.vecMulVec u (star v)) *
        ((σ₀ : ℂ) • Matrix.vecMulVec u (star v))ᴴ) = (σ₀ : ℂ) ^ 2
    rw [rankOne_mul_conjTranspose (σ₀ : ℂ) u v hv, Matrix.trace_smul,
      trace_vecMulVec_star, hu, smul_eq_mul, mul_one, Complex.star_def, Complex.conj_ofReal, sq]
  have htr_rhs : Matrix.trace (D * Dᴴ) = (σ ⟨0, hM⟩ : ℂ) ^ 2 := by
    have hU0 : star ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩) ⬝ᵥ
        (U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩ = 1 := by
      simpa using star_col_dotProduct_col U ⟨0, hM⟩ ⟨0, hM⟩
    have hV0 : star ((V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩) ⬝ᵥ
        (V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩ = 1 := by
      simpa using star_col_dotProduct_col V ⟨0, hM⟩ ⟨0, hM⟩
    rw [hD_single, rankOne_mul_conjTranspose (σ ⟨0, hM⟩ : ℂ) _ _ hV0, Matrix.trace_smul,
      trace_vecMulVec_star, hU0, smul_eq_mul, mul_one, Complex.star_def, Complex.conj_ofReal, sq]
  have hsq : (σ ⟨0, hM⟩) ^ 2 = σ₀ ^ 2 := by
    have hc : ((σ ⟨0, hM⟩ : ℂ) ^ 2) = (σ₀ : ℂ) ^ 2 := htr_rhs.symm.trans htr_lhs
    exact_mod_cast hc
  exact ⟨by nlinarith [hσ_nonneg ⟨0, hM⟩, hσ₀], htail⟩

/-- For `σ₀ > 0`, the leading outer product `col 0 U * (col 0 V)ᴴ` equals `u vᴴ`. -/
theorem rankOne_svd_outer_eq {M : ℕ} (hM : 0 < M) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {u v : Fin M → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    {U V : Matrix.unitaryGroup (Fin M) ℂ} {σ : Fin M → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hD : (σ₀ : ℂ) • Matrix.vecMulVec u (star v) =
      (U : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    Matrix.vecMulVec ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)
        (star ((V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)) =
      Matrix.vecMulVec u (star v) := by
  obtain ⟨h0, htail⟩ := rankOne_svd_singularValues hM hσ₀.le hu hv hσ_nonneg hσ_anti hD
  have hdiag_single : Matrix.diagonal (fun i ↦ (σ i : ℂ)) =
      Matrix.diagonal (fun i ↦ if i = ⟨0, hM⟩ then (σ₀ : ℂ) else 0) := by
    ext i j; by_cases hij : i = j
    · subst j; by_cases hi0 : i = ⟨0, hM⟩
      · subst hi0; simp [h0]
      · simp [hi0, htail i (fun h ↦ hi0 (Fin.ext h))]
    · simp [hij]
  have hEq : (σ₀ : ℂ) • Matrix.vecMulVec u (star v) =
      (σ₀ : ℂ) • Matrix.vecMulVec ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)
        (star ((V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)) := by
    rw [hD, hdiag_single, mul_single_diagonal_mul_conjTranspose]
  exact (smul_right_inj (Complex.ofReal_ne_zero.mpr hσ₀.ne')).mp hEq.symm

/-- For `σ₀ > 0`, the leading left singular projector `(col 0 U) (col 0 U)ᴴ` equals `u uᴴ`. -/
theorem rankOne_svd_left_proj_eq {M : ℕ} (hM : 0 < M) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {u v : Fin M → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    {U V : Matrix.unitaryGroup (Fin M) ℂ} {σ : Fin M → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hD : (σ₀ : ℂ) • Matrix.vecMulVec u (star v) =
      (U : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    Matrix.vecMulVec ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)
        (star ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)) =
      Matrix.vecMulVec u (star u) := by
  have hout := rankOne_svd_outer_eq hM hσ₀ hu hv hσ_nonneg hσ_anti hD
  have hV0 : star ((V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩) ⬝ᵥ
      (V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩ = 1 := by
    simpa using star_col_dotProduct_col V ⟨0, hM⟩ ⟨0, hM⟩
  have hmul : Matrix.vecMulVec ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)
        (star ((V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)) *
        (Matrix.vecMulVec ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)
          (star ((V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)))ᴴ =
      Matrix.vecMulVec u (star v) * (Matrix.vecMulVec u (star v))ᴴ := by rw [hout]
  simpa only [vecMulVec_conjTranspose_star, Matrix.vecMulVec_mul_vecMulVec, hV0, hv,
    one_smul] using hmul

/-- For `σ₀ > 0`, the cross outer product `(col 0 V) (col 0 U)ᴴ` equals `v uᴴ`. -/
theorem rankOne_svd_right_left_eq {M : ℕ} (hM : 0 < M) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {u v : Fin M → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    {U V : Matrix.unitaryGroup (Fin M) ℂ} {σ : Fin M → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hD : (σ₀ : ℂ) • Matrix.vecMulVec u (star v) =
      (U : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    Matrix.vecMulVec ((V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)
        (star ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩)) =
      Matrix.vecMulVec v (star u) := by
  have hout := rankOne_svd_outer_eq hM hσ₀ hu hv hσ_nonneg hσ_anti hD
  simpa only [vecMulVec_conjTranspose_star] using congrArg Matrix.conjTranspose hout

/-- Regularized left subspace operator identity for a single-target rank-one Prony block:
`U * diagonal (regSingularDiagInv ε 1 σ) * Uᴴ` equals
`(1 / (ε * σ₀)) • 1 + (1 / σ₀ - 1 / (ε * σ₀)) • u uᴴ`, independently of the SVD `(U, σ, V)`. -/
theorem rankOne_svd_regInv_left {M : ℕ} (hM : 0 < M) (ε : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {u v : Fin M → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    {U V : Matrix.unitaryGroup (Fin M) ℂ} {σ : Fin M → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hD : (σ₀ : ℂ) • Matrix.vecMulVec u (star v) =
      (U : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    (U : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (regSingularDiagInv ε 1 σ) *
        (U : Matrix (Fin M) (Fin M) ℂ)ᴴ =
      ((ε * σ₀)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) +
        ((σ₀⁻¹ : ℂ) - ((ε * σ₀)⁻¹ : ℂ)) • Matrix.vecMulVec u (star u) := by
  obtain ⟨h0, _⟩ := rankOne_svd_singularValues hM hσ₀.le hu hv hσ_nonneg hσ_anti hD
  have hproj := rankOne_svd_left_proj_eq hM hσ₀ hu hv hσ_nonneg hσ_anti hD
  rw [diagonal_eq_add_single hM h0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose_self,
    mul_single_diagonal_mul_conjTranspose, hproj]

private lemma vecMulVec_star_mulVec {M : ℕ} (u v w : Fin M → ℂ) :
    Matrix.vecMulVec u (star v) *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of `V * diagonal (regSingularDiagInv ε 1 σ) * Uᴴ` on `u`: it maps `u` to
`σ₀⁻¹ • v` for every unitary SVD `(U, σ, V)`. -/
theorem rankOne_svd_regInv_right_mulVec {M : ℕ} (hM : 0 < M) (ε : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {u v : Fin M → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    {U V : Matrix.unitaryGroup (Fin M) ℂ} {σ : Fin M → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hD : (σ₀ : ℂ) • Matrix.vecMulVec u (star v) =
      (U : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    ((V : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (regSingularDiagInv ε 1 σ) *
        (U : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ u = (σ₀⁻¹ : ℂ) • v := by
  obtain ⟨h0, _⟩ := rankOne_svd_singularValues hM hσ₀.le hu hv hσ_nonneg hσ_anti hD
  have hproj := rankOne_svd_left_proj_eq hM hσ₀ hu hv hσ_nonneg hσ_anti hD
  have hcross := rankOne_svd_right_left_eq hM hσ₀ hu hv hσ_nonneg hσ_anti hD
  have hu_col : u = (star ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩) ⬝ᵥ u) •
      (U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩ := by
    have h := congrFun (congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A *ᵥ u) hproj)
    ext i; have hi := h i; rw [vecMulVec_star_mulVec, vecMulVec_star_mulVec, hu, one_smul] at hi
    exact hi.symm
  have hUstar_u : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ u =
      (star ((U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩) ⬝ᵥ u) •
        fun k : Fin M ↦ if k = ⟨0, hM⟩ then (1 : ℂ) else 0 := by
    ext k; conv_lhs => rw [hu_col]
    rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    have hdot : ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ
        (U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩) k =
        star ((U : Matrix (Fin M) (Fin M) ℂ).col k) ⬝ᵥ
          (U : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩ := by
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply]
    rw [hdot, star_col_dotProduct_col]
  have hV_col : (V : Matrix (Fin M) (Fin M) ℂ) *ᵥ
      (fun k : Fin M ↦ if k = ⟨0, hM⟩ then (1 : ℂ) else 0) =
      (V : Matrix (Fin M) (Fin M) ℂ).col ⟨0, hM⟩ := by
    ext r; simp [Matrix.mulVec, dotProduct, Matrix.col_apply]
  have hVUu : ((V : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ u = v := by
    rw [← Matrix.mulVec_mulVec, hUstar_u, Matrix.mulVec_smul, hV_col]
    have h := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A *ᵥ u) hcross
    rwa [vecMulVec_star_mulVec, vecMulVec_star_mulVec, hu, one_smul] at h
  rw [diagonal_eq_add_single hM h0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, mul_single_diagonal_mul_conjTranspose, hcross,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hVUu, vecMulVec_star_mulVec,
    hu, one_smul, ← add_smul]
  simp

/-- Packs a block collection of vectors `v : Fin N → Fin M → ℂ` into a vector on
`Fin M × Fin N`. -/
def blockVec {M N : ℕ} (v : Fin N → Fin M → ℂ) : Fin M × Fin N → ℂ := fun mn ↦ v mn.2 mn.1

/-- Definitional unfolding of `blockVec`. -/
theorem blockVec_def {M N : ℕ} (v : Fin N → Fin M → ℂ) :
    blockVec v = fun mn ↦ v mn.2 mn.1 := rfl

/-- Evaluation of `blockVec`. -/
@[simp, grind =] theorem blockVec_apply {M N : ℕ} (v : Fin N → Fin M → ℂ) (m : Fin M)
    (n : Fin N) : blockVec v (m, n) = v n m := rfl

/-- Block-diagonal quadratic form evaluation over `Fin M × Fin N`. -/
theorem star_blockVec_dotProduct_blockDiagonal_mulVec {M N : ℕ}
    (u v : Fin N → Fin M → ℂ) (B : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    star (blockVec u) ⬝ᵥ Matrix.blockDiagonal B *ᵥ blockVec v =
      ∑ n : Fin N, star (u n) ⬝ᵥ B n *ᵥ v n := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Pi.star_apply, blockVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply]
  congr 1; rw [Finset.sum_comm]
  rw [Finset.sum_eq_single n
    (fun n' _ hn' ↦ Finset.sum_eq_zero fun m' _ ↦ by simp [hn'.symm]) (by simp)]
  simp

/-- Single-location illumination vector `aₙ(y) ∈ ℂ^M` at search point `y`. -/
noncomputable def illuminationABlock {M : ℕ} (ω : Fin M → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : Fin M → ℂ :=
  fun m ↦ (1 / ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((2 * ω m * ‖x - y‖ / c : ℝ) : ℂ))

/-- Definitional unfolding of `illuminationABlock`. -/
theorem illuminationABlock_def {M : ℕ} (ω : Fin M → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    illuminationABlock ω c x y = fun m ↦ (1 / ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * ω m * ‖x - y‖ / c : ℝ) : ℂ)) := rfl

/-- Entry formula for `illuminationABlock`. -/
@[simp, grind =] theorem illuminationABlock_apply {M : ℕ} (ω : Fin M → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    illuminationABlock ω c x y m = (1 / ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * ω m * ‖x - y‖ / c : ℝ) : ℂ)) := rfl

/-- Full illumination block-vector `a(y) = (a₁(y), ..., a_N(y))` over `N` SAR locations. -/
noncomputable def illuminationA {M N : ℕ} (ω : Fin M → ℝ) (c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    Fin N → Fin M → ℂ := fun n ↦ illuminationABlock ω c (x n) y

/-- Definitional unfolding of `illuminationA`. -/
theorem illuminationA_def {M N : ℕ} (ω : Fin M → ℝ) (c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    illuminationA ω c x y = fun n ↦ illuminationABlock ω c (x n) y := rfl

/-- Block evaluation of `illuminationA`. -/
@[simp, grind =] theorem illuminationA_apply {M N : ℕ} (ω : Fin M → ℝ) (c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    illuminationA ω c x y n = illuminationABlock ω c (x n) y := rfl

/-- Single-location complementary illumination vector `bₙ(y) ∈ ℂ^M` at search point `y`. -/
noncomputable def illuminationBBlock (M : ℕ) (Δω c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : Fin M → ℂ :=
  fun m ↦ (1 / ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * ((2 * (m.val : ℝ) * Δω * ‖x - y‖ / c : ℝ) : ℂ))

/-- Definitional unfolding of `illuminationBBlock`. -/
theorem illuminationBBlock_def (M : ℕ) (Δω c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    illuminationBBlock M Δω c x y = fun m ↦ (1 / ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((2 * (m.val : ℝ) * Δω * ‖x - y‖ / c : ℝ) : ℂ)) := rfl

/-- Entry formula for `illuminationBBlock`. -/
@[simp, grind =] theorem illuminationBBlock_apply (M : ℕ) (Δω c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    illuminationBBlock M Δω c x y m = (1 / ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((2 * (m.val : ℝ) * Δω * ‖x - y‖ / c : ℝ) : ℂ)) := rfl

/-- Full complementary illumination block-vector `b(y) = (b₁(y), ..., b_N(y))`. -/
noncomputable def illuminationB {M N : ℕ} (Δω c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    Fin N → Fin M → ℂ := fun n ↦ illuminationBBlock M Δω c (x n) y

/-- Definitional unfolding of `illuminationB`. -/
theorem illuminationB_def {M N : ℕ} (Δω c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    illuminationB Δω c x y = fun n ↦ illuminationBBlock M Δω c (x n) y := rfl

/-- Block evaluation of `illuminationB`. -/
@[simp, grind =] theorem illuminationB_apply {M N : ℕ} (Δω c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    illuminationB Δω c x y n = illuminationBBlock M Δω c (x n) y := rfl

/-- Signal-subspace localization imaging functional
`F_ε(y) = (1 / N) * a*(y) * blockDiag (Uₙ Σₙ⁺ Uₙ*) * a(y)`. -/
noncomputable def imagingFunctionalF {M N : ℕ}
    (U : Fin N → Matrix.unitaryGroup (Fin M) ℂ) (σ : Fin N → Fin M → ℝ)
    (ε : ℝ) (P : ℕ) (ω : Fin M → ℝ) (c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (1 / (N : ℂ)) * (star (blockVec (illuminationA ω c x y)) ⬝ᵥ
    Matrix.blockDiagonal (fun n ↦ (U n : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (regSingularDiagInv ε P (σ n)) *
      (U n : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ blockVec (illuminationA ω c x y))

/-- Definitional unfolding of `imagingFunctionalF`. -/
theorem imagingFunctionalF_def {M N : ℕ}
    (U : Fin N → Matrix.unitaryGroup (Fin M) ℂ) (σ : Fin N → Fin M → ℝ)
    (ε : ℝ) (P : ℕ) (ω : Fin M → ℝ) (c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    imagingFunctionalF U σ ε P ω c x y =
      (1 / (N : ℂ)) * (star (blockVec (illuminationA ω c x y)) ⬝ᵥ
        Matrix.blockDiagonal (fun n ↦ (U n : Matrix (Fin M) (Fin M) ℂ) *
          Matrix.diagonal (regSingularDiagInv ε P (σ n)) *
          (U n : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ blockVec (illuminationA ω c x y)) := rfl

/-- Blockwise sum identity for `imagingFunctionalF`. -/
theorem imagingFunctionalF_eq_sum {M N : ℕ}
    (U : Fin N → Matrix.unitaryGroup (Fin M) ℂ) (σ : Fin N → Fin M → ℝ)
    (ε : ℝ) (P : ℕ) (ω : Fin M → ℝ) (c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    imagingFunctionalF U σ ε P ω c x y =
      (1 / (N : ℂ)) * ∑ n : Fin N, star (illuminationA ω c x y n) ⬝ᵥ
        ((U n : Matrix (Fin M) (Fin M) ℂ) *
          Matrix.diagonal (regSingularDiagInv ε P (σ n)) *
          (U n : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ illuminationA ω c x y n := by
  rw [imagingFunctionalF_def, star_blockVec_dotProduct_blockDiagonal_mulVec]

/-- Quantitative complex-reflectivity imaging functional
`R_ε(y) = (1 / N) * b*(y) * blockDiag (Vₙ Σₙ⁺ Uₙ*) * a(y)`. -/
noncomputable def imagingFunctionalR {M N : ℕ}
    (U : Fin N → Matrix.unitaryGroup (Fin M) ℂ) (σ : Fin N → Fin M → ℝ)
    (V : Fin N → Matrix.unitaryGroup (Fin M) ℂ) (ε : ℝ) (P : ℕ)
    (ω : Fin M → ℝ) (Δω c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (1 / (N : ℂ)) * (star (blockVec (illuminationB Δω c x y)) ⬝ᵥ
    Matrix.blockDiagonal (fun n ↦ (V n : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (regSingularDiagInv ε P (σ n)) *
      (U n : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ blockVec (illuminationA ω c x y))

/-- Definitional unfolding of `imagingFunctionalR`. -/
theorem imagingFunctionalR_def {M N : ℕ}
    (U : Fin N → Matrix.unitaryGroup (Fin M) ℂ) (σ : Fin N → Fin M → ℝ)
    (V : Fin N → Matrix.unitaryGroup (Fin M) ℂ) (ε : ℝ) (P : ℕ)
    (ω : Fin M → ℝ) (Δω c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    imagingFunctionalR U σ V ε P ω Δω c x y =
      (1 / (N : ℂ)) * (star (blockVec (illuminationB Δω c x y)) ⬝ᵥ
        Matrix.blockDiagonal (fun n ↦ (V n : Matrix (Fin M) (Fin M) ℂ) *
          Matrix.diagonal (regSingularDiagInv ε P (σ n)) *
          (U n : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ blockVec (illuminationA ω c x y)) := rfl

/-- Blockwise sum identity for `imagingFunctionalR`. -/
theorem imagingFunctionalR_eq_sum {M N : ℕ}
    (U : Fin N → Matrix.unitaryGroup (Fin M) ℂ) (σ : Fin N → Fin M → ℝ)
    (V : Fin N → Matrix.unitaryGroup (Fin M) ℂ) (ε : ℝ) (P : ℕ)
    (ω : Fin M → ℝ) (Δω c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    imagingFunctionalR U σ V ε P ω Δω c x y =
      (1 / (N : ℂ)) * ∑ n : Fin N, star (illuminationB Δω c x y n) ⬝ᵥ
        ((V n : Matrix (Fin M) (Fin M) ℂ) *
          Matrix.diagonal (regSingularDiagInv ε P (σ n)) *
          (U n : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ illuminationA ω c x y n := by
  rw [imagingFunctionalR_def, star_blockVec_dotProduct_blockDiagonal_mulVec]

/-- Imaging functional `F_ε(y)` computed directly from Prony blocks `D` via canonical SVDs. -/
noncomputable def imagingFunctionalFOfData {M N : ℕ}
    (D : Fin N → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (P : ℕ) (ω : Fin M → ℝ) (c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  imagingFunctionalF (fun n ↦ svdLeftUnitary (D n)) (fun n ↦ svdSingularValues (D n))
    ε P ω c x y

/-- Definitional unfolding of `imagingFunctionalFOfData`. -/
theorem imagingFunctionalFOfData_def {M N : ℕ}
    (D : Fin N → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (P : ℕ) (ω : Fin M → ℝ) (c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    imagingFunctionalFOfData D ε P ω c x y =
      imagingFunctionalF (fun n ↦ svdLeftUnitary (D n)) (fun n ↦ svdSingularValues (D n))
        ε P ω c x y := rfl

/-- Blockwise sum identity for `imagingFunctionalFOfData`. -/
theorem imagingFunctionalFOfData_eq_sum {M N : ℕ}
    (D : Fin N → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (P : ℕ) (ω : Fin M → ℝ) (c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    imagingFunctionalFOfData D ε P ω c x y =
      (1 / (N : ℂ)) * ∑ n : Fin N, star (illuminationA ω c x y n) ⬝ᵥ
        ((svdLeftUnitary (D n) : Matrix (Fin M) (Fin M) ℂ) *
          Matrix.diagonal (regSingularDiagInv ε P (svdSingularValues (D n))) *
          (svdLeftUnitary (D n) : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ
            illuminationA ω c x y n :=
  imagingFunctionalF_eq_sum _ _ ε P ω c x y

/-- Reflectivity functional `R_ε(y)` computed directly from Prony blocks `D` via canonical SVDs. -/
noncomputable def imagingFunctionalROfData {M N : ℕ}
    (D : Fin N → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (P : ℕ) (ω : Fin M → ℝ) (Δω c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  imagingFunctionalR (fun n ↦ svdLeftUnitary (D n)) (fun n ↦ svdSingularValues (D n))
    (fun n ↦ svdRightUnitary (D n)) ε P ω Δω c x y

/-- Definitional unfolding of `imagingFunctionalROfData`. -/
theorem imagingFunctionalROfData_def {M N : ℕ}
    (D : Fin N → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (P : ℕ) (ω : Fin M → ℝ) (Δω c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    imagingFunctionalROfData D ε P ω Δω c x y =
      imagingFunctionalR (fun n ↦ svdLeftUnitary (D n)) (fun n ↦ svdSingularValues (D n))
        (fun n ↦ svdRightUnitary (D n)) ε P ω Δω c x y := rfl

/-- Blockwise sum identity for `imagingFunctionalROfData`. -/
theorem imagingFunctionalROfData_eq_sum {M N : ℕ}
    (D : Fin N → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (P : ℕ) (ω : Fin M → ℝ) (Δω c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    imagingFunctionalROfData D ε P ω Δω c x y =
      (1 / (N : ℂ)) * ∑ n : Fin N, star (illuminationB Δω c x y n) ⬝ᵥ
        ((svdRightUnitary (D n) : Matrix (Fin M) (Fin M) ℂ) *
          Matrix.diagonal (regSingularDiagInv ε P (svdSingularValues (D n))) *
          (svdLeftUnitary (D n) : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ
            illuminationA ω c x y n :=
  imagingFunctionalR_eq_sum _ _ _ ε P ω Δω c x y

end SubspaceAndSVD

/-! ### 4. Subspace decomposition and quantitative reflectivity recovery -/

section SingleTargetRecovery

/-- Normalized phase-correlation factor
`Φₙ = (1 / M) * ∑ m, exp (i * ω m * 2 * (‖x - y‖ - ‖x - y₀‖) / c)`. -/
noncomputable def phiFactor {M : ℕ} (ω : Fin M → ℝ) (c : ℝ)
    (x y₀ y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (1 / (M : ℂ)) * ∑ m : Fin M,
    Complex.exp (Complex.I * ((ω m * (2 * (‖x - y‖ - ‖x - y₀‖) / c) : ℝ) : ℂ))

/-- Definitional unfolding of `phiFactor`. -/
theorem phiFactor_def {M : ℕ} (ω : Fin M → ℝ) (c : ℝ) (x y₀ y : EuclideanSpace ℝ (Fin 3)) :
    phiFactor ω c x y₀ y = (1 / (M : ℂ)) * ∑ m : Fin M,
      Complex.exp (Complex.I * ((ω m * (2 * (‖x - y‖ - ‖x - y₀‖) / c) : ℝ) : ℂ)) := rfl

/-- At the true target position `y = y₀`, `phiFactor` equals `1` whenever `0 < M`. -/
@[simp] theorem phiFactor_at_target {M : ℕ} (hM : 0 < M) (ω : Fin M → ℝ) (c : ℝ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) : phiFactor ω c x y₀ y₀ = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hM.ne')
  rw [phiFactor_def]; simp [hM']

/-- Universal magnitude bound `‖phiFactor ω c x y₀ y‖ ≤ 1` for `0 < M`. -/
theorem norm_phiFactor_le_one {M : ℕ} (hM : 0 < M) (ω : Fin M → ℝ) (c : ℝ)
    (x y₀ y : EuclideanSpace ℝ (Fin 3)) : ‖phiFactor ω c x y₀ y‖ ≤ 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [phiFactor_def, norm_mul, one_div, norm_inv, Complex.norm_natCast]
  calc
    (M : ℝ)⁻¹ * ‖∑ m : Fin M,
        Complex.exp (Complex.I * ((ω m * (2 * (‖x - y‖ - ‖x - y₀‖) / c) : ℝ) : ℂ))‖
        ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖Complex.exp
            (Complex.I * ((ω m * (2 * (‖x - y‖ - ‖x - y₀‖) / c) : ℝ) : ℂ))‖ := by
          gcongr; exact norm_sum_le _ _
    _ = 1 := by
          simp_rw [Complex.norm_exp_I_mul_ofReal, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hMpos.ne']

/-- Squared magnitude bound `‖phiFactor ω c x y₀ y‖ ^ 2 ≤ 1` for `0 < M`. -/
theorem norm_sq_phiFactor_le_one {M : ℕ} (hM : 0 < M) (ω : Fin M → ℝ) (c : ℝ)
    (x y₀ y : EuclideanSpace ℝ (Fin 3)) : ‖phiFactor ω c x y₀ y‖ ^ 2 ≤ 1 := by
  have hle := norm_phiFactor_le_one hM ω c x y₀ y
  nlinarith [norm_nonneg (phiFactor ω c x y₀ y)]

private lemma star_aBlock_dotProduct_aBlock {M : ℕ} (ω : Fin M → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    star (illuminationABlock ω c x y) ⬝ᵥ illuminationABlock ω c x y =
      ((M : ℝ) / (4 * Real.pi * ‖x - y‖) ^ 2 : ℝ) := by
  rw [star_mul_self_eq_norm_sq]
  have hterm : ∀ m : Fin M, ‖illuminationABlock ω c x y m‖ ^ 2 =
      ((4 * Real.pi * ‖x - y‖) ^ 2)⁻¹ := fun m ↦ by
    rw [illuminationABlock_apply, norm_mul, norm_div, norm_one,
      Complex.norm_exp_I_mul_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), one_div, mul_one, inv_pow]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_inv,
    Complex.ofReal_pow]

private lemma star_uVec_dotProduct_aBlock {M : ℕ} (hM : 0 < M) (ω₁ Δω c θ₀ : ℝ)
    (x y₀ y : EuclideanSpace ℝ (Fin 3)) :
    star (uVec ω₁ Δω c θ₀ x y₀ M) ⬝ᵥ
        illuminationABlock (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y =
      (Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) * ((Real.sqrt M : ℝ) : ℂ) /
          ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) *
        phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y₀ y := by
  have hsqrt : ((Real.sqrt M : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hM))
  have hsqrt_sq : ((Real.sqrt M : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = (M : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M)]; simp
  rw [dotProduct, phiFactor_def]
  have hsum : ∑ m : Fin M, star (uVec ω₁ Δω c θ₀ x y₀ M m) *
        illuminationABlock (fun k : Fin M ↦ uniformFreq ω₁ Δω k.val) c x y m =
      ∑ m : Fin M, (Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) /
          (((Real.sqrt M : ℝ) : ℂ) * ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ))) *
        Complex.exp (Complex.I *
          ((uniformFreq ω₁ Δω m.val * (2 * (‖x - y‖ - ‖x - y₀‖) / c) : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [uVec_apply, illuminationABlock_apply, star_mul, star_div₀, star_exp_I_mul_ofReal,
      star_exp_I_mul_ofReal, Complex.star_def, Complex.conj_ofReal]
    have hexp : Complex.exp (-Complex.I * ((2 * uniformFreq ω₁ Δω m.val * ‖x - y₀‖ / c : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω m.val * ‖x - y‖ / c : ℝ) : ℂ)) =
        Complex.exp (Complex.I *
          ((uniformFreq ω₁ Δω m.val * (2 * (‖x - y‖ - ‖x - y₀‖) / c) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring
  change ∑ m : Fin M, star (uVec ω₁ Δω c θ₀ x y₀ M m) *
      illuminationABlock (fun k : Fin M ↦ uniformFreq ω₁ Δω k.val) c x y m = _
  rw [hsum, ← Finset.mul_sum]
  have hcoeff : Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) /
        (((Real.sqrt M : ℝ) : ℂ) * ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) =
      (Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) * ((Real.sqrt M : ℝ) : ℂ) /
        ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) * (1 / (M : ℂ)) := by
    rw [← hsqrt_sq]; field_simp [hsqrt]
  rw [hcoeff, mul_assoc]

private lemma star_aBlock_mul_vecMulVec_uVec {M : ℕ} (hM : 0 < M)
    (ω₁ Δω c θ₀ : ℝ) (x y₀ y : EuclideanSpace ℝ (Fin 3)) :
    star (illuminationABlock (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y) ⬝ᵥ
        Matrix.vecMulVec (uVec ω₁ Δω c θ₀ x y₀ M) (star (uVec ω₁ Δω c θ₀ x y₀ M)) *ᵥ
          illuminationABlock (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y =
      ((M : ℝ) / (4 * Real.pi * ‖x - y‖) ^ 2 *
        ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y₀ y‖ ^ 2 : ℝ) := by
  let a := illuminationABlock (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y
  let u := uVec ω₁ Δω c θ₀ x y₀ M
  have h1 : star a ⬝ᵥ Matrix.vecMulVec u (star u) *ᵥ a = (star (star u ⬝ᵥ a)) * (star u ⬝ᵥ a) := by
    rw [vecMulVec_star_mulVec, dotProduct_smul, smul_eq_mul]
    have hcomm : star a ⬝ᵥ u = star (star u ⬝ᵥ a) := by simp [dotProduct, mul_comm]
    rw [hcomm, mul_comm]
  rw [h1, Complex.star_def, Complex.conj_mul', star_uVec_dotProduct_aBlock hM,
    ← Complex.ofReal_pow, norm_mul, norm_div, norm_mul, norm_exp_neg_I_mul_ofReal, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg M),
    Real.norm_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]

private lemma aBlock_at_target {M : ℕ} (ω₁ Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    illuminationABlock (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y₀ =
      (((Real.sqrt M : ℝ) : ℂ) * Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) /
          ((4 * Real.pi * ‖x - y₀‖ : ℝ) : ℂ)) • uVec ω₁ Δω c θ₀ x y₀ M := by
  ext m; rw [illuminationABlock_apply, Pi.smul_apply, uVec_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos M with rfl | hM; · exact Fin.elim0 m
  have hsqrt : ((Real.sqrt M : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hM))
  have hexp : Complex.exp (-(Complex.I * ((θ₀ / 2 : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  field_simp [hsqrt]; rw [hexp]

private lemma bBlock_at_target {M : ℕ} (Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) :
    illuminationBBlock M Δω c x y₀ =
      (((Real.sqrt M : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) /
          ((4 * Real.pi * ‖x - y₀‖ : ℝ) : ℂ)) • vVec Δω c θ₀ x y₀ M := by
  ext m; rw [illuminationBBlock_apply, Pi.smul_apply, vVec_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos M with rfl | hM; · exact Fin.elim0 m
  have hsqrt : ((Real.sqrt M : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hM))
  have hexp : Complex.exp (Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((θ₀ / 2 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  field_simp [hsqrt]; rw [hexp]

/-- Exact subspace decomposition formula for `imagingFunctionalF` on single-target Born data
across any per-block unitary SVD `(U, σ, V)`. -/
theorem imagingFunctionalF_eq_sum_phi_of_svd {M N : ℕ} (hM : 0 < M)
    (ω₁ Δω c ε θ₀ : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hρ₀_polar : ρ₀ = (‖ρ₀‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) {U V : Fin N → Matrix.unitaryGroup (Fin M) ℂ}
    {σ : Fin N → Fin M → ℝ} (hσ_nonneg : ∀ n i, 0 ≤ σ n i) (hσ_anti : ∀ n, Antitone (σ n))
    (hD : ∀ n, pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀) =
        (U n : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ n i : ℂ)) *
          (V n : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    imagingFunctionalF U σ ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y =
      (1 / (‖ρ₀‖ : ℂ)) * ((1 / (N : ℂ)) * ∑ n : Fin N,
        (1 / (ε : ℂ) - (1 / (ε : ℂ) - 1) *
          ((‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2 : ℝ) : ℂ)) *
          (((‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2 : ℝ) : ℂ))) := by
  let ωVec : Fin M → ℝ := fun m ↦ uniformFreq ω₁ Δω m.val
  rw [imagingFunctionalF_eq_sum]
  have hsum :
      ∑ n : Fin N, star (illuminationA ωVec c x y n) ⬝ᵥ
          ((U n : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (regSingularDiagInv ε 1 (σ n)) *
            (U n : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ illuminationA ωVec c x y n =
        ∑ n : Fin N, (1 / (‖ρ₀‖ : ℂ)) * ((1 / (ε : ℂ) - (1 / (ε : ℂ) - 1) *
            ((‖phiFactor ωVec c (x n) y₀ y‖ ^ 2 : ℝ) : ℂ)) *
            (((‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2 : ℝ) : ℂ))) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    let σ₀ := targetSingularValue M ρ₀ (x n) y₀
    have hσ₀_pos : 0 < σ₀ := targetSingularValue_pos hM hρ₀ (hx n)
    have hDn := (pronyBlock_bornSingleTarget ω₁ Δω c θ₀ hρ₀_polar (x n) y₀).symm.trans (hD n)
    have hreg := rankOne_svd_regInv_left hM ε hσ₀_pos
      (star_uVec_dotProduct_uVec hM ω₁ Δω c θ₀ (x n) y₀)
      (star_vVec_dotProduct_vVec hM Δω c θ₀ (x n) y₀) (hσ_nonneg n) (hσ_anti n) hDn
    rw [illuminationA_apply, hreg, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, star_aBlock_dotProduct_aBlock, star_aBlock_mul_vecMulVec_uVec hM]
    have hM' : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hM.ne')
    have hnormρ : (‖ρ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hρ₀)
    have hpi : (4 * (Real.pi : ℂ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hr₀ : (‖x n - y₀‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx n)))
    simp only [σ₀, targetSingularValue_def]; push_cast
    by_cases hy : x n = y
    · have hzero : ‖x n - y‖ = 0 := by simp [hy]
      simp [hzero]
    · have hry : (‖x n - y‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
      field_simp [hM', hnormρ, hpi, hr₀, hry]; ring
  rw [hsum, ← Finset.mul_sum]; ring

/-- Exact subspace decomposition formula for `imagingFunctionalFOfData`. -/
theorem imagingFunctionalFOfData_eq_sum_phi {M N : ℕ} (hM : 0 < M)
    (ω₁ Δω c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) :
    imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y =
      (1 / (‖ρ₀‖ : ℂ)) * ((1 / (N : ℂ)) * ∑ n : Fin N,
        (1 / (ε : ℂ) - (1 / (ε : ℂ) - 1) *
          ((‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2 : ℝ) : ℂ)) *
          (((‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2 : ℝ) : ℂ))) :=
  imagingFunctionalF_eq_sum_phi_of_svd hM ω₁ Δω c ε (targetPhase ρ₀) hρ₀
    (polar_repr_targetPhase ρ₀) x y₀ y hx (fun _ ↦ svdSingularValues_nonneg _)
    (fun _ ↦ svdSingularValues_antitone _) (fun _ ↦ svd_eq_mul_diagonal_mul_conjTranspose _)

/-- Real coercion form of `imagingFunctionalF_eq_sum_phi_of_svd`. -/
theorem imagingFunctionalF_eq_ofReal_of_svd {M N : ℕ} (hM : 0 < M)
    (ω₁ Δω c ε θ₀ : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hρ₀_polar : ρ₀ = (‖ρ₀‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) {U V : Fin N → Matrix.unitaryGroup (Fin M) ℂ}
    {σ : Fin N → Fin M → ℝ} (hσ_nonneg : ∀ n i, 0 ≤ σ n i) (hσ_anti : ∀ n, Antitone (σ n))
    (hD : ∀ n, pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀) =
        (U n : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ n i : ℂ)) *
          (V n : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    imagingFunctionalF U σ ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y =
      ((1 / ‖ρ₀‖ * ((1 / (N : ℝ)) * ∑ n : Fin N,
        (1 / ε - (1 / ε - 1) *
          ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2) *
          (‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)) : ℝ) : ℂ) := by
  rw [imagingFunctionalF_eq_sum_phi_of_svd hM ω₁ Δω c ε θ₀ hρ₀ hρ₀_polar x y₀ y hx
    hσ_nonneg hσ_anti hD]; push_cast; rfl

/-- Real coercion form of `imagingFunctionalFOfData_eq_sum_phi`. -/
theorem imagingFunctionalFOfData_eq_ofReal {M N : ℕ} (hM : 0 < M)
    (ω₁ Δω c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) :
    imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y =
      ((1 / ‖ρ₀‖ * ((1 / (N : ℝ)) * ∑ n : Fin N,
        (1 / ε - (1 / ε - 1) *
          ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2) *
          (‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)) : ℝ) : ℂ) := by
  rw [imagingFunctionalFOfData_eq_sum_phi hM ω₁ Δω c ε hρ₀ x y₀ y hx]; push_cast; rfl

/-- `imagingFunctionalFOfData` is real-valued on single-target Born data. -/
theorem imagingFunctionalFOfData_im_zero {M N : ℕ} (hM : 0 < M)
    (ω₁ Δω c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) :
    (imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y).im = 0 := by
  rw [imagingFunctionalFOfData_eq_ofReal hM ω₁ Δω c ε hρ₀ x y₀ y hx, Complex.ofReal_im]

/-- Positivity of `(imagingFunctionalFOfData ...).re` away from sensor locations for `ε > 0`. -/
theorem imagingFunctionalFOfData_re_pos {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c : ℝ) {ε : ℝ} (hε : 0 < ε) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) (hy : ∀ n, x n ≠ y) :
    0 < (imagingFunctionalFOfData
      (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
      ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y).re := by
  rw [imagingFunctionalFOfData_eq_ofReal hM ω₁ Δω c ε hρ₀ x y₀ y hx, Complex.ofReal_re]
  refine mul_pos (one_div_pos.mpr (norm_pos_iff.mpr hρ₀))
    (mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hN)) ?_)
  refine Finset.sum_pos (fun n _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hPhi : ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2 ≤ 1 :=
    norm_sq_phiFactor_le_one hM _ c (x n) y₀ y
  have hfac : 0 < 1 / ε - (1 / ε - 1) *
      ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2 := by
    let s := ‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y‖ ^ 2
    have hs_nonneg : 0 ≤ s := sq_nonneg _
    change 0 < 1 / ε - (1 / ε - 1) * s
    rw [show 1 / ε - (1 / ε - 1) * s = (1 - s) / ε + s by ring]
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hspos
    · rw [← hs0, sub_zero, add_zero]; exact one_div_pos.mpr hε
    · have h1 : 0 ≤ (1 - s) / ε := div_nonneg (sub_nonneg.mpr hPhi) hε.le; linarith
  exact mul_pos hfac (div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx n))))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy n)))))

/-- At the target position `y = y₀`, `imagingFunctionalF` evaluates to `1 / ‖ρ₀‖`. -/
theorem imagingFunctionalF_at_target_of_svd {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c ε θ₀ : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hρ₀_polar : ρ₀ = (‖ρ₀‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) {U V : Fin N → Matrix.unitaryGroup (Fin M) ℂ}
    {σ : Fin N → Fin M → ℝ} (hσ_nonneg : ∀ n i, 0 ≤ σ n i) (hσ_anti : ∀ n, Antitone (σ n))
    (hD : ∀ n, pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀) =
        (U n : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ n i : ℂ)) *
          (V n : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    imagingFunctionalF U σ ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y₀ =
      ((‖ρ₀‖ : ℂ)⁻¹) := by
  rw [imagingFunctionalF_eq_sum_phi_of_svd hM ω₁ Δω c ε θ₀ hρ₀ hρ₀_polar x y₀ y₀ hx
    hσ_nonneg hσ_anti hD]
  have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hN.ne')
  have hterm : ∀ n : Fin N, (1 / (ε : ℂ) - (1 / (ε : ℂ) - 1) *
        ((‖phiFactor (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c (x n) y₀ y₀‖ ^ 2 : ℝ) : ℂ)) *
      ((‖x n - y₀‖ ^ 2 / ‖x n - y₀‖ ^ 2 : ℝ) : ℂ) = 1 := fun n ↦ by
    have hr₀ : ‖x n - y₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx n))
    rw [phiFactor_at_target hM, norm_one, one_pow, Complex.ofReal_one, mul_one,
      sub_sub_cancel, div_self (pow_ne_zero 2 hr₀), Complex.ofReal_one, mul_one]
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n]; simp [hN']

/-- At the target position `y = y₀`, `imagingFunctionalFOfData` evaluates to `1 / ‖ρ₀‖`. -/
theorem imagingFunctionalFOfData_at_target {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) :
    imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y₀ = ((‖ρ₀‖ : ℂ)⁻¹) :=
  imagingFunctionalF_at_target_of_svd hM hN ω₁ Δω c ε (targetPhase ρ₀) hρ₀
    (polar_repr_targetPhase ρ₀) x y₀ hx (fun _ ↦ svdSingularValues_nonneg _)
    (fun _ ↦ svdSingularValues_antitone _) (fun _ ↦ svd_eq_mul_diagonal_mul_conjTranspose _)

/-- At the target position `y = y₀`, `1 / F_ε(y₀) = ‖ρ₀‖` for any unitary SVD. -/
theorem inv_imagingFunctionalF_at_target_of_svd {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c ε θ₀ : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hρ₀_polar : ρ₀ = (‖ρ₀‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) {U V : Fin N → Matrix.unitaryGroup (Fin M) ℂ}
    {σ : Fin N → Fin M → ℝ} (hσ_nonneg : ∀ n i, 0 ≤ σ n i) (hσ_anti : ∀ n, Antitone (σ n))
    (hD : ∀ n, pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀) =
        (U n : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ n i : ℂ)) *
          (V n : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    1 / imagingFunctionalF U σ ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y₀ =
      (‖ρ₀‖ : ℂ) := by
  rw [imagingFunctionalF_at_target_of_svd hM hN ω₁ Δω c ε θ₀ hρ₀ hρ₀_polar x y₀ hx
    hσ_nonneg hσ_anti hD, one_div, inv_inv]

/-- At the target position `y = y₀`, `1 / F_ε(y₀) = ‖ρ₀‖` for `imagingFunctionalFOfData`. -/
theorem inv_imagingFunctionalFOfData_at_target {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) :
    1 / imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y₀ = (‖ρ₀‖ : ℂ) := by
  rw [imagingFunctionalFOfData_at_target hM hN ω₁ Δω c ε hρ₀ x y₀ hx, one_div, inv_inv]

/-- Exact target evaluation `R_ε(y₀) = exp (-i * θ₀) / ‖ρ₀‖` for any per-block unitary SVD
`(U, σ, V)` of the single-target Born Prony blocks. -/
theorem imagingFunctionalR_at_target_of_svd {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c ε θ₀ : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hρ₀_polar : ρ₀ = (‖ρ₀‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) {U V : Fin N → Matrix.unitaryGroup (Fin M) ℂ}
    {σ : Fin N → Fin M → ℝ} (hσ_nonneg : ∀ n i, 0 ≤ σ n i) (hσ_anti : ∀ n, Antitone (σ n))
    (hD : ∀ n, pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀) =
        (U n : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ n i : ℂ)) *
          (V n : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    imagingFunctionalR U σ V ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) Δω c x y₀ =
      Complex.exp (-Complex.I * (θ₀ : ℂ)) / (‖ρ₀‖ : ℂ) := by
  rw [imagingFunctionalR_eq_sum]
  have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hN.ne')
  have hterm :
      ∀ n : Fin N, star (illuminationB Δω c x y₀ n) ⬝ᵥ
          ((V n : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (regSingularDiagInv ε 1 (σ n)) *
            (U n : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ
            illuminationA (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y₀ n =
        Complex.exp (-Complex.I * (θ₀ : ℂ)) / (‖ρ₀‖ : ℂ) := by
    intro n; let σ₀ := targetSingularValue M ρ₀ (x n) y₀
    have hσ₀_pos : 0 < σ₀ := targetSingularValue_pos hM hρ₀ (hx n)
    have hDn := (pronyBlock_bornSingleTarget ω₁ Δω c θ₀ hρ₀_polar (x n) y₀).symm.trans (hD n)
    have hv := star_vVec_dotProduct_vVec hM Δω c θ₀ (x n) y₀
    have hreg := rankOne_svd_regInv_right_mulVec hM ε hσ₀_pos
      (star_uVec_dotProduct_uVec hM ω₁ Δω c θ₀ (x n) y₀) hv (hσ_nonneg n) (hσ_anti n) hDn
    rw [illuminationA_apply, illuminationB_apply, aBlock_at_target, bBlock_at_target,
      Matrix.mulVec_smul, hreg, smul_smul, dotProduct_smul, star_smul, smul_dotProduct, hv,
      smul_eq_mul, smul_eq_mul, mul_one, Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.star_def, star_exp_I_mul_ofReal]
    have hsqrt_sq : ((Real.sqrt M : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = (M : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M)]; simp
    have hphase : Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) = Complex.exp (-Complex.I * (θ₀ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hM' : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hM.ne')
    have hnormρ : (‖ρ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hρ₀)
    have hpi : (4 * (Real.pi : ℂ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hr₀ : (‖x n - y₀‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx n)))
    calc (((Real.sqrt M : ℝ) : ℂ) * Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) /
            ((4 * Real.pi * ‖x n - y₀‖ : ℝ) : ℂ)) * (σ₀⁻¹ : ℂ) *
          (((Real.sqrt M : ℝ) : ℂ) * Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) /
            ((4 * Real.pi * ‖x n - y₀‖ : ℝ) : ℂ))
        = ((M : ℂ) * Complex.exp (-Complex.I * (θ₀ : ℂ)) /
            ((4 * Real.pi * ‖x n - y₀‖ : ℝ) : ℂ) ^ 2) *
          ((targetSingularValue M ρ₀ (x n) y₀ : ℂ)⁻¹) := by
            rw [mul_assoc _ (σ₀⁻¹ : ℂ) _, ← hsqrt_sq, ← hphase]; ring
      _ = Complex.exp (-Complex.I * (θ₀ : ℂ)) / (‖ρ₀‖ : ℂ) := by
          simp only [targetSingularValue_def]; push_cast; field_simp [hM', hnormρ, hpi, hr₀]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_div, ← mul_assoc, inv_mul_cancel₀ hN', one_mul]

/-- Exact target evaluation `R_ε(y₀) = exp (-i * targetPhase ρ₀) / ‖ρ₀‖` for
`imagingFunctionalROfData`. -/
theorem imagingFunctionalROfData_at_target {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) :
    imagingFunctionalROfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) Δω c x y₀ =
      Complex.exp (-Complex.I * (targetPhase ρ₀ : ℂ)) / (‖ρ₀‖ : ℂ) :=
  imagingFunctionalR_at_target_of_svd hM hN ω₁ Δω c ε (targetPhase ρ₀) hρ₀
    (polar_repr_targetPhase ρ₀) x y₀ hx (fun _ ↦ svdSingularValues_nonneg _)
    (fun _ ↦ svdSingularValues_antitone _) (fun _ ↦ svd_eq_mul_diagonal_mul_conjTranspose _)

/-- Recovery of complex reflectivity (`1 / R_ε(y₀) = ρ₀`) at a single point target `y₀` for
any per-block unitary SVD `(U, σ, V)`. -/
theorem inv_imagingFunctionalR_target_of_svd {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c ε θ₀ : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hρ₀_polar : ρ₀ = (‖ρ₀‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) {U V : Fin N → Matrix.unitaryGroup (Fin M) ℂ}
    {σ : Fin N → Fin M → ℝ} (hσ_nonneg : ∀ n i, 0 ≤ σ n i) (hσ_anti : ∀ n, Antitone (σ n))
    (hD : ∀ n, pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀) =
        (U n : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (σ n i : ℂ)) *
          (V n : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    1 / imagingFunctionalR U σ V ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) Δω c x y₀ =
      ρ₀ := by
  have hexp :
      (Complex.exp (-Complex.I * (θ₀ : ℂ)))⁻¹ = Complex.exp (Complex.I * (θ₀ : ℂ)) := by
    rw [← Complex.exp_neg, neg_mul, neg_neg]
  rw [imagingFunctionalR_at_target_of_svd hM hN ω₁ Δω c ε θ₀ hρ₀ hρ₀_polar x y₀ hx
    hσ_nonneg hσ_anti hD, one_div_div, div_eq_mul_inv, hexp, ← hρ₀_polar]

/-- Recovery of complex reflectivity (`1 / R_ε(y₀) = ρ₀`) for `imagingFunctionalROfData`. -/
theorem inv_imagingFunctionalROfData_target {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ω₁ Δω c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) :
    1 / imagingFunctionalROfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) Δω c x y₀ = ρ₀ :=
  inv_imagingFunctionalR_target_of_svd hM hN ω₁ Δω c ε (targetPhase ρ₀) hρ₀
    (polar_repr_targetPhase ρ₀) x y₀ hx (fun _ ↦ svdSingularValues_nonneg _)
    (fun _ ↦ svdSingularValues_antitone _) (fun _ ↦ svd_eq_mul_diagonal_mul_conjTranspose _)

/-- Non-degenerate 3D SAR configuration witness (`M = 2`, `N = 2`, target at `(1, 1, 0)` with
complex reflectivity `3.4 * I`, linear flight path at `y = 3550`, `z = 7300`) showing joint
satisfiability of the standing hypotheses and exact recovery of both `‖ρ₀‖` and `ρ₀`. -/
theorem intendedDomain_born_reflectivity_witness :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(-65 : ℝ), 3550, 7300], WithLp.toLp 2 ![(65 : ℝ), 3550, 7300]]
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 1, 0]
    let ρ₀ : ℂ := ((34 / 10 : ℝ) : ℂ) * Complex.I
    let D := fun n ↦
      pronyBlock 2 (bornSingleTargetData (uniformFreq 9.6e9 3.11e7) 3e8 ρ₀ (x n) y₀)
    1 / imagingFunctionalFOfData D 1e-8 1 (fun m : Fin 2 ↦ uniformFreq 9.6e9 3.11e7 m.val)
        3e8 x y₀ = (‖ρ₀‖ : ℂ) ∧
      1 / imagingFunctionalROfData D 1e-8 1 (fun m : Fin 2 ↦ uniformFreq 9.6e9 3.11e7 m.val)
        3.11e7 3e8 x y₀ = ρ₀ := by
  intro x y₀ ρ₀ D
  have hρ₀ : ρ₀ ≠ 0 := by
    dsimp [ρ₀]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) Complex.I_ne_zero
  have hx : ∀ n : Fin 2, x n ≠ y₀ := by
    intro n h
    have hz := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) h) 2
    fin_cases n <;> norm_num [x, y₀] at hz
  exact ⟨inv_imagingFunctionalFOfData_at_target (by decide) (by decide)
      9.6e9 3.11e7 3e8 1e-8 hρ₀ x y₀ hx,
    inv_imagingFunctionalROfData_target (by decide) (by decide)
      9.6e9 3.11e7 3e8 1e-8 hρ₀ x y₀ hx⟩

end SingleTargetRecovery

end Papers.arxiv_2112_12270
