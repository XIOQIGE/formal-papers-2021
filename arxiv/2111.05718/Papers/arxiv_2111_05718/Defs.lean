module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junchao Chen, Bao-Feng Feng, "General
   bright and dark soliton solutions to the massive Thirring model via KP hierarchy reductions",
   arXiv:2111.05718 (v1), https://arxiv.org/abs/2111.05718. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HirotaBilinear
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for the Massive Thirring Model and KP Hierarchy Tau Functions

This module defines the massive Thirring (MT) model in light-cone and laboratory coordinates,
its zero-curvature Lax pair, its bilinear equations under vanishing and nonvanishing boundary
conditions, the two-component KP-Toda tau functions for multi-bright solitons, and the extended
KP Gram determinant tau functions for multi-dark solitons.

## Main declarations

* `Papers.arxiv_2111_05718.IsMTSolution`, `Papers.arxiv_2111_05718.IsMTLabSolution`,
  `Papers.arxiv_2111_05718.laxU`, `Papers.arxiv_2111_05718.laxV`,
  `Papers.arxiv_2111_05718.IsZeroCurvature`
* `Papers.arxiv_2111_05718.bilinearD`, `Papers.arxiv_2111_05718.bilinearD₁`,
  `Papers.arxiv_2111_05718.bilinearD₂`
* `Papers.arxiv_2111_05718.IsMTBrightBilinear`, `Papers.arxiv_2111_05718.IsMTDarkBilinear`
* `Papers.arxiv_2111_05718.brightTauF`, `Papers.arxiv_2111_05718.brightTauG`,
  `Papers.arxiv_2111_05718.brightTauGB`
* `Papers.arxiv_2111_05718.multiBrightF`, `Papers.arxiv_2111_05718.multiBrightFStar`,
  `Papers.arxiv_2111_05718.multiBrightG`, `Papers.arxiv_2111_05718.multiBrightH`
* `Papers.arxiv_2111_05718.kpTau`, `Papers.arxiv_2111_05718.multiDarkF`,
  `Papers.arxiv_2111_05718.multiDarkFStar`, `Papers.arxiv_2111_05718.multiDarkG`,
  `Papers.arxiv_2111_05718.multiDarkH`, `Papers.arxiv_2111_05718.DarkConstraint`

## Source correspondence

* `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`):
  - `\label{MTa}`, `\label{MTb}` -> `IsMTSolution`
  - `\label{matrix-MT}` -> `laxU`, `laxV`, `IsZeroCurvature`
  - `\label{MTLa}`, `\label{MTLb}` -> `IsMTLabSolution`, `toLabCoords`, `fromLabCoords`
  - `\label{bt_tran1}`, `\label{MTbtBL1}`--`\label{MTbtBL4}` -> `IsMTBrightBilinear`
  - Section 2.2 (lines 170--211) -> `brightTauF`, `brightTauG`, `brightTauGB`
  - `\label{multi-bright-sol-theorem-01}`, `\label{multi-bright-sol-theorem-02}` ->
    `multiBrightF`, `multiBrightFStar`, `multiBrightG`, `multiBrightH`, `multiBrightU`,
    `multiBrightV`
  - `\label{var_tran1}`, `\label{MTdkBL1}`--`\label{MTdkBL4}` -> `IsMTDarkBilinear`
  - `\label{KP-tau}` -> `kpTau`
  - `\label{multi-dark-sol-theorem-01}`--`\label{constraint-condition}` ->
    `multiDarkF`, `multiDarkFStar`, `multiDarkG`, `multiDarkH`, `multiDarkU`, `multiDarkV`,
    `DarkConstraint`

## Formalization notes

See `Papers/arxiv_2111_05718/README.md` (`## Formalization Notes`) for minor source
discrepancies verified in `Bilinearization.lean`, `BrightDynamicsAdvanced.lean`,
`DarkDynamicsAdvanced.lean`, and `DarkAlgebraicAndTwoSoliton.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2111_05718

open Complex Matrix

/-! ### 1. Massive Thirring model, Lax pair, and laboratory coordinates -/

/-- A pair of complex fields `(u, v)` on `ℝ × ℝ` solves the massive Thirring (MT) model in
light-cone coordinates with coupling `σ : ℝ` (`σ = ±1`) if `u` is differentiable in `x`,
`v` is differentiable in `t`, and
`i u_x + v + σ u |v|^2 = 0` and `i v_t + u + σ v |u|^2 = 0` everywhere. -/
def IsMTSolution (σ : ℝ) (u v : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun s ↦ u s t) x ∧
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧
    I * deriv (fun s ↦ u s t) x + v x t + (σ : ℂ) * u x t * (normSq (v x t) : ℂ) = 0 ∧
    I * deriv (fun s ↦ v x s) t + u x t + (σ : ℂ) * v x t * (normSq (u x t) : ℂ) = 0

/-- A pair of complex fields `(U, V)` on `ℝ × ℝ` solves the massive Thirring model in
laboratory coordinates `(X, T)` (`X = x + t`, `T = x - t`) with coupling `σ : ℝ` if `U` and `V`
are partially differentiable in `X` and `T` and satisfy
`i (U_T + U_X) + V + σ U |V|^2 = 0` and `i (V_X - V_T) + U + σ V |U|^2 = 0` everywhere. -/
def IsMTLabSolution (σ : ℝ) (U V : ℝ → ℝ → ℂ) : Prop :=
  ∀ X T : ℝ,
    DifferentiableAt ℝ (fun s ↦ U s T) X ∧
    DifferentiableAt ℝ (fun s ↦ U X s) T ∧
    DifferentiableAt ℝ (fun s ↦ V s T) X ∧
    DifferentiableAt ℝ (fun s ↦ V X s) T ∧
    I * (deriv (fun s ↦ U X s) T + deriv (fun s ↦ U s T) X) + V X T +
      (σ : ℂ) * U X T * (normSq (V X T) : ℂ) = 0 ∧
    I * (deriv (fun s ↦ V s T) X - deriv (fun s ↦ V X s) T) + U X T +
      (σ : ℂ) * V X T * (normSq (U X T) : ℂ) = 0

/-- Coordinate transformation from light-cone `(x, t)` to laboratory `(X, T)` coordinates,
where `X = x + t` and `T = x - t`. -/
noncomputable def toLabCoords (u : ℝ → ℝ → ℂ) (X T : ℝ) : ℂ :=
  u ((X + T) / 2) ((X - T) / 2)

@[simp]
lemma toLabCoords_apply (u : ℝ → ℝ → ℂ) (X T : ℝ) :
    toLabCoords u X T = u ((X + T) / 2) ((X - T) / 2) := rfl

/-- Coordinate transformation from laboratory `(X, T)` to light-cone `(x, t)` coordinates. -/
def fromLabCoords (U : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  U (x + t) (x - t)

@[simp]
lemma fromLabCoords_apply (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    fromLabCoords U x t = U (x + t) (x - t) := rfl

/-- Spatial Lax matrix `U(x, t; λ)` of the massive Thirring model. -/
noncomputable def laxU (σ : ℝ) (lam : ℂ) (v : ℝ → ℝ → ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(I / 2) * (lam ^ 2 - (σ : ℂ) * v x t * star (v x t))
    | 0, 1 => -(I / 2) * (2 * lam * v x t)
    | 1, 0 => -(I / 2) * (2 * lam * (σ : ℂ) * star (v x t))
    | 1, 1 => -(I / 2) * (-lam ^ 2 + (σ : ℂ) * v x t * star (v x t))

lemma laxU_apply (σ : ℝ) (lam : ℂ) (v : ℝ → ℝ → ℂ) (x t : ℝ) (i j : Fin 2) :
    laxU σ lam v x t i j = match i, j with
      | 0, 0 => -(I / 2) * (lam ^ 2 - (σ : ℂ) * v x t * star (v x t))
      | 0, 1 => -(I / 2) * (2 * lam * v x t)
      | 1, 0 => -(I / 2) * (2 * lam * (σ : ℂ) * star (v x t))
      | 1, 1 => -(I / 2) * (-lam ^ 2 + (σ : ℂ) * v x t * star (v x t)) := rfl

/-- Temporal Lax matrix `V(x, t; λ)` of the massive Thirring model. -/
noncomputable def laxV (σ : ℝ) (lam : ℂ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(I / 2) * (lam⁻¹ ^ 2 - (σ : ℂ) * u x t * star (u x t))
    | 0, 1 => -(I / 2) * (2 * lam⁻¹ * u x t)
    | 1, 0 => -(I / 2) * (2 * lam⁻¹ * (σ : ℂ) * star (u x t))
    | 1, 1 => -(I / 2) * (-lam⁻¹ ^ 2 + (σ : ℂ) * u x t * star (u x t))

lemma laxV_apply (σ : ℝ) (lam : ℂ) (u : ℝ → ℝ → ℂ) (x t : ℝ) (i j : Fin 2) :
    laxV σ lam u x t i j = match i, j with
      | 0, 0 => -(I / 2) * (lam⁻¹ ^ 2 - (σ : ℂ) * u x t * star (u x t))
      | 0, 1 => -(I / 2) * (2 * lam⁻¹ * u x t)
      | 1, 0 => -(I / 2) * (2 * lam⁻¹ * (σ : ℂ) * star (u x t))
      | 1, 1 => -(I / 2) * (-lam⁻¹ ^ 2 + (σ : ℂ) * u x t * star (u x t)) := rfl

/-- Zero-curvature compatibility condition `U_t - V_x + [U, V] = 0` for a `2 × 2` Lax pair. -/
def IsZeroCurvature (U V : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ x t : ℝ,
    Matrix.of (fun i j ↦ deriv (fun s ↦ U x s i j) t) -
      Matrix.of (fun i j ↦ deriv (fun s ↦ V s t i j) x) +
      (U x t * V x t - V x t * U x t) = 0

/-! ### 2. Bilinear formulations under VBC and NVBC -/

/-- First-order one-variable Hirota bilinear operator `D_x f · g`, specializing the canonical
operator `Hirota.hirotaD1 1` from `PaperLib.Analysis.PDE.HirotaBilinear`. -/
noncomputable abbrev bilinearD (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  Hirota.hirotaD1 1 f g x

/-- First-coordinate Hirota bilinear operator `D_x f · g` for two-variable functions,
specializing `Hirota.hirotaD2 1 0` from `PaperLib.Analysis.PDE.HirotaBilinear`. -/
noncomputable abbrev bilinearD₁ (f g : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Hirota.hirotaD2 1 0 f g x t

/-- Second-coordinate Hirota bilinear operator `D_t f · g` for two-variable functions,
specializing `Hirota.hirotaD2 0 1` from `PaperLib.Analysis.PDE.HirotaBilinear`. -/
noncomputable abbrev bilinearD₂ (f g : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Hirota.hirotaD2 0 1 f g x t

/-- Pointwise evaluation of `bilinearD`. -/
lemma bilinearD_apply (f g : ℝ → ℂ) (x : ℝ) :
    bilinearD f g x = deriv f x * g x - f x * deriv g x :=
  Hirota.hirotaD1_one f g x

/-- Pointwise evaluation of `bilinearD₁`. -/
lemma bilinearD₁_apply (f g : ℝ → ℝ → ℂ) (x t : ℝ) :
    bilinearD₁ f g x t = deriv (fun s ↦ f s t) x * g x t - f x t * deriv (fun s ↦ g s t) x :=
  Hirota.hirotaD2_one_zero f g x t

/-- Pointwise evaluation of `bilinearD₂`. -/
lemma bilinearD₂_apply (f g : ℝ → ℝ → ℂ) (x t : ℝ) :
    bilinearD₂ f g x t = deriv (fun s ↦ f x s) t * g x t - f x t * deriv (fun s ↦ g x s) t :=
  Hirota.hirotaD2_zero_one f g x t

/-- The four Hirota bilinear equations of the massive Thirring model under vanishing boundary
conditions (VBC) for `(f, g, h)` with `u = g / f*` and `v = h / f`. -/
def IsMTBrightBilinear (σ : ℝ) (f g h : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ,
    I * bilinearD₁ g f x t + h x t * star (f x t) = 0 ∧
    I * bilinearD₁ f (fun s r ↦ star (f s r)) x t = -(σ : ℂ) * h x t * star (h x t) ∧
    I * bilinearD₂ h (fun s r ↦ star (f s r)) x t + g x t * f x t = 0 ∧
    I * bilinearD₂ f (fun s r ↦ star (f s r)) x t = (σ : ℂ) * g x t * star (g x t)

/-- The four Hirota bilinear equations of the massive Thirring model under nonvanishing boundary
conditions (NVBC) with background amplitudes `ρ₁, ρ₂ : ℝ` for `(f, g, h)`. -/
def IsMTDarkBilinear (σ ρ₁ ρ₂ : ℝ) (f g h : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ,
    I * bilinearD₁ g f x t - ((ρ₂ : ℂ) / (ρ₁ : ℂ)) * g x t * f x t =
      -((ρ₂ : ℂ) / (ρ₁ : ℂ)) * h x t * star (f x t) ∧
    I * bilinearD₁ f (fun s r ↦ star (f s r)) x t -
      (σ : ℂ) * (ρ₂ : ℂ) ^ 2 * f x t * star (f x t) =
      -(σ : ℂ) * (ρ₂ : ℂ) ^ 2 * h x t * star (h x t) ∧
    I * bilinearD₂ h (fun s r ↦ star (f s r)) x t -
      ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * h x t * star (f x t) =
      -((ρ₁ : ℂ) / (ρ₂ : ℂ)) * g x t * f x t ∧
    I * bilinearD₂ (fun s r ↦ star (f s r)) f x t -
      (σ : ℂ) * (ρ₁ : ℂ) ^ 2 * star (f x t) * f x t =
      -(σ : ℂ) * (ρ₁ : ℂ) ^ 2 * g x t * star (g x t)

/-! ### 3. Two-component KP-Toda tau functions and multi-bright soliton solutions -/

/-- Dispersion phase `ξ_i(x₁, x₋₁) = p_i⁻¹ x₋₁ + p_i x₁ + ξ_{i0}` in the two-component
KP-Toda hierarchy. -/
noncomputable def brightXi (p ξ₀ : ℂ) (x₁ xm₁ : ℝ) : ℂ :=
  (1 / p) * (xm₁ : ℂ) + p * (x₁ : ℂ) + ξ₀

lemma brightXi_apply (p ξ₀ : ℂ) (x₁ xm₁ : ℝ) :
    brightXi p ξ₀ x₁ xm₁ = (1 / p) * (xm₁ : ℂ) + p * (x₁ : ℂ) + ξ₀ := rfl

/-- Wave function `φ_i(n) = p_i^n exp(ξ_i)` in the two-component KP-Toda tau functions. -/
noncomputable def brightPhi (p ξ₀ : ℂ) (n : ℤ) (x₁ xm₁ : ℝ) : ℂ :=
  p ^ n * exp (brightXi p ξ₀ x₁ xm₁)

lemma brightPhi_apply (p ξ₀ : ℂ) (n : ℤ) (x₁ xm₁ : ℝ) :
    brightPhi p ξ₀ n x₁ xm₁ = p ^ n * exp (brightXi p ξ₀ x₁ xm₁) := rfl

/-- Conjugate wave function `φ̄_j(n) = (-p̄_j)^(-n) exp(ξ̄_j)` in the two-component KP-Toda
tau functions. -/
noncomputable def brightPhiBar (pBar ξBar₀ : ℂ) (n : ℤ) (x₁ xm₁ : ℝ) : ℂ :=
  (-pBar) ^ (-n) * exp (brightXi pBar ξBar₀ x₁ xm₁)

lemma brightPhiBar_apply (pBar ξBar₀ : ℂ) (n : ℤ) (x₁ xm₁ : ℝ) :
    brightPhiBar pBar ξBar₀ n x₁ xm₁ = (-pBar) ^ (-n) * exp (brightXi pBar ξBar₀ x₁ xm₁) := rfl

/-- Upper-left `N × N` Gram block `A_n` of the two-component KP-Toda tau functions. -/
noncomputable def brightMatA (N : ℕ) (μ : ℂ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ)
    (n : ℤ) (x₁ xm₁ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    (μ * pBar j / (p i + pBar j)) * (-p i / pBar j) ^ n *
      exp (brightXi (p i) (ξ₀ i) x₁ xm₁ + brightXi (pBar j) (ξBar₀ j) x₁ xm₁)

lemma brightMatA_apply (N : ℕ) (μ : ℂ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ)
    (n : ℤ) (x₁ xm₁ : ℝ) (i j : Fin N) :
    brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁ i j =
      (μ * pBar j / (p i + pBar j)) * (-p i / pBar j) ^ n *
        exp (brightXi (p i) (ξ₀ i) x₁ xm₁ + brightXi (pBar j) (ξBar₀ j) x₁ xm₁) := rfl

/-- Shifted upper-left `N × N` Gram block `A'_n` appearing in `ḡ_{nm}`. -/
noncomputable def brightMatAPrime (N : ℕ) (μ : ℂ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ)
    (n : ℤ) (x₁ xm₁ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    -(μ * p i / (p i + pBar j)) * (-p i / pBar j) ^ n *
      exp (brightXi (p i) (ξ₀ i) x₁ xm₁ + brightXi (pBar j) (ξBar₀ j) x₁ xm₁)

lemma brightMatAPrime_apply (N : ℕ) (μ : ℂ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ)
    (n : ℤ) (x₁ xm₁ : ℝ) (i j : Fin N) :
    brightMatAPrime N μ p pBar ξ₀ ξBar₀ n x₁ xm₁ i j =
      -(μ * p i / (p i + pBar j)) * (-p i / pBar j) ^ n *
        exp (brightXi (p i) (ξ₀ i) x₁ xm₁ + brightXi (pBar j) (ξBar₀ j) x₁ xm₁) := rfl

/-- Lower-right `N × N` Gram block `B_m` of the two-component KP-Toda tau functions. -/
noncomputable def brightMatB (N : ℕ) (ν : ℂ) (q qBar η₀ ηBar₀ : Fin N → ℂ)
    (m : ℤ) (y₁ ym₁ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    (ν / (q i + qBar j)) * (-q i / qBar j) ^ m *
      exp (brightXi (q i) (η₀ i) y₁ ym₁ + brightXi (qBar j) (ηBar₀ j) y₁ ym₁)

lemma brightMatB_apply (N : ℕ) (ν : ℂ) (q qBar η₀ ηBar₀ : Fin N → ℂ)
    (m : ℤ) (y₁ ym₁ : ℝ) (i j : Fin N) :
    brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁ i j =
      (ν / (q i + qBar j)) * (-q i / qBar j) ^ m *
        exp (brightXi (q i) (η₀ i) y₁ ym₁ + brightXi (qBar j) (ηBar₀ j) y₁ ym₁) := rfl

/-- Two-component KP-Toda tau function `f_{nm} = det [[A_n, I], [-I, B_m]]`. -/
noncomputable def brightTauF (N : ℕ) (μ ν : ℂ) (p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ) : ℂ :=
  (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
    (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁)).det

lemma brightTauF_def (N : ℕ) (μ ν : ℂ) (p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ) :
    brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ =
      (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
        (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁)).det := rfl

/-- Two-component KP-Toda bordered tau function `g_{nm}`. -/
noncomputable def brightTauG (N : ℕ) (μ ν : ℂ) (p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ) : ℂ :=
  (fromBlocks
    (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
      (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
    (Matrix.of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦ match r with
      | Sum.inl i => brightPhi (p i) (ξ₀ i) n x₁ xm₁
      | Sum.inr _ => 0)
    (Matrix.of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦ match c with
      | Sum.inl _ => 0
      | Sum.inr j => -brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁)
    0).det

lemma brightTauG_def (N : ℕ) (μ ν : ℂ) (p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ) :
    brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (Matrix.of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦ match r with
          | Sum.inl i => brightPhi (p i) (ξ₀ i) n x₁ xm₁
          | Sum.inr _ => 0)
        (Matrix.of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦ match c with
          | Sum.inl _ => 0
          | Sum.inr j => -brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁)
        0).det := rfl

/-- Two-component KP-Toda bordered tau function `ḡ_{nm}`. -/
noncomputable def brightTauGB (N : ℕ) (μ ν : ℂ) (p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ) : ℂ :=
  (fromBlocks
    (fromBlocks (brightMatAPrime N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
      (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
    (Matrix.of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦ match r with
      | Sum.inl _ => 0
      | Sum.inr i => brightPhi (q i) (η₀ i) m y₁ ym₁)
    (Matrix.of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦ match c with
      | Sum.inl j => -brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁
      | Sum.inr _ => 0)
    0).det

lemma brightTauGB_def (N : ℕ) (μ ν : ℂ) (p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ) :
    brightTauGB N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ =
      (fromBlocks
        (fromBlocks (brightMatAPrime N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (Matrix.of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦ match r with
          | Sum.inl _ => 0
          | Sum.inr i => brightPhi (q i) (η₀ i) m y₁ ym₁)
        (Matrix.of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦ match c with
          | Sum.inl j => -brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁
          | Sum.inr _ => 0)
        0).det := rfl

/-- Reduced multi-bright soliton phase `ξ_i(x, t) = p_i x - p_i⁻¹ t + ξ_{i0}`. -/
noncomputable def multiBrightXi (p ξ₀ : ℂ) (x t : ℝ) : ℂ :=
  p * (x : ℂ) - (1 / p) * (t : ℂ) + ξ₀

lemma multiBrightXi_apply (p ξ₀ : ℂ) (x t : ℝ) :
    multiBrightXi p ξ₀ x t = p * (x : ℂ) - (1 / p) * (t : ℂ) + ξ₀ := rfl

/-- Reduced `N × N` block `A` in the multi-bright soliton determinant `f`. -/
noncomputable def multiBrightMatA (N : ℕ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    (I * p i / (p i + star (p j))) *
      exp (multiBrightXi (p i) (ξ₀ i) x t + star (multiBrightXi (p j) (ξ₀ j) x t))

lemma multiBrightMatA_apply (N : ℕ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) (i j : Fin N) :
    multiBrightMatA N p ξ₀ x t i j =
      (I * p i / (p i + star (p j))) *
        exp (multiBrightXi (p i) (ξ₀ i) x t + star (multiBrightXi (p j) (ξ₀ j) x t)) := rfl

/-- Reduced `N × N` block `A'` in the multi-bright soliton determinants `f^*`, `g`, and `h`. -/
noncomputable def multiBrightMatAPrime (N : ℕ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    -(I * star (p j) / (p i + star (p j))) *
      exp (multiBrightXi (p i) (ξ₀ i) x t + star (multiBrightXi (p j) (ξ₀ j) x t))

lemma multiBrightMatAPrime_apply (N : ℕ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) (i j : Fin N) :
    multiBrightMatAPrime N p ξ₀ x t i j =
      -(I * star (p j) / (p i + star (p j))) *
        exp (multiBrightXi (p i) (ξ₀ i) x t + star (multiBrightXi (p j) (ξ₀ j) x t)) := rfl

/-- Reduced `N × N` block `B` in the multi-bright soliton determinants. -/
noncomputable def multiBrightMatB (N : ℕ) (σ : ℝ) (p α : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    (σ : ℂ) * α i * star (α j) / (star (p i) + p j)

lemma multiBrightMatB_apply (N : ℕ) (σ : ℝ) (p α : Fin N → ℂ) (i j : Fin N) :
    multiBrightMatB N σ p α i j = (σ : ℂ) * α i * star (α j) / (star (p i) + p j) := rfl

/-- Multi-bright soliton tau function `f = det [[A, I], [-I, B]]`. -/
noncomputable def multiBrightF (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  (fromBlocks (multiBrightMatA N p ξ₀ x t) 1 (-1) (multiBrightMatB N σ p α)).det

lemma multiBrightF_def (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiBrightF N σ p α ξ₀ x t =
      (fromBlocks (multiBrightMatA N p ξ₀ x t) 1 (-1) (multiBrightMatB N σ p α)).det := rfl

/-- Conjugate multi-bright soliton tau function `f^* = det [[A', I], [-I, B]]`. -/
noncomputable def multiBrightFStar (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  (fromBlocks (multiBrightMatAPrime N p ξ₀ x t) 1 (-1) (multiBrightMatB N σ p α)).det

lemma multiBrightFStar_def (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiBrightFStar N σ p α ξ₀ x t =
      (fromBlocks (multiBrightMatAPrime N p ξ₀ x t) 1 (-1) (multiBrightMatB N σ p α)).det := rfl

/-- Multi-bright soliton numerator determinant `g` (with prefactor `-i`). -/
noncomputable def multiBrightG (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  -I * (fromBlocks
    (fromBlocks (multiBrightMatAPrime N p ξ₀ x t) 1 (-1) (multiBrightMatB N σ p α))
    (Matrix.of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦ match r with
      | Sum.inl i => exp (multiBrightXi (p i) (ξ₀ i) x t)
      | Sum.inr _ => 0)
    (Matrix.of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦ match c with
      | Sum.inl _ => 0
      | Sum.inr j => star (α j) / p j)
    0).det

lemma multiBrightG_def (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiBrightG N σ p α ξ₀ x t =
      -I * (fromBlocks
        (fromBlocks (multiBrightMatAPrime N p ξ₀ x t) 1 (-1) (multiBrightMatB N σ p α))
        (Matrix.of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦ match r with
          | Sum.inl i => exp (multiBrightXi (p i) (ξ₀ i) x t)
          | Sum.inr _ => 0)
        (Matrix.of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦ match c with
          | Sum.inl _ => 0
          | Sum.inr j => star (α j) / p j)
        0).det := rfl

/-- Multi-bright soliton numerator determinant `h`. -/
noncomputable def multiBrightH (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  (fromBlocks
    (fromBlocks (multiBrightMatAPrime N p ξ₀ x t) 1 (-1) (multiBrightMatB N σ p α))
    (Matrix.of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦ match r with
      | Sum.inl i => exp (multiBrightXi (p i) (ξ₀ i) x t)
      | Sum.inr _ => 0)
    (Matrix.of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦ match c with
      | Sum.inl _ => 0
      | Sum.inr j => -star (α j))
    0).det

lemma multiBrightH_def (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiBrightH N σ p α ξ₀ x t =
      (fromBlocks
        (fromBlocks (multiBrightMatAPrime N p ξ₀ x t) 1 (-1) (multiBrightMatB N σ p α))
        (Matrix.of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦ match r with
          | Sum.inl i => exp (multiBrightXi (p i) (ξ₀ i) x t)
          | Sum.inr _ => 0)
        (Matrix.of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦ match c with
          | Sum.inl _ => 0
          | Sum.inr j => -star (α j))
        0).det := rfl

/-- Multi-bright soliton field `u = g / f^*`. -/
noncomputable def multiBrightU (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  multiBrightG N σ p α ξ₀ x t / multiBrightFStar N σ p α ξ₀ x t

lemma multiBrightU_apply (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiBrightU N σ p α ξ₀ x t =
      multiBrightG N σ p α ξ₀ x t / multiBrightFStar N σ p α ξ₀ x t := rfl

/-- Multi-bright soliton field `v = h / f`. -/
noncomputable def multiBrightV (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  multiBrightH N σ p α ξ₀ x t / multiBrightF N σ p α ξ₀ x t

lemma multiBrightV_apply (N : ℕ) (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiBrightV N σ p α ξ₀ x t =
      multiBrightH N σ p α ξ₀ x t / multiBrightF N σ p α ξ₀ x t := rfl

/-! ### 4. Extended KP tau function and multi-dark soliton solutions -/

/-- Phase `ξ_i` of the extended KP hierarchy with negative flows `x₋₁, t_a, t_b`. -/
noncomputable def kpXi (p a b ξ₀ : ℂ) (x₁ xm₁ ta tb : ℝ) : ℂ :=
  (1 / p) * (xm₁ : ℂ) + p * (x₁ : ℂ) + (1 / (p - a)) * (ta : ℂ) + (1 / (p - b)) * (tb : ℂ) + ξ₀

lemma kpXi_apply (p a b ξ₀ : ℂ) (x₁ xm₁ ta tb : ℝ) :
    kpXi p a b ξ₀ x₁ xm₁ ta tb =
      (1 / p) * (xm₁ : ℂ) + p * (x₁ : ℂ) +
        (1 / (p - a)) * (ta : ℂ) + (1 / (p - b)) * (tb : ℂ) + ξ₀ := rfl

/-- Dual phase `ξ̄_j` of the extended KP hierarchy with negative flows `x₋₁, t_a, t_b`. -/
noncomputable def kpXiBar (pBar a b ξBar₀ : ℂ) (x₁ xm₁ ta tb : ℝ) : ℂ :=
  (1 / pBar) * (xm₁ : ℂ) + pBar * (x₁ : ℂ) +
    (1 / (pBar + a)) * (ta : ℂ) + (1 / (pBar + b)) * (tb : ℂ) + ξBar₀

lemma kpXiBar_apply (pBar a b ξBar₀ : ℂ) (x₁ xm₁ ta tb : ℝ) :
    kpXiBar pBar a b ξBar₀ x₁ xm₁ ta tb =
      (1 / pBar) * (xm₁ : ℂ) + pBar * (x₁ : ℂ) +
        (1 / (pBar + a)) * (ta : ℂ) + (1 / (pBar + b)) * (tb : ℂ) + ξBar₀ := rfl

/-- Factor `φ_i^{nkl} = p_i^n (p_i - a)^k (p_i - b)^l exp(ξ_i)` in the extended KP Gram matrix. -/
noncomputable def kpPhi (p a b ξ₀ : ℂ) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) : ℂ :=
  p ^ n * (p - a) ^ k * (p - b) ^ l * exp (kpXi p a b ξ₀ x₁ xm₁ ta tb)

lemma kpPhi_apply (p a b ξ₀ : ℂ) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpPhi p a b ξ₀ n k l x₁ xm₁ ta tb =
      p ^ n * (p - a) ^ k * (p - b) ^ l * exp (kpXi p a b ξ₀ x₁ xm₁ ta tb) := rfl

/-- Factor `ψ_j^{nkl} = (-p̄_j⁻¹)^n (-(p̄_j + a)⁻¹)^k (-(p̄_j + b)⁻¹)^l exp(ξ̄_j)` in the extended
KP Gram matrix. -/
noncomputable def kpPsi (pBar a b ξBar₀ : ℂ) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) : ℂ :=
  (-1 / pBar) ^ n * (-1 / (pBar + a)) ^ k * (-1 / (pBar + b)) ^ l *
    exp (kpXiBar pBar a b ξBar₀ x₁ xm₁ ta tb)

lemma kpPsi_apply (pBar a b ξBar₀ : ℂ) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpPsi pBar a b ξBar₀ n k l x₁ xm₁ ta tb =
      (-1 / pBar) ^ n * (-1 / (pBar + a)) ^ k * (-1 / (pBar + b)) ^ l *
        exp (kpXiBar pBar a b ξBar₀ x₁ xm₁ ta tb) := rfl

/-- `N × N` Gram determinant tau function `τ_{nkl}` of the extended KP hierarchy. -/
noncomputable def kpTau (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) : ℂ :=
  (Matrix.of fun i j : Fin N ↦
    (if i = j then (1 : ℂ) else 0) +
      (I * p i / (p i + pBar j)) *
        kpPhi (p i) a b (ξ₀ i) n k l x₁ xm₁ ta tb *
        kpPsi (pBar j) a b (ξBar₀ j) n k l x₁ xm₁ ta tb).det

lemma kpTau_def (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb =
      (Matrix.of fun i j : Fin N ↦
        (if i = j then (1 : ℂ) else 0) +
          (I * p i / (p i + pBar j)) *
            kpPhi (p i) a b (ξ₀ i) n k l x₁ xm₁ ta tb *
            kpPsi (pBar j) a b (ξBar₀ j) n k l x₁ xm₁ ta tb).det := rfl

/-- Reduced multi-dark soliton phase
`ξ_i(x, t) = (ρ₂ / (α ρ₁)) p_i x - (ρ₁ α (1 + σ ρ₁ ρ₂) / ρ₂) (t / p_i) + ξ_{i0}`. -/
noncomputable def multiDarkXi (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : ℂ) (x t : ℝ) : ℂ :=
  ((ρ₂ : ℂ) / ((α : ℂ) * (ρ₁ : ℂ))) * p * (x : ℂ) -
    ((ρ₁ : ℂ) * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) / (ρ₂ : ℂ)) *
      ((t : ℂ) / p) + ξ₀

lemma multiDarkXi_apply (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : ℂ) (x t : ℝ) :
    multiDarkXi σ ρ₁ ρ₂ α p ξ₀ x t =
      ((ρ₂ : ℂ) / ((α : ℂ) * (ρ₁ : ℂ))) * p * (x : ℂ) -
        ((ρ₁ : ℂ) * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) / (ρ₂ : ℂ)) *
          ((t : ℂ) / p) + ξ₀ := rfl

/-- Multi-dark soliton Gram determinant `f`. -/
noncomputable def multiDarkF (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  (Matrix.of fun i j : Fin N ↦
    (if i = j then (1 : ℂ) else 0) +
      (I * p i / (p i + star (p j))) *
        exp (multiDarkXi σ ρ₁ ρ₂ α (p i) (ξ₀ i) x t +
          star (multiDarkXi σ ρ₁ ρ₂ α (p j) (ξ₀ j) x t))).det

lemma multiDarkF_def (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiDarkF N σ ρ₁ ρ₂ α p ξ₀ x t =
      (Matrix.of fun i j : Fin N ↦
        (if i = j then (1 : ℂ) else 0) +
          (I * p i / (p i + star (p j))) *
            exp (multiDarkXi σ ρ₁ ρ₂ α (p i) (ξ₀ i) x t +
              star (multiDarkXi σ ρ₁ ρ₂ α (p j) (ξ₀ j) x t))).det := rfl

/-- Conjugate multi-dark soliton Gram determinant `f^*`. -/
noncomputable def multiDarkFStar (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  (Matrix.of fun i j : Fin N ↦
    (if i = j then (1 : ℂ) else 0) -
      (I * star (p j) / (p i + star (p j))) *
        exp (multiDarkXi σ ρ₁ ρ₂ α (p i) (ξ₀ i) x t +
          star (multiDarkXi σ ρ₁ ρ₂ α (p j) (ξ₀ j) x t))).det

lemma multiDarkFStar_def (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiDarkFStar N σ ρ₁ ρ₂ α p ξ₀ x t =
      (Matrix.of fun i j : Fin N ↦
        (if i = j then (1 : ℂ) else 0) -
          (I * star (p j) / (p i + star (p j))) *
            exp (multiDarkXi σ ρ₁ ρ₂ α (p i) (ξ₀ i) x t +
              star (multiDarkXi σ ρ₁ ρ₂ α (p j) (ξ₀ j) x t))).det := rfl

/-- Multi-dark soliton numerator Gram determinant `g`. -/
noncomputable def multiDarkG (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  (Matrix.of fun i j : Fin N ↦
    (if i = j then (1 : ℂ) else 0) +
      (-I * star (p j) / (p i + star (p j))) *
        (-(p i - I * (α : ℂ)) / (star (p j) + I * (α : ℂ))) *
        exp (multiDarkXi σ ρ₁ ρ₂ α (p i) (ξ₀ i) x t +
          star (multiDarkXi σ ρ₁ ρ₂ α (p j) (ξ₀ j) x t))).det

lemma multiDarkG_def (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiDarkG N σ ρ₁ ρ₂ α p ξ₀ x t =
      (Matrix.of fun i j : Fin N ↦
        (if i = j then (1 : ℂ) else 0) +
          (-I * star (p j) / (p i + star (p j))) *
            (-(p i - I * (α : ℂ)) / (star (p j) + I * (α : ℂ))) *
            exp (multiDarkXi σ ρ₁ ρ₂ α (p i) (ξ₀ i) x t +
              star (multiDarkXi σ ρ₁ ρ₂ α (p j) (ξ₀ j) x t))).det := rfl

/-- Multi-dark soliton numerator Gram determinant `h`. -/
noncomputable def multiDarkH (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  (Matrix.of fun i j : Fin N ↦
    (if i = j then (1 : ℂ) else 0) +
      (-I * star (p j) / (p i + star (p j))) *
        (-(p i - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) /
          (star (p j) + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))) *
        exp (multiDarkXi σ ρ₁ ρ₂ α (p i) (ξ₀ i) x t +
          star (multiDarkXi σ ρ₁ ρ₂ α (p j) (ξ₀ j) x t))).det

lemma multiDarkH_def (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiDarkH N σ ρ₁ ρ₂ α p ξ₀ x t =
      (Matrix.of fun i j : Fin N ↦
        (if i = j then (1 : ℂ) else 0) +
          (-I * star (p j) / (p i + star (p j))) *
            (-(p i - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) /
              (star (p j) + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))) *
            exp (multiDarkXi σ ρ₁ ρ₂ α (p i) (ξ₀ i) x t +
              star (multiDarkXi σ ρ₁ ρ₂ α (p j) (ξ₀ j) x t))).det := rfl

/-- Background carrier wave `exp(i (1 + σ ρ₁ ρ₂) ((ρ₂/ρ₁) x + (ρ₁/ρ₂) t))` for NVBC solutions. -/
noncomputable def multiDarkPhase (σ ρ₁ ρ₂ : ℝ) (x t : ℝ) : ℂ :=
  exp (I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) *
    (((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (x : ℂ) + ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (t : ℂ)))

lemma multiDarkPhase_apply (σ ρ₁ ρ₂ : ℝ) (x t : ℝ) :
    multiDarkPhase σ ρ₁ ρ₂ x t =
      exp (I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) *
        (((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (x : ℂ) + ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (t : ℂ))) := rfl

/-- Multi-dark soliton field `u = ρ₁ (g / f^*) exp(...)`. -/
noncomputable def multiDarkU (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  (ρ₁ : ℂ) * (multiDarkG N σ ρ₁ ρ₂ α p ξ₀ x t / multiDarkFStar N σ ρ₁ ρ₂ α p ξ₀ x t) *
    multiDarkPhase σ ρ₁ ρ₂ x t

lemma multiDarkU_apply (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiDarkU N σ ρ₁ ρ₂ α p ξ₀ x t =
      (ρ₁ : ℂ) * (multiDarkG N σ ρ₁ ρ₂ α p ξ₀ x t / multiDarkFStar N σ ρ₁ ρ₂ α p ξ₀ x t) *
        multiDarkPhase σ ρ₁ ρ₂ x t := rfl

/-- Multi-dark soliton field `v = ρ₂ (h / f) exp(...)`. -/
noncomputable def multiDarkV (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) : ℂ :=
  (ρ₂ : ℂ) * (multiDarkH N σ ρ₁ ρ₂ α p ξ₀ x t / multiDarkF N σ ρ₁ ρ₂ α p ξ₀ x t) *
    multiDarkPhase σ ρ₁ ρ₂ x t

lemma multiDarkV_apply (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiDarkV N σ ρ₁ ρ₂ α p ξ₀ x t =
      (ρ₂ : ℂ) * (multiDarkH N σ ρ₁ ρ₂ α p ξ₀ x t / multiDarkF N σ ρ₁ ρ₂ α p ξ₀ x t) *
        multiDarkPhase σ ρ₁ ρ₂ x t := rfl

/-- Spectral constraint `[p_i - i α (1 + σ ρ₁ ρ₂)][p_i^* + i α (1 + σ ρ₁ ρ₂)] =
α^2 ρ₁ ρ₂ (σ + ρ₁ ρ₂)` required for the dark-soliton reduction. -/
def DarkConstraint (σ ρ₁ ρ₂ α : ℝ) (p : ℂ) : Prop :=
  (p - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) *
    (star p + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) =
    (α : ℂ) ^ 2 * (ρ₁ : ℂ) * (ρ₂ : ℂ) * ((σ : ℂ) + (ρ₁ : ℂ) * (ρ₂ : ℂ))

lemma DarkConstraint_iff (σ ρ₁ ρ₂ α : ℝ) (p : ℂ) :
    DarkConstraint σ ρ₁ ρ₂ α p ↔
      (p - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) *
        (star p + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) =
        (α : ℂ) ^ 2 * (ρ₁ : ℂ) * (ρ₂ : ℂ) * ((σ : ℂ) + (ρ₁ : ℂ) * (ρ₂ : ℂ)) := Iff.rfl

end Papers.arxiv_2111_05718
