module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. O. Fatoyinbo, R. G. Brown, D. J. W.
   Simpson, B. van Brunt, "Pattern Formation in a Spatially-Extended Model of Pacemaker Dynamics
   in Smooth Muscle Cells", arXiv:2111.00168 (v1), https://arxiv.org/abs/2111.00168. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2111_00168.Model

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Stability Analysis and Absence of Turing Instability in Smooth Muscle Cells

This module formalizes, under standard Lean axioms, the linear stability analysis of spatially
homogeneous steady states in the nondimensionalised Morris–Lecar reaction–diffusion model for
smooth muscle cells:

1. **Perturbation shift, linearized reaction–diffusion PDE, and Fréchet remainder**:
   `perturbationField`, the classical real and complexified linearized reaction–diffusion PDE
   predicates `IsLinearizedRDSol` and `IsComplexLinearizedRDSol`, their exact real/imaginary part
   equivalence `isComplexLinearizedRDSol_iff_re_im`, local asymptotic stability of single-cell
   equilibria, and the first-order Fréchet remainder theorem
   `MorrisLecarParams.IsSingleCellEquilibrium.isLittleO_reactionVec_linearization`.
2. **Plane-wave dispersion relation and bounded-domain no-flux cosine modes**:
   `dispersionMatrix`, `homogeneousModeMatrix`, `planeWaveMode`, the exact plane-wave PDE
   equivalence `isComplexLinearizedRDSol_planeWaveMode_iff`, and bounded-domain homogeneous
   Neumann standing-wave eigenmodes `neumannWaveNumber` and `neumannCosineMode` on `[-L, L]`.
3. **Trace-determinant stability, absence of Turing instability, and eigenvalue trichotomy**:
   `dispersionTrace`, `dispersionDet`, `dispersionDisc`, strict trace negativity and determinant
   positivity across all wave numbers when `0 ≤ D` and `0 < p.psi`, universal complex eigenvalue
   decay `re_neg_of_homogeneousModeMatrix_mulVec_eq_zero`, Hurwitz stability
   `isHurwitzStable_dispersionMatrix`, exponential plane-wave norm decay, `HasTuringInstability`
   and `not_hasTuringInstability`, the guarded real quadratic root formula when
   `0 ≤ dispersionDisc`, short-wavelength eventual realness for `0 < D`, and the complex-conjugate
   focus regime when `dispersionDisc < 0` together with concrete biophysical parameter witnesses.

## Main declarations

* **Perturbation and linearized PDE**:
  * `perturbationField`, `IsLinearizedRDSol`, `IsComplexLinearizedRDSol`,
    `isComplexLinearizedRDSol_iff_re_im`,
    `MorrisLecarParams.IsSingleCellEquilibrium.isLittleO_reactionVec_linearization`,
    `MorrisLecarParams.IsSingleCellEquilibrium.isLittleO_reactionVec_linearization_norm`.
* **Plane-wave dispersion and Neumann eigenmodes**:
  * `dispersionMatrix`, `homogeneousModeMatrix`, `planeWaveMode`,
    `isComplexLinearizedRDSol_planeWaveMode_iff`, `neumannWaveNumber`, `neumannCosineMode`,
    `isNoFluxBCOn_const_mul_neumannCosineMode`,
    `isLinearizedRDSol_and_isNoFluxBCOn_neumannCosineMode`.
* **Hurwitz stability, absence of Turing instability, and dispersion discriminant regimes**:
  * `dispersionTrace`, `dispersionDet`, `dispersionDisc`,
    `exists_mulVec_homogeneousModeMatrix_eq_zero_iff`, `det_homogeneousModeMatrix`,
    `dispersionTrace_neg`, `dispersionDet_pos`,
    `re_neg_of_homogeneousModeMatrix_mulVec_eq_zero`, `isHurwitzStable_dispersionMatrix`,
    `tendsto_norm_planeWaveMode_atTop_zero`, `HasTuringInstability`, `not_hasTuringInstability`,
    `real_eigenvalues_of_dispersionDisc_nonneg`, `exists_dispersionDisc_nonneg_of_abs_ge`,
    `no_real_eigenvalue_and_exists_complex_of_dispersionDisc_neg`.

## Source correspondence

- `BMB_II.tex`:
  - `\label{eq:perturb_space}`, `\label{eq:linearised_plane}`: perturbation coordinates
    $(V_0, N_0) = (V - V^*, N - N^*)$, linearized reaction–diffusion system, and first-order
    Fréchet remainder.
  - `\label{eq:gN}`, `\label{eq:homogeneous1}`: negativity of $g_N$, plane-wave ansatz
    $\boldsymbol{\beta} e^{\lambda \tau + i k X}$, homogeneous algebraic dispersion system, and
    bounded-domain no-flux cosine standing waves on $[-L, L]$.
  - `\label{eq:tracedet}`, `\label{eq:stabilitycriteria}`: trace $T$, determinant $\Delta$,
    guarded quadratic formula vs. complex-conjugate focus eigenvalues, Hurwitz stability
    $\mathrm{Re}(\lambda) < 0$ for all $k \in \mathbb{R}$, and absence of Turing instability.

## Formalization Notes

When $T^2 - 4\Delta < 0$ (`no_real_eigenvalue_and_exists_complex_of_dispersionDisc_neg` and
`exists_biophysical_focus_and_node_dispersion`), the dispersion roots are complex conjugates with
$\mathrm{Re}(\lambda) = T / 2 < 0$ and $\mathrm{Im}(\lambda) \neq 0$, rather than real numbers
$\lambda < 0$.
-/

@[expose] public noncomputable section

open Asymptotics Filter Matrix Polynomial Set Topology

namespace Papers.arxiv_2111_00168

/-! ### 1. Perturbation Shift, Linearized Reaction–Diffusion PDE, and Fréchet Remainder -/

/-- Pointwise space-time perturbation `(V(X, τ) - V^*, N(X, τ) - N^*)` of a state `(V, N)` around
a homogeneous steady state `(V^*, N^*)`. -/
def perturbationField (Vstar Nstar : ℝ) (V N : ℝ → ℝ → ℝ) (X τ : ℝ) : ℝ × ℝ :=
  (V X τ - Vstar, N X τ - Nstar)

theorem perturbationField_def (Vstar Nstar : ℝ) (V N : ℝ → ℝ → ℝ) (X τ : ℝ) :
    perturbationField Vstar Nstar V N X τ = (V X τ - Vstar, N X τ - Nstar) := rfl

@[simp, grind =]
theorem perturbationField_apply (Vstar Nstar : ℝ) (V N : ℝ → ℝ → ℝ) (X τ : ℝ) :
    perturbationField Vstar Nstar V N X τ = (V X τ - Vstar, N X τ - Nstar) := rfl

@[simp]
theorem perturbationField_fst (Vstar Nstar : ℝ) (V N : ℝ → ℝ → ℝ) (X τ : ℝ) :
    (perturbationField Vstar Nstar V N X τ).1 = V X τ - Vstar := rfl

@[simp]
theorem perturbationField_snd (Vstar Nstar : ℝ) (V N : ℝ → ℝ → ℝ) (X τ : ℝ) :
    (perturbationField Vstar Nstar V N X τ).2 = N X τ - Nstar := rfl

theorem perturbationField_const (Vstar Nstar X τ : ℝ) :
    perturbationField Vstar Nstar (fun _ _ ↦ Vstar) (fun _ _ ↦ Nstar) X τ = 0 := by
  ext <;> simp

/-- `perturbationField` vanishes at `(X, τ)` if and only if `(V X τ, N X τ) = (Vstar, Nstar)`. -/
theorem perturbationField_eq_zero_iff {Vstar Nstar : ℝ} {V N : ℝ → ℝ → ℝ} {X τ : ℝ} :
    perturbationField Vstar Nstar V N X τ = 0 ↔ (V X τ, N X τ) = (Vstar, Nstar) := by
  rw [perturbationField_def, Prod.ext_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    sub_eq_zero, sub_eq_zero]

/-- Subtracting a constant equilibrium voltage `Vstar` preserves homogeneous Neumann boundary
conditions on `[-L, L]`. -/
theorem isNoFluxBCOn_perturbationField_fst_iff (Vstar Nstar L : ℝ) (I : Set ℝ)
    (V N : ℝ → ℝ → ℝ) :
    IsNoFluxBCOn L I (fun X τ ↦ (perturbationField Vstar Nstar V N X τ).1) ↔
      IsNoFluxBCOn L I V := by
  simp only [isNoFluxBCOn_iff, perturbationField_fst]
  refine and_congr_right' (forall₂_congr fun τ _ ↦ ?_)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa only [sub_add_cancel] using h1.add_const Vstar,
      by simpa only [sub_add_cancel] using h2.add_const Vstar⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.sub_const Vstar, h2.sub_const Vstar⟩

/-- Classical real-valued solution `(V₀, N₀)` of the Morris–Lecar reaction–diffusion PDE
linearized around `(Vstar, Nstar)` on the space-time plane, with guarded spatial differentiability
everywhere so `deriv` never evaluates to a non-differentiable default value. -/
def IsLinearizedRDSol (p : MorrisLecarParams) (D Vstar Nstar : ℝ) (V₀ N₀ : ℝ → ℝ → ℝ) : Prop :=
  (∀ X τ, DifferentiableAt ℝ (fun Z ↦ V₀ Z τ) X) ∧
  ∀ X τ, ∃ V₀XX : ℝ,
    HasDerivAt (fun Y ↦ deriv (fun Z ↦ V₀ Z τ) Y) V₀XX X ∧
    HasDerivAt (fun s ↦ V₀ X s)
      (D * V₀XX + p.fV Vstar Nstar * V₀ X τ + p.fN Vstar * N₀ X τ) τ ∧
    HasDerivAt (fun s ↦ N₀ X s)
      (p.gV Vstar Nstar * V₀ X τ + p.gN Vstar * N₀ X τ) τ

theorem isLinearizedRDSol_def (p : MorrisLecarParams) (D Vstar Nstar : ℝ)
    (V₀ N₀ : ℝ → ℝ → ℝ) :
    IsLinearizedRDSol p D Vstar Nstar V₀ N₀ =
      ((∀ X τ, DifferentiableAt ℝ (fun Z ↦ V₀ Z τ) X) ∧
        ∀ X τ, ∃ V₀XX : ℝ,
          HasDerivAt (fun Y ↦ deriv (fun Z ↦ V₀ Z τ) Y) V₀XX X ∧
          HasDerivAt (fun s ↦ V₀ X s)
            (D * V₀XX + p.fV Vstar Nstar * V₀ X τ + p.fN Vstar * N₀ X τ) τ ∧
          HasDerivAt (fun s ↦ N₀ X s)
            (p.gV Vstar Nstar * V₀ X τ + p.gN Vstar * N₀ X τ) τ) := rfl

@[simp, grind =]
theorem isLinearizedRDSol_iff {p : MorrisLecarParams} {D Vstar Nstar : ℝ}
    {V₀ N₀ : ℝ → ℝ → ℝ} :
    IsLinearizedRDSol p D Vstar Nstar V₀ N₀ ↔
      (∀ X τ, DifferentiableAt ℝ (fun Z ↦ V₀ Z τ) X) ∧
      ∀ X τ, ∃ V₀XX : ℝ,
        HasDerivAt (fun Y ↦ deriv (fun Z ↦ V₀ Z τ) Y) V₀XX X ∧
        HasDerivAt (fun s ↦ V₀ X s)
          (D * V₀XX + p.fV Vstar Nstar * V₀ X τ + p.fN Vstar * N₀ X τ) τ ∧
        HasDerivAt (fun s ↦ N₀ X s)
          (p.gV Vstar Nstar * V₀ X τ + p.gN Vstar * N₀ X τ) τ := Iff.rfl

/-- Constructor for `IsLinearizedRDSol` from explicit first and second spatial derivative
witnesses `V₀X` and `V₀XX`. -/
theorem IsLinearizedRDSol.of_hasDerivAt {p : MorrisLecarParams} {D Vstar Nstar : ℝ}
    {V₀ N₀ V₀X V₀XX : ℝ → ℝ → ℝ}
    (hVX : ∀ X τ, HasDerivAt (fun Z ↦ V₀ Z τ) (V₀X X τ) X)
    (hVXX : ∀ X τ, HasDerivAt (fun Y ↦ V₀X Y τ) (V₀XX X τ) X)
    (hVt : ∀ X τ, HasDerivAt (fun s ↦ V₀ X s)
      (D * V₀XX X τ + p.fV Vstar Nstar * V₀ X τ + p.fN Vstar * N₀ X τ) τ)
    (hNt : ∀ X τ, HasDerivAt (fun s ↦ N₀ X s)
      (p.gV Vstar Nstar * V₀ X τ + p.gN Vstar * N₀ X τ) τ) :
    IsLinearizedRDSol p D Vstar Nstar V₀ N₀ := by
  refine ⟨fun X τ ↦ (hVX X τ).differentiableAt, fun X τ ↦ ⟨V₀XX X τ, ?_, hVt X τ, hNt X τ⟩⟩
  have heq : (fun Y ↦ deriv (fun Z ↦ V₀ Z τ) Y) = fun Y ↦ V₀X Y τ :=
    funext fun Y ↦ (hVX Y τ).deriv
  rw [heq]
  exact hVXX X τ

/-- The identically zero perturbation solves `IsLinearizedRDSol`. -/
theorem isLinearizedRDSol_zero (p : MorrisLecarParams) (D Vstar Nstar : ℝ) :
    IsLinearizedRDSol p D Vstar Nstar (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  IsLinearizedRDSol.of_hasDerivAt
    (fun _ _ ↦ hasDerivAt_const _ 0)
    (fun _ _ ↦ hasDerivAt_const _ 0)
    (fun _ _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ))
    (fun _ _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ))

/-- Complexified linearized reaction–diffusion PDE on `ℂ`-valued space-time fields
`U, W : ℝ → ℝ → ℂ` around `(Vstar, Nstar)`, with guarded real spatial differentiability
everywhere. -/
def IsComplexLinearizedRDSol (p : MorrisLecarParams) (D Vstar Nstar : ℝ)
    (U W : ℝ → ℝ → ℂ) : Prop :=
  (∀ X τ, DifferentiableAt ℝ (fun Z : ℝ ↦ U Z τ) X) ∧
  ∀ X τ, ∃ UXX : ℂ,
    HasDerivAt (fun Y : ℝ ↦ deriv (fun Z : ℝ ↦ U Z τ) Y) UXX X ∧
    HasDerivAt (fun s : ℝ ↦ U X s)
      ((D : ℂ) * UXX + (p.fV Vstar Nstar : ℂ) * U X τ + (p.fN Vstar : ℂ) * W X τ) τ ∧
    HasDerivAt (fun s : ℝ ↦ W X s)
      ((p.gV Vstar Nstar : ℂ) * U X τ + (p.gN Vstar : ℂ) * W X τ) τ

theorem isComplexLinearizedRDSol_def (p : MorrisLecarParams) (D Vstar Nstar : ℝ)
    (U W : ℝ → ℝ → ℂ) :
    IsComplexLinearizedRDSol p D Vstar Nstar U W =
      ((∀ X τ, DifferentiableAt ℝ (fun Z : ℝ ↦ U Z τ) X) ∧
        ∀ X τ, ∃ UXX : ℂ,
          HasDerivAt (fun Y : ℝ ↦ deriv (fun Z : ℝ ↦ U Z τ) Y) UXX X ∧
          HasDerivAt (fun s : ℝ ↦ U X s)
            ((D : ℂ) * UXX + (p.fV Vstar Nstar : ℂ) * U X τ + (p.fN Vstar : ℂ) * W X τ) τ ∧
          HasDerivAt (fun s : ℝ ↦ W X s)
            ((p.gV Vstar Nstar : ℂ) * U X τ + (p.gN Vstar : ℂ) * W X τ) τ) := rfl

@[simp, grind =]
theorem isComplexLinearizedRDSol_iff {p : MorrisLecarParams} {D Vstar Nstar : ℝ}
    {U W : ℝ → ℝ → ℂ} :
    IsComplexLinearizedRDSol p D Vstar Nstar U W ↔
      (∀ X τ, DifferentiableAt ℝ (fun Z : ℝ ↦ U Z τ) X) ∧
      ∀ X τ, ∃ UXX : ℂ,
        HasDerivAt (fun Y : ℝ ↦ deriv (fun Z : ℝ ↦ U Z τ) Y) UXX X ∧
        HasDerivAt (fun s : ℝ ↦ U X s)
          ((D : ℂ) * UXX + (p.fV Vstar Nstar : ℂ) * U X τ + (p.fN Vstar : ℂ) * W X τ) τ ∧
        HasDerivAt (fun s : ℝ ↦ W X s)
          ((p.gV Vstar Nstar : ℂ) * U X τ + (p.gN Vstar : ℂ) * W X τ) τ := Iff.rfl

/-- Constructor for `IsComplexLinearizedRDSol` from explicit first and second spatial derivative
witnesses `UX` and `UXX`. -/
theorem IsComplexLinearizedRDSol.of_hasDerivAt {p : MorrisLecarParams} {D Vstar Nstar : ℝ}
    {U W UX UXX : ℝ → ℝ → ℂ}
    (hUX : ∀ X τ, HasDerivAt (fun Z : ℝ ↦ U Z τ) (UX X τ) X)
    (hUXX : ∀ X τ, HasDerivAt (fun Y : ℝ ↦ UX Y τ) (UXX X τ) X)
    (hUt : ∀ X τ, HasDerivAt (fun s : ℝ ↦ U X s)
      ((D : ℂ) * UXX X τ + (p.fV Vstar Nstar : ℂ) * U X τ + (p.fN Vstar : ℂ) * W X τ) τ)
    (hWt : ∀ X τ, HasDerivAt (fun s : ℝ ↦ W X s)
      ((p.gV Vstar Nstar : ℂ) * U X τ + (p.gN Vstar : ℂ) * W X τ) τ) :
    IsComplexLinearizedRDSol p D Vstar Nstar U W := by
  refine ⟨fun X τ ↦ (hUX X τ).differentiableAt, fun X τ ↦ ⟨UXX X τ, ?_, hUt X τ, hWt X τ⟩⟩
  have heq : (fun Y : ℝ ↦ deriv (fun Z : ℝ ↦ U Z τ) Y) = fun Y ↦ UX Y τ :=
    funext fun Y ↦ (hUX Y τ).deriv
  rw [heq]
  exact hUXX X τ

private lemma hasDerivAt_re_of_complex {f : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hf : HasDerivAt f z' t) :
    HasDerivAt (fun s : ℝ ↦ (f s).re) z'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_im_of_complex {f : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hf : HasDerivAt f z' t) :
    HasDerivAt (fun s : ℝ ↦ (f s).im) z'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_complex_of_re_im {f : ℝ → ℂ} {a b t : ℝ}
    (hre : HasDerivAt (fun s : ℝ ↦ (f s).re) a t)
    (him : HasDerivAt (fun s : ℝ ↦ (f s).im) b t) :
    HasDerivAt f ((a : ℂ) + (b : ℂ) * Complex.I) t := by
  have hsum := hre.ofReal_comp.fun_add (him.ofReal_comp.mul_const Complex.I)
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (Complex.re_add_im (f s)).symm)

/-- **Real and imaginary part equivalence for `IsComplexLinearizedRDSol`**: a complex space-time
pair `(U, W) : ℝ → ℝ → ℂ` solves `IsComplexLinearizedRDSol p D Vstar Nstar U W` if and only if
both its real part `(Re U, Re W)` and its imaginary part `(Im U, Im W)` solve the real linearized
PDE `IsLinearizedRDSol p D Vstar Nstar`. -/
theorem isComplexLinearizedRDSol_iff_re_im {p : MorrisLecarParams} {D Vstar Nstar : ℝ}
    {U W : ℝ → ℝ → ℂ} :
    IsComplexLinearizedRDSol p D Vstar Nstar U W ↔
      IsLinearizedRDSol p D Vstar Nstar (fun X τ ↦ (U X τ).re) (fun X τ ↦ (W X τ).re) ∧
      IsLinearizedRDSol p D Vstar Nstar (fun X τ ↦ (U X τ).im) (fun X τ ↦ (W X τ).im) := by
  constructor
  · rintro ⟨hUdiff, hsol⟩
    have hd_re : ∀ Y τ, HasDerivAt (fun Z : ℝ ↦ (U Z τ).re)
        (deriv (fun Z : ℝ ↦ U Z τ) Y).re Y :=
      fun Y τ ↦ hasDerivAt_re_of_complex (hUdiff Y τ).hasDerivAt
    have hd_im : ∀ Y τ, HasDerivAt (fun Z : ℝ ↦ (U Z τ).im)
        (deriv (fun Z : ℝ ↦ U Z τ) Y).im Y :=
      fun Y τ ↦ hasDerivAt_im_of_complex (hUdiff Y τ).hasDerivAt
    refine ⟨⟨fun X τ ↦ (hd_re X τ).differentiableAt, fun X τ ↦ ?_⟩,
      ⟨fun X τ ↦ (hd_im X τ).differentiableAt, fun X τ ↦ ?_⟩⟩
    · obtain ⟨UXX, hUXX, hUt, hWt⟩ := hsol X τ
      refine ⟨UXX.re, ?_, ?_, ?_⟩
      · have heq : (fun Y : ℝ ↦ deriv (fun Z : ℝ ↦ (U Z τ).re) Y) =
            fun Y ↦ (deriv (fun Z : ℝ ↦ U Z τ) Y).re :=
          funext fun Y ↦ (hd_re Y τ).deriv
        rw [heq]; exact hasDerivAt_re_of_complex hUXX
      · simpa only [Complex.add_re, Complex.re_ofReal_mul] using hasDerivAt_re_of_complex hUt
      · simpa only [Complex.add_re, Complex.re_ofReal_mul] using hasDerivAt_re_of_complex hWt
    · obtain ⟨UXX, hUXX, hUt, hWt⟩ := hsol X τ
      refine ⟨UXX.im, ?_, ?_, ?_⟩
      · have heq : (fun Y : ℝ ↦ deriv (fun Z : ℝ ↦ (U Z τ).im) Y) =
            fun Y ↦ (deriv (fun Z : ℝ ↦ U Z τ) Y).im :=
          funext fun Y ↦ (hd_im Y τ).deriv
        rw [heq]; exact hasDerivAt_im_of_complex hUXX
      · simpa only [Complex.add_im, Complex.im_ofReal_mul] using hasDerivAt_im_of_complex hUt
      · simpa only [Complex.add_im, Complex.im_ofReal_mul] using hasDerivAt_im_of_complex hWt
  · rintro ⟨⟨hre_diff, hre_sol⟩, ⟨him_diff, him_sol⟩⟩
    have hdU : ∀ Y τ, HasDerivAt (fun Z : ℝ ↦ U Z τ)
        (Complex.ofReal (deriv (fun Z ↦ (U Z τ).re) Y) +
          Complex.ofReal (deriv (fun Z ↦ (U Z τ).im) Y) * Complex.I) Y :=
      fun Y τ ↦ hasDerivAt_complex_of_re_im (hre_diff Y τ).hasDerivAt (him_diff Y τ).hasDerivAt
    refine ⟨fun X τ ↦ (hdU X τ).differentiableAt, fun X τ ↦ ?_⟩
    obtain ⟨UXX_re, hXX_re, hUt_re, hWt_re⟩ := hre_sol X τ
    obtain ⟨UXX_im, hXX_im, hUt_im, hWt_im⟩ := him_sol X τ
    refine ⟨(UXX_re : ℂ) + (UXX_im : ℂ) * Complex.I, ?_, ?_, ?_⟩
    · have heq : (fun Y : ℝ ↦ deriv (fun Z : ℝ ↦ U Z τ) Y) =
          fun Y ↦ Complex.ofReal (deriv (fun Z ↦ (U Z τ).re) Y) +
            Complex.ofReal (deriv (fun Z ↦ (U Z τ).im) Y) * Complex.I :=
        funext fun Y ↦ (hdU Y τ).deriv
      rw [heq]
      exact hXX_re.ofReal_comp.fun_add (hXX_im.ofReal_comp.mul_const Complex.I)
    · refine (hasDerivAt_complex_of_re_im hUt_re hUt_im).congr_deriv ?_
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
    · refine (hasDerivAt_complex_of_re_im hWt_re hWt_im).congr_deriv ?_
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]

/-- Fréchet derivative of the shifted planar reaction vector field
`u ↦ p.reactionVec (Vstar + u.1, Nstar + u.2)` at `0 : ℝ × ℝ` when `p.v2 ≠ 0` and `p.v4 ≠ 0`. -/
theorem MorrisLecarParams.hasFDerivAt_reactionVec_shift {p : MorrisLecarParams}
    (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0) (Vstar Nstar : ℝ) :
    HasFDerivAt (fun u : ℝ × ℝ ↦ p.reactionVec (Vstar + u.1, Nstar + u.2))
      (ODE.prodMatrixCLM (p.reactionJacobian Vstar Nstar)) 0 := by
  have hshift : HasFDerivAt (fun u : ℝ × ℝ ↦ (Vstar + u.1, Nstar + u.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_add Vstar).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_add Nstar)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by ext <;> simp)
  have hbase : HasFDerivAt p.reactionVec
      (ODE.prodMatrixCLM (p.reactionJacobian Vstar Nstar))
      (Vstar + (0 : ℝ × ℝ).1, Nstar + (0 : ℝ × ℝ).2) := by
    simpa only [Prod.fst_zero, Prod.snd_zero, add_zero] using
      p.hasFDerivAt_reactionVec hv2 hv4 Vstar Nstar
  exact (hbase.comp (0 : ℝ × ℝ) hshift).congr_fderiv (ContinuousLinearMap.comp_id _)

/-- **First-order Taylor / Fréchet linearization remainder at equilibrium**: at any single-cell
equilibrium `p.IsSingleCellEquilibrium Vstar Nstar` with `p.v2 ≠ 0` and `p.v4 ≠ 0`, the nonlinear
reaction remainder `p.reactionVec (Vstar + u.1, Nstar + u.2) - J(Vstar, Nstar) u` is `o(u)` as
`u → 0` in `ℝ × ℝ`. -/
theorem MorrisLecarParams.IsSingleCellEquilibrium.isLittleO_reactionVec_linearization
    {p : MorrisLecarParams} (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0) {Vstar Nstar : ℝ}
    (heq : p.IsSingleCellEquilibrium Vstar Nstar) :
    (fun u : ℝ × ℝ ↦
      p.reactionVec (Vstar + u.1, Nstar + u.2) -
        ODE.prodMatrixCLM (p.reactionJacobian Vstar Nstar) u) =o[𝓝 0]
      (fun u : ℝ × ℝ ↦ u) := by
  have h0 : p.reactionVec (Vstar, Nstar) = 0 :=
    p.isSingleCellEquilibrium_iff_reactionVec_eq_zero.mp heq
  simpa only [Prod.fst_zero, Prod.snd_zero, add_zero, h0, sub_zero] using
    (p.hasFDerivAt_reactionVec_shift hv2 hv4 Vstar Nstar).isLittleO

/-- Norm-form of the first-order Fréchet linearization remainder `=o[𝓝 0] (fun u ↦ ‖u‖)` at a
single-cell equilibrium. -/
theorem MorrisLecarParams.IsSingleCellEquilibrium.isLittleO_reactionVec_linearization_norm
    {p : MorrisLecarParams} (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0) {Vstar Nstar : ℝ}
    (heq : p.IsSingleCellEquilibrium Vstar Nstar) :
    (fun u : ℝ × ℝ ↦
      p.reactionVec (Vstar + u.1, Nstar + u.2) -
        ODE.prodMatrixCLM (p.reactionJacobian Vstar Nstar) u) =o[𝓝 0]
      (fun u : ℝ × ℝ ↦ ‖u‖) :=
  (heq.isLittleO_reactionVec_linearization hv2 hv4).norm_right

/-! ### 2. Plane-Wave Ansatz, Dispersion Matrix, and Bounded-Domain Neumann Eigenmodes -/

/-- Planar `2 × 2` reaction–diffusion dispersion matrix at wave number `k` around `(Vstar, Nstar)`:
`[[-k ^ 2 * D + f_V, f_N], [g_V, g_N]]`. -/
def dispersionMatrix (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-k ^ 2 * D + p.fV Vstar Nstar, p.fN Vstar], ![p.gV Vstar Nstar, p.gN Vstar]]

theorem dispersionMatrix_def (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    dispersionMatrix p Vstar Nstar D k =
      Matrix.of ![![-k ^ 2 * D + p.fV Vstar Nstar, p.fN Vstar],
        ![p.gV Vstar Nstar, p.gN Vstar]] := rfl

@[simp] theorem dispersionMatrix_apply_zero_zero (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    dispersionMatrix p Vstar Nstar D k 0 0 = -k ^ 2 * D + p.fV Vstar Nstar := rfl
@[simp] theorem dispersionMatrix_apply_zero_one (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    dispersionMatrix p Vstar Nstar D k 0 1 = p.fN Vstar := rfl
@[simp] theorem dispersionMatrix_apply_one_zero (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    dispersionMatrix p Vstar Nstar D k 1 0 = p.gV Vstar Nstar := rfl
@[simp] theorem dispersionMatrix_apply_one_one (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    dispersionMatrix p Vstar Nstar D k 1 1 = p.gN Vstar := rfl

/-- At wave number `k = 0`, `dispersionMatrix` coincides with `p.reactionJacobian Vstar Nstar`. -/
@[simp]
theorem dispersionMatrix_zero_right (p : MorrisLecarParams) (Vstar Nstar D : ℝ) :
    dispersionMatrix p Vstar Nstar D 0 = p.reactionJacobian Vstar Nstar := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- At zero diffusivity `D = 0`, `dispersionMatrix` coincides with
`p.reactionJacobian Vstar Nstar`. -/
@[simp]
theorem dispersionMatrix_zero_left (p : MorrisLecarParams) (Vstar Nstar k : ℝ) :
    dispersionMatrix p Vstar Nstar 0 k = p.reactionJacobian Vstar Nstar := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Even reflection symmetry of `dispersionMatrix` in the wave number `k`. -/
@[simp]
theorem dispersionMatrix_neg_right (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    dispersionMatrix p Vstar Nstar D (-k) = dispersionMatrix p Vstar Nstar D k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Complex `2 × 2` homogeneous plane-wave dispersion matrix `(dispersionMatrix - lam • 1)`
governing temporal growth rate `lam : ℂ` at wave number `k : ℝ`. -/
def homogeneousModeMatrix (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (dispersionMatrix p Vstar Nstar D k).map Complex.ofReal - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem homogeneousModeMatrix_def (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) (lam : ℂ) :
    homogeneousModeMatrix p Vstar Nstar D k lam =
      (dispersionMatrix p Vstar Nstar D k).map Complex.ofReal -
        lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

@[simp] theorem homogeneousModeMatrix_apply_zero_zero (p : MorrisLecarParams)
    (Vstar Nstar D k : ℝ) (lam : ℂ) :
    homogeneousModeMatrix p Vstar Nstar D k lam 0 0 =
      ((-k ^ 2 * D + p.fV Vstar Nstar : ℝ) : ℂ) - lam := by simp [homogeneousModeMatrix_def]
@[simp] theorem homogeneousModeMatrix_apply_zero_one (p : MorrisLecarParams)
    (Vstar Nstar D k : ℝ) (lam : ℂ) :
    homogeneousModeMatrix p Vstar Nstar D k lam 0 1 = (p.fN Vstar : ℂ) := by
  simp [homogeneousModeMatrix_def]
@[simp] theorem homogeneousModeMatrix_apply_one_zero (p : MorrisLecarParams)
    (Vstar Nstar D k : ℝ) (lam : ℂ) :
    homogeneousModeMatrix p Vstar Nstar D k lam 1 0 = (p.gV Vstar Nstar : ℂ) := by
  simp [homogeneousModeMatrix_def]
@[simp] theorem homogeneousModeMatrix_apply_one_one (p : MorrisLecarParams)
    (Vstar Nstar D k : ℝ) (lam : ℂ) :
    homogeneousModeMatrix p Vstar Nstar D k lam 1 1 = (p.gN Vstar : ℂ) - lam := by
  simp [homogeneousModeMatrix_def]

@[simp]
theorem homogeneousModeMatrix_zero (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    homogeneousModeMatrix p Vstar Nstar D k 0 =
      (dispersionMatrix p Vstar Nstar D k).map Complex.ofReal := by
  simp [homogeneousModeMatrix_def]

/-- `(homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0` holds iff `β` is a complex
eigenvector of `dispersionMatrix p Vstar Nstar D k` with eigenvalue `lam`. -/
theorem homogeneousModeMatrix_mulVec_eq_zero_iff (p : MorrisLecarParams) (Vstar Nstar D k : ℝ)
    (lam : ℂ) (β : Fin 2 → ℂ) :
    (homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0 ↔
      ((dispersionMatrix p Vstar Nstar D k).map Complex.ofReal).mulVec β = lam • β := by
  rw [homogeneousModeMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero]

/-- Coordinatewise expansion of `(homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0`. -/
theorem homogeneousModeMatrix_mulVec_eq_zero_iff_coords (p : MorrisLecarParams)
    (Vstar Nstar D k : ℝ) (lam : ℂ) (β : Fin 2 → ℂ) :
    (homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0 ↔
      (((-k ^ 2 * D + p.fV Vstar Nstar : ℝ) : ℂ) - lam) * β 0 + (p.fN Vstar : ℂ) * β 1 = 0 ∧
      (p.gV Vstar Nstar : ℂ) * β 0 + ((p.gN Vstar : ℂ) - lam) * β 1 = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Complex plane-wave perturbation ansatz `i ↦ β i * exp(lam * τ + I * k * X)` with amplitude
vector `β : Fin 2 → ℂ`, temporal growth rate `lam : ℂ`, and spatial wave number `k : ℝ`. -/
def planeWaveMode (β : Fin 2 → ℂ) (lam : ℂ) (k X τ : ℝ) : Fin 2 → ℂ :=
  fun i ↦ β i * Complex.exp (lam * (τ : ℂ) + Complex.I * (k : ℂ) * (X : ℂ))

theorem planeWaveMode_def (β : Fin 2 → ℂ) (lam : ℂ) (k X τ : ℝ) :
    planeWaveMode β lam k X τ =
      fun i ↦ β i * Complex.exp (lam * (τ : ℂ) + Complex.I * (k : ℂ) * (X : ℂ)) := rfl

@[simp, grind =]
theorem planeWaveMode_apply (β : Fin 2 → ℂ) (lam : ℂ) (k X τ : ℝ) (i : Fin 2) :
    planeWaveMode β lam k X τ i =
      β i * Complex.exp (lam * (τ : ℂ) + Complex.I * (k : ℂ) * (X : ℂ)) := rfl

/-- First spatial derivative of `planeWaveMode` with respect to `X`. -/
theorem hasDerivAt_planeWaveMode_space (β : Fin 2 → ℂ) (lam : ℂ) (k X τ : ℝ) (i : Fin 2) :
    HasDerivAt (fun Z : ℝ ↦ planeWaveMode β lam k Z τ i)
      (Complex.I * (k : ℂ) * planeWaveMode β lam k X τ i) X := by
  have hphase : HasDerivAt (fun Z : ℝ ↦ lam * (τ : ℂ) + Complex.I * (k : ℂ) * (Z : ℂ))
      (Complex.I * (k : ℂ)) X :=
    (((hasDerivAt_id X).ofReal_comp.const_mul (Complex.I * (k : ℂ))).const_add
      (lam * (τ : ℂ))).congr_deriv (by simp)
  exact (hphase.cexp.const_mul (β i)).congr_deriv (by rw [planeWaveMode_apply]; ring)

/-- Second spatial derivative of `planeWaveMode` with respect to `X`. -/
theorem hasDerivAt_deriv_planeWaveMode_space (β : Fin 2 → ℂ) (lam : ℂ) (k X τ : ℝ) (i : Fin 2) :
    HasDerivAt (fun Y : ℝ ↦ deriv (fun Z : ℝ ↦ planeWaveMode β lam k Z τ i) Y)
      (-((k : ℂ) ^ 2) * planeWaveMode β lam k X τ i) X := by
  have heq : (fun Y : ℝ ↦ deriv (fun Z : ℝ ↦ planeWaveMode β lam k Z τ i) Y) =
      fun Y ↦ Complex.I * (k : ℂ) * planeWaveMode β lam k Y τ i :=
    funext fun Y ↦ (hasDerivAt_planeWaveMode_space β lam k Y τ i).deriv
  rw [heq]
  refine ((hasDerivAt_planeWaveMode_space β lam k X τ i).const_mul
    (Complex.I * (k : ℂ))).congr_deriv ?_
  calc
    Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * planeWaveMode β lam k X τ i)
      = Complex.I ^ 2 * (k : ℂ) ^ 2 * planeWaveMode β lam k X τ i := by ring
    _ = -((k : ℂ) ^ 2) * planeWaveMode β lam k X τ i := by rw [Complex.I_sq]; ring

/-- Temporal derivative of `planeWaveMode` with respect to `τ`. -/
theorem hasDerivAt_planeWaveMode_time (β : Fin 2 → ℂ) (lam : ℂ) (k X τ : ℝ) (i : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ planeWaveMode β lam k X s i)
      (lam * planeWaveMode β lam k X τ i) τ := by
  have hphase : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ) + Complex.I * (k : ℂ) * (X : ℂ))
      lam τ :=
    (((hasDerivAt_id τ).ofReal_comp.const_mul lam).add_const
      (Complex.I * (k : ℂ) * (X : ℂ))).congr_deriv (by simp)
  exact (hphase.cexp.const_mul (β i)).congr_deriv (by rw [planeWaveMode_apply]; ring)

/-- **Exact Plane-Wave Equivalence Theorem**: the complex plane-wave ansatz `planeWaveMode β lam k`
solves `IsComplexLinearizedRDSol p D Vstar Nstar` if and only if the homogeneous algebraic
dispersion equation `(homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0` holds. -/
theorem isComplexLinearizedRDSol_planeWaveMode_iff (p : MorrisLecarParams)
    (D Vstar Nstar : ℝ) (β : Fin 2 → ℂ) (lam : ℂ) (k : ℝ) :
    IsComplexLinearizedRDSol p D Vstar Nstar
        (fun X τ ↦ planeWaveMode β lam k X τ 0)
        (fun X τ ↦ planeWaveMode β lam k X τ 1) ↔
      (homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0 := by
  rw [homogeneousModeMatrix_mulVec_eq_zero_iff_coords]
  constructor
  · rintro ⟨_, hsol⟩
    obtain ⟨UXX, hUXX, hUt, hWt⟩ := hsol 0 0
    have hUXX_eq : UXX = -((k : ℂ) ^ 2) * planeWaveMode β lam k 0 0 0 :=
      hUXX.unique (hasDerivAt_deriv_planeWaveMode_space β lam k 0 0 0)
    have hUt_eq := (hasDerivAt_planeWaveMode_time β lam k 0 0 0).unique hUt
    have hWt_eq := (hasDerivAt_planeWaveMode_time β lam k 0 0 1).unique hWt
    dsimp only at hUt_eq hWt_eq
    have hp0 : planeWaveMode β lam k 0 0 0 = β 0 := by simp [planeWaveMode_apply]
    have hp1 : planeWaveMode β lam k 0 0 1 = β 1 := by simp [planeWaveMode_apply]
    rw [hUXX_eq, hp0, hp1] at hUt_eq
    rw [hp0, hp1] at hWt_eq
    exact ⟨by push_cast; linear_combination -hUt_eq, by linear_combination -hWt_eq⟩
  · rintro ⟨hrow0, hrow1⟩
    refine IsComplexLinearizedRDSol.of_hasDerivAt
      (UX := fun X τ ↦ Complex.I * (k : ℂ) * planeWaveMode β lam k X τ 0)
      (UXX := fun X τ ↦ -((k : ℂ) ^ 2) * planeWaveMode β lam k X τ 0)
      (fun X τ ↦ hasDerivAt_planeWaveMode_space β lam k X τ 0)
      (fun X τ ↦ ((hasDerivAt_planeWaveMode_space β lam k X τ 0).const_mul
        (Complex.I * (k : ℂ))).congr_deriv (by
          calc Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * planeWaveMode β lam k X τ 0)
              = Complex.I ^ 2 * (k : ℂ) ^ 2 * planeWaveMode β lam k X τ 0 := by ring
            _ = -((k : ℂ) ^ 2) * planeWaveMode β lam k X τ 0 := by rw [Complex.I_sq]; ring))
      (fun X τ ↦ ?_) (fun X τ ↦ ?_)
    · refine (hasDerivAt_planeWaveMode_time β lam k X τ 0).congr_deriv ?_
      set E : ℂ := Complex.exp (lam * (τ : ℂ) + Complex.I * (k : ℂ) * (X : ℂ))
      simp only [planeWaveMode_apply]
      push_cast at hrow0 ⊢
      linear_combination -E * hrow0
    · refine (hasDerivAt_planeWaveMode_time β lam k X τ 1).congr_deriv ?_
      set E : ℂ := Complex.exp (lam * (τ : ℂ) + Complex.I * (k : ℂ) * (X : ℂ))
      simp only [planeWaveMode_apply]
      linear_combination -E * hrow1

/-- Whenever `(homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0`, both the real and
imaginary parts of `planeWaveMode β lam k` solve the real linearized reaction–diffusion PDE
`IsLinearizedRDSol p D Vstar Nstar`. -/
theorem isLinearizedRDSol_planeWaveMode_re_and_im {p : MorrisLecarParams} {D Vstar Nstar : ℝ}
    {β : Fin 2 → ℂ} {lam : ℂ} {k : ℝ}
    (hmode : (homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0) :
    IsLinearizedRDSol p D Vstar Nstar
        (fun X τ ↦ (planeWaveMode β lam k X τ 0).re)
        (fun X τ ↦ (planeWaveMode β lam k X τ 1).re) ∧
      IsLinearizedRDSol p D Vstar Nstar
        (fun X τ ↦ (planeWaveMode β lam k X τ 0).im)
        (fun X τ ↦ (planeWaveMode β lam k X τ 1).im) :=
  isComplexLinearizedRDSol_iff_re_im.mp
    ((isComplexLinearizedRDSol_planeWaveMode_iff p D Vstar Nstar β lam k).mpr hmode)

/-- Quantized homogeneous Neumann wave number `k_n = n * π / (2 * L)` on `[-L, L]`. -/
def neumannWaveNumber (L : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.pi / (2 * L)

theorem neumannWaveNumber_def (L : ℝ) (n : ℕ) :
    neumannWaveNumber L n = (n : ℝ) * Real.pi / (2 * L) := rfl

@[simp] theorem neumannWaveNumber_zero (L : ℝ) : neumannWaveNumber L 0 = 0 := by
  simp [neumannWaveNumber_def]

theorem neumannWaveNumber_nonneg {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ neumannWaveNumber L n := by
  rw [neumannWaveNumber_def]; positivity

theorem neumannWaveNumber_pos {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    0 < neumannWaveNumber L n := by
  rw [neumannWaveNumber_def]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

/-- Spatial homogeneous Neumann cosine eigenmode `cos (neumannWaveNumber L n * (X + L))` on
`[-L, L]`. -/
def neumannCosineMode (L : ℝ) (n : ℕ) (X : ℝ) : ℝ :=
  Real.cos (neumannWaveNumber L n * (X + L))

theorem neumannCosineMode_def (L : ℝ) (n : ℕ) (X : ℝ) :
    neumannCosineMode L n X = Real.cos (neumannWaveNumber L n * (X + L)) := rfl

@[simp] theorem neumannCosineMode_zero_mode (L X : ℝ) : neumannCosineMode L 0 X = 1 := by
  simp [neumannCosineMode_def]
@[simp] theorem neumannCosineMode_neg_left (L : ℝ) (n : ℕ) : neumannCosineMode L n (-L) = 1 := by
  simp [neumannCosineMode_def]

theorem neumannCosineMode_right {L : ℝ} (hL : 0 < L) (n : ℕ) :
    neumannCosineMode L n L = (-1 : ℝ) ^ n := by
  rw [neumannCosineMode_def, neumannWaveNumber_def]
  have h2L : 2 * L ≠ 0 := by positivity
  have harg : (n : ℝ) * Real.pi / (2 * L) * (L + L) = (n : ℝ) * Real.pi := by
    field_simp [h2L]; ring
  rw [harg, Real.cos_nat_mul_pi]

/-- First spatial derivative of `neumannCosineMode L n`. -/
theorem hasDerivAt_neumannCosineMode (L : ℝ) (n : ℕ) (X : ℝ) :
    HasDerivAt (neumannCosineMode L n)
      (-neumannWaveNumber L n * Real.sin (neumannWaveNumber L n * (X + L))) X := by
  have hlin : HasDerivAt (fun Z : ℝ ↦ neumannWaveNumber L n * (Z + L))
      (neumannWaveNumber L n) X :=
    (((hasDerivAt_id X).add_const L).const_mul (neumannWaveNumber L n)).congr_deriv (mul_one _)
  exact ((Real.hasDerivAt_cos _).comp X hlin).congr_deriv (by ring)

theorem deriv_neumannCosineMode (L : ℝ) (n : ℕ) (X : ℝ) :
    deriv (neumannCosineMode L n) X =
      -neumannWaveNumber L n * Real.sin (neumannWaveNumber L n * (X + L)) :=
  (hasDerivAt_neumannCosineMode L n X).deriv

/-- Second spatial derivative of `neumannCosineMode L n`: each mode is a Neumann–Laplacian
eigenfunction with eigenvalue `-neumannWaveNumber L n ^ 2`. -/
theorem hasDerivAt_deriv_neumannCosineMode (L : ℝ) (n : ℕ) (X : ℝ) :
    HasDerivAt (deriv (neumannCosineMode L n))
      (-neumannWaveNumber L n ^ 2 * neumannCosineMode L n X) X := by
  have heq : deriv (neumannCosineMode L n) =
      fun Y ↦ -neumannWaveNumber L n * Real.sin (neumannWaveNumber L n * (Y + L)) :=
    funext (deriv_neumannCosineMode L n)
  rw [heq]
  have hlin : HasDerivAt (fun Y : ℝ ↦ neumannWaveNumber L n * (Y + L))
      (neumannWaveNumber L n) X :=
    (((hasDerivAt_id X).add_const L).const_mul (neumannWaveNumber L n)).congr_deriv (mul_one _)
  have hsin := ((Real.hasDerivAt_sin _).comp X hlin).const_mul (-neumannWaveNumber L n)
  exact hsin.congr_deriv (by rw [neumannCosineMode_def]; ring)

/-- Any time-modulated spatial cosine mode `(X, τ) ↦ a τ * neumannCosineMode L n X` satisfies the
homogeneous Neumann boundary condition `IsNoFluxBCOn L I` for `0 < L`. -/
theorem isNoFluxBCOn_mul_neumannCosineMode {L : ℝ} (hL : 0 < L) (n : ℕ) (a : ℝ → ℝ) (I : Set ℝ) :
    IsNoFluxBCOn L I (fun X τ ↦ a τ * neumannCosineMode L n X) := by
  rw [isNoFluxBCOn_iff]
  refine ⟨hL, fun τ _ ↦ ⟨?_, ?_⟩⟩
  · refine ((hasDerivAt_neumannCosineMode L n (-L)).const_mul (a τ)).congr_deriv ?_
    simp
  · refine ((hasDerivAt_neumannCosineMode L n L).const_mul (a τ)).congr_deriv ?_
    have h2L : 2 * L ≠ 0 := by positivity
    have harg : neumannWaveNumber L n * (L + L) = (n : ℝ) * Real.pi := by
      rw [neumannWaveNumber_def]; field_simp [h2L]; ring
    rw [harg, Real.sin_nat_mul_pi, mul_zero, mul_zero]

/-- Every scalar multiple `(X, τ) ↦ c * neumannCosineMode L n X` satisfies the homogeneous Neumann
boundary condition `IsNoFluxBCOn L Set.univ` on `[-L, L]` for `0 < L`. -/
theorem isNoFluxBCOn_const_mul_neumannCosineMode {L : ℝ} (hL : 0 < L) (n : ℕ) (c : ℝ) :
    IsNoFluxBCOn L Set.univ (fun X _ ↦ c * neumannCosineMode L n X) :=
  isNoFluxBCOn_mul_neumannCosineMode hL n (fun _ ↦ c) Set.univ

/-- **Bounded-Domain Standing-Wave Mode Theorem**: if `0 < L` and `(β, lam)` satisfies the
homogeneous dispersion relation at the quantized Neumann wave number `neumannWaveNumber L n`, then
the real standing-wave perturbation
`((X, τ) ↦ Re(β 0 * exp(lam * τ)) * neumannCosineMode L n X,
  (X, τ) ↦ Re(β 1 * exp(lam * τ)) * neumannCosineMode L n X)`
solves the real linearized reaction–diffusion PDE `IsLinearizedRDSol p D Vstar Nstar` and
satisfies homogeneous Neumann boundary conditions `IsNoFluxBCOn L Set.univ` on `[-L, L]`. -/
theorem isLinearizedRDSol_and_isNoFluxBCOn_neumannCosineMode {p : MorrisLecarParams}
    {D Vstar Nstar L : ℝ} (hL : 0 < L) (n : ℕ) {β : Fin 2 → ℂ} {lam : ℂ}
    (hmode : (homogeneousModeMatrix p Vstar Nstar D (neumannWaveNumber L n) lam).mulVec β = 0) :
    IsLinearizedRDSol p D Vstar Nstar
        (fun X τ ↦ (β 0 * Complex.exp (lam * (τ : ℂ))).re * neumannCosineMode L n X)
        (fun X τ ↦ (β 1 * Complex.exp (lam * (τ : ℂ))).re * neumannCosineMode L n X) ∧
      IsNoFluxBCOn L Set.univ
        (fun X τ ↦ (β 0 * Complex.exp (lam * (τ : ℂ))).re * neumannCosineMode L n X) ∧
      IsNoFluxBCOn L Set.univ
        (fun X τ ↦ (β 1 * Complex.exp (lam * (τ : ℂ))).re * neumannCosineMode L n X) := by
  set k : ℝ := neumannWaveNumber L n
  obtain ⟨hrow0, hrow1⟩ :=
    (homogeneousModeMatrix_mulVec_eq_zero_iff_coords p Vstar Nstar D k lam β).mp hmode
  have htime : ∀ i : Fin 2, ∀ τ : ℝ,
      HasDerivAt (fun s : ℝ ↦ (β i * Complex.exp (lam * (s : ℂ))).re)
        (lam * (β i * Complex.exp (lam * (τ : ℂ)))).re τ := by
    intro i τ
    have hc : HasDerivAt (fun s : ℝ ↦ β i * Complex.exp (lam * (s : ℂ)))
        (lam * (β i * Complex.exp (lam * (τ : ℂ)))) τ := by
      simpa [planeWaveMode_apply] using hasDerivAt_planeWaveMode_time β lam k 0 τ i
    exact hasDerivAt_re_of_complex hc
  refine ⟨IsLinearizedRDSol.of_hasDerivAt
    (V₀X := fun X τ ↦ (β 0 * Complex.exp (lam * (τ : ℂ))).re *
      (-k * Real.sin (k * (X + L))))
    (V₀XX := fun X τ ↦ (β 0 * Complex.exp (lam * (τ : ℂ))).re *
      (-k ^ 2 * neumannCosineMode L n X))
    (fun X τ ↦ (hasDerivAt_neumannCosineMode L n X).const_mul _)
    (fun X τ ↦ by
      have heq : (fun Y ↦ (β 0 * Complex.exp (lam * (τ : ℂ))).re *
          (-k * Real.sin (k * (Y + L)))) =
          fun Y ↦ (β 0 * Complex.exp (lam * (τ : ℂ))).re * deriv (neumannCosineMode L n) Y :=
        funext fun Y ↦ by rw [deriv_neumannCosineMode]
      rw [heq]
      exact (hasDerivAt_deriv_neumannCosineMode L n X).const_mul _)
    (fun X τ ↦ ?_) (fun X τ ↦ ?_),
    isNoFluxBCOn_mul_neumannCosineMode hL n _ Set.univ,
    isNoFluxBCOn_mul_neumannCosineMode hL n _ Set.univ⟩
  · refine ((htime 0 τ).mul_const (neumannCosineMode L n X)).congr_deriv ?_
    set E : ℂ := Complex.exp (lam * (τ : ℂ))
    have h0C : lam * (β 0 * E) =
        ((-k ^ 2 * D + p.fV Vstar Nstar : ℝ) : ℂ) * (β 0 * E) +
          (p.fN Vstar : ℂ) * (β 1 * E) := by
      linear_combination -E * hrow0
    have h0R : (lam * (β 0 * E)).re =
        (-k ^ 2 * D + p.fV Vstar Nstar) * (β 0 * E).re + p.fN Vstar * (β 1 * E).re := by
      simpa only [Complex.add_re, Complex.re_ofReal_mul] using congrArg Complex.re h0C
    rw [h0R]; ring
  · refine ((htime 1 τ).mul_const (neumannCosineMode L n X)).congr_deriv ?_
    set E : ℂ := Complex.exp (lam * (τ : ℂ))
    have h1C : lam * (β 1 * E) =
        (p.gV Vstar Nstar : ℂ) * (β 0 * E) + (p.gN Vstar : ℂ) * (β 1 * E) := by
      linear_combination -E * hrow1
    have h1R : (lam * (β 1 * E)).re =
        p.gV Vstar Nstar * (β 0 * E).re + p.gN Vstar * (β 1 * E).re := by
      simpa only [Complex.add_re, Complex.re_ofReal_mul] using congrArg Complex.re h1C
    rw [h1R]; ring

/-! ### 3. Trace, Determinant, Absence of Turing Instability, and Eigenvalue Regimes -/

/-- Trace `T = -k ^ 2 * D + f_V + g_N` of `dispersionMatrix p Vstar Nstar D k`. -/
def dispersionTrace (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) : ℝ :=
  -k ^ 2 * D + p.fV Vstar Nstar + p.gN Vstar

theorem dispersionTrace_def (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    dispersionTrace p Vstar Nstar D k = -k ^ 2 * D + p.fV Vstar Nstar + p.gN Vstar := rfl

@[simp]
theorem trace_dispersionMatrix (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    (dispersionMatrix p Vstar Nstar D k).trace = dispersionTrace p Vstar Nstar D k := by
  rw [Matrix.trace_fin_two, dispersionMatrix_apply_zero_zero, dispersionMatrix_apply_one_one,
    dispersionTrace_def]

@[simp]
theorem dispersionTrace_zero_right (p : MorrisLecarParams) (Vstar Nstar D : ℝ) :
    dispersionTrace p Vstar Nstar D 0 = p.fV Vstar Nstar + p.gN Vstar := by
  simp [dispersionTrace_def]

/-- Determinant `Δ = -k ^ 2 * D * g_N + f_V * g_N - g_V * f_N` of
`dispersionMatrix p Vstar Nstar D k`. -/
def dispersionDet (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) : ℝ :=
  -k ^ 2 * D * p.gN Vstar + p.fV Vstar Nstar * p.gN Vstar - p.gV Vstar Nstar * p.fN Vstar

theorem dispersionDet_def (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    dispersionDet p Vstar Nstar D k =
      -k ^ 2 * D * p.gN Vstar + p.fV Vstar Nstar * p.gN Vstar -
        p.gV Vstar Nstar * p.fN Vstar := rfl

@[simp]
theorem det_dispersionMatrix (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    (dispersionMatrix p Vstar Nstar D k).det = dispersionDet p Vstar Nstar D k := by
  rw [Matrix.det_fin_two, dispersionMatrix_apply_zero_zero, dispersionMatrix_apply_zero_one,
    dispersionMatrix_apply_one_zero, dispersionMatrix_apply_one_one, dispersionDet_def]
  ring

@[simp]
theorem dispersionDet_zero_right (p : MorrisLecarParams) (Vstar Nstar D : ℝ) :
    dispersionDet p Vstar Nstar D 0 =
      p.fV Vstar Nstar * p.gN Vstar - p.gV Vstar Nstar * p.fN Vstar := by
  simp [dispersionDet_def]

/-- Quadratic discriminant `T ^ 2 - 4 * Δ` of the dispersion characteristic polynomial at wave
number `k`. -/
def dispersionDisc (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) : ℝ :=
  dispersionTrace p Vstar Nstar D k ^ 2 - 4 * dispersionDet p Vstar Nstar D k

theorem dispersionDisc_def (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    dispersionDisc p Vstar Nstar D k =
      dispersionTrace p Vstar Nstar D k ^ 2 - 4 * dispersionDet p Vstar Nstar D k := rfl

/-- Completed-square decomposition of `dispersionDisc` in `k ^ 2 * D`:
`dispersionDisc = (k ^ 2 * D - (f_V - g_N)) ^ 2 + 4 * g_V * f_N`. -/
theorem dispersionDisc_eq_sq_add (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) :
    dispersionDisc p Vstar Nstar D k =
      (k ^ 2 * D - (p.fV Vstar Nstar - p.gN Vstar)) ^ 2 +
        4 * p.gV Vstar Nstar * p.fN Vstar := by
  rw [dispersionDisc_def, dispersionTrace_def, dispersionDet_def]
  ring

/-- The homogeneous algebraic plane-wave system admits a nonzero amplitude vector `β ≠ 0` if and
only if `homogeneousModeMatrix p Vstar Nstar D k lam` is singular (`det = 0`). -/
theorem exists_mulVec_homogeneousModeMatrix_eq_zero_iff (p : MorrisLecarParams)
    (Vstar Nstar D k : ℝ) (lam : ℂ) :
    (∃ β : Fin 2 → ℂ, β ≠ 0 ∧ (homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0) ↔
      (homogeneousModeMatrix p Vstar Nstar D k lam).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

/-- Explicit quadratic characteristic polynomial formula for the determinant of
`homogeneousModeMatrix`: `det = lam ^ 2 - T * lam + Δ`. -/
theorem det_homogeneousModeMatrix (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) (lam : ℂ) :
    (homogeneousModeMatrix p Vstar Nstar D k lam).det =
      lam ^ 2 - (dispersionTrace p Vstar Nstar D k : ℂ) * lam +
        (dispersionDet p Vstar Nstar D k : ℂ) := by
  rw [Matrix.det_fin_two, homogeneousModeMatrix_apply_zero_zero,
    homogeneousModeMatrix_apply_zero_one, homogeneousModeMatrix_apply_one_zero,
    homogeneousModeMatrix_apply_one_one, dispersionTrace_def, dispersionDet_def]
  push_cast
  ring

/-- Evaluating the characteristic polynomial of `dispersionMatrix` at `lam : ℂ` coincides with
`(homogeneousModeMatrix p Vstar Nstar D k lam).det`. -/
theorem aeval_charpoly_dispersionMatrix (p : MorrisLecarParams) (Vstar Nstar D k : ℝ) (lam : ℂ) :
    aeval lam (dispersionMatrix p Vstar Nstar D k).charpoly =
      (homogeneousModeMatrix p Vstar Nstar D k lam).det := by
  rw [Matrix.charpoly_fin_two, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, aeval_C,
    Matrix.det_fin_two, ← Matrix.det_fin_two, trace_dispersionMatrix, det_dispersionMatrix,
    det_homogeneousModeMatrix]
  rfl

/-- **Dispersion trace negativity**: for nonnegative diffusivity `0 ≤ D` and any single-cell
linearly stable equilibrium `(Vstar, Nstar)`, `dispersionTrace p Vstar Nstar D k < 0` for all
wave numbers `k : ℝ`. -/
theorem dispersionTrace_neg {p : MorrisLecarParams} {Vstar Nstar D : ℝ} (hD : 0 ≤ D)
    (hst : p.IsLinearlyStableEquilibrium Vstar Nstar) (k : ℝ) :
    dispersionTrace p Vstar Nstar D k < 0 := by
  rw [dispersionTrace_def]
  nlinarith [mul_nonneg (sq_nonneg k) hD, hst.trace_neg]

/-- **Dispersion determinant positivity**: for nonnegative diffusivity `0 ≤ D`, positive potassium
rate scale `0 < p.psi`, and any single-cell linearly stable equilibrium `(Vstar, Nstar)`,
`0 < dispersionDet p Vstar Nstar D k` for all wave numbers `k : ℝ` because `g_N < 0`. -/
theorem dispersionDet_pos {p : MorrisLecarParams} {Vstar Nstar D : ℝ} (hD : 0 ≤ D)
    (hpsi : 0 < p.psi) (hst : p.IsLinearlyStableEquilibrium Vstar Nstar) (k : ℝ) :
    0 < dispersionDet p Vstar Nstar D k := by
  rw [dispersionDet_def]
  have hgN : p.gN Vstar < 0 := p.gN_neg hpsi Vstar
  have hdiff : 0 ≤ -k ^ 2 * D * p.gN Vstar := by
    nlinarith [mul_nonneg (sq_nonneg k) hD]
  linarith [hst.det_pos]

/-- Every root `lam : ℂ` of `(homogeneousModeMatrix p Vstar Nstar D k lam).det = 0` has strictly
negative real part whenever `0 ≤ D`, `0 < p.psi`, and `p.IsLinearlyStableEquilibrium Vstar Nstar`.
-/
theorem re_neg_of_det_homogeneousModeMatrix_eq_zero {p : MorrisLecarParams}
    {Vstar Nstar D : ℝ} (hD : 0 ≤ D) (hpsi : 0 < p.psi)
    (hst : p.IsLinearlyStableEquilibrium Vstar Nstar) (k : ℝ) {lam : ℂ}
    (hdet : (homogeneousModeMatrix p Vstar Nstar D k lam).det = 0) :
    lam.re < 0 := by
  have hT : 0 < -dispersionTrace p Vstar Nstar D k :=
    neg_pos.mpr (dispersionTrace_neg hD hst k)
  have hΔ : 0 < dispersionDet p Vstar Nstar D k := dispersionDet_pos hD hpsi hst k
  have hquad : lam ^ 2 + ((-dispersionTrace p Vstar Nstar D k : ℝ) : ℂ) * lam +
      (dispersionDet p Vstar Nstar D k : ℂ) = 0 := by
    rw [det_homogeneousModeMatrix] at hdet
    push_cast
    linear_combination hdet
  exact (ODE.forall_re_neg_of_quadratic_iff
    (-dispersionTrace p Vstar Nstar D k) (dispersionDet p Vstar Nstar D k)).mpr ⟨hT, hΔ⟩ lam hquad

/-- **Universal Complex Plane-Wave Decay Rate Theorem**: for `0 ≤ D`, `0 < p.psi`, and any
linearly stable single-cell equilibrium `(Vstar, Nstar)`, every nontrivial solution `β ≠ 0` of
`(homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0` satisfies `lam.re < 0`. -/
theorem re_neg_of_homogeneousModeMatrix_mulVec_eq_zero {p : MorrisLecarParams}
    {Vstar Nstar D : ℝ} (hD : 0 ≤ D) (hpsi : 0 < p.psi)
    (hst : p.IsLinearlyStableEquilibrium Vstar Nstar) (k : ℝ) {lam : ℂ} {β : Fin 2 → ℂ}
    (hβ : β ≠ 0) (hmode : (homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0) :
    lam.re < 0 :=
  re_neg_of_det_homogeneousModeMatrix_eq_zero hD hpsi hst k
    ((exists_mulVec_homogeneousModeMatrix_eq_zero_iff p Vstar Nstar D k lam).mp ⟨β, hβ, hmode⟩)

/-- **Hurwitz Stability of the Dispersion Matrix**: for `0 ≤ D`, `0 < p.psi`, and any linearly
stable single-cell equilibrium `(Vstar, Nstar)`, `dispersionMatrix p Vstar Nstar D k` is Hurwitz
stable for every wave number `k : ℝ`. -/
theorem isHurwitzStable_dispersionMatrix {p : MorrisLecarParams} {Vstar Nstar D : ℝ}
    (hD : 0 ≤ D) (hpsi : 0 < p.psi) (hst : p.IsLinearlyStableEquilibrium Vstar Nstar) (k : ℝ) :
    Matrix.IsHurwitzStable (dispersionMatrix p Vstar Nstar D k) := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_dispersionMatrix, det_dispersionMatrix]
  exact ⟨dispersionTrace_neg hD hst k, dispersionDet_pos hD hpsi hst k⟩

/-- Pointwise modulus of `planeWaveMode`: the spatial oscillatory factor `exp(I * k * X)` has unit
modulus, leaving `‖β i‖ * Real.exp (lam.re * τ)`. -/
theorem norm_planeWaveMode (β : Fin 2 → ℂ) (lam : ℂ) (k X τ : ℝ) (i : Fin 2) :
    ‖planeWaveMode β lam k X τ i‖ = ‖β i‖ * Real.exp (lam.re * τ) := by
  rw [planeWaveMode_apply, norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.add_re, Complex.mul_re]

/-- **Exponential Decay of Plane Waves**: whenever `lam.re < 0`, the modulus
`‖planeWaveMode β lam k X τ i‖` decays to `0` as `τ → +∞` at every spatial point `X : ℝ` and
component `i : Fin 2`. -/
theorem tendsto_norm_planeWaveMode_atTop_zero {lam : ℂ} (hre : lam.re < 0)
    (β : Fin 2 → ℂ) (k X : ℝ) (i : Fin 2) :
    Tendsto (fun τ : ℝ ↦ ‖planeWaveMode β lam k X τ i‖) atTop (𝓝 0) := by
  have hlim : Tendsto (fun τ : ℝ ↦ ‖β i‖ * Real.exp (-((-lam.re) * τ))) atTop (𝓝 (‖β i‖ * 0)) :=
    tendsto_const_nhds.mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (neg_pos.mpr hre)))
  rw [mul_zero] at hlim
  exact hlim.congr fun τ ↦ by rw [norm_planeWaveMode, neg_mul, neg_neg]

/-- Vector-valued convergence `planeWaveMode β lam k X τ → 0` as `τ → +∞` when `lam.re < 0`. -/
theorem tendsto_planeWaveMode_atTop_zero {lam : ℂ} (hre : lam.re < 0)
    (β : Fin 2 → ℂ) (k X : ℝ) (i : Fin 2) :
    Tendsto (fun τ : ℝ ↦ planeWaveMode β lam k X τ i) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_planeWaveMode_atTop_zero hre β k X i)

/-- Every nontrivial plane-wave solution of `IsComplexLinearizedRDSol p D Vstar Nstar` around a
linearly stable equilibrium (`0 ≤ D`, `0 < p.psi`) decays exponentially to `0` as `τ → +∞`. -/
theorem tendsto_norm_planeWaveMode_atTop_zero_of_isLinearlyStableEquilibrium
    {p : MorrisLecarParams} {Vstar Nstar D : ℝ} (hD : 0 ≤ D) (hpsi : 0 < p.psi)
    (hst : p.IsLinearlyStableEquilibrium Vstar Nstar) {β : Fin 2 → ℂ} (hβ : β ≠ 0)
    {lam : ℂ} {k : ℝ}
    (hsol : IsComplexLinearizedRDSol p D Vstar Nstar
      (fun X τ ↦ planeWaveMode β lam k X τ 0)
      (fun X τ ↦ planeWaveMode β lam k X τ 1))
    (X : ℝ) (i : Fin 2) :
    Tendsto (fun τ : ℝ ↦ ‖planeWaveMode β lam k X τ i‖) atTop (𝓝 0) :=
  tendsto_norm_planeWaveMode_atTop_zero
    (re_neg_of_homogeneousModeMatrix_mulVec_eq_zero hD hpsi hst k hβ
      ((isComplexLinearizedRDSol_planeWaveMode_iff p D Vstar Nstar β lam k).mp hsol))
    β k X i

/-- Every nontrivial bounded-domain Neumann standing-wave mode around a linearly stable
equilibrium (`0 ≤ D`, `0 < p.psi`) decays to `0` as `τ → +∞` at every spatial point `X : ℝ`. -/
theorem tendsto_standingWave_atTop_zero {p : MorrisLecarParams} {Vstar Nstar D L : ℝ}
    (hD : 0 ≤ D) (hpsi : 0 < p.psi) (hst : p.IsLinearlyStableEquilibrium Vstar Nstar)
    (n : ℕ) {β : Fin 2 → ℂ} (hβ : β ≠ 0) {lam : ℂ}
    (hmode : (homogeneousModeMatrix p Vstar Nstar D (neumannWaveNumber L n) lam).mulVec β = 0)
    (X : ℝ) (i : Fin 2) :
    Tendsto (fun τ : ℝ ↦ (β i * Complex.exp (lam * (τ : ℂ))).re * neumannCosineMode L n X)
      atTop (𝓝 0) := by
  have hre : lam.re < 0 :=
    re_neg_of_homogeneousModeMatrix_mulVec_eq_zero hD hpsi hst (neumannWaveNumber L n) hβ hmode
  have hc : Tendsto (fun τ : ℝ ↦ planeWaveMode β lam (neumannWaveNumber L n) 0 τ i)
      atTop (𝓝 0) :=
    tendsto_planeWaveMode_atTop_zero hre β (neumannWaveNumber L n) 0 i
  have hre0 : Tendsto (fun τ : ℝ ↦ (planeWaveMode β lam (neumannWaveNumber L n) 0 τ i).re)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp hc
  have hre_lim : Tendsto (fun τ : ℝ ↦ (β i * Complex.exp (lam * (τ : ℂ))).re) atTop (𝓝 0) :=
    hre0.congr fun τ ↦ by simp [planeWaveMode_apply]
  simpa only [zero_mul] using hre_lim.mul_const (neumannCosineMode L n X)

/-- Diffusion-driven (Turing) linear instability of a single-cell equilibrium `(Vstar, Nstar)`:
`(Vstar, Nstar)` is linearly stable in the absence of diffusion, yet for some positive diffusion
coefficient `D > 0`, wave number `k : ℝ`, complex growth rate `lam : ℂ` with `0 ≤ lam.re`, and
nonzero amplitude vector `β : Fin 2 → ℂ`, the homogeneous plane-wave dispersion relation holds. -/
def HasTuringInstability (p : MorrisLecarParams) (Vstar Nstar : ℝ) : Prop :=
  p.IsLinearlyStableEquilibrium Vstar Nstar ∧
    ∃ D > 0, ∃ k : ℝ, ∃ lam : ℂ, ∃ β : Fin 2 → ℂ,
      β ≠ 0 ∧ (homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0 ∧ 0 ≤ lam.re

theorem hasTuringInstability_def (p : MorrisLecarParams) (Vstar Nstar : ℝ) :
    HasTuringInstability p Vstar Nstar =
      (p.IsLinearlyStableEquilibrium Vstar Nstar ∧
        ∃ D > 0, ∃ k : ℝ, ∃ lam : ℂ, ∃ β : Fin 2 → ℂ,
          β ≠ 0 ∧ (homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0 ∧ 0 ≤ lam.re) := rfl

@[simp, grind =]
theorem hasTuringInstability_iff {p : MorrisLecarParams} {Vstar Nstar : ℝ} :
    HasTuringInstability p Vstar Nstar ↔
      p.IsLinearlyStableEquilibrium Vstar Nstar ∧
        ∃ D > 0, ∃ k : ℝ, ∃ lam : ℂ, ∃ β : Fin 2 → ℂ,
          β ≠ 0 ∧ (homogeneousModeMatrix p Vstar Nstar D k lam).mulVec β = 0 ∧ 0 ≤ lam.re :=
  Iff.rfl

/-- **Absence of Turing Instability**: whenever the potassium rate constant satisfies `0 < p.psi`,
no single-cell equilibrium `(Vstar, Nstar)` of the smooth muscle cell Morris–Lecar model can
undergo diffusion-driven linear instability. -/
theorem not_hasTuringInstability {p : MorrisLecarParams} (hpsi : 0 < p.psi) (Vstar Nstar : ℝ) :
    ¬ HasTuringInstability p Vstar Nstar := by
  rintro ⟨hst, D, hD, k, lam, β, hβ, hmode, hre⟩
  exact not_lt_of_ge hre
    (re_neg_of_homogeneousModeMatrix_mulVec_eq_zero hD.le hpsi hst k hβ hmode)

/-- Biophysical Morris–Lecar parameter sets (`p.IsBiophysical`) never exhibit Turing instability.
-/
theorem MorrisLecarParams.IsBiophysical.not_hasTuringInstability {p : MorrisLecarParams}
    (hp : p.IsBiophysical) (Vstar Nstar : ℝ) :
    ¬ HasTuringInstability p Vstar Nstar :=
  Papers.arxiv_2111_00168.not_hasTuringInstability hp.psi_pos Vstar Nstar

/-! ### 4. Guarded Real Quadratic Formula vs. Complex-Conjugate Focus Regime -/

/-- Guarded real quadratic root equivalence when `0 ≤ dispersionDisc p Vstar Nstar D k`. -/
theorem det_homogeneousModeMatrix_ofReal_eq_zero_iff {p : MorrisLecarParams}
    {Vstar Nstar D k : ℝ} (hdisc : 0 ≤ dispersionDisc p Vstar Nstar D k) (lam : ℝ) :
    (homogeneousModeMatrix p Vstar Nstar D k (lam : ℂ)).det = 0 ↔
      lam = dispersionTrace p Vstar Nstar D k / 2 +
          Real.sqrt (dispersionDisc p Vstar Nstar D k) / 2 ∨
        lam = dispersionTrace p Vstar Nstar D k / 2 -
          Real.sqrt (dispersionDisc p Vstar Nstar D k) / 2 := by
  set T : ℝ := dispersionTrace p Vstar Nstar D k
  set Δ : ℝ := dispersionDet p Vstar Nstar D k
  set s : ℝ := Real.sqrt (dispersionDisc p Vstar Nstar D k)
  have hs_sq : s ^ 2 = T ^ 2 - 4 * Δ := Real.sq_sqrt hdisc
  have hcast : (homogeneousModeMatrix p Vstar Nstar D k (lam : ℂ)).det =
      ((lam ^ 2 - T * lam + Δ : ℝ) : ℂ) := by
    rw [det_homogeneousModeMatrix]; push_cast; rfl
  have hfac : lam ^ 2 - T * lam + Δ = (lam - (T / 2 + s / 2)) * (lam - (T / 2 - s / 2)) := by
    linear_combination (1 / 4 : ℝ) * hs_sq
  rw [hcast, Complex.ofReal_eq_zero, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Guarded Real Quadratic Formula in the Nonnegative-Discriminant Regime**: when
`0 ≤ dispersionDisc p Vstar Nstar D k`, the real roots of
`(homogeneousModeMatrix p Vstar Nstar D k (lam : ℂ)).det = 0` are `T / 2 ± √(T ^ 2 - 4 * Δ) / 2`,
and under `0 ≤ D`, `0 < p.psi`, and `p.IsLinearlyStableEquilibrium Vstar Nstar`, both real roots
are strictly negative. -/
theorem real_eigenvalues_of_dispersionDisc_nonneg {p : MorrisLecarParams}
    {Vstar Nstar D k : ℝ} (hdisc : 0 ≤ dispersionDisc p Vstar Nstar D k) :
    (∀ lam : ℝ,
      (homogeneousModeMatrix p Vstar Nstar D k (lam : ℂ)).det = 0 ↔
        lam = dispersionTrace p Vstar Nstar D k / 2 +
            Real.sqrt (dispersionDisc p Vstar Nstar D k) / 2 ∨
          lam = dispersionTrace p Vstar Nstar D k / 2 -
            Real.sqrt (dispersionDisc p Vstar Nstar D k) / 2) ∧
    (0 ≤ D → 0 < p.psi → p.IsLinearlyStableEquilibrium Vstar Nstar →
      dispersionTrace p Vstar Nstar D k / 2 +
          Real.sqrt (dispersionDisc p Vstar Nstar D k) / 2 < 0 ∧
        dispersionTrace p Vstar Nstar D k / 2 -
          Real.sqrt (dispersionDisc p Vstar Nstar D k) / 2 < 0) := by
  refine ⟨det_homogeneousModeMatrix_ofReal_eq_zero_iff hdisc, fun hD hpsi hst ↦ ?_⟩
  set r₁ : ℝ := dispersionTrace p Vstar Nstar D k / 2 +
    Real.sqrt (dispersionDisc p Vstar Nstar D k) / 2
  set r₂ : ℝ := dispersionTrace p Vstar Nstar D k / 2 -
    Real.sqrt (dispersionDisc p Vstar Nstar D k) / 2
  have hdet₁ : (homogeneousModeMatrix p Vstar Nstar D k (r₁ : ℂ)).det = 0 :=
    (det_homogeneousModeMatrix_ofReal_eq_zero_iff hdisc r₁).mpr (Or.inl rfl)
  have hdet₂ : (homogeneousModeMatrix p Vstar Nstar D k (r₂ : ℂ)).det = 0 :=
    (det_homogeneousModeMatrix_ofReal_eq_zero_iff hdisc r₂).mpr (Or.inr rfl)
  exact ⟨by simpa using re_neg_of_det_homogeneousModeMatrix_eq_zero hD hpsi hst k hdet₁,
    by simpa using re_neg_of_det_homogeneousModeMatrix_eq_zero hD hpsi hst k hdet₂⟩

/-- **Short-Wavelength Eventual Realness**: for any positive diffusivity `0 < D`, there exists a
wave-number threshold `K₀ ≥ 0` such that `0 ≤ dispersionDisc p Vstar Nstar D k` holds for all
wave numbers `k : ℝ` with `K₀ ≤ |k|`. -/
theorem exists_dispersionDisc_nonneg_of_abs_ge (p : MorrisLecarParams) (Vstar Nstar : ℝ)
    {D : ℝ} (hD : 0 < D) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ k : ℝ, K₀ ≤ |k| → 0 ≤ dispersionDisc p Vstar Nstar D k := by
  set S : ℝ := Real.sqrt (max 0 (-4 * p.gV Vstar Nstar * p.fN Vstar))
  set M : ℝ := max 0 ((p.fV Vstar Nstar - p.gN Vstar + S) / D)
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun k hk ↦ ?_⟩
  have hk_sq : M ≤ k ^ 2 := by
    have h1 : Real.sqrt M ^ 2 ≤ |k| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg M) hk 2
    rwa [Real.sq_sqrt hM, sq_abs] at h1
  have hS_le : S ≤ k ^ 2 * D - (p.fV Vstar Nstar - p.gN Vstar) := by
    have hmul : p.fV Vstar Nstar - p.gN Vstar + S ≤ k ^ 2 * D :=
      (div_le_iff₀ hD).mp ((le_max_right _ _).trans hk_sq)
    linarith
  have hS_sq : S ^ 2 ≤ (k ^ 2 * D - (p.fV Vstar Nstar - p.gN Vstar)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hS_le 2
  have hmax : -4 * p.gV Vstar Nstar * p.fN Vstar ≤ S ^ 2 := by
    dsimp [S]; rw [Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
  rw [dispersionDisc_eq_sq_add]; linarith

/-- When `dispersionDisc p Vstar Nstar D k < 0`, `homogeneousModeMatrix` is nonsingular at every
real candidate growth rate `r : ℝ`. -/
theorem det_homogeneousModeMatrix_ofReal_ne_zero_of_dispersionDisc_neg {p : MorrisLecarParams}
    {Vstar Nstar D k : ℝ} (hdisc : dispersionDisc p Vstar Nstar D k < 0) (r : ℝ) :
    (homogeneousModeMatrix p Vstar Nstar D k (r : ℂ)).det ≠ 0 := by
  set T : ℝ := dispersionTrace p Vstar Nstar D k
  set Δ : ℝ := dispersionDet p Vstar Nstar D k
  rw [det_homogeneousModeMatrix]
  intro h0
  have hre : r ^ 2 - T * r + Δ = 0 := by
    simpa [Complex.sub_re, Complex.add_re, Complex.mul_re, sq] using congrArg Complex.re h0
  have hcs : r ^ 2 - T * r + Δ = (r - T / 2) ^ 2 - dispersionDisc p Vstar Nstar D k / 4 := by
    rw [dispersionDisc_def]; dsimp [T, Δ]; ring
  nlinarith [sq_nonneg (r - T / 2)]

/-- **Complex-Conjugate Focus Dispersion Theorem**: when `dispersionDisc p Vstar Nstar D k < 0`,
1. no real growth rate `r : ℝ` admits a nonzero mode vector `β ≠ 0` solving
   `(homogeneousModeMatrix p Vstar Nstar D k (r : ℂ)).mulVec β = 0`;
2. there exist complex-conjugate eigenvalues
   `lam₁ = ⟨T / 2, √(4 * Δ - T ^ 2) / 2⟩` and `lam₂ = starRingEnd ℂ lam₁` with `lam₁.im ≠ 0`,
   `lam₁.re = T / 2`, and explicit nonzero eigenvectors `β₁, β₂ : Fin 2 → ℂ` solving
   `(homogeneousModeMatrix p Vstar Nstar D k lam₁).mulVec β₁ = 0` and
   `(homogeneousModeMatrix p Vstar Nstar D k lam₂).mulVec β₂ = 0`, whose common real part `T / 2`
   is strictly negative whenever `0 ≤ D` and `p.IsLinearlyStableEquilibrium Vstar Nstar`. -/
theorem no_real_eigenvalue_and_exists_complex_of_dispersionDisc_neg {p : MorrisLecarParams}
    {Vstar Nstar D k : ℝ} (hdisc : dispersionDisc p Vstar Nstar D k < 0) :
    (∀ (r : ℝ) (β : Fin 2 → ℂ), β ≠ 0 →
      (homogeneousModeMatrix p Vstar Nstar D k (r : ℂ)).mulVec β ≠ 0) ∧
    (∃ lam₁ lam₂ : ℂ, ∃ β₁ β₂ : Fin 2 → ℂ,
      lam₁ = ⟨dispersionTrace p Vstar Nstar D k / 2,
        Real.sqrt (4 * dispersionDet p Vstar Nstar D k -
          dispersionTrace p Vstar Nstar D k ^ 2) / 2⟩ ∧
      lam₂ = starRingEnd ℂ lam₁ ∧
      lam₁.re = dispersionTrace p Vstar Nstar D k / 2 ∧
      lam₂.re = dispersionTrace p Vstar Nstar D k / 2 ∧
      0 < lam₁.im ∧ lam₁.im ≠ 0 ∧ lam₂.im ≠ 0 ∧
      β₁ ≠ 0 ∧ β₂ ≠ 0 ∧
      (homogeneousModeMatrix p Vstar Nstar D k lam₁).mulVec β₁ = 0 ∧
      (homogeneousModeMatrix p Vstar Nstar D k lam₂).mulVec β₂ = 0 ∧
      (0 ≤ D → p.IsLinearlyStableEquilibrium Vstar Nstar → lam₁.re < 0 ∧ lam₂.re < 0)) := by
  refine ⟨fun r β hβ hmv ↦ det_homogeneousModeMatrix_ofReal_ne_zero_of_dispersionDisc_neg hdisc r
    ((exists_mulVec_homogeneousModeMatrix_eq_zero_iff p Vstar Nstar D k (r : ℂ)).mp ⟨β, hβ, hmv⟩),
    ?_⟩
  set T : ℝ := dispersionTrace p Vstar Nstar D k
  set Δ : ℝ := dispersionDet p Vstar Nstar D k
  have hpos : 0 < 4 * Δ - T ^ 2 := by rw [dispersionDisc_def] at hdisc; linarith
  set ω : ℝ := Real.sqrt (4 * Δ - T ^ 2) / 2
  have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr hpos) zero_lt_two
  have hω_sq : ω ^ 2 = Δ - T ^ 2 / 4 := by dsimp [ω]; rw [div_pow, Real.sq_sqrt hpos.le]; ring
  set lam₁ : ℂ := ⟨T / 2, ω⟩; set lam₂ : ℂ := ⟨T / 2, -ω⟩
  set a : ℝ := -k ^ 2 * D + p.fV Vstar Nstar; set b : ℝ := p.fN Vstar
  set c : ℝ := p.gV Vstar Nstar; set d : ℝ := p.gN Vstar
  have hT_eq : T = a + d := by dsimp [T, a, d]; rw [dispersionTrace_def]
  have hΔ_eq : Δ = a * d - c * b := by dsimp [Δ, a, b, c, d]; rw [dispersionDet_def]; ring
  have hquad_of : ∀ z : ℂ, z.re = T / 2 → z.im ^ 2 = Δ - T ^ 2 / 4 →
      ((a : ℂ) - z) * ((d : ℂ) - z) - (b : ℂ) * (c : ℂ) = 0 := by
    intro z hz_re hz_im
    have hpoly : ((a : ℂ) - z) * ((d : ℂ) - z) - (b : ℂ) * (c : ℂ) =
        z ^ 2 - (T : ℂ) * z + (Δ : ℂ) := by
      rw [hT_eq, hΔ_eq]; push_cast; ring
    rw [hpoly]
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re]
      nlinarith [hz_re, hz_im]
    · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im]
      rw [hz_re]; ring
  have hquad₁ : ((a : ℂ) - lam₁) * ((d : ℂ) - lam₁) - (b : ℂ) * (c : ℂ) = 0 :=
    hquad_of lam₁ rfl (by simpa [lam₁] using hω_sq)
  have hquad₂ : ((a : ℂ) - lam₂) * ((d : ℂ) - lam₂) - (b : ℂ) * (c : ℂ) = 0 :=
    hquad_of lam₂ rfl (by simp only [lam₂, neg_sq]; exact hω_sq)
  let β₁ : Fin 2 → ℂ := ![-(b : ℂ), (a : ℂ) - lam₁]
  let β₂ : Fin 2 → ℂ := ![-(b : ℂ), (a : ℂ) - lam₂]
  have hβ₁_ne : β₁ ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im (congrFun h0 1); simp [β₁, lam₁, hω_pos.ne'] at him
  have hβ₂_ne : β₂ ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im (congrFun h0 1); simp [β₂, lam₂, hω_pos.ne'] at him
  refine ⟨lam₁, lam₂, β₁, β₂, rfl, by apply Complex.ext <;> simp [lam₁, lam₂],
    rfl, rfl, hω_pos, hω_pos.ne', neg_ne_zero.mpr hω_pos.ne', hβ₁_ne, hβ₂_ne, ?_, ?_, ?_⟩
  · rw [homogeneousModeMatrix_mulVec_eq_zero_iff_coords]
    dsimp [β₁]; exact ⟨by ring, by linear_combination hquad₁⟩
  · rw [homogeneousModeMatrix_mulVec_eq_zero_iff_coords]
    dsimp [β₂]; exact ⟨by ring, by linear_combination hquad₂⟩
  · intro hD hst; have hT_neg : T < 0 := dispersionTrace_neg hD hst k
    exact ⟨by dsimp [lam₁]; linarith, by dsimp [lam₂]; linarith⟩

/-! ### 5. Concrete Biophysical Regime Witnesses and Hypothesis-Sharpness Counterexample -/

/-- Concrete biophysical Morris–Lecar parameter set (`vCa = 1`) admitting the exact linearly
stable single-cell equilibrium `(V^*, N^*) = (0, 1 / 2)` whose dispersion discriminant is strictly
negative at `(D, k) = (1, 1 / 2)` (damped oscillatory focus modes, no real eigenvalue) and strictly
positive at `(D, k) = (1, 2)` (overdamped real node modes). -/
def focusNodeWitnessParams : MorrisLecarParams where
  gL := 1 / 2; gK := 1; gCa := 2; vL := -1; vK := -1; vCa := 1
  v1 := 0; v2 := 1; v3 := 0; v4 := 1 / 4; psi := 1

/-- Non-vacuity witness on genuine biophysical `MorrisLecarParams` (`vCa = 1`) simultaneously
inhabiting `IsBiophysical`, `IsLinearlyStableEquilibrium`, the negative-discriminant complex-focus
dispersion regime at nonzero wave number `k = 1 / 2` (`D = 1`), and the positive-discriminant
real-node dispersion regime at `k = 2` (`D = 1`). -/
theorem exists_biophysical_focus_and_node_dispersion :
    ∃ (p : MorrisLecarParams) (Vstar Nstar : ℝ),
      p.IsBiophysical ∧ p.vCa = 1 ∧
      p.IsLinearlyStableEquilibrium Vstar Nstar ∧
      dispersionDisc p Vstar Nstar 1 (1 / 2) < 0 ∧
      (∀ (r : ℝ) (β : Fin 2 → ℂ), β ≠ 0 →
        (homogeneousModeMatrix p Vstar Nstar 1 (1 / 2) (r : ℂ)).mulVec β ≠ 0) ∧
      0 < dispersionDisc p Vstar Nstar 1 2 := by
  let p := focusNodeWitnessParams
  have hp : p.IsBiophysical := by
    rw [MorrisLecarParams.isBiophysical_iff]; norm_num [p, focusNodeWitnessParams]
  have hfV : p.fV 0 (1 / 2) = -1 := by
    rw [MorrisLecarParams.fV_def]; norm_num [p, focusNodeWitnessParams]
  have hfN : p.fN 0 = -1 := by
    rw [MorrisLecarParams.fN_def]; norm_num [p, focusNodeWitnessParams]
  have hgV : p.gV 0 (1 / 2) = 2 := by
    rw [MorrisLecarParams.gV_def]; norm_num [p, focusNodeWitnessParams]
  have hgN : p.gN 0 = -1 := by
    rw [MorrisLecarParams.gN_def]; norm_num [p, focusNodeWitnessParams]
  have hst : p.IsLinearlyStableEquilibrium 0 (1 / 2) := by
    rw [MorrisLecarParams.isLinearlyStableEquilibrium_iff,
      MorrisLecarParams.isSingleCellEquilibrium_iff, MorrisLecarParams.voltageReaction_def,
      MorrisLecarParams.gateReaction_def, MorrisLecarParams.mInf_def,
      MorrisLecarParams.nInf_def, MorrisLecarParams.kRate_def, hfV, hfN, hgV, hgN]
    norm_num [p, focusNodeWitnessParams]
  have hdisc_neg : dispersionDisc p 0 (1 / 2) 1 (1 / 2) < 0 := by
    rw [dispersionDisc_eq_sq_add, hfV, hfN, hgV, hgN]; norm_num
  have hdisc_pos : 0 < dispersionDisc p 0 (1 / 2) 1 2 := by
    rw [dispersionDisc_eq_sq_add, hfV, hfN, hgV, hgN]; norm_num
  exact ⟨p, 0, 1 / 2, hp, rfl, hst, hdisc_neg,
    (no_real_eigenvalue_and_exists_complex_of_dispersionDisc_neg hdisc_neg).1, hdisc_pos⟩

/-- Sharpness of the biophysical positivity hypothesis `0 < p.psi` in `not_hasTuringInstability`:
when `p.psi < 0` (`g_N > 0`), a single-cell linearly stable equilibrium can undergo genuine
diffusion-driven instability (`HasTuringInstability`) with a strictly positive real growth rate
at `D > 0` and `k ≠ 0`. -/
theorem exists_hasTuringInstability_of_psi_neg :
    ∃ (p : MorrisLecarParams) (Vstar Nstar : ℝ),
      p.psi < 0 ∧ HasTuringInstability p Vstar Nstar := by
  let p : MorrisLecarParams :=
    { gL := 1, gK := 1, gCa := 1, vL := -1, vK := 1, vCa := 1,
      v1 := 0, v2 := 1, v3 := 0, v4 := 1 / 6, psi := -1 }
  have hfV : p.fV 0 (1 / 2) = -3 / 2 := by rw [MorrisLecarParams.fV_def]; norm_num [p]
  have hfN : p.fN 0 = 1 := by rw [MorrisLecarParams.fN_def]; norm_num [p]
  have hgV : p.gV 0 (1 / 2) = -3 := by rw [MorrisLecarParams.gV_def]; norm_num [p]
  have hgN : p.gN 0 = 1 := by rw [MorrisLecarParams.gN_def]; norm_num [p]
  have hst : p.IsLinearlyStableEquilibrium 0 (1 / 2) := by
    rw [MorrisLecarParams.isLinearlyStableEquilibrium_iff,
      MorrisLecarParams.isSingleCellEquilibrium_iff, MorrisLecarParams.voltageReaction_def,
      MorrisLecarParams.gateReaction_def, MorrisLecarParams.mInf_def,
      MorrisLecarParams.nInf_def, MorrisLecarParams.kRate_def, hfV, hfN, hgV, hgN]
    norm_num [p]
  have hdet_neg : dispersionDet p 0 (1 / 2) 2 1 < 0 := by
    rw [dispersionDet_def, hfV, hfN, hgV, hgN]; norm_num
  obtain ⟨μ, hμ_pos, hchar⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg
    (a := dispersionMatrix p 0 (1 / 2) 2 1 0 0) (b := dispersionMatrix p 0 (1 / 2) 2 1 0 1)
    (c := dispersionMatrix p 0 (1 / 2) 2 1 1 0) (d := dispersionMatrix p 0 (1 / 2) 2 1 1 1)
    (by simpa only [← Matrix.det_fin_two, det_dispersionMatrix] using hdet_neg)
  have hdet0 : (homogeneousModeMatrix p 0 (1 / 2) 2 1 (μ : ℂ)).det = 0 := by
    rw [det_homogeneousModeMatrix, ← trace_dispersionMatrix, ← det_dispersionMatrix,
      Matrix.trace_fin_two, Matrix.det_fin_two]
    exact ODE.isPlanarCharRoot_iff.mp hchar
  obtain ⟨β, hβ, hmv⟩ :=
    (exists_mulVec_homogeneousModeMatrix_eq_zero_iff p 0 (1 / 2) 2 1 (μ : ℂ)).mpr hdet0
  refine ⟨p, 0, 1 / 2, by norm_num [p], ?_⟩
  rw [hasTuringInstability_iff]
  exact ⟨hst, 2, by norm_num, 1, (μ : ℂ), β, hβ, hmv, by simpa using hμ_pos.le⟩

end Papers.arxiv_2111_00168

end
