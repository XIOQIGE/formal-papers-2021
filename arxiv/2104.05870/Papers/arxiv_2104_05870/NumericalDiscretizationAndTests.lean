/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Klibanov, Loc H. Nguyen, Hung V.
   Tran, "Numerical viscosity solutions to Hamilton-Jacobi equations via a Carleman estimate and
   the convexification method", arXiv:2104.05870, https://arxiv.org/abs/2104.05870, DOI:
   https://doi.org/10.1016/j.jcp.2021.110828. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import «Papers».arxiv_2104_05870.DomainAndViscosity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 2D Finite-Difference Discretization and Numerical Test Problems

Formalizes Section 5 (`\label{sec:num}`) of Klibanov, Nguyen, and Tran (`arXiv:2104.05870`):
1. **2D finite-difference discretization (`\eqref{5.1}`)**: `vec2`, `gridStep`, `gridPoint`,
   `gridVal`, `fdLaplacian`, `fdDerivX`, `fdDerivZ`, `discreteCostFunctional`,
   `discreteCostFunctional_nonneg`.
2. **Test 1 (`\eqref{F1}`--`\eqref{g1}`)**: `F_test1`, `f_test1`, `u_test1`,
   `test1_isViscositySolution`.
3. **Test 2 (`\eqref{F2}`--`\eqref{g2}`)**: `F_test2`, `f_test2`, `u_test2`,
   `test2_isViscositySolution`.
4. **Test 3 (`\eqref{5.9999}`)**: `G_test3`, `F_test3`, `f_test3`, `u_test3`,
   `test3_isDiscontinuousViscositySolution`.
5. **Test 4 (`\eqref{F4}`--`\eqref{f4}`)**: `F_test4`, `f_test4`, `u_test4`,
   `test4_isViscositySolution`.
6. **Test 5 (`\eqref{F6}`--`\eqref{f6}`)**: `G_test5`, `F_test5`, `F_test5_sq`, `f_test5`,
   `u_test5`, `test5_literal_counterexample`, `test5_counterexample`, `F_test5_repaired`,
   `test5_repaired_isDiscontinuousViscositySolution`.

## Formalization notes
In Section 5, Test 5 (`\eqref{F6}`), the source omits the square on $\cos(2\pi(x+z))$ in the
radicand $|G(x,z)|^2 + 4\pi^2\cos(2\pi(x+z))$, reverses the $\pm 1$ signs in $G(x,z)$ relative to
$\partial_x(-|x|) = -x/|x|$, and overestimates $|\nabla\phi(0,z)|^2 \le 1 + 4\pi + 4\pi^2 < 64$
instead of $1 + 4\pi + 8\pi^2 \approx 92.52 \in (64, 100)$, placing $|\nabla\phi|$ inside the
decreasing branch $(8, 10)$ of $r \mapsto \min\{r, |r - 10| + 6\}$ (`test5_counterexample`).
Replacing thresholds `(10, 6)` with `(12, 8)`, aligning the sign of $\pm 1$ with $-x/|x|$, and
squaring the cosine restores monotonicity on $[0, 10]$ (`F_test5_repaired`).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set TauCeti.PDE TopologicalSpace Topology
open scoped Gradient

namespace Papers.arxiv_2104_05870

/-! ### Section 5.1: 2D Finite-Difference Convexification Discretization -/

section FiniteDifference
/-- Construct a vector `(x, z)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def vec2 (x z : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, z]
@[simp] theorem vec2_zero (x z : ℝ) : vec2 x z 0 = x := rfl
@[simp] theorem vec2_one (x z : ℝ) : vec2 x z 1 = z := rfl
/-- Uniform 2D grid step $h = \delta_x = \delta_z = 2R / (N - 1)$ on $[-R, R]^2$. -/
@[expose] def gridStep (R : ℝ) (N : ℕ) : ℝ := 2 * R / ((N : ℝ) - 1)
theorem gridStep_def (R : ℝ) (N : ℕ) : gridStep R N = 2 * R / ((N : ℝ) - 1) := rfl
/-- The `(i, j)`-th 2D grid point $\mathbf{x}_{ij} = (-R + i h, -R + j h)$ (0-indexed). -/
@[expose] def gridPoint (R : ℝ) (N : ℕ) (i j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-R + (i : ℝ) * gridStep R N) (-R + (j : ℝ) * gridStep R N)
theorem gridPoint_def (R : ℝ) (N : ℕ) (i j : ℕ) :
    gridPoint R N i j = vec2 (-R + (i : ℝ) * gridStep R N) (-R + (j : ℝ) * gridStep R N) := rfl
/-- Totalized lookup of a grid array `U : Fin N → Fin N → ℝ` at 0-indexed coordinates `(i, j)`. -/
@[expose] def gridVal {N : ℕ} (U : Fin N → Fin N → ℝ) (i j : ℕ) : ℝ :=
  if h : i < N ∧ j < N then U ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
/-- Five-point finite-difference Laplacian $\Delta^h U(x_i, z_j)$ at interior indices `(i, j)`. -/
@[expose] def fdLaplacian (R : ℝ) (N : ℕ) (U : Fin N → Fin N → ℝ) (i j : ℕ) : ℝ :=
  (gridVal U i (j - 1) + gridVal U i (j + 1) + gridVal U (i - 1) j + gridVal U (i + 1) j -
    4 * gridVal U i j) / (gridStep R N) ^ 2
theorem fdLaplacian_def (R : ℝ) (N : ℕ) (U : Fin N → Fin N → ℝ) (i j : ℕ) :
    fdLaplacian R N U i j = (gridVal U i (j - 1) + gridVal U i (j + 1) +
      gridVal U (i - 1) j + gridVal U (i + 1) j - 4 * gridVal U i j) / (gridStep R N) ^ 2 := rfl
/-- Centered finite-difference $x$-derivative $\partial_x^h U(x_i, z_j)$. -/
@[expose] def fdDerivX (R : ℝ) (N : ℕ) (U : Fin N → Fin N → ℝ) (i j : ℕ) : ℝ :=
  (gridVal U (i + 1) j - gridVal U (i - 1) j) / (2 * gridStep R N)
theorem fdDerivX_def (R : ℝ) (N : ℕ) (U : Fin N → Fin N → ℝ) (i j : ℕ) :
    fdDerivX R N U i j = (gridVal U (i + 1) j - gridVal U (i - 1) j) / (2 * gridStep R N) := rfl
/-- Centered finite-difference $z$-derivative $\partial_z^h U(x_i, z_j)$. -/
@[expose] def fdDerivZ (R : ℝ) (N : ℕ) (U : Fin N → Fin N → ℝ) (i j : ℕ) : ℝ :=
  (gridVal U i (j + 1) - gridVal U i (j - 1)) / (2 * gridStep R N)
theorem fdDerivZ_def (R : ℝ) (N : ℕ) (U : Fin N → Fin N → ℝ) (i j : ℕ) :
    fdDerivZ R N U i j = (gridVal U i (j + 1) - gridVal U i (j - 1)) / (2 * gridStep R N) := rfl
/-- Discrete finite-difference convexification cost functional $J_{\lambda,\beta,\eta}(U)$
from Eq. (5.1) (`\label{5.1}`). -/
@[expose] def discreteCostFunctional (R : ℝ) (N : ℕ) (lam beta r b eps0 eta : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : Fin N → Fin N → ℝ) : ℝ :=
  (gridStep R N) ^ 2 * ∑ i ∈ Finset.Icc 1 (N - 2), ∑ j ∈ Finset.Icc 1 (N - 2),
    Real.exp (2 * lam * |((gridPoint R N i j 1 + r) / b)| ^ beta) *
      (-eps0 * fdLaplacian R N U i j + F (gridPoint R N i j) (gridVal U i j)
        (vec2 (fdDerivX R N U i j) (fdDerivZ R N U i j))) ^ 2 +
  eta * (gridStep R N) ^ 2 * ((∑ i : Fin N, ∑ j : Fin N, (U i j) ^ 2) +
    ∑ i ∈ Finset.Icc 1 (N - 2), ∑ j ∈ Finset.Icc 1 (N - 2),
      ((fdDerivX R N U i j) ^ 2 + (fdDerivZ R N U i j) ^ 2 + (fdLaplacian R N U i j) ^ 2))
/-- The discrete convexification functional is nonnegative whenever $\eta \ge 0$. -/
theorem discreteCostFunctional_nonneg (R : ℝ) (N : ℕ) (lam beta r b eps0 eta : ℝ)
    (heta : 0 ≤ eta) (F : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : Fin N → Fin N → ℝ) : 0 ≤ discreteCostFunctional R N lam beta r b eps0 eta F U := by
  rw [discreteCostFunctional]; refine add_nonneg
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)))
    (mul_nonneg (mul_nonneg heta (sq_nonneg _)) (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)))
end FiniteDifference

/-! ### Private Viscosity Calculus Helpers on `(-R, R)^2` -/

section Helpers
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev Jet2 := R2 × ℝ × R2
private def stepLine (x₀ : R2) (i : Fin 2) (t : ℝ) : R2 := x₀ + t • EuclideanSpace.single i 1
private lemma norm_euclid2_eq (v : R2) : ‖v‖ = √(v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_euclid2_sq (v : R2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma coord_eq_inner (v : R2) (i : Fin 2) : v i = ⟪v, EuclideanSpace.single i 1⟫_ℝ := by
  simp [EuclideanSpace.inner_single_right]
private lemma stepLine_zero (x₀ : R2) (i : Fin 2) : stepLine x₀ i 0 = x₀ := by simp [stepLine]
private lemma stepLine_coord_eq (x₀ : R2) (i : Fin 2) (t : ℝ) : stepLine x₀ i t i = x₀ i + t := by
  rw [stepLine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coord_eq_inner,
    EuclideanSpace.inner_single_right]; simp
private lemma stepLine_coord_eq_of_ne (x₀ : R2) {i j : Fin 2} (hij : j ≠ i) (t : ℝ) :
    stepLine x₀ i t j = x₀ j := by
  rw [stepLine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coord_eq_inner,
    EuclideanSpace.inner_single_right]; simp [hij]
private lemma stepLine_ne_of_ne_zero (x₀ : R2) (i : Fin 2) {t : ℝ} (ht0 : t ≠ 0) :
    stepLine x₀ i t ≠ x₀ := fun heq ↦ ht0 <| by
  have hi := (congrFun (congrArg WithLp.ofLp heq) i).symm.trans (stepLine_coord_eq x₀ i t)
  linarith
private lemma tendsto_stepLine_zero (x₀ : R2) (i : Fin 2) :
    Tendsto (stepLine x₀ i) (𝓝 0) (𝓝 x₀) := by
  have hc : Continuous (stepLine x₀ i) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa [stepLine, stepLine_zero] using hc.tendsto 0
private lemma stepLine_eventually_mem_cubeOpen {R : ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (i : Fin 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), stepLine x₀ i t ∈ (cubeOpen 2 R : Set _) :=
  (tendsto_stepLine_zero x₀ i) ((cubeOpen 2 R).isOpen.mem_nhds hx₀)
private lemma differentiableAt_of_contDiffOn_cubeClosed {R : ℝ} {φ : R2 → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (cubeClosed 2 R)) {x₀ : R2} (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) :
    DifferentiableAt ℝ φ x₀ :=
  (hφ.differentiableOn one_ne_zero).differentiableAt
    (Filter.mem_of_superset ((cubeOpen 2 R).isOpen.mem_nhds hx₀) (cubeOpen_subset_cubeClosed 2 R))
private lemma contDiff_coord2 (i : Fin 2) : ContDiff ℝ 1 (fun x : R2 ↦ x i) := by
  simpa [EuclideanSpace.inner_single_left] using
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff (n := (1 : ℕ∞))
private lemma continuous_jet_x (i : Fin 2) : Continuous (fun q : Jet2 ↦ q.1 i) :=
  (contDiff_coord2 i).continuous.comp continuous_fst
private lemma continuous_jet_s : Continuous (fun q : Jet2 ↦ q.2.1) :=
  continuous_fst.comp continuous_snd
private lemma continuous_jet_p : Continuous (fun q : Jet2 ↦ q.2.2) :=
  continuous_snd.comp continuous_snd
private lemma continuous_jet_pi (i : Fin 2) : Continuous (fun q : Jet2 ↦ q.2.2 i) :=
  (contDiff_coord2 i).continuous.comp continuous_jet_p
private lemma hasDerivAt_stepLine_coord (x₀ : R2) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ stepLine x₀ i t j) (if j = i then 1 else 0) 0 := by
  by_cases hji : j = i
  · subst hji; rw [ite_eq_left rfl, funext (stepLine_coord_eq x₀ j)]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x₀ j)
  · rw [ite_eq_right hji, funext (stepLine_coord_eq_of_ne x₀ hji)]
    exact hasDerivAt_const 0 (x₀ j)
private lemma hasDerivAt_stepLine_apply {φ : R2 → ℝ} {x₀ : R2} (hφ : DifferentiableAt ℝ φ x₀)
    (i : Fin 2) : HasDerivAt (fun t : ℝ ↦ φ (stepLine x₀ i t))
      (fderiv ℝ φ x₀ (EuclideanSpace.single i 1)) 0 := by
  have hl : HasDerivAt (stepLine x₀ i) (EuclideanSpace.single i 1) 0 := by
    convert (hasDerivAt_const (0 : ℝ) x₀).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))) using 1
    · ext t; simp [stepLine]
    · simp
  simpa [Function.comp_def, stepLine_zero] using
    (by simpa [stepLine_zero] using hφ.hasFDerivAt :
      HasFDerivAt φ (fderiv ℝ φ x₀) (stepLine x₀ i 0)).comp_hasDerivAt 0 hl
private lemma gradient_coord_eq_of_hasDerivAt {φ : R2 → ℝ} {x₀ : R2}
    (hφ : DifferentiableAt ℝ φ x₀) (i : Fin 2) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ φ (stepLine x₀ i t)) d 0) : gradient φ x₀ i = d := by
  rw [coord_eq_inner, ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
    hd.unique (hasDerivAt_stepLine_apply hφ i)]
private lemma hasDerivAt_stepLine_gradient {ψ : R2 → ℝ} {x₀ : R2} (hψ : DifferentiableAt ℝ ψ x₀)
    (i : Fin 2) : HasDerivAt (fun t : ℝ ↦ ψ (stepLine x₀ i t)) (gradient ψ x₀ i) 0 := by
  have hd := hasDerivAt_stepLine_apply hψ i; rwa [← gradient_coord_eq_of_hasDerivAt hψ i hd] at hd
private lemma gradWithin_coord_eq_of_hasDerivAt {R : ℝ} {φ : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (hφ : DifferentiableAt ℝ φ x₀) (i : Fin 2) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ φ (stepLine x₀ i t)) d 0) : gradWithin 2 R φ x₀ i = d := by
  rw [gradWithin_eq_gradient_of_mem_cubeOpen 2 R hx₀]
  exact gradient_coord_eq_of_hasDerivAt hφ i hd
private lemma gradWithin_coord_eq_of_isLocalExtr {R : ℝ} {u φ : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (hφ : DifferentiableAt ℝ φ x₀) (i : Fin 2) {d : ℝ}
    (hu : HasDerivAt (fun t : ℝ ↦ u (stepLine x₀ i t)) d 0)
    (hextr : IsLocalExtr (fun t : ℝ ↦ u (stepLine x₀ i t) - φ (stepLine x₀ i t)) 0) :
    gradWithin 2 R φ x₀ i = d := by
  have h0 := hextr.hasDerivAt_eq_zero (hu.sub (hasDerivAt_stepLine_apply hφ i))
  rw [gradWithin_coord_eq_of_hasDerivAt hx₀ hφ i (hasDerivAt_stepLine_apply hφ i)]; linarith
private lemma isMaxFilter_stepLine_of_nhdsWithin {R : ℝ} {f : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (i : Fin 2)
    (hev : ∀ᶠ y in 𝓝[cubeClosed 2 R] x₀, y ≠ x₀ → f y < f x₀) :
    IsMaxFilter (fun t : ℝ ↦ f (stepLine x₀ i t)) (𝓝 0) 0 := by
  change ∀ᶠ t in 𝓝 (0 : ℝ), f (stepLine x₀ i t) ≤ f (stepLine x₀ i 0); rw [stepLine_zero]
  filter_upwards [(tendsto_stepLine_zero x₀ i) (eventually_nhdsWithin_iff.1 hev),
    stepLine_eventually_mem_cubeOpen hx₀ i] with t ht htopen
  by_cases ht0 : t = 0
  · subst ht0; simp [stepLine_zero]
  · exact (ht (cubeOpen_subset_cubeClosed 2 R htopen) (stepLine_ne_of_ne_zero x₀ i ht0)).le
private lemma gradWithin_coord_eq_of_strictTouchesFromAboveOn {R : ℝ} {u φ : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (hφ : DifferentiableAt ℝ φ x₀)
    (htouch : StrictTouchesFromAboveOn (cubeClosed 2 R) u φ x₀) (i : Fin 2) {d : ℝ}
    (hu : HasDerivAt (fun t : ℝ ↦ u (stepLine x₀ i t)) d 0) : gradWithin 2 R φ x₀ i = d := by
  obtain ⟨_, hux₀, hev⟩ := strictTouchesFromAboveOn_iff.1 htouch
  exact gradWithin_coord_eq_of_isLocalExtr hx₀ hφ i hu <| Or.inr <|
    isMaxFilter_stepLine_of_nhdsWithin (f := fun x ↦ u x - φ x) hx₀ i
      (Filter.Eventually.mono hev fun _ hy hne ↦ by linarith [hy hne, hux₀])
private lemma gradWithin_coord_eq_of_strictTouchesFromBelowOn {R : ℝ} {u φ : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (hφ : DifferentiableAt ℝ φ x₀)
    (htouch : StrictTouchesFromBelowOn (cubeClosed 2 R) u φ x₀) (i : Fin 2) {d : ℝ}
    (hu : HasDerivAt (fun t : ℝ ↦ u (stepLine x₀ i t)) d 0) : gradWithin 2 R φ x₀ i = d := by
  obtain ⟨_, hux₀, hev⟩ := strictTouchesFromBelowOn_iff.1 htouch
  exact gradWithin_coord_eq_of_isLocalExtr hx₀ hφ i hu <| Or.inl <|
    Filter.Eventually.mono (isMaxFilter_stepLine_of_nhdsWithin (f := fun x ↦ -(u x - φ x)) hx₀ i
      (Filter.Eventually.mono hev fun _ hy hne ↦ by linarith [hy hne, hux₀]))
      fun _ h ↦ by dsimp at h ⊢; linarith
private lemma hasDerivAt_gradWithin_sub {R : ℝ} {ψ φ : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (hφ : DifferentiableAt ℝ φ x₀) (i : Fin 2) {d : ℝ}
    (hψ : HasDerivAt (fun t : ℝ ↦ ψ (stepLine x₀ i t)) d 0) :
    HasDerivAt (fun t : ℝ ↦ φ (stepLine x₀ i t) - ψ (stepLine x₀ i t))
      (gradWithin 2 R φ x₀ i - d) 0 := by
  have hc := hasDerivAt_stepLine_apply hφ i
  rw [← gradWithin_coord_eq_of_hasDerivAt hx₀ hφ i hc] at hc; exact hc.sub hψ
private lemma deriv_bounds_of_eventually_mul_abs_le {g : ℝ → ℝ} {s d' : ℝ}
    (hd : HasDerivAt g d' 0) (hg0 : g 0 = 0) (hle : ∀ᶠ t in 𝓝 (0 : ℝ), s * |t| ≤ g t) :
    s ≤ d' ∧ d' ≤ -s := by
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd; refine ⟨?_, ?_⟩
  · refine ge_of_tendsto (hslope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))) ?_
    filter_upwards [nhdsWithin_le_nhds hle, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [slope_def_field]; change s ≤ (g t - g 0) / (t - 0)
    rw [hg0, sub_zero, sub_zero, le_div_iff₀ ht0]; rw [abs_of_pos ht0] at ht; linarith
  · refine le_of_tendsto (hslope.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))) ?_
    filter_upwards [nhdsWithin_le_nhds hle, self_mem_nhdsWithin] with t ht (ht0 : t < 0)
    rw [slope_def_field]; change (g t - g 0) / (t - 0) ≤ -s
    rw [hg0, sub_zero, sub_zero, div_le_iff_of_neg ht0]; rw [abs_of_neg ht0] at ht; linarith
private lemma neg_abs_touch_filter {R : ℝ} {ψ φ : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (i : Fin 2) {c : ℝ} (hxc : x₀ i = c) {s : ℝ}
    (hev : ∀ᶠ y in 𝓝[cubeClosed 2 R] x₀, y ≠ x₀ → s * |y i - c| ≤ φ y - ψ y - (φ x₀ - ψ x₀)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), s * |t| ≤ φ (stepLine x₀ i t) - ψ (stepLine x₀ i t) - (φ x₀ - ψ x₀) := by
  filter_upwards [(tendsto_stepLine_zero x₀ i) (eventually_nhdsWithin_iff.1 hev),
    stepLine_eventually_mem_cubeOpen hx₀ i] with t ht htopen
  by_cases ht0 : t = 0
  · subst ht0; simp [stepLine_zero]
  · have hlt := ht (cubeOpen_subset_cubeClosed 2 R htopen) (stepLine_ne_of_ne_zero x₀ i ht0)
    rwa [stepLine_coord_eq, hxc, add_sub_cancel_left] at hlt
private lemma not_strictTouchesFromBelowOn_neg_abs_coord {R : ℝ} {ψ φ : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (hφ : DifferentiableAt ℝ φ x₀) (i : Fin 2)
    {c d : ℝ} (hxc : x₀ i = c) (hψ : HasDerivAt (fun t : ℝ ↦ ψ (stepLine x₀ i t)) d 0) :
    ¬ StrictTouchesFromBelowOn (cubeClosed 2 R) (fun x ↦ -|x i - c| + ψ x) φ x₀ := by
  intro htouch; obtain ⟨_, hux₀, hev⟩ := strictTouchesFromBelowOn_iff.1 htouch
  have h0 : ψ x₀ - φ x₀ = 0 := by simp [hxc] at hux₀; linarith
  have hg0 : -(φ (stepLine x₀ i 0) - ψ (stepLine x₀ i 0)) = 0 := by simp [stepLine_zero]; linarith
  have hev' : ∀ᶠ y in 𝓝[cubeClosed 2 R] x₀,
      y ≠ x₀ → (1 : ℝ) * |y i - c| ≤ ψ y - φ y - (ψ x₀ - φ x₀) :=
    Filter.Eventually.mono hev fun y hy hne ↦ by linarith [hy hne]
  have hle : ∀ᶠ t in 𝓝 (0 : ℝ), 1 * |t| ≤ -(φ (stepLine x₀ i t) - ψ (stepLine x₀ i t)) :=
    Filter.Eventually.mono (neg_abs_touch_filter hx₀ i hxc hev') fun _ h ↦ by linarith
  obtain ⟨h1, h2⟩ := deriv_bounds_of_eventually_mul_abs_le
    (hasDerivAt_gradWithin_sub hx₀ hφ i hψ).neg hg0 hle; linarith
private lemma strictTouchesFromAboveOn_neg_abs_coord_mem_Icc {R : ℝ} {ψ φ : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (hφ : DifferentiableAt ℝ φ x₀) (i : Fin 2)
    {c d : ℝ} (hxc : x₀ i = c) (hψ : HasDerivAt (fun t : ℝ ↦ ψ (stepLine x₀ i t)) d 0)
    (htouch : StrictTouchesFromAboveOn (cubeClosed 2 R) (fun x ↦ -|x i - c| + ψ x) φ x₀) :
    gradWithin 2 R φ x₀ i ∈ Set.Icc (d - 1) (d + 1) := by
  obtain ⟨_, hux₀, hev⟩ := strictTouchesFromAboveOn_iff.1 htouch
  have h0 : φ x₀ - ψ x₀ = 0 := by simp [hxc] at hux₀; linarith
  have hg0 : φ (stepLine x₀ i 0) - ψ (stepLine x₀ i 0) = 0 := by simp [stepLine_zero, h0]
  have hev' : ∀ᶠ y in 𝓝[cubeClosed 2 R] x₀,
      y ≠ x₀ → (-1 : ℝ) * |y i - c| ≤ φ y - ψ y - (φ x₀ - ψ x₀) :=
    Filter.Eventually.mono hev fun y hy hne ↦ by linarith [hy hne]
  have hge : ∀ᶠ t in 𝓝 (0 : ℝ), (-1 : ℝ) * |t| ≤ φ (stepLine x₀ i t) - ψ (stepLine x₀ i t) :=
    Filter.Eventually.mono (neg_abs_touch_filter hx₀ i hxc hev') fun _ h ↦ by linarith
  obtain ⟨h1, h2⟩ := deriv_bounds_of_eventually_mul_abs_le
    (hasDerivAt_gradWithin_sub hx₀ hφ i hψ) hg0 hge; exact ⟨by linarith, by linarith⟩
private lemma hasDerivAt_neg_abs_coord_line (x₀ : R2) (i : Fin 2) {c : ℝ} (hxc : x₀ i ≠ c) :
    HasDerivAt (fun t : ℝ ↦ -|stepLine x₀ i t i - c|) (if c < x₀ i then -1 else 1) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ stepLine x₀ i t i - c) 1 0 := by
    have h1 : (fun t : ℝ ↦ stepLine x₀ i t i - c) = fun t ↦ (x₀ i - c) + t := by
      ext t; rw [stepLine_coord_eq]; ring
    rw [h1]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (x₀ i - c)
  rcases lt_or_gt_of_ne hxc with hlt | hgt
  · rw [ite_eq_right (not_lt.2 hlt.le)]; simpa [Function.comp_def] using
      ((hasDerivAt_abs_neg (x := stepLine x₀ i 0 i - c)
        (by rw [stepLine_coord_eq]; linarith)).comp (0 : ℝ) hlin).const_mul (-1)
  · rw [ite_eq_left hgt]; simpa [Function.comp_def] using
      ((hasDerivAt_abs_pos (x := stepLine x₀ i 0 i - c)
        (by rw [stepLine_coord_eq]; linarith)).comp (0 : ℝ) hlin).const_mul (-1)
private lemma hasDerivAt_neg_abs_plus_smooth_z {c : ℝ} {ψ : R2 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (x₀ : R2) : HasDerivAt (fun t : ℝ ↦ -|stepLine x₀ 1 t 0 - c| + ψ (stepLine x₀ 1 t))
      (gradient ψ x₀ 1) 0 := by
  convert (hasDerivAt_const (0 : ℝ) (-|x₀ 0 - c|)).add
    (hasDerivAt_stepLine_gradient (hψ.differentiable one_ne_zero x₀) 1) using 1
  · ext t; simp [stepLine_coord_eq_of_ne x₀ (by decide : (0 : Fin 2) ≠ 1)]
  · ring
private lemma hasDerivAt_neg_abs_plus_smooth_x {c : ℝ} {ψ : R2 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {x₀ : R2} (hx0 : x₀ 0 ≠ c) : HasDerivAt (fun t : ℝ ↦ -|stepLine x₀ 0 t 0 - c| +
      ψ (stepLine x₀ 0 t)) ((if c < x₀ 0 then -1 else 1) + gradient ψ x₀ 0) 0 :=
  (hasDerivAt_neg_abs_coord_line x₀ 0 hx0).add
    (hasDerivAt_stepLine_gradient (hψ.differentiable one_ne_zero x₀) 0)
private lemma isDiscontinuousViscositySolution_neg_abs_x {R c : ℝ} {F : R2 → ℝ → R2 → ℝ}
    {ψ : R2 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hcont : ∀ x₀ p₀, x₀ 0 ≠ c →
      ContinuousAt (fun q : Jet2 ↦ F q.1 q.2.1 q.2.2) (x₀, -|x₀ 0 - c| + ψ x₀, p₀))
    (heq0 : ∀ x₀ p₀, x₀ 0 ≠ c → p₀ 0 = (if c < x₀ 0 then -1 else 1) + gradient ψ x₀ 0 →
      p₀ 1 = gradient ψ x₀ 1 → F x₀ (-|x₀ 0 - c| + ψ x₀) p₀ = 0)
    (hkink : ∀ x₀ p₀, x₀ 0 = c → p₀ 1 = gradient ψ x₀ 1 →
      p₀ 0 ∈ Set.Icc (gradient ψ x₀ 0 - 1) (gradient ψ x₀ 0 + 1) →
      lscEnvelope (fun q : Jet2 ↦ F q.1 q.2.1 q.2.2) (x₀, -|x₀ 0 - c| + ψ x₀, p₀) ≤ 0) :
    IsDiscontinuousViscositySolution 2 R F
      (fun x ↦ -|x 0 - c| + ψ x) (fun x ↦ -|x 0 - c| + ψ x) := by
  have hu_cont : ContinuousOn (fun x : R2 ↦ -|x 0 - c| + ψ x) (cubeClosed 2 R) :=
    (((contDiff_coord2 0).continuous.sub continuous_const).abs.neg.add hψ.continuous).continuousOn
  refine ⟨⟨hu_cont, fun φ hφ x₀ htouch ↦ ⟨fun hx₀ ↦ ?_, fun _ ↦ ?_⟩⟩,
    ⟨hu_cont, fun φ hφ x₀ htouch ↦ ⟨fun hx₀ ↦ ?_, fun _ ↦ ?_⟩⟩⟩
  · have hφ_at := differentiableAt_of_contDiffOn_cubeClosed hφ hx₀
    have hgrad_z := gradWithin_coord_eq_of_strictTouchesFromAboveOn hx₀ hφ_at htouch 1
      (hasDerivAt_neg_abs_plus_smooth_z hψ x₀)
    by_cases hx0 : x₀ 0 = c
    · exact hkink x₀ _ hx0 hgrad_z (strictTouchesFromAboveOn_neg_abs_coord_mem_Icc hx₀ hφ_at 0 hx0
        (hasDerivAt_stepLine_gradient (hψ.differentiable one_ne_zero x₀) 0) htouch)
    · rw [lscEnvelope_eq_coe_of_continuousAt (hcont x₀ _ hx0), ← EReal.coe_zero,
        EReal.coe_le_coe_iff, heq0 x₀ _ hx0 (gradWithin_coord_eq_of_strictTouchesFromAboveOn
          hx₀ hφ_at htouch 0 (hasDerivAt_neg_abs_plus_smooth_x hψ hx0)) hgrad_z]
  · refine le_trans (min_le_right _ _) ?_; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; simp
  · have hφ_at := differentiableAt_of_contDiffOn_cubeClosed hφ hx₀
    by_cases hx0 : x₀ 0 = c
    · exact False.elim (not_strictTouchesFromBelowOn_neg_abs_coord hx₀ hφ_at 0 hx0
        (hasDerivAt_stepLine_gradient (hψ.differentiable one_ne_zero x₀) 0) htouch)
    · rw [uscEnvelope_eq_coe_of_continuousAt (hcont x₀ _ hx0), ← EReal.coe_zero,
        EReal.coe_le_coe_iff, heq0 x₀ _ hx0 (gradWithin_coord_eq_of_strictTouchesFromBelowOn
          hx₀ hφ_at htouch 0 (hasDerivAt_neg_abs_plus_smooth_x hψ hx0))
          (gradWithin_coord_eq_of_strictTouchesFromBelowOn hx₀ hφ_at htouch 1
            (hasDerivAt_neg_abs_plus_smooth_z hψ x₀))]
  · refine le_trans ?_ (le_max_right _ _); rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; simp
private lemma isViscositySolution_neg_abs_x_of_cont {R c : ℝ} {F : R2 → ℝ → R2 → ℝ}
    (hF : Continuous (fun q : Jet2 ↦ F q.1 q.2.1 q.2.2)) {ψ : R2 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (heq0 : ∀ x₀ p₀, x₀ 0 ≠ c → p₀ 0 = (if c < x₀ 0 then -1 else 1) + gradient ψ x₀ 0 →
      p₀ 1 = gradient ψ x₀ 1 → F x₀ (-|x₀ 0 - c| + ψ x₀) p₀ = 0)
    (hkink : ∀ x₀ p₀, x₀ 0 = c → p₀ 1 = gradient ψ x₀ 1 →
      p₀ 0 ∈ Set.Icc (gradient ψ x₀ 0 - 1) (gradient ψ x₀ 0 + 1) →
      F x₀ (-|x₀ 0 - c| + ψ x₀) p₀ ≤ 0) :
    IsViscositySolution 2 R F (fun x ↦ -|x 0 - c| + ψ x) (fun x ↦ -|x 0 - c| + ψ x) :=
  (isDiscontinuousViscositySolution_iff 2 R hF _ _).1
    (isDiscontinuousViscositySolution_neg_abs_x hψ (fun _ _ _ ↦ hF.continuousAt) heq0
      fun x₀ p₀ hx0 hp1 hp0 ↦ by
        rw [lscEnvelope_eq_coe_of_continuousAt hF.continuousAt, ← EReal.coe_zero,
          EReal.coe_le_coe_iff]; exact hkink x₀ p₀ hx0 hp1 hp0)
private lemma lscEnvelope_le_of_tendsto {α : Type*} [TopologicalSpace α] {g : α → ℝ} {q : α}
    {u : ℕ → α} (hu : Tendsto u atTop (𝓝 q)) {L : ℝ} (hgu : Tendsto (g ∘ u) atTop (𝓝 L))
    (hL : L ≤ 0) : lscEnvelope g q ≤ (0 : EReal) := by
  rw [lscEnvelope, ← EReal.coe_zero]; refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  induction y using EReal.rec with
  | bot => simp at hy
  | top => exact le_top
  | coe r =>
    have hr0 : (0 : ℝ) < r := EReal.coe_lt_coe_iff.1 hy
    refine Filter.liminf_le_of_frequently_le (Filter.frequently_iff.2 fun {U} hU ↦ ?_)
    obtain ⟨k, hkU, hkg⟩ :=
      ((hu.eventually hU).and (hgu.eventually (Iio_mem_nhds (lt_of_le_of_lt hL hr0)))).exists
    exact ⟨u k, hkU, EReal.coe_le_coe_iff.2 hkg.le⟩
private lemma tendsto_stepLine_x_seq (x₀ : R2) (σ : ℝ) :
    Tendsto (fun k : ℕ ↦ stepLine x₀ 0 (σ / ((k : ℝ) + 1))) atTop (𝓝 x₀) :=
  (tendsto_stepLine_zero x₀ 0).comp (by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul σ)
private lemma lscEnvelope_neg_abs_kink_le_zero {F F_branch : R2 → ℝ → R2 → ℝ} {ψ : R2 → ℝ}
    {x₀ p₀ : R2} {c : ℝ} (σ : ℝ) (hcont : Continuous (fun q : Jet2 ↦ F_branch q.1 q.2.1 q.2.2))
    (hcongr : ∀ k : ℕ, F (stepLine x₀ 0 (σ / ((k : ℝ) + 1))) (-|x₀ 0 - c| + ψ x₀) p₀ =
      F_branch (stepLine x₀ 0 (σ / ((k : ℝ) + 1))) (-|x₀ 0 - c| + ψ x₀) p₀)
    (hL : F_branch x₀ (-|x₀ 0 - c| + ψ x₀) p₀ ≤ 0) :
    lscEnvelope (fun q : Jet2 ↦ F q.1 q.2.1 q.2.2) (x₀, -|x₀ 0 - c| + ψ x₀, p₀) ≤ 0 := by
  let u_seq : ℕ → Jet2 := fun k ↦ (stepLine x₀ 0 (σ / ((k : ℝ) + 1)), -|x₀ 0 - c| + ψ x₀, p₀)
  have hu_lim : Tendsto u_seq atTop (𝓝 (x₀, -|x₀ 0 - c| + ψ x₀, p₀)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact (tendsto_stepLine_x_seq x₀ σ).prodMk (tendsto_const_nhds.prodMk tendsto_const_nhds)
  refine lscEnvelope_le_of_tendsto hu_lim (L := F_branch x₀ (-|x₀ 0 - c| + ψ x₀) p₀) ?_ hL
  have hc : ((fun q : Jet2 ↦ F q.1 q.2.1 q.2.2) ∘ u_seq) =
      (fun q : Jet2 ↦ F_branch q.1 q.2.1 q.2.2) ∘ u_seq := funext hcongr
  rw [hc]; exact (hcont.tendsto _).comp hu_lim
end Helpers

/-! ### Section 5.2: Test 1 (Smooth Quadratic Problem, Eqs. (5.2)--(5.4)) -/
section Test1
/-- Hamiltonian $F(\mathbf{x}, s, \mathbf{p}) = \frac{1}{150}s + |\mathbf{p}| +
\frac{1}{150}(x^2 + z^2) - 2\sqrt{x^2 + z^2}$ for Test 1 (`\eqref{F1}`). -/
@[expose] def F_test1 (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 150 : ℝ) * s + ‖p‖ + (1 / 150 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - 2 * √(x 0 ^ 2 + x 1 ^ 2)
/-- Dirichlet boundary datum $f(x, z) = -(x^2 + z^2)$ for Test 1 (`\eqref{f1}`). -/
@[expose] def f_test1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -(x 0 ^ 2 + x 1 ^ 2)
/-- Exact viscosity solution $u_{\mathrm{true}}(x, z) = -(x^2 + z^2)$ for Test 1. -/
@[expose] def u_test1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -(x 0 ^ 2 + x 1 ^ 2)

/-- Verification of Test 1 (`\eqref{F1}`--`\eqref{g1}`): `u_test1` is a classical $C^1$ solution
and hence a viscosity solution on $[-R, R]^2$. -/
theorem test1_isViscositySolution {R : ℝ} (_hR : 0 < R) :
    IsViscositySolution 2 R F_test1 f_test1 u_test1 := by
  have hcd : ContDiff ℝ 1 u_test1 :=
    (((contDiff_coord2 0).pow 2).add ((contDiff_coord2 1).pow 2)).neg
  refine isViscositySolution_of_classical 2 R hcd.contDiffOn ?_ (fun _ _ ↦ rfl)
  intro x _; have hdiff := hcd.differentiable one_ne_zero x
  have hgrad : ∀ i : Fin 2, gradient u_test1 x i = -2 * x i := fun i ↦ by
    apply gradient_coord_eq_of_hasDerivAt hdiff i
    convert (((hasDerivAt_stepLine_coord x i 0).pow 2).add
      ((hasDerivAt_stepLine_coord x i 1).pow 2)).neg using 1
    · ext t; simp [u_test1]
    · fin_cases i <;> simp [stepLine_zero]
  simp only [F_test1, u_test1]; rw [norm_euclid2_eq, hgrad 0, hgrad 1]
  have hsq : (-2 * x 0) ^ 2 + (-2 * x 1) ^ 2 = 2 ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
end Test1

/-! ### Section 5.3: Test 2 (Eikonal Equation, Eqs. (5.5)--(5.7)) -/
section Test2
/-- Eikonal Hamiltonian $F(\mathbf{x}, s, \mathbf{p}) = |\mathbf{p}| - \sqrt{2}$ for Test 2
(`\eqref{F2}`). -/
@[expose] def F_test2 (_x : EuclideanSpace ℝ (Fin 2)) (_s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖p‖ - √2
/-- Dirichlet boundary datum $f(x, z) = -(|x| + |z|)$ for Test 2 (`\eqref{f2}`). -/
@[expose] def f_test2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -(|x 0| + |x 1|)
/-- Exact viscosity solution $u_{\mathrm{true}}(x, z) = -(|x| + |z|)$ for Test 2. -/
@[expose] def u_test2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -(|x 0| + |x 1|)

private def otherCoord (i : Fin 2) : Fin 2 := match i with | 0 => 1 | 1 => 0
private lemma otherCoord_ne (i : Fin 2) : otherCoord i ≠ i := by fin_cases i <;> decide
private lemma u_test2_split (i : Fin 2) :
    u_test2 = fun x ↦ -|x i - 0| + (-|x (otherCoord i)|) := by
  ext x; match i with | 0 => simp [u_test2, otherCoord]; ring | 1 => simp [u_test2, otherCoord]
private lemma hasDerivAt_neg_abs_other_coord (x₀ : R2) (i : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ -|stepLine x₀ i t (otherCoord i)|) 0 0 := by
  have hc : (fun t : ℝ ↦ -|stepLine x₀ i t (otherCoord i)|) = fun _ ↦ -|x₀ (otherCoord i)| :=
    funext fun t ↦ by rw [stepLine_coord_eq_of_ne x₀ (otherCoord_ne i)]
  rw [hc]; exact hasDerivAt_const 0 _
private lemma hasDerivAt_u_test2_line (x₀ : R2) (i : Fin 2) (hxi : x₀ i ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ u_test2 (stepLine x₀ i t)) (if 0 < x₀ i then -1 else 1) 0 := by
  convert (hasDerivAt_neg_abs_coord_line x₀ i hxi).add (hasDerivAt_neg_abs_other_coord x₀ i)
    using 1
  · ext t; rw [u_test2_split i]; simp
  · ring
private lemma test2_above_bound {R : ℝ} {φ : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (hφ : DifferentiableAt ℝ φ x₀)
    (htouch : StrictTouchesFromAboveOn (cubeClosed 2 R) u_test2 φ x₀) (i : Fin 2) :
    |gradWithin 2 R φ x₀ i| ≤ 1 := by
  by_cases hxi : x₀ i = 0
  · have hmem := strictTouchesFromAboveOn_neg_abs_coord_mem_Icc hx₀ hφ i hxi
      (hasDerivAt_neg_abs_other_coord x₀ i) (u_test2_split i ▸ htouch)
    rw [abs_le]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · rw [gradWithin_coord_eq_of_strictTouchesFromAboveOn hx₀ hφ htouch i
      (hasDerivAt_u_test2_line x₀ i hxi)]; split_ifs <;> norm_num
private lemma test2_below_deriv {R : ℝ} {φ : R2 → ℝ} {x₀ : R2}
    (hx₀ : x₀ ∈ (cubeOpen 2 R : Set _)) (hφ : DifferentiableAt ℝ φ x₀)
    (htouch : StrictTouchesFromBelowOn (cubeClosed 2 R) u_test2 φ x₀) (i : Fin 2) :
    gradWithin 2 R φ x₀ i = if 0 < x₀ i then -1 else 1 := by
  by_cases hxi : x₀ i = 0
  · exact False.elim (not_strictTouchesFromBelowOn_neg_abs_coord hx₀ hφ i hxi
      (hasDerivAt_neg_abs_other_coord x₀ i) (u_test2_split i ▸ htouch))
  · exact gradWithin_coord_eq_of_strictTouchesFromBelowOn hx₀ hφ htouch i
      (hasDerivAt_u_test2_line x₀ i hxi)

/-- Verification of Test 2 (`\eqref{F2}`--`\eqref{g2}`): `u_test2` is a viscosity solution of
the eikonal equation $|\nabla u| - \sqrt{2} = 0$ on $[-R, R]^2$. -/
theorem test2_isViscositySolution {R : ℝ} (_hR : 0 < R) :
    IsViscositySolution 2 R F_test2 f_test2 u_test2 := by
  have hu_cont : ContinuousOn u_test2 (cubeClosed 2 R) :=
    ((contDiff_coord2 0).continuous.abs.add (contDiff_coord2 1).continuous.abs).neg.continuousOn
  refine ⟨⟨hu_cont, fun φ hφ x₀ htouch ↦ ⟨fun hx₀ ↦ ?_, fun _ ↦ ?_⟩⟩,
    ⟨hu_cont, fun φ hφ x₀ htouch ↦ ⟨fun hx₀ ↦ ?_, fun _ ↦ ?_⟩⟩⟩
  · have hφ_at := differentiableAt_of_contDiffOn_cubeClosed hφ hx₀
    have hsq : ∀ i : Fin 2, gradWithin 2 R φ x₀ i ^ 2 ≤ 1 := fun i ↦ by
      have hi := test2_above_bound hx₀ hφ_at htouch i
      nlinarith [abs_nonneg (gradWithin 2 R φ x₀ i), sq_abs (gradWithin 2 R φ x₀ i)]
    simp only [F_test2, sub_nonpos]; refine Real.le_sqrt_of_sq_le ?_
    rw [norm_euclid2_sq]; linarith [hsq 0, hsq 1]
  · exact le_trans (min_le_right _ _) (by simp [u_test2, f_test2])
  · have hφ_at := differentiableAt_of_contDiffOn_cubeClosed hφ hx₀
    have hsq : ∀ i : Fin 2, (if (0 : ℝ) < x₀ i then (-1 : ℝ) else 1) ^ 2 = 1 := fun i ↦ by
      split_ifs <;> norm_num
    simp only [F_test2, sub_nonneg]; rw [norm_euclid2_eq,
      test2_below_deriv hx₀ hφ_at htouch 0, test2_below_deriv hx₀ hφ_at htouch 1, hsq 0, hsq 1]
    norm_num
  · exact le_trans (by simp [u_test2, f_test2]) (le_max_right _ _)
end Test2

/-! ### Section 5.4: Test 3 (Discontinuous Nonconvex Hamiltonian, Eq. (5.8)) -/
section Test3
/-- Discontinuous coefficient function $G(x, z)$ for Test 3 (`\eqref{5.9999}`). -/
@[expose] def G_test3 (x z : ℝ) : ℝ :=
  if x < 1 / 2 then
    |1 + 2 * Real.pi * x * Real.cos (Real.pi * (x ^ 2 + z ^ 2)) *
      Real.exp (Real.sin (Real.pi * (x ^ 2 + z ^ 2)))|
  else
    |-1 + 2 * Real.pi * x * Real.cos (Real.pi * (x ^ 2 + z ^ 2)) *
      Real.exp (Real.sin (Real.pi * (x ^ 2 + z ^ 2)))|
/-- Nonconvex, noncoercive, discontinuous Hamiltonian $F(\mathbf{x}, s, \mathbf{p})$ for
Test 3 (`\eqref{5.9999}`). -/
@[expose] def F_test3 (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  20 * s + |p 0| - |p 1| -
    (20 * (-|x 0 - 1 / 2| + Real.exp (Real.sin (Real.pi * (x 0 ^ 2 + x 1 ^ 2)))) +
      G_test3 (x 0) (x 1) -
      |2 * Real.pi * x 1 * Real.cos (Real.pi * (x 0 ^ 2 + x 1 ^ 2)) *
        Real.exp (Real.sin (Real.pi * (x 0 ^ 2 + x 1 ^ 2)))|)
/-- Dirichlet boundary datum $f(x, z) = -|x - 0.5| + e^{\sin(\pi(x^2 + z^2))}$ for Test 3. -/
@[expose] def f_test3 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -|x 0 - 1 / 2| + Real.exp (Real.sin (Real.pi * (x 0 ^ 2 + x 1 ^ 2)))
/-- Exact discontinuous viscosity solution $u_{\mathrm{true}}(x, z)$ for Test 3. -/
@[expose] def u_test3 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -|x 0 - 1 / 2| + Real.exp (Real.sin (Real.pi * (x 0 ^ 2 + x 1 ^ 2)))
private def psi3 (x : R2) : ℝ := Real.exp (Real.sin (Real.pi * (x 0 ^ 2 + x 1 ^ 2)))
private lemma contDiff_psi3 : ContDiff ℝ 1 psi3 :=
  ((contDiff_const.mul (((contDiff_coord2 0).pow 2).add ((contDiff_coord2 1).pow 2))).sin).exp
private lemma gradient_psi3 (x₀ : R2) (i : Fin 2) :
    gradient psi3 x₀ i = 2 * Real.pi * x₀ i * Real.cos (Real.pi * (x₀ 0 ^ 2 + x₀ 1 ^ 2)) *
      Real.exp (Real.sin (Real.pi * (x₀ 0 ^ 2 + x₀ 1 ^ 2))) := by
  apply gradient_coord_eq_of_hasDerivAt (contDiff_psi3.differentiable one_ne_zero x₀) i
  have harg : HasDerivAt (fun t : ℝ ↦ Real.pi *
      (stepLine x₀ i t 0 ^ 2 + stepLine x₀ i t 1 ^ 2)) (2 * Real.pi * x₀ i) 0 := by
    convert (((hasDerivAt_stepLine_coord x₀ i 0).pow 2).add
      ((hasDerivAt_stepLine_coord x₀ i 1).pow 2)).const_mul Real.pi using 1
    fin_cases i <;> simp [stepLine_zero] <;> ring
  convert (Real.hasDerivAt_exp _).comp (0 : ℝ) ((Real.hasDerivAt_sin _).comp (0 : ℝ) harg) using 1
  · ext t; simp [psi3]
  · simp [stepLine_zero]; ring
private def F_test3_branch (σ : ℝ) (x : R2) (s : ℝ) (p : R2) : ℝ :=
  20 * s + |p 0| - |p 1| - (20 * (-|x 0 - 1 / 2| + psi3 x) +
    |σ + 2 * Real.pi * x 0 * Real.cos (Real.pi * (x 0 ^ 2 + x 1 ^ 2)) * psi3 x| -
    |2 * Real.pi * x 1 * Real.cos (Real.pi * (x 0 ^ 2 + x 1 ^ 2)) * psi3 x|)
private lemma continuous_F_test3_branch (σ : ℝ) :
    Continuous (fun q : Jet2 ↦ F_test3_branch σ q.1 q.2.1 q.2.2) := by
  have hc0 := continuous_jet_x 0; have hc1 := continuous_jet_x 1
  have hp0 := continuous_jet_pi 0; have hp1 := continuous_jet_pi 1; have hs := continuous_jet_s
  have hpsi : Continuous (fun q : Jet2 ↦ psi3 q.1) := contDiff_psi3.continuous.comp continuous_fst
  unfold F_test3_branch; fun_prop
private lemma continuousAt_F_test3_of_ne {q : Jet2} (hq : q.1 0 ≠ 1 / 2) :
    ContinuousAt (fun q' : Jet2 ↦ F_test3 q'.1 q'.2.1 q'.2.2) q := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have hev : ∀ᶠ q' in 𝓝 q, q'.1 0 < 1 / 2 :=
      (continuous_jet_x 0).continuousAt (Iio_mem_nhds hlt)
    exact (continuous_F_test3_branch 1).continuousAt.congr (Filter.Eventually.mono hev
      fun _ hq' ↦ by simp only [F_test3, F_test3_branch, G_test3, psi3, ite_eq_left hq'])
  · have hev : ∀ᶠ q' in 𝓝 q, ¬ q'.1 0 < 1 / 2 := Filter.Eventually.mono
      ((continuous_jet_x 0).continuousAt (Ioi_mem_nhds hgt)) fun _ h ↦ not_lt.2 h.le
    exact (continuous_F_test3_branch (-1)).continuousAt.congr (Filter.Eventually.mono hev
      fun _ hq' ↦ by simp only [F_test3, F_test3_branch, G_test3, psi3, ite_eq_right hq'])
private lemma test3_kink_lsc_le_zero {x₀ p₀ : R2} (hx0 : x₀ 0 = 1 / 2)
    (hp1 : p₀ 1 = gradient psi3 x₀ 1)
    (hp0 : p₀ 0 ∈ Set.Icc (gradient psi3 x₀ 0 - 1) (gradient psi3 x₀ 0 + 1)) :
    lscEnvelope (fun q' : Jet2 ↦ F_test3 q'.1 q'.2.1 q'.2.2)
      (x₀, -|x₀ 0 - 1 / 2| + psi3 x₀, p₀) ≤ (0 : EReal) := by
  set C : ℝ := gradient psi3 x₀ 0; let σ : ℝ := if 0 ≤ C then -1 else 1
  refine lscEnvelope_neg_abs_kink_le_zero σ (continuous_F_test3_branch (-σ)) (fun k ↦ ?_) ?_
  · by_cases hC : 0 ≤ C
    · have hk_lt : stepLine x₀ 0 ((-1 : ℝ) / ((k : ℝ) + 1)) 0 < 1 / 2 := by
        rw [stepLine_coord_eq, hx0]; have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hpos]
      simp only [F_test3, F_test3_branch, G_test3, psi3, σ, ite_eq_left hC, ite_eq_left hk_lt,
        neg_neg]
    · have hk_gt : ¬ stepLine x₀ 0 ((1 : ℝ) / ((k : ℝ) + 1)) 0 < 1 / 2 := by
        rw [stepLine_coord_eq, hx0]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      simp only [F_test3, F_test3_branch, G_test3, psi3, σ, ite_eq_right hC, ite_eq_right hk_gt]
  · have hp0_bound : |p₀ 0| ≤ 1 + |C| :=
      abs_le.2 ⟨by linarith [hp0.1, neg_abs_le C], by linarith [hp0.2, le_abs_self C]⟩
    have hC1 : |-σ + C| = 1 + |C| := by
      by_cases hC : 0 ≤ C
      · dsimp [σ]; rw [ite_eq_left hC, neg_neg, abs_of_nonneg (by linarith), abs_of_nonneg hC]
      · push Not at hC; dsimp [σ]
        rw [ite_eq_right (not_le.2 hC), abs_of_neg (by linarith), abs_of_neg hC]; ring
    simp only [C, gradient_psi3] at hC1 hp0_bound; rw [hx0] at hC1 hp0_bound
    simp only [F_test3_branch, psi3, hx0, hp1, gradient_psi3, sub_self, abs_zero, neg_zero,
      zero_add]; linarith

/-- Verification of Test 3 (`\eqref{5.9999}`): `u_test3` is a Barles--Perthame discontinuous
viscosity solution on $[-R, R]^2$. -/
theorem test3_isDiscontinuousViscositySolution {R : ℝ} (_hR : 0 < R) :
    IsDiscontinuousViscositySolution 2 R F_test3 f_test3 u_test3 := by
  refine isDiscontinuousViscositySolution_neg_abs_x (c := 1 / 2) contDiff_psi3
    (fun x₀ _ hx0 ↦ continuousAt_F_test3_of_ne hx0) (fun x₀ p₀ hx0 hp0 hp1 ↦ ?_)
    (fun x₀ p₀ hx0 hp1 hp0 ↦ test3_kink_lsc_le_zero hx0 hp1 hp0)
  change p₀ 0 = (if 1 / 2 < x₀ 0 then -1 else 1) + gradient psi3 x₀ 0 at hp0
  change p₀ 1 = gradient psi3 x₀ 1 at hp1
  simp only [F_test3, G_test3]; rw [hp0, hp1, gradient_psi3, gradient_psi3]
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · rw [ite_eq_right (not_lt.2 hlt.le), ite_eq_left hlt]; ring
  · rw [ite_eq_left hgt, ite_eq_right (not_lt.2 hgt.le)]; ring
end Test3

/-! ### Section 5.5: Test 4 (G-Equation, Eqs. (5.9)--(5.10)) -/
section Test4
/-- G-equation Hamiltonian $F(\mathbf{x}, s, \mathbf{p}) = s + |\mathbf{p}| - x p_1$ for Test 4
(`\eqref{F4}`). -/
@[expose] def F_test4 (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ := s + ‖p‖ - x 0 * p 0
/-- Dirichlet boundary datum $f(x, z) = -|x| - 1$ for Test 4 (`\eqref{f4}`). -/
@[expose] def f_test4 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -|x 0| - 1
/-- Exact viscosity solution $u_{\mathrm{true}}(x, z) = -|x| - 1$ for Test 4. -/
@[expose] def u_test4 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -|x 0| - 1
/-- Verification of Test 4 (`\eqref{F4}`--`\eqref{f4}`): `u_test4` is a viscosity solution of the
G-equation $u + |\nabla u| - x u_x = 0$ on $[-R, R]^2$. -/
theorem test4_isViscositySolution {R : ℝ} (_hR : 0 < R) :
    IsViscositySolution 2 R F_test4 f_test4 u_test4 := by
  have hu_eq : u_test4 = fun x ↦ -|x 0 - 0| + (-1) := by ext x; simp [u_test4, sub_eq_add_neg]
  have hf_eq : f_test4 = fun x ↦ -|x 0 - 0| + (-1) := by ext x; simp [f_test4, sub_eq_add_neg]
  have hF : Continuous (fun q : Jet2 ↦ F_test4 q.1 q.2.1 q.2.2) := by
    have hc0 := continuous_jet_x 0; have hp0 := continuous_jet_pi 0
    have hp := continuous_jet_p; have hs := continuous_jet_s; unfold F_test4; fun_prop
  have hpsi : ContDiff ℝ 1 (fun _ : R2 ↦ (-1 : ℝ)) := contDiff_const
  have hg : ∀ (x₀ : R2) (i : Fin 2), gradient (fun _ : R2 ↦ (-1 : ℝ)) x₀ i = 0 := fun x₀ i ↦
    gradient_coord_eq_of_hasDerivAt (hpsi.differentiable one_ne_zero x₀) i (hasDerivAt_const 0 _)
  rw [hu_eq, hf_eq]; refine isViscositySolution_neg_abs_x_of_cont hF hpsi
    (fun x₀ p₀ hx0 hp0 hp1 ↦ ?_) (fun x₀ p₀ hx0 hp1 hp0 ↦ ?_)
  · simp only [F_test4, norm_euclid2_eq, hp0, hp1, hg, add_zero, sub_zero, zero_pow two_ne_zero]
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · rw [ite_eq_right (not_lt.2 hlt.le), abs_of_neg hlt]; norm_num
    · rw [ite_eq_left hgt, abs_of_pos hgt]; norm_num
  · simp only [F_test4, norm_euclid2_eq, hx0, hp1, hg, sub_self, abs_zero, neg_zero, zero_add,
      zero_mul, sub_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rw [hg, zero_sub, zero_add] at hp0
    have h0 : |p₀ 0| ≤ 1 := abs_le.2 ⟨by linarith [hp0.1], by linarith [hp0.2]⟩; linarith
end Test4

/-! ### Section 5.6: Test 5 Counterexample and Repaired Hamiltonian (Eqs. (5.14)--(5.15)) -/
section Test5
/-- Discontinuous coefficient function $G(x, z)$ for Test 5 (`\eqref{F6}`). -/
@[expose] def G_test5 (x z : ℝ) : ℝ :=
  if 0 < x then 1 + 2 * Real.pi * Real.cos (2 * Real.pi * (x + z))
  else -1 + 2 * Real.pi * Real.cos (2 * Real.pi * (x + z))
/-- Literal Test 5 Hamiltonian (`\eqref{F6}`) with unsquared $4\pi^2 \cos(2\pi(x + z))$ in the
radicand and published thresholds `(10, 6)`. -/
@[expose] def F_test5 (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  15 * s + min ‖p‖ (|‖p‖ - 10| + 6) -
    (15 * (-|x 0| + Real.sin (2 * Real.pi * (x 0 + x 1))) +
      min |√(G_test5 (x 0) (x 1) ^ 2 +
              4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (x 0 + x 1)))|
          (|√(G_test5 (x 0) (x 1) ^ 2 +
              4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (x 0 + x 1))) - 10| + 6))
/-- Test 5 Hamiltonian (`\eqref{F6}`) with squared cosine in the radicand so the square root
is real-valued everywhere, retaining the published thresholds `(10, 6)`. -/
@[expose] def F_test5_sq (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  15 * s + min ‖p‖ (|‖p‖ - 10| + 6) -
    (15 * (-|x 0| + Real.sin (2 * Real.pi * (x 0 + x 1))) +
      min |√(G_test5 (x 0) (x 1) ^ 2 +
              4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (x 0 + x 1)) ^ 2)|
          (|√(G_test5 (x 0) (x 1) ^ 2 +
              4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (x 0 + x 1)) ^ 2) - 10| + 6))
/-- Dirichlet boundary datum $f(x, z) = -|x| + \sin(2\pi(x + z))$ for Test 5 (`\eqref{f6}`). -/
@[expose] def f_test5 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -|x 0| + Real.sin (2 * Real.pi * (x 0 + x 1))
/-- Candidate solution $u_{\mathrm{true}}(x, z) = -|x| + \sin(2\pi(x + z))$ for Test 5. -/
@[expose] def u_test5 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -|x 0| + Real.sin (2 * Real.pi * (x 0 + x 1))
/-- Repaired Test 5 Hamiltonian replacing thresholds `(10, 6)` with `(12, 8)`, aligning the
sign of $\pm 1$ in $G$ with $\partial_x(-|x|) = -x/|x|$, and squaring $\cos(2\pi(x+z))$ in the
radicand so $r \mapsto \min\{r, |r - 12| + 8\} = r$ on $[0, 10]$. -/
@[expose] def F_test5_repaired (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  15 * s + min ‖p‖ (|‖p‖ - 12| + 8) -
    (15 * (-|x 0| + Real.sin (2 * Real.pi * (x 0 + x 1))) +
      min |√(((if 0 < x 0 then -1 else 1) +
                2 * Real.pi * Real.cos (2 * Real.pi * (x 0 + x 1))) ^ 2 +
              4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (x 0 + x 1)) ^ 2)|
          (|√(((if 0 < x 0 then -1 else 1) +
                2 * Real.pi * Real.cos (2 * Real.pi * (x 0 + x 1))) ^ 2 +
              4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (x 0 + x 1)) ^ 2) - 12| + 8))
private def psi5 (x : R2) : ℝ := Real.sin (2 * Real.pi * (x 0 + x 1))
private lemma contDiff_psi5 : ContDiff ℝ 1 psi5 :=
  (contDiff_const.mul ((contDiff_coord2 0).add (contDiff_coord2 1))).sin
private lemma hasDerivAt_sin5_line (x₀ : R2) (i : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ psi5 (stepLine x₀ i t))
      (2 * Real.pi * Real.cos (2 * Real.pi * (x₀ 0 + x₀ 1))) 0 := by
  have hsum : HasDerivAt (fun t : ℝ ↦ stepLine x₀ i t 0 + stepLine x₀ i t 1) 1 0 := by
    convert (hasDerivAt_stepLine_coord x₀ i 0).add (hasDerivAt_stepLine_coord x₀ i 1) using 1
    fin_cases i <;> simp
  convert (Real.hasDerivAt_sin _).comp (0 : ℝ)
    (by simpa using hsum.const_mul (2 * Real.pi)) using 1
  · ext t; simp [psi5]
  · simp [stepLine_zero]; ring
private lemma gradient_psi5 (x₀ : R2) (i : Fin 2) :
    gradient psi5 x₀ i = 2 * Real.pi * Real.cos (2 * Real.pi * (x₀ 0 + x₀ 1)) :=
  gradient_coord_eq_of_hasDerivAt (contDiff_psi5.differentiable one_ne_zero x₀) i
    (hasDerivAt_sin5_line x₀ i)
private def F_test5_literal_branch (a b σ : ℝ) (x : R2) (s : ℝ) (p : R2) : ℝ :=
  15 * s + min ‖p‖ (|‖p‖ - a| + b) - (15 * (-|x 0| + psi5 x) +
    min |√((σ + 2 * Real.pi * Real.cos (2 * Real.pi * (x 0 + x 1))) ^ 2 +
            4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (x 0 + x 1)))|
        (|√((σ + 2 * Real.pi * Real.cos (2 * Real.pi * (x 0 + x 1))) ^ 2 +
            4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (x 0 + x 1))) - a| + b))
private lemma continuous_F_test5_literal_branch (a b σ : ℝ) :
    Continuous (fun q : Jet2 ↦ F_test5_literal_branch a b σ q.1 q.2.1 q.2.2) := by
  have hc0 := continuous_jet_x 0; have hc1 := continuous_jet_x 1
  have hp := continuous_jet_p; have hs := continuous_jet_s
  have hpsi : Continuous (fun q : Jet2 ↦ psi5 q.1) := contDiff_psi5.continuous.comp continuous_fst
  unfold F_test5_literal_branch; fun_prop
private def F_test5_branch (a b σ : ℝ) (x : R2) (s : ℝ) (p : R2) : ℝ :=
  15 * s + min ‖p‖ (|‖p‖ - a| + b) - (15 * (-|x 0| + psi5 x) +
    min |√((σ + 2 * Real.pi * Real.cos (2 * Real.pi * (x 0 + x 1))) ^ 2 +
            4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (x 0 + x 1)) ^ 2)|
        (|√((σ + 2 * Real.pi * Real.cos (2 * Real.pi * (x 0 + x 1))) ^ 2 +
            4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (x 0 + x 1)) ^ 2) - a| + b))
private lemma continuous_F_test5_branch (a b σ : ℝ) :
    Continuous (fun q : Jet2 ↦ F_test5_branch a b σ q.1 q.2.1 q.2.2) := by
  have hc0 := continuous_jet_x 0; have hc1 := continuous_jet_x 1
  have hp := continuous_jet_p; have hs := continuous_jet_s
  have hpsi : Continuous (fun q : Jet2 ↦ psi5 q.1) := contDiff_psi5.continuous.comp continuous_fst
  unfold F_test5_branch; fun_prop
private lemma min12_eq_self_of_le_ten {r : ℝ} (hr10 : r ≤ 10) : min r (|r - 12| + 8) = r := by
  rw [abs_of_neg (by linarith)]; exact min_eq_left (by linarith)
private lemma abs_two_pi_cos_le (θ : ℝ) : |2 * Real.pi * Real.cos θ| ≤ 2 * Real.pi := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
private lemma norm_grad5_lt_ten {c α : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1)
    (hα : |α| ≤ 2 * Real.pi) : √((c + α) ^ 2 + α ^ 2) < 10 := by
  have hpi := Real.pi_lt_d2; have hpi0 := Real.pi_pos; have habs_α := abs_le.1 hα
  have hca : (c + α) ^ 2 ≤ (1 + 2 * Real.pi) ^ 2 := by
    have h1 : |c + α| ≤ 1 + 2 * Real.pi := by rw [abs_le]; constructor <;> linarith
    nlinarith [sq_abs (c + α), abs_nonneg (c + α)]
  have hα2 : α ^ 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith [sq_abs α, abs_nonneg α]
  exact Real.sqrt_lt' (by norm_num) |>.2 (by nlinarith)
private lemma continuousAt_F_test5_repaired_of_ne {q : Jet2} (hq : q.1 0 ≠ 0) :
    ContinuousAt (fun q' : Jet2 ↦ F_test5_repaired q'.1 q'.2.1 q'.2.2) q := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have hev : ∀ᶠ q' in 𝓝 q, ¬ 0 < q'.1 0 := Filter.Eventually.mono
      ((continuous_jet_x 0).continuousAt (Iio_mem_nhds hlt)) fun _ h ↦ not_lt.2 h.le
    exact (continuous_F_test5_branch 12 8 1).continuousAt.congr (Filter.Eventually.mono hev
      fun _ hq' ↦ by simp only [F_test5_repaired, F_test5_branch, psi5, ite_eq_right hq'])
  · have hev : ∀ᶠ q' in 𝓝 q, 0 < q'.1 0 := (continuous_jet_x 0).continuousAt (Ioi_mem_nhds hgt)
    exact (continuous_F_test5_branch 12 8 (-1)).continuousAt.congr (Filter.Eventually.mono hev
      fun _ hq' ↦ by simp only [F_test5_repaired, F_test5_branch, psi5, ite_eq_left hq'])

private lemma test5_counterexample_core {R : ℝ} (hR : 0 < R) (F : R2 → ℝ → R2 → ℝ)
    (hcont : ∀ (q₀ : Jet2), q₀.1 = vec2 (R / 2) (-(R / 2)) →
      ContinuousAt (fun q' : Jet2 ↦ F q'.1 q'.2.1 q'.2.2) q₀)
    (hval : ∀ (p₀ : R2), F (vec2 (R / 2) (-(R / 2))) (u_test5 (vec2 (R / 2) (-(R / 2)))) p₀ =
      15 * u_test5 (vec2 (R / 2) (-(R / 2))) + min ‖p₀‖ (|‖p₀‖ - 10| + 6) -
        (15 * (-|(R / 2)| + Real.sin (2 * Real.pi * (R / 2 + -(R / 2)))) +
          min |√((1 + 2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 2)|
              (|√((1 + 2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 2) - 10| + 6))) :
    ¬ IsDiscontinuousViscositySolution 2 R F f_test5 u_test5 := by
  intro hsol; let x₀ : R2 := vec2 (R / 2) (-(R / 2))
  let φ : R2 → ℝ := fun y ↦ -y 0 + psi5 y + ((y 0 - R / 2) ^ 2 + (y 1 + R / 2) ^ 2)
  have hx₀_open : x₀ ∈ (cubeOpen 2 R : Set _) := by
    rw [SetLike.mem_coe, mem_cubeOpen_iff, Fin.forall_fin_two]
    simp only [x₀, vec2_zero, vec2_one, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hφ_diff : ContDiffOn ℝ 1 φ (cubeClosed 2 R) := (((contDiff_coord2 0).neg.add
    contDiff_psi5).add ((((contDiff_coord2 0).sub contDiff_const).pow 2).add
      (((contDiff_coord2 1).add contDiff_const).pow 2))).contDiffOn
  have htouch : StrictTouchesFromAboveOn (cubeClosed 2 R) u_test5 φ x₀ := by
    rw [strictTouchesFromAboveOn_iff]
    refine ⟨cubeOpen_subset_cubeClosed 2 R hx₀_open, ?_, Filter.Eventually.of_forall fun y hy ↦ ?_⟩
    · simp only [φ, u_test5, psi5, x₀, vec2_zero, vec2_one]
      rw [abs_of_pos (by linarith)]; ring
    · have hdiff : φ y - u_test5 y = (|y 0| - y 0) + ((y 0 - R / 2) ^ 2 + (y 1 + R / 2) ^ 2) := by
        simp only [φ, u_test5, psi5]; ring
      have hpos : 0 < (y 0 - R / 2) ^ 2 + (y 1 + R / 2) ^ 2 := by
        by_contra hle; push Not at hle
        have hy0 : y 0 = R / 2 := by nlinarith [sq_nonneg (y 0 - R / 2), sq_nonneg (y 1 + R / 2)]
        have hy1 : y 1 = -(R / 2) := by nlinarith [sq_nonneg (y 0 - R / 2), sq_nonneg (y 1 + R / 2)]
        apply hy; ext i; fin_cases i <;> simp [x₀, hy0, hy1]
      linarith [le_abs_self (y 0)]
  have hsub := (hsol.1.2 φ hφ_diff x₀ htouch).1 hx₀_open
  have hφ_at := differentiableAt_of_contDiffOn_cubeClosed hφ_diff hx₀_open
  have hcos_x₀ : Real.cos (2 * Real.pi * (x₀ 0 + x₀ 1)) = 1 := by simp [x₀]
  have hgrad0 : gradWithin 2 R φ x₀ 0 = -1 + 2 * Real.pi := by
    apply gradWithin_coord_eq_of_hasDerivAt hx₀_open hφ_at 0
    have hq : HasDerivAt
        (fun t : ℝ ↦ (stepLine x₀ 0 t 0 - R / 2) ^ 2 + (stepLine x₀ 0 t 1 + R / 2) ^ 2) 0 0 := by
      convert (((hasDerivAt_stepLine_coord x₀ 0 0).sub_const (R / 2)).pow 2).add
        (((hasDerivAt_stepLine_coord x₀ 0 1).add_const (R / 2)).pow 2) using 1
      simp [stepLine_zero, x₀]
    convert (((hasDerivAt_stepLine_coord x₀ 0 0).neg).add
      (hasDerivAt_sin5_line x₀ 0)).add hq using 1
    simp only [ite_true, hcos_x₀]; ring
  have hgrad1 : gradWithin 2 R φ x₀ 1 = 2 * Real.pi := by
    apply gradWithin_coord_eq_of_hasDerivAt hx₀_open hφ_at 1
    have hq : HasDerivAt
        (fun t : ℝ ↦ (stepLine x₀ 1 t 0 - R / 2) ^ 2 + (stepLine x₀ 1 t 1 + R / 2) ^ 2) 0 0 := by
      convert (((hasDerivAt_stepLine_coord x₀ 1 0).sub_const (R / 2)).pow 2).add
        (((hasDerivAt_stepLine_coord x₀ 1 1).add_const (R / 2)).pow 2) using 1
      simp [stepLine_zero, x₀]
    convert (((hasDerivAt_stepLine_coord x₀ 1 0).neg).add
      (hasDerivAt_sin5_line x₀ 1)).add hq using 1
    simp [hcos_x₀]
  set q₀ : Jet2 := (x₀, u_test5 x₀, gradWithin 2 R φ x₀)
  have hcont_x₀ : ContinuousAt (fun q' : Jet2 ↦ F q'.1 q'.2.1 q'.2.2) q₀ := hcont q₀ rfl
  rw [lscEnvelope_eq_coe_of_continuousAt hcont_x₀, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub
  let rm : ℝ := ‖gradWithin 2 R φ x₀‖
  let rp : ℝ := √((1 + 2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 2)
  have hrm_eq : rm = √((-1 + 2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 2) := by
    dsimp [rm]; rw [norm_euclid2_eq, hgrad0, hgrad1]
  have hpi_lo := Real.pi_gt_d2; have hpi_hi := Real.pi_lt_d2
  have hrm_lo : (8 : ℝ) < rm := hrm_eq ▸ Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hrm_hi : rm < (8.5 : ℝ) := hrm_eq ▸ (Real.sqrt_lt' (by norm_num) |>.2 (by nlinarith))
  have hrp_lo : (9 : ℝ) < rp := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hrp_hi : rp < (10 : ℝ) := Real.sqrt_lt' (by norm_num) |>.2 (by nlinarith)
  have hpsi_rm : min rm (|rm - 10| + 6) = 16 - rm := by
    rw [abs_of_neg (by linarith [hrm_hi]), min_eq_right (by linarith [hrm_lo])]; ring
  have hpsi_rp : min rp (|rp - 10| + 6) = 16 - rp := by
    rw [abs_of_neg (by linarith [hrp_hi]), min_eq_right (by linarith [hrp_lo])]; ring
  have hF_eq : F q₀.1 q₀.2.1 q₀.2.2 = rp - rm := by
    dsimp [q₀]; rw [hval, u_test5]
    simp only [x₀, vec2_zero, vec2_one, add_neg_cancel, mul_zero, Real.sin_zero, add_zero]
    rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith [hrp_lo] : 0 ≤ rp),
      show ‖gradWithin 2 R φ x₀‖ = rm from rfl, hpsi_rm, hpsi_rp]
    dsimp [rp]; ring
  linarith [hsub, hF_eq, hrm_hi, hrp_lo]

/-- **Counterexample to literal Test 5 (`\eqref{F6}`)**: for every `0 < R`, `u_test5` is NOT a
discontinuous viscosity solution of literal `F_test5` (with unsquared `cos`). At
$\mathbf{x}_0 = (R/2, -R/2) \in (-R, R)^2$, $\cos(2\pi(x_0 + z_0)) = 1$ (so the radicand is
strictly positive near $\mathbf{x}_0$ and matches `F_test5_sq`), placing
$|\nabla u_{\mathrm{true}}(\mathbf{x}_0)| \in (8, 10)$ and the target norm
$\sqrt{(2\pi + 1)^2 + 4\pi^2} \in (8, 10)$ inside the decreasing branch of
$r \mapsto \min\{r, |r - 10| + 6\}$ and giving
$F_*(\mathbf{x}_0, u_{\mathrm{true}}(\mathbf{x}_0), \nabla\varphi(\mathbf{x}_0)) > 0$. -/
theorem test5_literal_counterexample {R : ℝ} (hR : 0 < R) :
    ¬ IsDiscontinuousViscositySolution 2 R F_test5 f_test5 u_test5 := by
  refine test5_counterexample_core hR F_test5 (fun q₀ hq₀ ↦ ?_) (fun p₀ ↦ ?_)
  · have hev : ∀ᶠ q' in 𝓝 q₀, 0 < q'.1 0 :=
      (continuous_jet_x 0).continuousAt (Ioi_mem_nhds (by rw [hq₀]; simp; linarith))
    exact (continuous_F_test5_literal_branch 10 6 1).continuousAt.congr
      (Filter.Eventually.mono hev fun _ hq' ↦ by
        simp only [F_test5, F_test5_literal_branch, G_test5, psi5, ite_eq_left hq'])
  · have hx0_pos : (0 : ℝ) < R / 2 := by linarith
    simp only [F_test5, G_test5, vec2_zero, vec2_one, ite_eq_left hx0_pos, add_neg_cancel,
      mul_zero, Real.cos_zero]
    congr 2; ring_nf

/-- **Counterexample to Test 5 (`\eqref{F6}` with squared cosine `F_test5_sq`)**: for every
`0 < R`, `u_test5` is NOT a discontinuous viscosity solution of `F_test5_sq`. Even after
squaring $\cos(2\pi(x + z))$ in the radicand, at $\mathbf{x}_0 = (R/2, -R/2) \in (-R, R)^2$ the
sign flip in $G$ and the thresholds `(10, 6)` place both gradient norms inside $(8, 10)$, giving
$F_*(\mathbf{x}_0, u_{\mathrm{true}}(\mathbf{x}_0), \nabla\varphi(\mathbf{x}_0)) > 0$. -/
theorem test5_counterexample {R : ℝ} (hR : 0 < R) :
    ¬ IsDiscontinuousViscositySolution 2 R F_test5_sq f_test5 u_test5 := by
  refine test5_counterexample_core hR F_test5_sq (fun q₀ hq₀ ↦ ?_) (fun p₀ ↦ ?_)
  · have hev : ∀ᶠ q' in 𝓝 q₀, 0 < q'.1 0 :=
      (continuous_jet_x 0).continuousAt (Ioi_mem_nhds (by rw [hq₀]; simp; linarith))
    exact (continuous_F_test5_branch 10 6 1).continuousAt.congr (Filter.Eventually.mono hev
      fun _ hq' ↦ by simp only [F_test5_sq, F_test5_branch, G_test5, psi5, ite_eq_left hq'])
  · have hx0_pos : (0 : ℝ) < R / 2 := by linarith
    simp only [F_test5_sq, G_test5, vec2_zero, vec2_one, ite_eq_left hx0_pos, add_neg_cancel,
      mul_zero, Real.cos_zero]
    congr 2; ring_nf

private lemma test5_repaired_kink_lsc_le_zero {x₀ p₀ : R2} (hx0 : x₀ 0 = 0)
    (hp1 : p₀ 1 = gradient psi5 x₀ 1)
    (hp0 : p₀ 0 ∈ Set.Icc (gradient psi5 x₀ 0 - 1) (gradient psi5 x₀ 0 + 1)) :
    lscEnvelope (fun q' : Jet2 ↦ F_test5_repaired q'.1 q'.2.1 q'.2.2)
      (x₀, -|x₀ 0 - 0| + psi5 x₀, p₀) ≤ (0 : EReal) := by
  set α : ℝ := 2 * Real.pi * Real.cos (2 * Real.pi * (0 + x₀ 1)); set c : ℝ := p₀ 0 - α
  have hp1' : p₀ 1 = α := by rw [hp1, gradient_psi5, hx0]
  rw [gradient_psi5, hx0] at hp0
  have hc1 : -1 ≤ c := by dsimp [c, α]; linarith [hp0.1]
  have hc2 : c ≤ 1 := by dsimp [c, α]; linarith [hp0.2]
  have hp0_eq : ‖p₀‖ = √((c + α) ^ 2 + α ^ 2) := by
    rw [norm_euclid2_eq, hp1', show p₀ 0 = c + α by dsimp [c]; ring]
  have hp0_lt10 : ‖p₀‖ < 10 := hp0_eq ▸ norm_grad5_lt_ten hc1 hc2 (abs_two_pi_cos_le _)
  let σ : ℝ := if 0 ≤ α then -1 else 1
  have hrσ_lt10 : √((-σ + α) ^ 2 + α ^ 2) < 10 := by
    by_cases hα : 0 ≤ α
    · simpa [σ, hα] using norm_grad5_lt_ten (by norm_num) le_rfl (abs_two_pi_cos_le _)
    · simpa [σ, hα] using norm_grad5_lt_ten le_rfl (by norm_num) (abs_two_pi_cos_le _)
  have hle0 : ‖p₀‖ - √((-σ + α) ^ 2 + α ^ 2) ≤ 0 := by
    rw [hp0_eq, sub_nonpos]; refine Real.sqrt_le_sqrt ?_
    by_cases hα : 0 ≤ α
    · dsimp [σ]; rw [ite_eq_left hα, neg_neg]; nlinarith
    · push Not at hα; dsimp [σ]; rw [ite_eq_right (not_le.2 hα)]; nlinarith
  refine lscEnvelope_neg_abs_kink_le_zero σ (continuous_F_test5_branch 12 8 (-σ)) (fun k ↦ ?_) ?_
  · by_cases hα : 0 ≤ α
    · have hk_neg : ¬ 0 < stepLine x₀ 0 ((-1 : ℝ) / ((k : ℝ) + 1)) 0 := by
        rw [stepLine_coord_eq, hx0]; have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hpos]
      simp only [F_test5_repaired, F_test5_branch, psi5, σ, ite_eq_left hα,
        ite_eq_right hk_neg, neg_neg]
    · have hk_pos : 0 < stepLine x₀ 0 ((1 : ℝ) / ((k : ℝ) + 1)) 0 := by
        rw [stepLine_coord_eq, hx0]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      simp only [F_test5_repaired, F_test5_branch, psi5, σ, ite_eq_right hα, ite_eq_left hk_pos]
  · have hrad : √((-σ + 2 * Real.pi * Real.cos (2 * Real.pi * (0 + x₀ 1))) ^ 2 +
        4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (0 + x₀ 1)) ^ 2) = √((-σ + α) ^ 2 + α ^ 2) := by
      dsimp [α]; congr 1; ring
    rw [F_test5_branch, hx0, hrad, abs_of_nonneg (Real.sqrt_nonneg _),
      min12_eq_self_of_le_ten hp0_lt10.le, min12_eq_self_of_le_ten hrσ_lt10.le]
    simp only [sub_zero, abs_zero, neg_zero, zero_add]; linarith

/-- Verification of the repaired Test 5 Hamiltonian (`F_test5_repaired`): `u_test5` is a
Barles--Perthame discontinuous viscosity solution on $[-R, R]^2$ for every $R > 0$. -/
theorem test5_repaired_isDiscontinuousViscositySolution {R : ℝ} (_hR : 0 < R) :
    IsDiscontinuousViscositySolution 2 R F_test5_repaired f_test5 u_test5 := by
  have hu_eq : u_test5 = fun x ↦ -|x 0 - 0| + psi5 x := funext fun x ↦ by simp [u_test5, psi5]
  have hf_eq : f_test5 = fun x ↦ -|x 0 - 0| + psi5 x := funext fun x ↦ by simp [f_test5, psi5]
  rw [hu_eq, hf_eq]; refine isDiscontinuousViscositySolution_neg_abs_x contDiff_psi5
    (fun x₀ _ hx0 ↦ continuousAt_F_test5_repaired_of_ne hx0) (fun x₀ p₀ hx0 hp0 hp1 ↦ ?_)
    (fun x₀ p₀ hx0 hp1 hp0 ↦ test5_repaired_kink_lsc_le_zero hx0 hp1 hp0)
  set α : ℝ := 2 * Real.pi * Real.cos (2 * Real.pi * (x₀ 0 + x₀ 1))
  rw [F_test5_repaired, norm_euclid2_eq, hp0, hp1, gradient_psi5, gradient_psi5]
  simp only [psi5, sub_zero]
  have hbranch : ∀ σ : ℝ, √((σ + α) ^ 2 + 4 * Real.pi ^ 2 *
      Real.cos (2 * Real.pi * (x₀ 0 + x₀ 1)) ^ 2) = √((σ + α) ^ 2 + α ^ 2) := fun σ ↦ by
    dsimp [α]; congr 1; ring
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · rw [ite_eq_right (not_lt.2 hlt.le), hbranch 1, abs_of_nonneg (Real.sqrt_nonneg _),
      min12_eq_self_of_le_ten
        (norm_grad5_lt_ten (by norm_num) le_rfl (abs_two_pi_cos_le _)).le]; ring
  · rw [ite_eq_left hgt, hbranch (-1), abs_of_nonneg (Real.sqrt_nonneg _),
      min12_eq_self_of_le_ten
        (norm_grad5_lt_ten le_rfl (by norm_num) (abs_two_pi_cos_le _)).le]; ring
end Test5
end Papers.arxiv_2104_05870
