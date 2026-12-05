module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Naumann, "Numerical Stability of
   Tangents and Adjoints of Implicit Functions", arXiv:2106.08714,
   https://arxiv.org/abs/2106.08714. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2106_08714.ImplicitCalculus
public import Papers.arxiv_2106_08714.StatePerturbation
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convex Unconstrained Objective Derivative Calculus

This module formalizes the differential calculus of first-order optimality residuals
`∇ₓf(x, p) = 0` for smooth convex unconstrained objectives `f : ℝⁿ × ℝᵐ → ℝ`
(`arXiv:2106.08714`, v1, Section 3.3), establishing gradient optimality equivalence, Hessian
symmetry, index-sum expansions of third-derivative state-perturbation contractions, and the
symmetry identity `Δf̄_{x,x}(z) = Δḟ_{x,x}(z)`.

## Main declarations

- `Papers.arxiv_2106_08714.gradX`, `Papers.arxiv_2106_08714.inner_gradX_eq_fderiv`,
  `Papers.arxiv_2106_08714.convex_isMinOn_iff_gradX_eq_zero`.
- `Papers.arxiv_2106_08714.hessXX`, `Papers.arxiv_2106_08714.hessXP`,
  `Papers.arxiv_2106_08714.hessXX_isSymm`.
- `Papers.arxiv_2106_08714.deltaTanHessXX`, `Papers.arxiv_2106_08714.deltaTanHessXP`,
  `Papers.arxiv_2106_08714.deltaAdjHessXX`, `Papers.arxiv_2106_08714.deltaAdjHessXP`.
- `Papers.arxiv_2106_08714.deltaTanHessXX_apply_eq_sum`,
  `Papers.arxiv_2106_08714.deltaTanHessXP_apply_eq_sum`,
  `Papers.arxiv_2106_08714.deltaAdjHessXX_apply_eq_sum`,
  `Papers.arxiv_2106_08714.deltaAdjHessXP_apply_eq_sum`,
  `Papers.arxiv_2106_08714.deltaAdjHessXX_eq_deltaTanHessXX`.

## Source correspondence

- `paper.tex` (`arXiv:2106.08714`, v1):
  - Section 3.3 (first-order optimality residual `f_x(x, p) = 0`, Hessian symmetry, and
    third-derivative contractions `Δḟ_{x,x}`, `Δḟ_{x,p}`, `Δf̄_{x,x}`, `Δf̄_{x,p}`):
    `gradX`, `inner_gradX_eq_fderiv`, `convex_isMinOn_iff_gradX_eq_zero`, `hessXX`,
    `hessXP`, `hessXX_isSymm`, `deltaTanHessXX`, `deltaTanHessXP`, `deltaAdjHessXX`,
    `deltaAdjHessXP`, `deltaTanHessXX_apply_eq_sum`, `deltaTanHessXP_apply_eq_sum`,
    `deltaAdjHessXX_apply_eq_sum`, `deltaAdjHessXP_apply_eq_sum`,
    `deltaAdjHessXX_eq_deltaTanHessXX`.
-/

public section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace Matrix

namespace Papers.arxiv_2106_08714

/-! ### Private Helpers -/

private lemma sum_ofLp_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, v.ofLp j • (EuclideanSpace.single j (1 : ℝ)) = v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma differentiableAt_coord_iff {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    DifferentiableAt ℝ g x ↔ ∀ i : Fin m, DifferentiableAt ℝ (fun x' ↦ (g x').ofLp i) x := by
  constructor
  · intro hg i
    exact ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i).differentiableAt).comp x hg
  · intro hcoord
    have heq : g = fun x' ↦ WithLp.toLp 2 fun i ↦ (g x').ofLp i := by
      ext x' i
      rfl
    rw [heq]
    exact ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv.differentiableAt).comp
      x (differentiableAt_pi.mpr hcoord)

private lemma fderiv_coord_apply {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x)
    (i : Fin m) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun x' ↦ (g x').ofLp i) x v = (fderiv ℝ g x v).ofLp i := by
  have hd : HasFDerivAt (fun x' ↦ (PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i) (g x'))
      ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i) ∘L fderiv ℝ g x) x :=
    ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i).hasFDerivAt).comp x hg.hasFDerivAt
  have hd' : HasFDerivAt (fun x' ↦ (g x').ofLp i)
      ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i) ∘L fderiv ℝ g x) x := hd
  rw [hd'.fderiv]
  rfl

/-! ### Partial Gradient and Hessian Blocks -/

/-- Partial gradient `∇ₓf(x, p) ∈ ℝⁿ` of a scalar objective `f : ℝⁿ × ℝᵐ → ℝ`. -/
noncomputable def gradX {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ (fun x' ↦ f (x', p)) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `gradX`. -/
theorem gradX_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    gradX f x p =
      WithLp.toLp 2 fun i ↦ fderiv ℝ (fun x' ↦ f (x', p)) x (EuclideanSpace.single i 1) := by
  unfold gradX; rfl

/-- Coordinate evaluation of `gradX`. -/
@[simp, grind =]
theorem gradX_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (gradX f x p).ofLp i = fderiv ℝ (fun x' ↦ f (x', p)) x (EuclideanSpace.single i 1) := by
  unfold gradX; rfl

/-- Inner product representation `inner ℝ (gradX f x p) v = fderiv ℝ (fun x' ↦ f (x', p)) x v`. -/
theorem inner_gradX_eq_fderiv {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradX f x p) v = fderiv ℝ (fun x' ↦ f (x', p)) x v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradX_apply]
  conv_rhs => rw [← sum_ofLp_smul_single v, map_sum]
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul]

/-- Hessian block `f_{x,x}(x, p) = ∂(∇ₓf)/∂x` of a scalar objective `f : ℝⁿ × ℝᵐ → ℝ`. -/
noncomputable def hessXX {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin n) ℝ :=
  jacX (fun (x', p') ↦ gradX f x' p') x p

/-- Definitional unfolding of `hessXX`. -/
theorem hessXX_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    hessXX f x p = jacX (fun (x', p') ↦ gradX f x' p') x p := by
  unfold hessXX; rfl

/-- Entrywise evaluation of `hessXX`. -/
@[simp, grind =]
theorem hessXX_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) (i j : Fin n) :
    hessXX f x p i j =
      (fderiv ℝ (fun x' ↦ gradX f x' p) x (EuclideanSpace.single j 1)).ofLp i := by
  unfold hessXX; rw [jacX_apply]

/-- Mixed Hessian block `f_{x,p}(x, p) = ∂(∇ₓf)/∂p` of a scalar objective `f : ℝⁿ × ℝᵐ → ℝ`. -/
noncomputable def hessXP {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin m) ℝ :=
  jacP (fun (x', p') ↦ gradX f x' p') x p

/-- Definitional unfolding of `hessXP`. -/
theorem hessXP_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    hessXP f x p = jacP (fun (x', p') ↦ gradX f x' p') x p := by
  unfold hessXP; rfl

/-- Entrywise evaluation of `hessXP`. -/
@[simp, grind =]
theorem hessXP_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) (i : Fin n) (j : Fin m) :
    hessXP f x p i j =
      (fderiv ℝ (fun p' ↦ gradX f x p') p (EuclideanSpace.single j 1)).ofLp i := by
  unfold hessXP; rw [jacP_apply]

/-! ### Convex Optimality Equivalence and Hessian Symmetry -/

/-- First-order optimality equivalence: for a convex differentiable objective `x' ↦ f (x', p)`,
`x` is a global minimizer if and only if `gradX f x p = 0`. -/
theorem convex_isMinOn_iff_gradX_eq_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hconv : ConvexOn ℝ Set.univ (fun x' ↦ f (x', p)))
    (hdiff : DifferentiableAt ℝ (fun x' ↦ f (x', p)) x) :
    IsMinOn (fun x' ↦ f (x', p)) Set.univ x ↔ gradX f x p = 0 := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ f (x', p)
  have hdir_nonneg : ∀ (hmin : IsMinOn g Set.univ x) (v : EuclideanSpace ℝ (Fin n)),
      0 ≤ fderiv ℝ g x v := by
    intro hmin v
    let ψ : ℝ → ℝ := fun t ↦ g (x + t • v)
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hdiff0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
      simpa [g] using hdiff.hasFDerivAt
    have hψ : HasDerivAt ψ (fderiv ℝ g x v) 0 := by
      convert hdiff0.comp_hasDerivAt (0 : ℝ) hline
      rfl
    have hslope : Tendsto (fun t : ℝ ↦ (ψ t - ψ 0) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ g x v)) := by
      have hs := hψ.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)
      simpa [div_eq_inv_mul] using hs
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) ≤ (ψ t - ψ 0) / t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hle_pt : g x ≤ g (x + t • v) := hmin (Set.mem_univ _)
      have hψ0 : ψ 0 = g x := by simp [ψ]
      rw [hψ0]
      exact div_nonneg (sub_nonneg.mpr hle_pt) ht.le
    exact ge_of_tendsto hslope hbound
  constructor
  · intro hmin
    have hf0 : fderiv ℝ g x = 0 := by
      ext v
      have h1 := hdir_nonneg hmin v
      have h2 := hdir_nonneg hmin (-v)
      rw [map_neg] at h2
      simp only [zero_apply]
      linarith
    ext i
    simp [gradX_apply, g, hf0]
  · intro hgrad y _
    have hf0 : fderiv ℝ g x = 0 := by
      ext v
      rw [← inner_gradX_eq_fderiv f x p v, hgrad, inner_zero_left]
      rfl
    let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hdiff0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (y - x)) := by
      simpa [g] using hdiff.hasFDerivAt
    have hφ : HasDerivAt φ 0 0 := by
      convert hdiff0.comp_hasDerivAt (0 : ℝ) hline
      · rfl
      · rw [hf0, zero_apply]
    have hslope : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 0) := by
      have hs := hφ.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)
      simpa [div_eq_inv_mul] using hs
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, (φ t - φ 0) / t ≤ g y - g x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hpt : x + t • (y - x) = (1 - t) • x + t • y := by
        module
      have hconv_ineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hφt : φ t ≤ (1 - t) * g x + t * g y := by
        simpa [φ, hpt, smul_eq_mul] using hconv_ineq
      have hφ0 : φ 0 = g x := by simp [φ]
      rw [hφ0, div_le_iff₀ ht.1]
      linarith
    have hle : (0 : ℝ) ≤ g y - g x := le_of_tendsto hslope hbound
    change g x ≤ g y
    linarith

/-- Symmetry of the Hessian matrix `hessXX f x p` for a `C^2` objective `x' ↦ f (x', p)`. -/
theorem hessXX_isSymm {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 (fun x' ↦ f (x', p)) x) :
    (hessXX f x p).IsSymm := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ f (x', p)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hgrad_diff : DifferentiableAt ℝ (fun x' ↦ gradX f x' p) x := by
    refine differentiableAt_coord_iff.mpr fun i ↦ ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).differentiableAt).comp x hg2
  have hentry : ∀ i j : Fin n,
      hessXX f x p i j = fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) := by
    intro i j
    rw [hessXX_apply, ← fderiv_coord_apply hgrad_diff i (EuclideanSpace.single j 1)]
    have hd_eval : HasFDerivAt (fun x' ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (fderiv ℝ g x'))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘L fderiv ℝ (fderiv ℝ g) x)
        x :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt).comp x
        hg2.hasFDerivAt
    have hd_eval' : HasFDerivAt (fun x' ↦ (gradX f x' p).ofLp i)
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘L fderiv ℝ (fderiv ℝ g) x)
        x := hd_eval
    rw [hd_eval'.fderiv]
    rfl
  ext i j
  rw [Matrix.transpose_apply, hentry j i, hentry i j]
  exact (hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-! ### Third-Derivative Contractions -/

/-- Tangent state-perturbation contraction `Δḟ_{x,x}` of the Hessian `f_{x,x}`. -/
noncomputable def deltaTanHessXX {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xdot : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  deltaTanJacX (fun (x', p') ↦ gradX f x' p') x p xdot

/-- Definitional unfolding of `deltaTanHessXX`. -/
theorem deltaTanHessXX_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xdot : EuclideanSpace ℝ (Fin n)) :
    deltaTanHessXX f x p xdot = deltaTanJacX (fun (x', p') ↦ gradX f x' p') x p xdot := by
  unfold deltaTanHessXX; rfl

/-- Entrywise evaluation of `deltaTanHessXX`. -/
@[simp, grind =]
theorem deltaTanHessXX_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xdot : EuclideanSpace ℝ (Fin n)) (i k : Fin n) :
    deltaTanHessXX f x p xdot i k =
      (fderiv ℝ (fun x' ↦ ((hessXX f x' p).toEuclideanLin xdot).ofLp i) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaTanHessXX hessXX; rw [deltaTanJacX_apply]

/-- Tangent state-perturbation contraction `Δḟ_{x,p}` of the mixed Hessian `f_{x,p}`. -/
noncomputable def deltaTanHessXP {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  deltaTanJacP (fun (x', p') ↦ gradX f x' p') x p pdot

/-- Definitional unfolding of `deltaTanHessXP`. -/
theorem deltaTanHessXP_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) :
    deltaTanHessXP f x p pdot = deltaTanJacP (fun (x', p') ↦ gradX f x' p') x p pdot := by
  unfold deltaTanHessXP; rfl

/-- Entrywise evaluation of `deltaTanHessXP`. -/
@[simp, grind =]
theorem deltaTanHessXP_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (i k : Fin n) :
    deltaTanHessXP f x p pdot i k =
      (fderiv ℝ (fun x' ↦ ((hessXP f x' p).toEuclideanLin pdot).ofLp i) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaTanHessXP hessXP; rw [deltaTanJacP_apply]

/-- Adjoint state-perturbation contraction `Δf̄_{x,x}` of the Hessian `f_{x,x}`. -/
noncomputable def deltaAdjHessXX {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  deltaAdjJacX (fun (x', p') ↦ gradX f x' p') x p z

/-- Definitional unfolding of `deltaAdjHessXX`. -/
theorem deltaAdjHessXX_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    deltaAdjHessXX f x p z = deltaAdjJacX (fun (x', p') ↦ gradX f x' p') x p z := by
  unfold deltaAdjHessXX; rfl

/-- Entrywise evaluation of `deltaAdjHessXX`. -/
@[simp, grind =]
theorem deltaAdjHessXX_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    deltaAdjHessXX f x p z j k =
      (fderiv ℝ (fun x' ↦ ((hessXX f x' p)ᵀ.toEuclideanLin z).ofLp j) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaAdjHessXX hessXX; rw [deltaAdjJacX_apply]

/-- Adjoint state-perturbation contraction `Δf̄_{x,p}` of the mixed Hessian `f_{x,p}`. -/
noncomputable def deltaAdjHessXP {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  deltaAdjJacP (fun (x', p') ↦ gradX f x' p') x p z

/-- Definitional unfolding of `deltaAdjHessXP`. -/
theorem deltaAdjHessXP_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    deltaAdjHessXP f x p z = deltaAdjJacP (fun (x', p') ↦ gradX f x' p') x p z := by
  unfold deltaAdjHessXP; rfl

/-- Entrywise evaluation of `deltaAdjHessXP`. -/
@[simp, grind =]
theorem deltaAdjHessXP_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin m) (k : Fin n) :
    deltaAdjHessXP f x p z j k =
      (fderiv ℝ (fun x' ↦ ((hessXP f x' p)ᵀ.toEuclideanLin z).ofLp j) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaAdjHessXP hessXP; rw [deltaAdjJacP_apply]

private lemma contDiffAt_gradX {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 3 f (x, p)) :
    ContDiffAt ℝ 2 (fun (x', p') ↦ gradX f x' p') (x, p) := by
  have hD : ContDiffAt ℝ 2 (fderiv ℝ f) (x, p) := hf.fderiv_right (m := 2) (by decide)
  have hcoord : ∀ l : Fin n, ContDiffAt ℝ 2
      (fun qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ (gradX f qp.1 qp.2).ofLp l)
      (x, p) := by
    intro l
    obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := 3) le_rfl (by simp)
    rcases mem_nhds_iff.mp hu with ⟨v, hv_sub, hv_open, hxp_v⟩
    have hev : (fun qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (gradX f qp.1 qp.2).ofLp l) =ᶠ[𝓝 (x, p)]
        fun qp ↦ fderiv ℝ f qp (EuclideanSpace.single l 1, 0) := by
      filter_upwards [hv_open.mem_nhds hxp_v] with qp hqp
      have hqp_diff : DifferentiableAt ℝ f qp :=
        ((hfu.mono hv_sub).contDiffAt (hv_open.mem_nhds hqp)).differentiableAt (by simp)
      have hd : HasFDerivAt (fun x' ↦ f (x', qp.2))
          (fderiv ℝ f qp ∘L ContinuousLinearMap.inl ℝ _ _) qp.1 :=
        hqp_diff.hasFDerivAt.comp qp.1 ((hasFDerivAt_id qp.1).prodMk (hasFDerivAt_const qp.2 qp.1))
      simp [gradX_apply, hd.fderiv]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1, 0)).contDiff.contDiffAt).comp
      (x, p) hD
  have heq : (fun (x', p') ↦ gradX f x' p') =
      fun qp ↦ WithLp.toLp 2 fun l ↦ (gradX f qp.1 qp.2).ofLp l := by
    ext qp l
    rfl
  rw [heq]
  exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp
    (x, p) (contDiffAt_pi.mpr hcoord)

/-- Index-sum expansion `[Δḟ_{x,x}]_{i,k} = ∑_j (∂(f_{x,x})_{i,j}/∂x_k) ẋ_j`. -/
theorem deltaTanHessXX_apply_eq_sum {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 3 f (x, p))
    (xdot : EuclideanSpace ℝ (Fin n)) (i k : Fin n) :
    deltaTanHessXX f x p xdot i k =
      ∑ j : Fin n,
        (fderiv ℝ (fun x' ↦ hessXX f x' p i j) x (EuclideanSpace.single k 1)) * xdot.ofLp j :=
  deltaTanJacX_apply_eq_sum (contDiffAt_gradX hf) xdot i k

/-- Index-sum expansion `[Δḟ_{x,p}]_{i,k} = ∑_j (∂(f_{x,p})_{i,j}/∂x_k) ṗ_j`. -/
theorem deltaTanHessXP_apply_eq_sum {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 3 f (x, p))
    (pdot : EuclideanSpace ℝ (Fin m)) (i k : Fin n) :
    deltaTanHessXP f x p pdot i k =
      ∑ j : Fin m,
        (fderiv ℝ (fun x' ↦ hessXP f x' p i j) x (EuclideanSpace.single k 1)) * pdot.ofLp j :=
  deltaTanJacP_apply_eq_sum (contDiffAt_gradX hf) pdot i k

/-- Index-sum expansion `[Δf̄_{x,x}]_{j,k} = ∑_i (∂(f_{x,x})_{i,j}/∂x_k) z_i`. -/
theorem deltaAdjHessXX_apply_eq_sum {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 3 f (x, p))
    (z : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    deltaAdjHessXX f x p z j k =
      ∑ i : Fin n,
        (fderiv ℝ (fun x' ↦ hessXX f x' p i j) x (EuclideanSpace.single k 1)) * z.ofLp i :=
  deltaAdjJacX_apply_eq_sum (contDiffAt_gradX hf) z j k

/-- Index-sum expansion `[Δf̄_{x,p}]_{j,k} = ∑_i (∂(f_{x,p})_{i,j}/∂x_k) z_i`. -/
theorem deltaAdjHessXP_apply_eq_sum {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 3 f (x, p))
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin m) (k : Fin n) :
    deltaAdjHessXP f x p z j k =
      ∑ i : Fin n,
        (fderiv ℝ (fun x' ↦ hessXP f x' p i j) x (EuclideanSpace.single k 1)) * z.ofLp i :=
  deltaAdjJacP_apply_eq_sum (contDiffAt_gradX hf) z j k

/-- Symmetry of the Hessian `f_{x,x}` implies equality of the adjoint and tangent third-derivative
contractions `Δf̄_{x,x}(z) = Δḟ_{x,x}(z)`. -/
theorem deltaAdjHessXX_eq_deltaTanHessXX {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 (fun x' ↦ f (x', p)) x)
    (z : EuclideanSpace ℝ (Fin n)) :
    deltaAdjHessXX f x p z = deltaTanHessXX f x p z := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (le_refl 2) (by simp)
  rcases mem_nhds_iff.mp hu with ⟨v, hv_sub, hv_open, hxv⟩
  ext j k
  have hev : (fun x' ↦ ((hessXX f x' p)ᵀ.toEuclideanLin z).ofLp j) =ᶠ[𝓝 x]
      fun x' ↦ ((hessXX f x' p).toEuclideanLin z).ofLp j := by
    filter_upwards [hv_open.mem_nhds hxv] with x' hx'
    have hsymm : (hessXX f x' p)ᵀ = hessXX f x' p :=
      hessXX_isSymm ((hfu.mono hv_sub).contDiffAt (hv_open.mem_nhds hx'))
    rw [hsymm]
  rw [deltaAdjHessXX_apply, deltaTanHessXX_apply, hev.fderiv_eq]

end Papers.arxiv_2106_08714
