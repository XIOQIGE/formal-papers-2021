module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridha Moussa, James Tipton, "A Unified
   Approach to Computing the Zeros of Classical Orthogonal Polynomials", arXiv:2109.09184 (v1),
   https://arxiv.org/abs/2109.09184. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.HessianTaylor
public import PaperLib.LinearAlgebra.Matrix.DiagDominant

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic

/-!
# Domain Geometry, Logarithmic Repulsion Hessian, and Strict Concavity

Develops the shared calculus and convexity infrastructure for Sections 2–4 of Moussa and Tipton
(arXiv:2109.09184v1):

1. **Ordered configuration domain** (`strictMonoSet`): openness, convexity, and closure
   characterization `{x : Fin n → ℝ | Monotone x}`.
2. **Logarithmic Vandermonde repulsion** (`logRepulsionSum`): `C²` smoothness on `strictMonoSet n`
   and exact first and second Fréchet derivatives, expressed via `repulsionHessianMatrix` whose
   off-diagonal entries are `+(x_i - x_j)⁻² > 0` (`i ≠ j`) and diagonal entries are
   `-∑ j ≠ i, (x_i - x_j)⁻²`.
3. **Positive-definiteness of separated negative Hessians** (`separatedHessian`): for `StrictMono x`
   and `∀ i, 0 < d i`, `separatedHessian x d = -repulsionHessianMatrix x + diagonal d` is real
   symmetric (`IsHermitian`), strictly row diagonally dominant, invertible (`IsUnit`, `det ≠ 0`,
   `Bijective mulVec`), and positive definite (`PosDef`).
4. **Separated logarithmic-repulsion optimization**: for any `C²` function
   `E x = -logRepulsionSum x + ∑ k, φ k (x k)` on an open convex subset `U ⊆ strictMonoSet n` with
   `0 < (φ k)''(x k)`, `E` is strictly convex (`StrictConvexOn`) on `U` (`-E` is `StrictConcaveOn`),
   has at most one critical point in `U`, and any critical point in `U` is the unique strict
   global minimizer of `E` on `U` (respectively maximizer of `-E`).

## Source correspondence

* `body.tex`, Lemmas 4, 6, and 8 proofs (lines 103–113, 141–151, 179–189)
  and Section 3 energy minimization (lines 191–208).

## Formalization notes

Addresses the sign and spurious-summation erratum in the off-diagonal Hessian entries and the
diagonal-dominance / negative-definiteness argument (`body.tex:108–112, 146–150, 184–188`): the
true off-diagonal Hessian entry of `ln f` is `+(x_i - x_j)⁻² > 0`, and negative definiteness of
`∇² ln f` holds because `-(∇² ln f)` is symmetric, has positive diagonal entries, and is strictly
row diagonally dominant.
-/

public section

open Filter Finset Matrix Set
open scoped Topology

namespace Papers.arxiv_2109_09184

section OrderedDomain

/-- The open ordered domain `{x : Fin n → ℝ | StrictMono x}` in `Fin n → ℝ`. -/
def strictMonoSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x}

/-- Membership characterization for `strictMonoSet`. -/
@[simp, grind =]
theorem mem_strictMonoSet {n : ℕ} {x : Fin n → ℝ} :
    x ∈ strictMonoSet n ↔ StrictMono x := by
  rw [strictMonoSet, mem_ofPred]

/-- `strictMonoSet n` is open in `Fin n → ℝ`. -/
theorem isOpen_strictMonoSet (n : ℕ) : IsOpen (strictMonoSet n) := by
  have heq : strictMonoSet n =
      ⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {x : Fin n → ℝ | x p.1.1 < x p.1.2} := by
    ext x
    simp only [mem_strictMonoSet, mem_iInter, mem_ofPred, Subtype.forall, Prod.forall]
    exact ⟨fun hx i j hij ↦ hx hij, fun hx i j hij ↦ hx i j hij⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ ?_
  exact isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)

/-- `strictMonoSet n` is convex in `Fin n → ℝ`. -/
theorem convex_strictMonoSet (n : ℕ) : Convex ℝ (strictMonoSet n) := by
  intro x hx y hy a b ha hb hab i j hij
  rcases eq_or_lt_of_le ha with rfl | ha0
  · rw [zero_add] at hab
    subst hab
    simp [hy hij]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx hij, hy hij]

/-- Closure characterization: `closure (strictMonoSet n) = {x : Fin n → ℝ | Monotone x}`. -/
theorem closure_strictMonoSet (n : ℕ) :
    closure (strictMonoSet n) = {x : Fin n → ℝ | Monotone x} := by
  refine subset_antisymm ?_ ?_
  · have hclosed : IsClosed {x : Fin n → ℝ | Monotone x} := by
      have heq : {x : Fin n → ℝ | Monotone x} =
          ⋂ p : {p : Fin n × Fin n // p.1 ≤ p.2}, {x : Fin n → ℝ | x p.1.1 ≤ x p.1.2} := by
        ext x
        simp only [mem_ofPred, mem_iInter, Subtype.forall, Prod.forall]
        exact ⟨fun hx i j hij ↦ hx hij, fun hx i j hij ↦ hx i j hij⟩
      rw [heq]
      exact isClosed_iInter fun p ↦ isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2)
    exact closure_minimal (fun _ hx ↦ hx.monotone) hclosed
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * ((n : ℝ) + 1))
    have hδpos : 0 < δ := by positivity
    let y : Fin n → ℝ := fun i ↦ x i + δ * (i.val : ℝ)
    have hy : y ∈ strictMonoSet n := fun i j hij ↦ by
      have h1 : x i ≤ x j := hx hij.le
      have h2 : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      dsimp only [y]
      nlinarith
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2)).mpr ?_)
      (half_lt_self hε)
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, show x i - y i = -(δ * (i.val : ℝ)) by dsimp [y]; ring,
      abs_neg, abs_of_nonneg (mul_nonneg hδpos.le (Nat.cast_nonneg _))]
    have hi : (i.val : ℝ) < (n : ℝ) + 1 := by
      have : i.val < n := i.isLt
      exact_mod_cast Nat.lt_succ_of_lt this
    calc
      δ * (i.val : ℝ) ≤ δ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hi.le hδpos.le
      _ = ε / 2 := by dsimp [δ]; field_simp

end OrderedDomain

section LogRepulsionCalculus

private lemma sum_lt_add_symm {E : Type*} [AddCommMonoid E] {n : ℕ} (g : Fin n → Fin n → E) :
    ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), (g i j + g j i) =
      ∑ i : Fin n, ∑ j ∈ univ.erase i, g i j := by
  have h1 : ∀ i : Fin n,
      ∑ j ∈ univ.filter (i < ·), g i j + ∑ j ∈ univ.filter (· < i), g i j =
        ∑ j ∈ univ.erase i, g i j := fun i ↦ by
    have hdisj : Disjoint (univ.filter (i < ·)) (univ.filter (· < i)) :=
      Finset.disjoint_filter.mpr fun j _ hij hji ↦ lt_asymm hij hji
    have hunion : univ.filter (i < ·) ∪ univ.filter (· < i) = univ.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.elim LT.lt.ne' LT.lt.ne, trivial⟩,
        fun hne ↦ (lt_or_gt_of_ne hne.1).symm⟩
    rw [← sum_union hdisj, hunion]
  have h2 : (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), g j i) =
      ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), g i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  calc
    ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), (g i j + g j i)
        = (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), g i j) +
            ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), g j i := by
          simp_rw [sum_add_distrib]
    _ = (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), g i j) +
          ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), g i j := by rw [h2]
    _ = ∑ i : Fin n, (∑ j ∈ univ.filter (i < ·), g i j +
          ∑ j ∈ univ.filter (· < i), g i j) := by rw [← sum_add_distrib]
    _ = ∑ i : Fin n, ∑ j ∈ univ.erase i, g i j := sum_congr rfl fun i _ ↦ h1 i

/-- The logarithmic Vandermonde repulsion sum `∑ i < j, log (x j - x i)` on `Fin n → ℝ`. -/
noncomputable def logRepulsionSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), Real.log (x j - x i)

/-- Definitional expansion of `logRepulsionSum`. -/
theorem logRepulsionSum_def {n : ℕ} (x : Fin n → ℝ) :
    logRepulsionSum x = ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), Real.log (x j - x i) := by
  rw [logRepulsionSum]

/-- The explicit gradient map of `logRepulsionSum`, namely
`x ↦ ∑ k, (∑ j ∈ univ.erase k, (x k - x j)⁻¹) • proj k`. -/
noncomputable def repulsionGrad {n : ℕ} (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin n, (∑ j ∈ univ.erase k, (x k - x j)⁻¹) •
    (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)

/-- Definitional expansion of `repulsionGrad`. -/
theorem repulsionGrad_def {n : ℕ} (x : Fin n → ℝ) :
    repulsionGrad x = ∑ k : Fin n, (∑ j ∈ univ.erase k, (x k - x j)⁻¹) •
      (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := by
  rw [repulsionGrad]

/-- Coordinate evaluation of `repulsionGrad x v`. -/
@[simp, grind =]
theorem repulsionGrad_apply {n : ℕ} (x v : Fin n → ℝ) :
    repulsionGrad x v = ∑ k : Fin n, (∑ j ∈ univ.erase k, (x k - x j)⁻¹) * v k := by
  rw [repulsionGrad_def]
  simp [smul_eq_mul]

/-- The Hessian matrix of `logRepulsionSum` at `x`: diagonal entry `-∑ j ≠ i, (x i - x j)⁻²`
and off-diagonal entry `+(x i - x j)⁻²` for `i ≠ j`. -/
noncomputable def repulsionHessianMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -∑ m ∈ univ.erase i, ((x i - x m) ^ 2)⁻¹ else ((x i - x j) ^ 2)⁻¹

/-- Definitional expansion of `repulsionHessianMatrix`. -/
theorem repulsionHessianMatrix_def {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    repulsionHessianMatrix x i j =
      if i = j then -∑ m ∈ univ.erase i, ((x i - x m) ^ 2)⁻¹ else ((x i - x j) ^ 2)⁻¹ := by
  rw [repulsionHessianMatrix, Matrix.of_apply]

/-- Diagonal entry of `repulsionHessianMatrix x`. -/
@[simp, grind =]
theorem repulsionHessianMatrix_diag {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    repulsionHessianMatrix x i i = -∑ m ∈ univ.erase i, ((x i - x m) ^ 2)⁻¹ := by
  simp [repulsionHessianMatrix_def]

/-- Off-diagonal entry of `repulsionHessianMatrix x` (`i ≠ j`). -/
theorem repulsionHessianMatrix_of_ne {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    repulsionHessianMatrix x i j = ((x i - x j) ^ 2)⁻¹ := by
  simp [repulsionHessianMatrix_def, hij]

/-- Smoothness (`ContDiffOn ℝ 2`) of `logRepulsionSum` on `strictMonoSet n`. -/
theorem contDiffOn_logRepulsionSum (n : ℕ) :
    ContDiffOn ℝ 2 (logRepulsionSum (n := n)) (strictMonoSet n) := by
  intro x hx
  refine (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j hj ↦ ?_).contDiffWithinAt
  have hij : i < j := (mem_filter.mp hj).2
  have hpos : x j - x i ≠ 0 := (sub_pos.mpr (hx hij)).ne'
  have hlin : ContDiffAt ℝ 2 (fun y : Fin n → ℝ ↦ y j - y i) x :=
    ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ) -
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).contDiff.contDiffAt
  exact hlin.log hpos

/-- First Fréchet derivative of `logRepulsionSum` at any `x ∈ strictMonoSet n`. -/
theorem hasFDerivAt_logRepulsionSum {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    HasFDerivAt logRepulsionSum (repulsionGrad x) x := by
  let L : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i j ↦
    (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ) -
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  have hdiff : HasFDerivAt (fun y : Fin n → ℝ ↦
      ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), Real.log (y j - y i))
      (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), (x j - x i)⁻¹ • L i j) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j hj ↦ ?_
    have hij : i < j := (mem_filter.mp hj).2
    have hpos : x j - x i ≠ 0 := (sub_pos.mpr (hx hij)).ne'
    have hsub : HasFDerivAt (fun y : Fin n → ℝ ↦ y j - y i) (L i j) x :=
      (hasFDerivAt_apply j x).sub (hasFDerivAt_apply i x)
    exact (Real.hasDerivAt_log hpos).comp_hasFDerivAt x hsub
  have hgrad : (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), (x j - x i)⁻¹ • L i j) =
      repulsionGrad x := by
    let g : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i j ↦
      (x i - x j)⁻¹ • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
    have hterm : ∀ i j : Fin n, (x j - x i)⁻¹ • L i j = g i j + g j i := fun i j ↦ by
      dsimp only [L, g]
      rw [smul_sub, show x i - x j = -(x j - x i) by ring, inv_neg, neg_smul, sub_eq_add_neg,
        add_comm]
    simp_rw [hterm, sum_lt_add_symm]
    rw [repulsionGrad_def]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_smul]
  rw [← hgrad]
  exact hdiff

/-- Explicit formula for `fderiv ℝ logRepulsionSum` at `x ∈ strictMonoSet n`. -/
theorem fderiv_logRepulsionSum {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    fderiv ℝ logRepulsionSum x = repulsionGrad x :=
  (hasFDerivAt_logRepulsionSum hx).fderiv

/-- `fderiv ℝ logRepulsionSum` agrees with `repulsionGrad` on a neighborhood of any
`x ∈ strictMonoSet n`. -/
theorem fderiv_logRepulsionSum_eventuallyEq {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    fderiv ℝ logRepulsionSum =ᶠ[𝓝 x] repulsionGrad := by
  filter_upwards [(isOpen_strictMonoSet n).mem_nhds hx] with y hy
  exact fderiv_logRepulsionSum hy

/-- Second Fréchet derivative of `logRepulsionSum` evaluated bilinearly via
`repulsionHessianMatrix`. -/
theorem fderiv_fderiv_logRepulsionSum_apply {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n)
    (v w : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ logRepulsionSum) x v w =
      w ⬝ᵥ (repulsionHessianMatrix x *ᵥ v) := by
  have hev : fderiv ℝ logRepulsionSum =ᶠ[𝓝 x] repulsionGrad :=
    fderiv_logRepulsionSum_eventuallyEq hx
  let Dk : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun k ↦
    ∑ j ∈ univ.erase k, -(((x k - x j) ^ 2)⁻¹) •
      ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) -
        (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ))
  have hG : HasFDerivAt repulsionGrad
      (∑ k : Fin n, (Dk k).smulRight (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    rw [show repulsionGrad = fun y ↦ ∑ k : Fin n, (∑ j ∈ univ.erase k, (y k - y j)⁻¹) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) by funext y; rw [repulsionGrad_def]]
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    refine HasFDerivAt.smul_const ?_ _
    refine HasFDerivAt.fun_sum fun j hj ↦ ?_
    have hkj : x k - x j ≠ 0 := sub_ne_zero.mpr (hx.injective.ne (mem_erase.mp hj).1.symm)
    have hsub : HasFDerivAt (fun y : Fin n → ℝ ↦ y k - y j)
        ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) -
          (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
      (hasFDerivAt_apply k x).sub (hasFDerivAt_apply j x)
    exact ((hasDerivAt_inv hkj).comp_hasFDerivAt x hsub).congr_fderiv (by simp)
  rw [hev.fderiv_eq, hG.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [dotProduct]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [mulVec, dotProduct]
  rw [← add_sum_erase univ (fun j ↦ repulsionHessianMatrix x k j * v j) (mem_univ k),
    repulsionHessianMatrix_diag]
  have hsum : (∑ j ∈ univ.erase k, repulsionHessianMatrix x k j * v j) =
      ∑ j ∈ univ.erase k, ((x k - x j) ^ 2)⁻¹ * v j :=
    sum_congr rfl fun j hj ↦ by
      rw [repulsionHessianMatrix_of_ne x (mem_erase.mp hj).1.symm]
  rw [hsum]
  dsimp only [Dk]
  simp only [sum_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [sum_mul, mul_add, neg_mul, mul_neg, sum_mul, mul_sum, mul_sum, ← sum_neg_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

end LogRepulsionCalculus

section SeparatedHessianDefiniteness

/-- The separated negative Hessian matrix `-repulsionHessianMatrix x + diagonal d`. -/
noncomputable def separatedHessian {n : ℕ} (x d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -repulsionHessianMatrix x + Matrix.diagonal d

/-- Definitional expansion of `separatedHessian`. -/
theorem separatedHessian_def {n : ℕ} (x d : Fin n → ℝ) :
    separatedHessian x d = -repulsionHessianMatrix x + Matrix.diagonal d := by
  rw [separatedHessian]

/-- Diagonal entry of `separatedHessian x d`. -/
@[simp, grind =]
theorem separatedHessian_diag {n : ℕ} (x d : Fin n → ℝ) (i : Fin n) :
    separatedHessian x d i i = d i + ∑ m ∈ univ.erase i, ((x i - x m) ^ 2)⁻¹ := by
  simp [separatedHessian_def]
  ring

/-- Off-diagonal entry of `separatedHessian x d` (`i ≠ j`). -/
theorem separatedHessian_of_ne {n : ℕ} (x d : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    separatedHessian x d i j = -((x i - x j) ^ 2)⁻¹ := by
  simp [separatedHessian_def, repulsionHessianMatrix_of_ne, hij]

/-- `separatedHessian x d` is symmetric (`IsHermitian`). -/
theorem isHermitian_separatedHessian {n : ℕ} (x d : Fin n → ℝ) :
    (separatedHessian x d).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [separatedHessian_of_ne x d hij.symm, separatedHessian_of_ne x d hij, sub_sq_comm]

/-- Off-diagonal row sum of `separatedHessian x d`. -/
theorem offDiagRowSum_separatedHessian {n : ℕ} (x d : Fin n → ℝ) (i : Fin n) :
    (separatedHessian x d).offDiagRowSum i = ∑ j ∈ univ.erase i, ((x i - x j) ^ 2)⁻¹ := by
  rw [offDiagRowSum_def]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [separatedHessian_of_ne x d (mem_erase.mp hj).1.symm, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]

/-- When `∀ i, 0 < d i`, `separatedHessian x d` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_separatedHessian {n : ℕ} (x : Fin n → ℝ) {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) :
    (separatedHessian x d).IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_iff]
  intro i
  rw [offDiagRowSum_separatedHessian, separatedHessian_diag]
  have hnonneg : 0 ≤ ∑ m ∈ univ.erase i, ((x i - x m) ^ 2)⁻¹ :=
    sum_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have hdiag_pos : 0 ≤ d i + ∑ m ∈ univ.erase i, ((x i - x m) ^ 2)⁻¹ :=
    add_nonneg (hd i).le hnonneg
  rw [Real.norm_of_nonneg hdiag_pos]
  linarith [hd i]

/-- When `∀ i, 0 < d i`, `separatedHessian x d` is positive definite (`PosDef`). -/
theorem posDef_separatedHessian {n : ℕ} (x : Fin n → ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (separatedHessian x d).PosDef := by
  refine (isHermitian_separatedHessian x d).posDef_of_isStrictlyRowDiagDominant (fun i ↦ ?_)
    (isStrictlyRowDiagDominant_separatedHessian x hd)
  rw [RCLike.re_to_real, separatedHessian_diag]
  exact add_nonneg (hd i).le (sum_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _))

/-- When `∀ i, 0 < d i`, `separatedHessian x d` is a unit (`IsUnit`), has nonzero determinant,
and defines a bijective linear map via `mulVec`. -/
theorem separatedHessian_invertible {n : ℕ} (x : Fin n → ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    IsUnit (separatedHessian x d) ∧ (separatedHessian x d).det ≠ 0 ∧
      Function.Bijective (separatedHessian x d).mulVec :=
  let hdom := isStrictlyRowDiagDominant_separatedHessian x hd
  ⟨hdom.isUnit, hdom.det_ne_zero, hdom.mulVec_bijective⟩

end SeparatedHessianDefiniteness

section StrictConvexityAndCriticalUniqueness

/-- Any differentiable strictly convex function `E` on a convex set `U` satisfies the strict
first-order subgradient inequality `E x + fderiv ℝ E x (y - x) < E y` for all `x ≠ y` in `U`. -/
theorem strict_first_order_of_strictConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) {f : E → ℝ} (hf_sc : StrictConvexOn ℝ U f)
    (hf_diff : ∀ x ∈ U, DifferentiableAt ℝ f x) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x ≠ y) :
    f x + fderiv ℝ f x (y - x) < f y := by
  let v : E := y - x
  let g : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hpt : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = x + (1 / 2 : ℝ) • v := by
    dsimp only [v]
    module
  have hmid' := hf_sc.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  rw [hpt] at hmid'
  have hmid : g (1 / 2) < (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g 1 := by
    dsimp only [g]
    rw [show x + (0 : ℝ) • v = x by simp, show x + (1 : ℝ) • v = y by dsimp [v]; module]
    simpa [smul_eq_mul] using hmid'
  have hxmid : x + (1 / 2 : ℝ) • v ∈ U := by
    rw [← hpt]
    exact hU hx hy (by norm_num) (by norm_num) (by norm_num)
  have hslope_le : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), (g s - g 0) / s ≤ 2 * (g (1 / 2) - g 0) := by
    intro s hs
    have hcomb : x + s • v = (1 - 2 * s) • x + (2 * s) • (x + (1 / 2 : ℝ) • v) := by
      dsimp only [v]
      rw [smul_add, smul_smul, show (2 * s) * (1 / 2 : ℝ) = s by ring]
      module
    have hconv := hf_sc.convexOn.2 hx hxmid
      (show 0 ≤ 1 - 2 * s by linarith [hs.2]) (show 0 ≤ 2 * s by linarith [hs.1]) (by ring)
    have hgs : g s ≤ (1 - 2 * s) * g 0 + (2 * s) * g (1 / 2) := by
      simpa [g, smul_eq_mul, hcomb] using hconv
    rw [div_le_iff₀ hs.1]
    linarith
  have hgderiv : HasDerivAt g (fderiv ℝ f x v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using (hf_diff x hx).hasFDerivAt
    exact hfx.comp_hasDerivAt 0 hline
  have hlim : Tendsto (fun s : ℝ ↦ (g s - g 0) / s) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
    simpa [div_eq_inv_mul] using hgderiv.tendsto_slope_zero_right
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have hle : fderiv ℝ f x v ≤ 2 * (g (1 / 2) - g 0) :=
    le_of_tendsto hlim (eventually_of_mem hmem hslope_le)
  have hfg0 : g 0 = f x := by simp [g]
  have hfg1 : g 1 = f y := by simp [g, v]
  linarith

/-- Any differentiable strictly convex function on a convex set `U` has at most one critical point
in `U`, and any critical point in `U` is the unique strict global minimizer on `U`. -/
theorem unique_min_of_strictConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) {f : E → ℝ} (hf_sc : StrictConvexOn ℝ U f)
    (hf_diff : ∀ x ∈ U, DifferentiableAt ℝ f x) {x : E} (hx : x ∈ U)
    (hcrit : fderiv ℝ f x = 0) :
    (∀ y ∈ U, y ≠ x → f x < f y) ∧ ∀ y ∈ U, fderiv ℝ f y = 0 → y = x := by
  have hmin : ∀ y ∈ U, y ≠ x → f x < f y := fun y hy hyx ↦ by
    have h := strict_first_order_of_strictConvexOn hU hf_sc hf_diff hx hy hyx.symm
    rw [hcrit, zero_apply, add_zero] at h
    exact h
  refine ⟨hmin, fun y hy hycrit ↦ ?_⟩
  by_contra hne
  have h1 := hmin y hy hne
  have h2 := strict_first_order_of_strictConvexOn hU hf_sc hf_diff hy hx hne
  rw [hycrit, zero_apply, add_zero] at h2
  linarith

/-- Symmetric version for differentiable strictly concave functions (`StrictConcaveOn`) on `U`. -/
theorem unique_max_of_strictConcaveOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) {f : E → ℝ} (hf_sc : StrictConcaveOn ℝ U f)
    (hf_diff : ∀ x ∈ U, DifferentiableAt ℝ f x) {x : E} (hx : x ∈ U)
    (hcrit : fderiv ℝ f x = 0) :
    (∀ y ∈ U, y ≠ x → f y < f x) ∧ ∀ y ∈ U, fderiv ℝ f y = 0 → y = x := by
  have hneg : ∀ y ∈ U, fderiv ℝ (-f) y = 0 ↔ fderiv ℝ f y = 0 := fun y _ ↦ by
    rw [fderiv_neg, neg_eq_zero]
  have hres := unique_min_of_strictConvexOn hU hf_sc.neg (fun y hy ↦ (hf_diff y hy).neg) hx
    ((hneg x hx).mpr hcrit)
  exact ⟨fun y hy hne ↦ neg_lt_neg_iff.mp (hres.1 y hy hne),
    fun y hy hyc ↦ hres.2 y hy ((hneg y hy).mpr hyc)⟩

/-- **Unified separated logarithmic-repulsion Hessian & strict convexity theorem**: for
`E x = -logRepulsionSum x + ∑ k, φ k (x k)` on an open convex set `U ⊆ strictMonoSet n`, if each
slice `φ k` is `C²` around `x k` with `0 < (φ k)''(x k)` for all `x ∈ U`, then `E` is `C²` on `U`,
its Fréchet derivative and second derivative match `separatedHessian`, `E` is `StrictConvexOn ℝ U`,
and `-E` is `StrictConcaveOn ℝ U`. -/
theorem separatedLogRepulsion_strictConvexOn {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hUconv : Convex ℝ U) (hUsub : U ⊆ strictMonoSet n)
    (φ : Fin n → ℝ → ℝ)
    (hφ_c2 : ∀ x ∈ U, ∀ k : Fin n, ContDiffAt ℝ 2 (φ k) (x k))
    (hφ_pos : ∀ x ∈ U, ∀ k : Fin n, 0 < deriv (deriv (φ k)) (x k)) :
    let E : (Fin n → ℝ) → ℝ := fun x ↦ -logRepulsionSum x + ∑ k : Fin n, φ k (x k)
    ContDiffOn ℝ 2 E U ∧
    (∀ x ∈ U, fderiv ℝ E x =
      ∑ k : Fin n, (deriv (φ k) (x k) - ∑ j ∈ univ.erase k, (x k - x j)⁻¹) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) ∧
    (∀ x ∈ U, ∀ v w : Fin n → ℝ,
      fderiv ℝ (fderiv ℝ E) x v w =
        w ⬝ᵥ (separatedHessian x (fun k ↦ deriv (deriv (φ k)) (x k)) *ᵥ v)) ∧
    StrictConvexOn ℝ U E ∧
    StrictConcaveOn ℝ U (fun x ↦ -E x) := by
  intro E
  have hE_c2 : ContDiffOn ℝ 2 E U := by
    intro x hx
    have h1 := ((contDiffOn_logRepulsionSum n).contDiffAt
      ((isOpen_strictMonoSet n).mem_nhds (hUsub hx))).neg
    have h2 : ContDiffAt ℝ 2 (fun y : Fin n → ℝ ↦ ∑ k : Fin n, φ k (y k)) x :=
      ContDiffAt.sum fun k _ ↦
        (hφ_c2 x hx k).comp x (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
    exact (h1.add h2).contDiffWithinAt
  have hφ_diff : ∀ x ∈ U, ∀ k : Fin n, DifferentiableAt ℝ (φ k) (x k) := fun x hx k ↦
    (hφ_c2 x hx k).differentiableAt (by norm_num)
  have hE_fderiv : ∀ x ∈ U, fderiv ℝ E x =
      ∑ k : Fin n, (deriv (φ k) (x k) - ∑ j ∈ univ.erase k, (x k - x j)⁻¹) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := fun x hx ↦ by
    have h1 := (hasFDerivAt_logRepulsionSum (hUsub hx)).fun_neg
    have h2 := TauCeti.hasFDerivAt_sum_comp_eval (𝕜 := ℝ) (φ := φ) (y := x)
      fun k ↦ (hφ_diff x hx k).hasDerivAt
    have hsum := h1.fun_add h2
    rw [hsum.fderiv, repulsionGrad_def, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← neg_smul, ← add_smul, add_comm, ← sub_eq_add_neg]
  have hE_hess : ∀ x ∈ U, ∀ v w : Fin n → ℝ,
      fderiv ℝ (fderiv ℝ E) x v w =
        w ⬝ᵥ (separatedHessian x (fun k ↦ deriv (deriv (φ k)) (x k)) *ᵥ v) := by
    intro x hx v w
    let S : (Fin n → ℝ) → ℝ := fun y ↦ ∑ k : Fin n, φ k (y k)
    have hS_hev : fderiv ℝ S =ᶠ[𝓝 x]
        fun y ↦ ∑ k : Fin n, deriv (φ k) (y k) •
          (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact TauCeti.fderiv_sum_comp_eval (fun k ↦ hφ_diff y hy k)
    have hE_hev : fderiv ℝ E =ᶠ[𝓝 x] fun y ↦ -fderiv ℝ logRepulsionSum y + fderiv ℝ S y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have h1 : DifferentiableAt ℝ logRepulsionSum y :=
        (hasFDerivAt_logRepulsionSum (hUsub hy)).differentiableAt
      have h2 : DifferentiableAt ℝ S y :=
        (TauCeti.hasFDerivAt_sum_comp_eval (𝕜 := ℝ) fun k ↦
          (hφ_diff y hy k).hasDerivAt).differentiableAt
      rw [show E = fun z ↦ -logRepulsionSum z + S z from rfl, fderiv_fun_add h1.fun_neg h2,
        fderiv_fun_neg]
    have hlog_d : DifferentiableAt ℝ (fderiv ℝ logRepulsionSum) x :=
      (((contDiffOn_logRepulsionSum n).contDiffAt
        ((isOpen_strictMonoSet n).mem_nhds (hUsub hx))).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
    have hS_c2 : ContDiffAt ℝ 2 S x := ContDiffAt.sum fun k _ ↦
      (hφ_c2 x hx k).comp x (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
    have hS_d : DifferentiableAt ℝ (fderiv ℝ S) x :=
      (hS_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hS_fderiv : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ k : Fin n, deriv (φ k) (y k) •
          (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ))
        (∑ k : Fin n,
          ((deriv (deriv (φ k)) (x k)) •
              (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)).smulRight
            (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
      refine HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.smul_const ?_ _
      have hdk : DifferentiableAt ℝ (deriv (φ k)) (x k) :=
        ((hφ_c2 x hx k).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact hdk.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) k x)
    rw [hE_hev.fderiv_eq, fderiv_fun_add hlog_d.fun_neg hS_d, fderiv_fun_neg]
    simp only [add_apply, neg_apply]
    rw [fderiv_fderiv_logRepulsionSum_apply (hUsub hx), hS_hev.fderiv_eq, hS_fderiv.fderiv,
      separatedHessian_def, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg]
    congr 1
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [dotProduct]
    simp_rw [Matrix.mulVec_diagonal]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  have hsc : StrictConvexOn ℝ U E := by
    refine Convex.strictConvexOn_of_hessian_pos hU hUconv hE_c2 fun x hx v hv ↦ ?_
    rw [hE_hess x hx v v]
    simpa only [star_trivial] using
      (posDef_separatedHessian x (hφ_pos x hx)).dotProduct_mulVec_pos hv
  exact ⟨hE_c2, hE_fderiv, hE_hess, hsc, hsc.neg⟩

end StrictConvexityAndCriticalUniqueness

end Papers.arxiv_2109_09184

end
