/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "Smoothing Proximal Gradient
   Methods for Nonsmooth Sparsity Constrained Optimization: Optimality Conditions and Global
   Convergence", arXiv:2104.13782 (v5), https://arxiv.org/abs/2104.13782. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Problem Formulation, Assumptions, and SPGM Algorithms for `arxiv-2104.13782`

Core definitions, standing assumptions, symmetric quadratic majorizer structure, repaired
assumptions, algorithmic trajectories, and auxiliary appendix lemmas for Ganzhao Yuan's paper on
nonsmooth sparsity constrained optimization via Smoothing Proximal Gradient Methods
(`arXiv:2104.13782v5`).

## Main declarations

* `Papers.arxiv_2104_13782.l0Norm`, `Papers.arxiv_2104_13782.l1Norm`,
  `Papers.arxiv_2104_13782.primalObj`, `Papers.arxiv_2104_13782.reducedObj`,
  `Papers.arxiv_2104_13782.penalizedSmoothTerm`, `Papers.arxiv_2104_13782.penalizedSmoothGrad`,
  `Papers.arxiv_2104_13782.penalizedObjReal`, `Papers.arxiv_2104_13782.penalizedObj`,
  `Papers.arxiv_2104_13782.moreauProx`, `Papers.arxiv_2104_13782.smoothedObj`,
  `Papers.arxiv_2104_13782.smoothedGrad`, `Papers.arxiv_2104_13782.compositeLipConst`,
  `Papers.arxiv_2104_13782.dimCompositeLipConst`, `Papers.arxiv_2104_13782.IsGlobalSparseMin`.
* `Papers.arxiv_2104_13782.HasLiteralAssumptions`,
  `Papers.arxiv_2104_13782.literal_assumptions_inconsistent`,
  `Papers.arxiv_2104_13782.HasStandingObjAssumptions`,
  `Papers.arxiv_2104_13782.HasGlobalObjAssumptions`,
  `Papers.arxiv_2104_13782.HasQuadMajorizer`,
  `Papers.arxiv_2104_13782.standingAssumptions_nonempty`,
  `Papers.arxiv_2104_13782.quadMajorizer_nonempty`.
* `Papers.arxiv_2104_13782.ihtStepSize`, `Papers.arxiv_2104_13782.ihtMajorizer`,
  `Papers.arxiv_2104_13782.bcdHessian`, `Papers.arxiv_2104_13782.bcdMajorizer`,
  `Papers.arxiv_2104_13782.penalizedSmoothTerm_le_ihtMajorizer`,
  `Papers.arxiv_2104_13782.penalizedSmoothTerm_le_bcdMajorizer`.
* `Papers.arxiv_2104_13782.IsSPGMIHTStep`, `Papers.arxiv_2104_13782.isSPGMIHTStep_iff_sq`,
  `Papers.arxiv_2104_13782.IsSPGMIHTTraj`, `Papers.arxiv_2104_13782.IsProxYSeq`,
  `Papers.arxiv_2104_13782.Block`, `Papers.arxiv_2104_13782.blockProj`,
  `Papers.arxiv_2104_13782.bcdBlockHessian`, `Papers.arxiv_2104_13782.IsSPGMBCDStep`.
* `Papers.arxiv_2104_13782.pythagoras_quadForm`,
  `Papers.arxiv_2104_13782.nonneg_seq_geom_bound`,
  `Papers.arxiv_2104_13782.seq_geom_bound_exact`.

## Source correspondence

* `main.tex:123-130` (`eq:main`, `eq:proximal:operator`),
  `main.tex:201-223` (Assumptions `ass:1`–`ass:3`, including `eq:inequality:H`),
  `main.tex:231-345` (`eq:penalty:J`, Algorithm 1 `algo:main`, `eq:subprob:x:1`,
  `eq:subprob:x:2`, `eq:major:1`, `eq:major:2`, `eq:opt:xt1`, `eq:BCD:2`),
  `main.tex:1216-1255` (Appendix A `Lemma A.1` `lemma:relation` and `Lemma A.2`
  `lemma:two:non:negative:sequences`).
-/

public section
noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2104_13782

/- Note: `PaperLib.Optimization.SparseSphere.Basic` (which defines `EuclideanSpace.l0Norm`
and `EuclideanSpace.l1Norm`) transitively imports
`PaperLib.Statistics.HighDimensional.SubgaussianProcess`, which currently fails to compile
on Lean `v4.36.0`, and `PaperLib/` is add-only in paper revisits; we therefore keep minimal
paper-local `\ell_0` and `\ell_1` helpers here. -/
section SparseNorms

variable {n : ℕ}

/-- Coordinate `\ell_0` sparsity count `‖x‖_0 = |{i | x_i ≠ 0}|`. -/
def l0Norm (x : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical exact (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card

/-- Definitional unfolding of `l0Norm`. -/
theorem l0Norm_def (x : EuclideanSpace ℝ (Fin n)) [DecidablePred (fun i : Fin n ↦ x i ≠ 0)] :
    l0Norm x = (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card := by
  classical
  simp only [l0Norm]

@[simp]
theorem l0Norm_zero : l0Norm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  classical simp [l0Norm]

@[simp]
theorem l0Norm_single_of_ne_zero (i : Fin n) {a : ℝ} (ha : a ≠ 0) :
    l0Norm (EuclideanSpace.single i a) = 1 := by
  classical
  rw [l0Norm_def]
  have hfilt :
      Finset.univ.filter (fun j : Fin n ↦ (EuclideanSpace.single i a) j ≠ 0) = {i} := by
    ext j
    simp [PiLp.single_apply, ha]
  rw [hfilt, Finset.card_singleton]

theorem l0Norm_le_card (x : EuclideanSpace ℝ (Fin n)) : l0Norm x ≤ n := by
  classical
  rw [l0Norm_def]
  simpa [Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ≠ 0)

theorem l0Norm_eq_zero_iff (x : EuclideanSpace ℝ (Fin n)) : l0Norm x = 0 ↔ x = 0 := by
  classical
  rw [l0Norm_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; ext i; by_contra hne; exact h (Finset.mem_univ i) hne
  · rintro rfl i _; simp

/-- Coordinate `\ell_1` norm `‖x‖_1 = ∑_i |x_i|`. -/
@[expose] def l1Norm (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x = ∑ i : Fin n, |x i| := rfl

@[simp]
theorem l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l1Norm_def]

theorem l1Norm_neg (x : EuclideanSpace ℝ (Fin n)) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

theorem l1Norm_add_le (x y : EuclideanSpace ℝ (Fin n)) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le _ _

theorem l1Norm_le_sqrt_card_mul_norm (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x ≤ Real.sqrt n * ‖x‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hnorm : ∑ i : Fin n, x i ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
  rw [hnorm] at hcs
  have h1 : l1Norm x ^ 2 ≤ (Real.sqrt n * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), l1Norm_def]
    exact hcs
  have hnn : 0 ≤ Real.sqrt n * ‖x‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hl1nn : 0 ≤ l1Norm x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [sq_nonneg (l1Norm x - Real.sqrt n * ‖x‖)]

end SparseNorms

section Objectives

variable {m n : ℕ}

/-- Smooth quadratic-penalty term
`\mathcal{R}(x, y; \mu) = f(x) + \frac{1}{2\mu} \|A x - b - y\|_2^2` (`main.tex:233`). -/
@[expose] def penalizedSmoothTerm (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + (1 / (2 * μ)) * ‖A x - b - y‖ ^ 2

/-- Definitional unfolding of `penalizedSmoothTerm`. -/
theorem penalizedSmoothTerm_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    penalizedSmoothTerm f A b y μ x = f x + (1 / (2 * μ)) * ‖A x - b - y‖ ^ 2 := rfl

@[simp]
theorem penalizedSmoothTerm_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    penalizedSmoothTerm f A b y μ x = f x + (1 / (2 * μ)) * ‖A x - b - y‖ ^ 2 := rfl

/-- Gradient of `penalizedSmoothTerm` with respect to `x`:
`\nabla_x \mathcal{R}(x, y; \mu) = \nabla f(x) + \frac{1}{\mu} A^T (A x - b - y)`
(`main.tex:246`). -/
@[expose] def penalizedSmoothGrad (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  gradF x + (1 / μ) • A.adjoint (A x - b - y)

/-- Definitional unfolding of `penalizedSmoothGrad`. -/
theorem penalizedSmoothGrad_def (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    penalizedSmoothGrad gradF A b y μ x = gradF x + (1 / μ) • A.adjoint (A x - b - y) := rfl

@[simp]
theorem penalizedSmoothGrad_apply (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    penalizedSmoothGrad gradF A b y μ x = gradF x + (1 / μ) • A.adjoint (A x - b - y) := rfl

/-- Real-valued penalty objective without the sparsity indicator:
`\mathcal{R}(x, y; \mu) + h(y)` (`main.tex:232`). -/
@[expose] def penalizedObjReal (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) : ℝ :=
  penalizedSmoothTerm f A b y μ x + h y

/-- Definitional unfolding of `penalizedObjReal`. -/
theorem penalizedObjReal_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    penalizedObjReal f h A b x y μ = penalizedSmoothTerm f A b y μ x + h y := rfl

@[simp]
theorem penalizedObjReal_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    penalizedObjReal f h A b x y μ = penalizedSmoothTerm f A b y μ x + h y := rfl

/-- Extended-real penalty objective
`\mathcal{J}(x, y; \mu) = \mathcal{R}(x, y; \mu) + h(y) + \delta(x)` (`main.tex:232`). -/
@[expose] def penalizedObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (s : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) : EReal :=
  if l0Norm x ≤ s then (penalizedObjReal f h A b x y μ : EReal) else ⊤

/-- Definitional unfolding of `penalizedObj`. -/
theorem penalizedObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (s : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    penalizedObj f h A b s x y μ =
      if l0Norm x ≤ s then (penalizedObjReal f h A b x y μ : EReal) else ⊤ := rfl

@[simp]
theorem penalizedObj_of_sparse {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {s : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : l0Norm x ≤ s) (y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    penalizedObj f h A b s x y μ = (penalizedObjReal f h A b x y μ : EReal) := by
  simp [penalizedObj_def, hx]

/-- Reduced primal objective `F(x) = f(x) + h(A x - b)` (`main.tex:125`). -/
@[expose] def reducedObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + h (A x - b)

/-- Definitional unfolding of `reducedObj`. -/
theorem reducedObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    reducedObj f h A b x = f x + h (A x - b) := rfl

@[simp]
theorem reducedObj_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    reducedObj f h A b x = f x + h (A x - b) := rfl

/-- Primal sparsity-constrained extended-real objective `f(x) + h(y) + \delta(x)`. -/
@[expose] def primalObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  if l0Norm x ≤ s then (f x + h y : EReal) else ⊤

/-- Definitional unfolding of `primalObj`. -/
theorem primalObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    primalObj f h s x y =
      if l0Norm x ≤ s then (f x + h y : EReal) else ⊤ := rfl

@[simp]
theorem primalObj_of_sparse {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} {s : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : l0Norm x ≤ s) (y : EuclideanSpace ℝ (Fin m)) :
    primalObj f h s x y = (f x + h y : EReal) := by
  simp [primalObj_def, hx]

/-- Proximal operator `\mathbb{P}_\mu(c) = \arg\min_y \{h(y) + \frac{1}{2\mu}\|c - y\|_2^2\}`
for real `μ > 0`, delegated to `TauCeti.proximalMap` (`main.tex:129`). -/
@[expose] def moreauProx (h : EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  TauCeti.proximalMap (fun y ↦ (h y : EReal)) (Real.toNNReal μ) c

/-- Definitional unfolding of `moreauProx`. -/
theorem moreauProx_def (h : EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) :
    moreauProx h μ c = TauCeti.proximalMap (fun y ↦ (h y : EReal)) (Real.toNNReal μ) c := rfl

/-- Moreau-smoothed surrogate objective
`\mathcal{G}(x; \mu) = f(x) + e_\mu h(A x - b)` (`main.tex:366`). -/
@[expose] def smoothedObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : ℝ :=
  f x + TauCeti.moreauEnvelope (fun y ↦ (h y : EReal)) (Real.toNNReal μ) (A x - b)

/-- Definitional unfolding of `smoothedObj`. -/
theorem smoothedObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    smoothedObj f h A b x μ =
      f x + TauCeti.moreauEnvelope (fun y ↦ (h y : EReal)) (Real.toNNReal μ) (A x - b) := rfl

/-- Gradient of `smoothedObj` with respect to `x`:
`\nabla_x \mathcal{G}(x; \mu) =
  \nabla f(x) + \frac{1}{\mu} A^T (Ax - b - \mathbb{P}_\mu(Ax - b))` (`main.tex:372`). -/
@[expose] def smoothedGrad (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  gradF x + (1 / μ) • A.adjoint (A x - b - moreauProx h μ (A x - b))

/-- Definitional unfolding of `smoothedGrad`. -/
theorem smoothedGrad_def (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothedGrad gradF h A b μ x =
      gradF x + (1 / μ) • A.adjoint (A x - b - moreauProx h μ (A x - b)) := rfl

@[simp]
theorem smoothedGrad_apply (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothedGrad gradF h A b μ x =
      gradF x + (1 / μ) • A.adjoint (A x - b - moreauProx h μ (A x - b)) := rfl

/-- Composite Lipschitz constant `L_F = L_f + L_h * ‖A‖` (`main.tex:202, 390`). -/
@[expose] def compositeLipConst (L_f L_h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  L_f + L_h * ‖A‖

/-- Definitional unfolding of `compositeLipConst`. -/
theorem compositeLipConst_def (L_f L_h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    compositeLipConst L_f L_h A = L_f + L_h * ‖A‖ := rfl

/-- Diminishing-stepsize composite constant `L'_F = L_f + ((t_0 + 1) / t_0) * L_h * ‖A‖`
(`main.tex:830, 967, 1124`). -/
@[expose] def dimCompositeLipConst (L_f L_h t₀ : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  L_f + ((t₀ + 1) / t₀) * L_h * ‖A‖

/-- Definitional unfolding of `dimCompositeLipConst`. -/
theorem dimCompositeLipConst_def (L_f L_h t₀ : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    dimCompositeLipConst L_f L_h t₀ A = L_f + ((t₀ + 1) / t₀) * L_h * ‖A‖ := rfl

/-- Global optimality of `xBar` for the sparsity-constrained objective `F` (`main.tex:125`). -/
@[expose] def IsGlobalSparseMin (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (s : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  l0Norm xBar ≤ s ∧
    ∀ x : EuclideanSpace ℝ (Fin n), l0Norm x ≤ s →
      reducedObj f h A b xBar ≤ reducedObj f h A b x

/-- Characterization of `IsGlobalSparseMin`. -/
theorem isGlobalSparseMin_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {s : ℕ} {xBar : EuclideanSpace ℝ (Fin n)} :
    IsGlobalSparseMin f h A b s xBar ↔
      l0Norm xBar ≤ s ∧
        ∀ x : EuclideanSpace ℝ (Fin n), l0Norm x ≤ s →
          reducedObj f h A b xBar ≤ reducedObj f h A b x := Iff.rfl

end Objectives

section Assumptions

variable {m n : ℕ}

/-- Literal standing Assumptions 1–3 from `main.tex:201-223`: global bounded gradient norm
`‖∇f(x)‖ ≤ L_f` on `s`-sparse vectors alongside restricted `V_s`-strong convexity on `s`-sparse
pairs. -/
structure HasLiteralAssumptions (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (s : ℕ) (L_f L_h V_s M_s A_s : ℝ) : Prop where
  /-- `f` is Fréchet differentiable everywhere with gradient `gradF`. -/
  hasGrad : ∀ x, HasGradientAt f (gradF x) x
  /-- `h` is convex on `ℝᵐ`. -/
  hConvex : ConvexOn ℝ Set.univ h
  /-- Literal Assumption 1 on `f`: `‖∇f(x)‖ ≤ L_f` for all `s`-sparse `x`. -/
  gradF_bdd_sparse : ∀ x, l0Norm x ≤ s → ‖gradF x‖ ≤ L_f
  /-- Literal Assumption 1 on `h`: subgradients bounded by `L_h`. -/
  subdiffH_bdd : ∀ y v : EuclideanSpace ℝ (Fin m),
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ (h z : EReal)) y → ‖v‖ ≤ L_h
  /-- `V_s > 0` (from `0 ≺ V_s I_n` in Assumption 2). -/
  Vs_pos : 0 < V_s
  /-- `A_s > 0` (Assumption 3). -/
  As_pos : 0 < A_s
  /-- Restricted `V_s`-strong convexity and `M_s`-smoothness on `s`-sparse pairs (Assumption 2). -/
  bregman_bounds : ∀ x y, l0Norm x ≤ s → l0Norm y ≤ s →
    (V_s / 2) * ‖x - y‖ ^ 2 ≤ f y - f x - ⟪gradF x, y - x⟫ ∧
      f y - f x - ⟪gradF x, y - x⟫ ≤ (M_s / 2) * ‖x - y‖ ^ 2
  /-- Restricted operator bound `‖A(x - y)‖ ≤ A_s ‖x - y‖` on `s`-sparse pairs (Assumption 3). -/
  linOp_sparse_bdd : ∀ x y, l0Norm x ≤ s → l0Norm y ≤ s →
    ‖A (x - y)‖ ≤ A_s * ‖x - y‖

/-- **Statement Inconsistency**: Literal Assumption 1 (`‖∇f(x)‖ ≤ L_f` for all `s`-sparse `x`) and
Assumption 2 (restricted `V_s`-strong convexity with `V_s > 0`) in `main.tex:201-215` are mutually
inconsistent whenever `1 ≤ n` and `1 ≤ s`. -/
theorem literal_assumptions_inconsistent {m n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (L_f L_h V_s M_s A_s : ℝ)
    (hLit : HasLiteralAssumptions f gradF h A s L_f L_h V_s M_s A_s) : False := by
  let i0 : Fin n := ⟨0, hn⟩
  let t : ℝ := max 1 ((2 * |L_f| + 1) / V_s)
  let x : EuclideanSpace ℝ (Fin n) := (0 : EuclideanSpace ℝ (Fin n))
  let y : EuclideanSpace ℝ (Fin n) := t • EuclideanSpace.single i0 (1 : ℝ)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx_sparse : l0Norm x ≤ s := by simp [x]
  have hy_sparse : l0Norm y ≤ s := by
    have hne : (t • EuclideanSpace.single i0 (1 : ℝ) : EuclideanSpace ℝ (Fin n)) =
        EuclideanSpace.single i0 t := by ext j; simp [PiLp.single_apply]
    rw [show y = EuclideanSpace.single i0 t from hne,
      l0Norm_single_of_ne_zero i0 ht_pos.ne']
    exact hs
  have hxy_breg := (hLit.bregman_bounds x y hx_sparse hy_sparse).1
  have hyx_breg := (hLit.bregman_bounds y x hy_sparse hx_sparse).1
  have hsum : V_s * ‖x - y‖ ^ 2 ≤ ⟪gradF y - gradF x, y - x⟫ := by
    have h := add_le_add hxy_breg hyx_breg
    have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    have hlhs : (V_s / 2) * ‖x - y‖ ^ 2 + (V_s / 2) * ‖y - x‖ ^ 2 = V_s * ‖x - y‖ ^ 2 := by
      rw [hnorm]; ring
    have hrhs : (f y - f x - ⟪gradF x, y - x⟫) + (f x - f y - ⟪gradF y, x - y⟫) =
        ⟪gradF y - gradF x, y - x⟫ := by
      rw [← neg_sub y x, inner_neg_right, inner_sub_left]; ring
    linarith
  have hcs : ⟪gradF y - gradF x, y - x⟫ ≤ (‖gradF y‖ + ‖gradF x‖) * ‖x - y‖ := by
    refine le_trans (real_inner_le_norm _ _) ?_
    rw [norm_sub_rev y x]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
  have hgrad : ‖gradF y‖ + ‖gradF x‖ ≤ 2 * |L_f| := by
    have hgx := le_trans (hLit.gradF_bdd_sparse x hx_sparse) (le_abs_self L_f)
    have hgy := le_trans (hLit.gradF_bdd_sparse y hy_sparse) (le_abs_self L_f)
    linarith
  have hnorm_xy : ‖x - y‖ = t := by
    simp only [x, y, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    rw [PiLp.norm_single, norm_one, mul_one]
  have hineq : V_s * t ^ 2 ≤ (2 * |L_f|) * t := by
    have h1 := le_trans hsum hcs
    rw [hnorm_xy] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hgrad ht_pos.le)
  have ht_ge : (2 * |L_f| + 1) / V_s ≤ t := le_max_right _ _
  have hVs_t : 2 * |L_f| + 1 ≤ V_s * t := by
    simpa [mul_comm] using (div_le_iff₀ hLit.Vs_pos).1 ht_ge
  have hcontra : (2 * |L_f| + 1) * t ≤ (2 * |L_f|) * t :=
    le_trans (mul_le_mul_of_nonneg_right hVs_t ht_pos.le) (by nlinarith)
  nlinarith

/-- Repaired standing assumptions on `(f, h, A)` consistent across all lemmas and theorems of
`arXiv:2104.13782v5`: `h` is convex and globally `L_h`-Lipschitz on `ℝᵐ`, `f` is convex and
`C¹`-differentiable with restricted `V_s`-strong convexity and `M_s`-smoothness on `s`-sparse
pairs, and `‖A(x - y)‖ ≤ A_s ‖x - y‖` on `s`-sparse pairs (`A_s > 0`). Iterate-wise gradient
bounds `‖∇f(xᵗ)‖ ≤ L_f` are supplied where used rather than globally. -/
structure HasStandingObjAssumptions (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (s : ℕ) (L_h V_s M_s A_s : ℝ) : Prop where
  /-- `f` has Fréchet gradient `gradF` everywhere. -/
  hasGrad : ∀ x, HasGradientAt f (gradF x) x
  /-- `f` is convex on `ℝⁿ`. -/
  fConvex : ConvexOn ℝ Set.univ f
  /-- `h` is convex on `ℝᵐ`. -/
  hConvex : ConvexOn ℝ Set.univ h
  /-- `L_h ≥ 0`. -/
  Lh_nonneg : 0 ≤ L_h
  /-- `h` is globally `L_h`-Lipschitz on `ℝᵐ`. -/
  hLip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin m), |h y₁ - h y₂| ≤ L_h * ‖y₁ - y₂‖
  /-- `V_s > 0`. -/
  Vs_pos : 0 < V_s
  /-- `V_s ≤ M_s`. -/
  Vs_le_Ms : V_s ≤ M_s
  /-- `A_s > 0`. -/
  As_pos : 0 < A_s
  /-- Restricted `V_s`-strong convexity and `M_s`-smoothness of `f` on `s`-sparse pairs. -/
  bregman_bounds : ∀ x y : EuclideanSpace ℝ (Fin n),
    l0Norm x ≤ s → l0Norm y ≤ s →
      (V_s / 2) * ‖x - y‖ ^ 2 ≤ f y - f x - ⟪gradF x, y - x⟫ ∧
        f y - f x - ⟪gradF x, y - x⟫ ≤ (M_s / 2) * ‖x - y‖ ^ 2
  /-- Restricted operator bound `‖A(x - y)‖ ≤ A_s ‖x - y‖` on `s`-sparse pairs. -/
  linOp_sparse_bdd : ∀ x y : EuclideanSpace ℝ (Fin n),
    l0Norm x ≤ s → l0Norm y ≤ s →
      ‖A (x - y)‖ ≤ A_s * ‖x - y‖

/-- Convenience consequence `0 ≤ M_s`. -/
theorem HasStandingObjAssumptions.Ms_nonneg {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {s : ℕ} {L_h V_s M_s A_s : ℝ}
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s) : 0 ≤ M_s :=
  le_trans hA.Vs_pos.le hA.Vs_le_Ms

/-- Squared restricted operator bound `‖A(x - y)‖² ≤ A_s² ‖x - y‖²` on `s`-sparse pairs. -/
theorem HasStandingObjAssumptions.linOp_sparse_sq_bdd {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {s : ℕ} {L_h V_s M_s A_s : ℝ}
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : l0Norm x ≤ s)
    (hy : l0Norm y ≤ s) :
    ‖A (x - y)‖ ^ 2 ≤ A_s ^ 2 * ‖x - y‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hA.linOp_sparse_bdd x y hx hy) 2
  simpa [mul_pow] using h1

/-- Symmetric quadratic majorizer matrix `\tilde{M}` from Assumption 2 (`eq:inequality:H`,
`main.tex:210-214`): `V_s I_n ⪯ \tilde{M} ⪯ M_s I_n` and
`\mathcal{Q}(x, x') ≤ \frac{1}{2} ⟪x' - x, \tilde{M}(x' - x)⟫` on `s`-sparse pairs. -/
structure HasQuadMajorizer (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s : ℕ) (V_s M_s : ℝ) : Prop where
  /-- Symmetry (self-adjointness) of `\tilde{M}`. -/
  selfAdjoint : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫
  /-- Spectral sandwich `V_s ‖u‖² ≤ ⟪u, \tilde{M} u⟫ ≤ M_s ‖u‖²`. -/
  spectral_bounds : ∀ u : EuclideanSpace ℝ (Fin n),
    V_s * ‖u‖ ^ 2 ≤ ⟪u, Mtilde u⟫ ∧ ⟪u, Mtilde u⟫ ≤ M_s * ‖u‖ ^ 2
  /-- Restricted quadratic majorization `eq:inequality:H` on `s`-sparse pairs. -/
  bregman_upper : ∀ x y : EuclideanSpace ℝ (Fin n),
    l0Norm x ≤ s → l0Norm y ≤ s →
      f y - f x - ⟪gradF x, y - x⟫ ≤ (1 / 2) * ⟪y - x, Mtilde (y - x)⟫

/-- Stronger global assumptions where `f` is globally `V_s`-strongly convex and `M_s`-smooth and
`‖A z‖ ≤ A_s ‖z‖` everywhere. -/
structure HasGlobalObjAssumptions (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (L_h V_s M_s A_s : ℝ) : Prop where
  /-- `f` has Fréchet gradient `gradF` everywhere. -/
  hasGrad : ∀ x, HasGradientAt f (gradF x) x
  /-- `f` is globally `V_s`-strongly convex. -/
  fStrongConvex : StrongConvexOn Set.univ V_s f
  /-- `f` has globally `M_s`-Lipschitz gradient. -/
  fSmooth : TauCeti.HasLipschitzGrad M_s f gradF
  /-- `h` is convex on `ℝᵐ`. -/
  hConvex : ConvexOn ℝ Set.univ h
  /-- `L_h ≥ 0`. -/
  Lh_nonneg : 0 ≤ L_h
  /-- `h` is globally `L_h`-Lipschitz on `ℝᵐ`. -/
  hLip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin m), |h y₁ - h y₂| ≤ L_h * ‖y₁ - y₂‖
  /-- `V_s > 0`. -/
  Vs_pos : 0 < V_s
  /-- `V_s ≤ M_s`. -/
  Vs_le_Ms : V_s ≤ M_s
  /-- `A_s > 0`. -/
  As_pos : 0 < A_s
  /-- Global operator bound `‖A z‖ ≤ A_s ‖z‖`. -/
  linOp_bdd : ∀ z : EuclideanSpace ℝ (Fin n), ‖A z‖ ≤ A_s * ‖z‖

/-- Global assumptions induce `HasStandingObjAssumptions` for every sparsity `s`. -/
theorem HasGlobalObjAssumptions.toStanding {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {L_h V_s M_s A_s : ℝ} (hG : HasGlobalObjAssumptions f gradF h A L_h V_s M_s A_s) (s : ℕ) :
    HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s where
  hasGrad := hG.hasGrad
  fConvex := hG.fStrongConvex.convexOn fun _ ↦
    mul_nonneg (div_nonneg hG.Vs_pos.le zero_le_two) (sq_nonneg _)
  hConvex := hG.hConvex
  Lh_nonneg := hG.Lh_nonneg
  hLip := hG.hLip
  Vs_pos := hG.Vs_pos
  Vs_le_Ms := hG.Vs_le_Ms
  As_pos := hG.As_pos
  bregman_bounds x y _ _ :=
    ⟨by
      have h1 := hG.fStrongConvex.add_inner_add_half_le_of_hasFDerivAt
        (hG.hasGrad x).hasFDerivAt y
      rw [norm_sub_rev y x] at h1
      linarith,
     by
      have h2 := hG.fSmooth.apply_le_add_inner_add_div_norm_sq x y
      rw [norm_sub_rev y x] at h2
      linarith⟩
  linOp_sparse_bdd x y _ _ := hG.linOp_bdd (x - y)

/-- Under `HasStandingObjAssumptions`, `M_s • I_n` always provides a canonical quadratic majorizer
satisfying `HasQuadMajorizer`. -/
theorem HasStandingObjAssumptions.toQuadMajorizer_smul_id {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {s : ℕ} {L_h V_s M_s A_s : ℝ}
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s) :
    HasQuadMajorizer f gradF (M_s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      s V_s M_s where
  selfAdjoint u v := by simp [real_inner_smul_left, real_inner_smul_right]
  spectral_bounds u := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact ⟨mul_le_mul_of_nonneg_right hA.Vs_le_Ms (sq_nonneg _), le_rfl⟩
  bregman_upper x y hx hy := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hb := (hA.bregman_bounds x y hx hy).2
    rw [norm_sub_rev y x]
    linarith

namespace HasStandingObjAssumptions

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {s : ℕ} {L_h V_s M_s A_s : ℝ}

/-- Under `HasStandingObjAssumptions`, the real epigraph of `y ↦ (h y : EReal)` is convex. -/
theorem convex_epigraph_h (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | (h p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := hA.hConvex.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hc
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- Under `HasStandingObjAssumptions`, `y ↦ (h y : EReal)` is lower semicontinuous. -/
theorem lsc_h (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s) :
    LowerSemicontinuous (fun y ↦ (h y : EReal)) :=
  (EReal.continuous_coe_iff.2 (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_h) fun y₁ y₂ ↦ by
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_h hA.Lh_nonneg] using
      hA.hLip y₁ y₂).continuous).lowerSemicontinuous

/-- Under `HasStandingObjAssumptions`, every subgradient of `h` has norm at most `L_h`. -/
theorem norm_le_of_mem_subdiff_h (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {y v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ (h z : EReal)) y) : ‖v‖ ≤ L_h := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ _) h).1 hv (y + v)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hsub
  have hlip := hA.hLip (y + v) y; rw [add_sub_cancel_left] at hlip
  have hsq : ‖v‖ ^ 2 ≤ L_h * ‖v‖ := by linarith [(abs_le.1 hlip).2]
  by_cases hv0 : v = 0
  · rw [hv0, norm_zero]; exact hA.Lh_nonneg
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) (norm_pos_iff.2 hv0)

end HasStandingObjAssumptions

/-- Standing-hypothesis **non-vacuity witness** on a nontrivial Euclidean space (`n = 2, m = 2,
s = 1`) with quadratic `f(x) = ½‖x‖²`, nonsmooth `h(y) = ‖y‖₁`, `A = id`, `V_s = M_s = A_s = 1`,
and `L_h = √2 > 0`. -/
theorem standingAssumptions_nonempty :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      HasGlobalObjAssumptions f gradF h A (Real.sqrt 2) 1 1 1 ∧
        HasStandingObjAssumptions f gradF h A 1 (Real.sqrt 2) 1 1 1 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := l1Norm
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  have hf_lip : TauCeti.HasLipschitzGrad 1 f gradF := TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, ?_⟩
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - (1 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; simp [f]; ring
    rw [hfun]
    intro _ _ _ _ _ _ _ _ _
    simp
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [h, l1Norm_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    calc ∑ i : Fin 2, |a * x i + b * y i|
      _ ≤ ∑ i : Fin 2, (|a * x i| + |b * y i|) :=
          Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
      _ = a * ∑ i : Fin 2, |x i| + b * ∑ i : Fin 2, |y i| := by
          simp only [Finset.sum_add_distrib, abs_mul, abs_of_nonneg ha,
            abs_of_nonneg hb, ← Finset.mul_sum]
  have hh_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 2), |h y₁ - h y₂| ≤ Real.sqrt 2 * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have htri : |h y₁ - h y₂| ≤ h (y₁ - y₂) := by
      rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · have := l1Norm_add_le (y₁ - y₂) y₂
        simpa [sub_add_cancel] using sub_le_iff_le_add.mpr this
      · have hadd := l1Norm_add_le (y₂ - y₁) y₁
        have hsym : l1Norm (y₂ - y₁) = l1Norm (y₁ - y₂) := by
          rw [show y₂ - y₁ = -(y₁ - y₂) from (neg_sub y₁ y₂).symm]
          exact l1Norm_neg _
        rw [sub_add_cancel, hsym] at hadd
        linarith
    have hbd := l1Norm_le_sqrt_card_mul_norm (y₁ - y₂)
    simpa [Fintype.card_fin] using le_trans htri hbd
  have hGlob : HasGlobalObjAssumptions f gradF h A (Real.sqrt 2) 1 1 1 :=
    { hasGrad := fun x ↦ hasGradientAt_iff_hasFDerivAt.2 (hf_lip.hasFDerivAt x)
      fStrongConvex := hf_sc
      fSmooth := hf_lip
      hConvex := hh_conv
      Lh_nonneg := Real.sqrt_nonneg 2
      hLip := hh_lip
      Vs_pos := zero_lt_one
      Vs_le_Ms := le_rfl
      As_pos := zero_lt_one
      linOp_bdd := fun z ↦ by simp [A] }
  exact ⟨f, gradF, h, A, hGlob, hGlob.toStanding 1⟩

/-- Joint **non-vacuity witness** inhabiting `HasStandingObjAssumptions` and `HasQuadMajorizer`
on `(n = 2, m = 2, s = 1)` with nonsmooth `h(y) = ‖y‖₁`. -/
theorem quadMajorizer_nonempty :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Mtilde : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      HasStandingObjAssumptions f gradF h A 1 (Real.sqrt 2) 1 1 1 ∧
        HasQuadMajorizer f gradF Mtilde 1 1 1 := by
  obtain ⟨f, gradF, h, A, _, hS⟩ := standingAssumptions_nonempty
  exact ⟨f, gradF, h, A, (1 : ℝ) • ContinuousLinearMap.id ℝ _, hS, hS.toQuadMajorizer_smul_id⟩

end Assumptions

section MajorizersAndAlgorithms

variable {m n : ℕ}

/-- Scalar IHT quadratic-majorizer curvature `H(μ) = A_s² / μ + M_s + θ` (`main.tex:270, 926`). -/
@[expose] def ihtStepSize (A_s M_s θ μ : ℝ) : ℝ :=
  A_s ^ 2 / μ + M_s + θ

/-- Definitional unfolding of `ihtStepSize`. -/
theorem ihtStepSize_def (A_s M_s θ μ : ℝ) :
    ihtStepSize A_s M_s θ μ = A_s ^ 2 / μ + M_s + θ := rfl

@[simp]
theorem ihtStepSize_apply (A_s M_s θ μ : ℝ) :
    ihtStepSize A_s M_s θ μ = A_s ^ 2 / μ + M_s + θ := rfl

/-- IHT quadratic majorizer `\dot{\mathcal{M}}(z, x, y; \mu)` (`eq:subprob:x:1`,
`main.tex:266-267`). -/
@[expose] def ihtMajorizer (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (A_s M_s θ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  penalizedSmoothTerm f A b y μ x +
    (ihtStepSize A_s M_s θ μ / 2) * ‖z - x‖ ^ 2 +
    ⟪z - x, penalizedSmoothGrad gradF A b y μ x⟫

/-- Definitional unfolding of `ihtMajorizer`. -/
theorem ihtMajorizer_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (A_s M_s θ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    ihtMajorizer f gradF A b A_s M_s θ μ x y z =
      penalizedSmoothTerm f A b y μ x +
        (ihtStepSize A_s M_s θ μ / 2) * ‖z - x‖ ^ 2 +
        ⟪z - x, penalizedSmoothGrad gradF A b y μ x⟫ := rfl

/-- BCD quadratic-majorizer Hessian operator
`\mathbf{H}(\mu) = (\mathbf{A}^\top \mathbf{A} + \theta_1 \mathbf{I}_n) / \mu +
  \tilde{\mathbf{M}} + \theta_2 \mathbf{I}_n` (`main.tex:280, 1070`). -/
@[expose] def bcdHessian (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ μ : ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (1 / μ) • (A.adjoint.comp A + θ₁ • ContinuousLinearMap.id ℝ _) +
    Mtilde + θ₂ • ContinuousLinearMap.id ℝ _

/-- Definitional unfolding of `bcdHessian`. -/
theorem bcdHessian_def (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ μ : ℝ) :
    bcdHessian A Mtilde θ₁ θ₂ μ =
      (1 / μ) • (A.adjoint.comp A + θ₁ • ContinuousLinearMap.id ℝ _) +
        Mtilde + θ₂ • ContinuousLinearMap.id ℝ _ := rfl

/-- Quadratic form of `bcdHessian`:
`⟪u, H(μ) u⟫ = (1 / μ) * (‖A u‖² + θ₁ ‖u‖²) + ⟪u, \tilde{M} u⟫ + θ₂ ‖u‖²`. -/
theorem inner_bcdHessian_self (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ μ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, bcdHessian A Mtilde θ₁ θ₂ μ u⟫ =
      (1 / μ) * (‖A u‖ ^ 2 + θ₁ * ‖u‖ ^ 2) + ⟪u, Mtilde u⟫ + θ₂ * ‖u‖ ^ 2 := by
  simp only [bcdHessian_def, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Symmetry of `bcdHessian` whenever `Mtilde` is self-adjoint. -/
theorem bcdHessian_selfAdjoint (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫) (θ₁ θ₂ μ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪bcdHessian A Mtilde θ₁ θ₂ μ u, v⟫ = ⟪u, bcdHessian A Mtilde θ₁ θ₂ μ v⟫ := by
  simp only [bcdHessian_def, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, hM u v]

/-- BCD quadratic majorizer `\ddot{\mathcal{M}}(z, x, y; \mu)` (`eq:subprob:x:2`,
`main.tex:276-277`). -/
@[expose] def bcdMajorizer (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  penalizedSmoothTerm f A b y μ x +
    (1 / 2) * ⟪z - x, bcdHessian A Mtilde θ₁ θ₂ μ (z - x)⟫ +
    ⟪z - x, penalizedSmoothGrad gradF A b y μ x⟫

/-- Definitional unfolding of `bcdMajorizer`. -/
theorem bcdMajorizer_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ x y z =
      penalizedSmoothTerm f A b y μ x +
        (1 / 2) * ⟪z - x, bcdHessian A Mtilde θ₁ θ₂ μ (z - x)⟫ +
        ⟪z - x, penalizedSmoothGrad gradF A b y μ x⟫ := rfl

/-- Exact quadratic expansion of `penalizedSmoothTerm` minus `f`:
`\frac{1}{2\mu}\|Az - b - y\|^2 - \frac{1}{2\mu}\|Ax - b - y\|^2 -
  \frac{1}{\mu}\langle A^\top(Ax - b - y), z - x\rangle = \frac{1}{2\mu}\|A(z - x)\|^2`. -/
private lemma quad_penalty_expansion
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    (1 / (2 * μ)) * ‖A z - b - y‖ ^ 2 - (1 / (2 * μ)) * ‖A x - b - y‖ ^ 2 -
        ⟪z - x, (1 / μ) • A.adjoint (A x - b - y)⟫ =
      (1 / (2 * μ)) * ‖A (z - x)‖ ^ 2 := by
  have hsplit : A z - b - y = (A x - b - y) + A (z - x) := by
    rw [map_sub]; abel
  rw [hsplit, norm_add_sq_real, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm (A (z - x)) (A x - b - y)]
  ring

/-- **IHT Majorization Inequality** (`eq:major:1`, `main.tex:310`):
`\mathcal{R}(z, y; \mu) + \frac{\theta}{2}\|z - x\|^2 ≤ \dot{\mathcal{M}}(z, x, y; \mu)`
(and in particular `\mathcal{R}(z, y; \mu) ≤ \dot{\mathcal{M}}(z, x, y; \mu)` for `0 ≤ θ`). -/
theorem penalizedSmoothTerm_le_ihtMajorizer
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {s : ℕ} {L_h V_s M_s A_s : ℝ}
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b y : EuclideanSpace ℝ (Fin m)) {θ μ : ℝ} (hμ : 0 < μ)
    {x z : EuclideanSpace ℝ (Fin n)}
    (hx : l0Norm x ≤ s) (hz : l0Norm z ≤ s) :
    penalizedSmoothTerm f A b y μ z + (θ / 2) * ‖z - x‖ ^ 2 ≤
      ihtMajorizer f gradF A b A_s M_s θ μ x y z := by
  have hf := (hA.bregman_bounds x z hx hz).2
  have hAq := hA.linOp_sparse_sq_bdd hz hx
  have hquad := quad_penalty_expansion A b y μ x z
  rw [ihtMajorizer_def, ihtStepSize_def, penalizedSmoothTerm_apply, penalizedSmoothTerm_apply,
    penalizedSmoothGrad_apply, inner_add_right, real_inner_comm (gradF x) (z - x)]
  rw [norm_sub_rev x z] at hf
  have hAs : (1 / (2 * μ)) * ‖A (z - x)‖ ^ 2 ≤ (A_s ^ 2 / μ / 2) * ‖z - x‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hAq (by positivity : 0 ≤ 1 / (2 * μ))
    linarith [show (1 / (2 * μ)) * (A_s ^ 2 * ‖z - x‖ ^ 2) =
      (A_s ^ 2 / μ / 2) * ‖z - x‖ ^ 2 by ring]
  linarith

/-- **BCD Majorization Inequality** (`eq:major:2`, `main.tex:322`):
`\mathcal{R}(z, y; \mu) + \frac{\theta_1/\mu + \theta_2}{2}\|z - x\|^2 ≤
  \ddot{\mathcal{M}}(z, x, y; \mu)`. -/
theorem penalizedSmoothTerm_le_bcdMajorizer
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {s : ℕ} {V_s M_s : ℝ}
    (hM : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b y : EuclideanSpace ℝ (Fin m)) (θ₁ θ₂ μ : ℝ)
    {x z : EuclideanSpace ℝ (Fin n)}
    (hx : l0Norm x ≤ s) (hz : l0Norm z ≤ s) :
    penalizedSmoothTerm f A b y μ z + ((θ₁ / μ + θ₂) / 2) * ‖z - x‖ ^ 2 ≤
      bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ x y z := by
  have hf := hM.bregman_upper x z hx hz
  have hquad := quad_penalty_expansion A b y μ x z
  rw [bcdMajorizer_def, inner_bcdHessian_self, penalizedSmoothTerm_apply,
    penalizedSmoothTerm_apply, penalizedSmoothGrad_apply, inner_add_right,
    real_inner_comm (gradF x) (z - x)]
  linarith [show (1 / 2) * ((1 / μ) * (‖A (z - x)‖ ^ 2 + θ₁ * ‖z - x‖ ^ 2) +
        ⟪z - x, Mtilde (z - x)⟫ + θ₂ * ‖z - x‖ ^ 2) =
      (1 / (2 * μ)) * ‖A (z - x)‖ ^ 2 + (1 / 2) * ⟪z - x, Mtilde (z - x)⟫ +
        ((θ₁ / μ + θ₂) / 2) * ‖z - x‖ ^ 2 by ring]

/-- Single iteration `(S1)` Option I (`SPGM-IHT`) and `(S2)` of Algorithm 1
(`eq:subprob:x:1`, `eq:subprob:y`, `main.tex:264-297`). -/
@[expose] def IsSPGMIHTStep (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (s : ℕ) (A_s M_s θ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) (yNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  let H := ihtStepSize A_s M_s θ μ
  let r := penalizedSmoothGrad gradF A b y μ x
  l0Norm xNext ≤ s ∧
    (∀ z : EuclideanSpace ℝ (Fin n), l0Norm z ≤ s →
      (H / 2) * ‖xNext - x‖ ^ 2 + ⟪xNext - x, r⟫ ≤ (H / 2) * ‖z - x‖ ^ 2 + ⟪z - x, r⟫) ∧
    yNext = moreauProx h μ (A xNext - b)

/-- Characterization of `IsSPGMIHTStep`. -/
theorem isSPGMIHTStep_iff {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {s : ℕ} {A_s M_s θ μ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {xNext : EuclideanSpace ℝ (Fin n)} {yNext : EuclideanSpace ℝ (Fin m)} :
    IsSPGMIHTStep gradF h A b s A_s M_s θ μ x y xNext yNext ↔
      l0Norm xNext ≤ s ∧
        (∀ z : EuclideanSpace ℝ (Fin n), l0Norm z ≤ s →
          (ihtStepSize A_s M_s θ μ / 2) * ‖xNext - x‖ ^ 2 +
              ⟪xNext - x, penalizedSmoothGrad gradF A b y μ x⟫ ≤
            (ihtStepSize A_s M_s θ μ / 2) * ‖z - x‖ ^ 2 +
              ⟪z - x, penalizedSmoothGrad gradF A b y μ x⟫) ∧
        yNext = moreauProx h μ (A xNext - b) := Iff.rfl

/-- Characterization of `IsSPGMIHTStep` via the equivalent sparse Euclidean projection objective
(`eq:opt:xt1`, `main.tex:314-316`) whenever `0 < H`. -/
theorem isSPGMIHTStep_iff_sq {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {s : ℕ} {A_s M_s θ μ : ℝ}
    (hH : 0 < ihtStepSize A_s M_s θ μ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {xNext : EuclideanSpace ℝ (Fin n)} {yNext : EuclideanSpace ℝ (Fin m)} :
    IsSPGMIHTStep gradF h A b s A_s M_s θ μ x y xNext yNext ↔
      l0Norm xNext ≤ s ∧
        (∀ z : EuclideanSpace ℝ (Fin n), l0Norm z ≤ s →
          (1 / 2 : ℝ) * ‖xNext - (x - (ihtStepSize A_s M_s θ μ)⁻¹ •
              penalizedSmoothGrad gradF A b y μ x)‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖z - (x - (ihtStepSize A_s M_s θ μ)⁻¹ •
              penalizedSmoothGrad gradF A b y μ x)‖ ^ 2) ∧
        yNext = moreauProx h μ (A xNext - b) := by
  set H := ihtStepSize A_s M_s θ μ
  set r := penalizedSmoothGrad gradF A b y μ x
  set xPlus := x - H⁻¹ • r
  have hid (w : EuclideanSpace ℝ (Fin n)) :
      H * ((1 / 2 : ℝ) * ‖w - xPlus‖ ^ 2) =
        ((H / 2) * ‖w - x‖ ^ 2 + ⟪w - x, r⟫) + (H / 2) * ‖H⁻¹ • r‖ ^ 2 := by
    rw [show w - xPlus = (w - x) + H⁻¹ • r by dsimp only [xPlus]; abel, norm_add_sq_real,
      real_inner_smul_right]
    have hinv : H * (1 / 2 * (2 * (H⁻¹ * ⟪w - x, r⟫))) = ⟪w - x, r⟫ := by
      field_simp [hH.ne']
    linarith [show H * (1 / 2 * (‖w - x‖ ^ 2 + 2 * (H⁻¹ * ⟪w - x, r⟫) + ‖H⁻¹ • r‖ ^ 2)) =
      (H / 2) * ‖w - x‖ ^ 2 + H * (1 / 2 * (2 * (H⁻¹ * ⟪w - x, r⟫))) +
        (H / 2) * ‖H⁻¹ • r‖ ^ 2 by ring]
  rw [isSPGMIHTStep_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun z _ ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · exact le_of_mul_le_mul_left (by rw [hid xNext, hid z]; linarith) hH
  · have hm := mul_le_mul_of_nonneg_left hle hH.le
    rw [hid xNext, hid z] at hm
    linarith

/-- Shared 1-indexed proximal `y`-update trajectory predicate matching Algorithm 1 (`main.tex:257`,
`818`): positive nonincreasing `μ 0 ≥ μ 1 ≥ μ 2 ≥ ... > 0` and
`y t = \mathbb{P}_{\mu^{t-1}}(A x^t - b)` for all `t ≥ 1`. -/
structure IsProxYSeq (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Positivity of `μ t` for all `t ≥ 0`. -/
  mu_pos : ∀ t, 0 < μ t
  /-- Nonincreasing stepsize `μ (t + 1) ≤ μ t` for all `t ≥ 0`. -/
  mu_antitone : ∀ t, μ (t + 1) ≤ μ t
  /-- Proximal `y`-update `y t = \mathbb{P}_{\mu^{t-1}}(A x^t - b)` for all `t ≥ 1`. -/
  y_eq : ∀ t, 1 ≤ t → y t = moreauProx h (μ (t - 1)) (A (x t) - b)

/-- Monotonicity `μ t₂ ≤ μ t₁` whenever `t₁ ≤ t₂` along any `IsProxYSeq`. -/
theorem IsProxYSeq.mu_anti {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {μ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (hy : IsProxYSeq h A b μ x y) : Antitone μ :=
  antitone_nat_of_succ_le hy.mu_antitone

/-- Monotonicity `μ t ≤ μ (t - 1)` for all `t : ℕ`. -/
theorem IsProxYSeq.mu_le_prev {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {μ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (hy : IsProxYSeq h A b μ x y) (t : ℕ) : μ t ≤ μ (t - 1) :=
  hy.mu_anti (Nat.sub_le t 1)

/-- Full 1-indexed SPGM-IHT trajectory `(x^t, y^t)_{t ≥ 1}` with positive nonincreasing `μ^t`
(`μ 0` denotes `\mu^0`), initial `s`-sparse `x^1`, proximal `y^1 = \mathbb{P}_{\mu^0}(Ax^1 - b)`,
and SPGM-IHT steps for every `t ≥ 1`. -/
structure IsSPGMIHTTraj (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (s : ℕ) (A_s M_s θ : ℝ) (μ : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Positivity of `μ t` for all `t ≥ 0`. -/
  mu_pos : ∀ t, 0 < μ t
  /-- Nonincreasing stepsize `μ (t + 1) ≤ μ t` for all `t ≥ 0`. -/
  mu_antitone : ∀ t, μ (t + 1) ≤ μ t
  /-- Initial sparsity `‖x^1‖₀ ≤ s`. -/
  x1_sparse : l0Norm (x 1) ≤ s
  /-- Initial proximal `y`-update `y^1 = \mathbb{P}_{\mu^0}(A x^1 - b)`. -/
  y1_init : y 1 = moreauProx h (μ 0) (A (x 1) - b)
  /-- Step relation `(S1)-(S2)` for every `t ≥ 1`. -/
  step : ∀ t, 1 ≤ t →
    IsSPGMIHTStep gradF h A b s A_s M_s θ (μ t) (x t) (y t) (x (t + 1)) (y (t + 1))

/-- Every iterate `x^t` (`t ≥ 1`) of an SPGM-IHT trajectory is `s`-sparse. -/
theorem IsSPGMIHTTraj.x_sparse
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {s : ℕ} {A_s M_s θ : ℝ} {μ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) :
    ∀ t, 1 ≤ t → l0Norm (x t) ≤ s
  | 0, ht => absurd ht (by omega)
  | 1, _ => htraj.x1_sparse
  | t + 2, _ => (htraj.step (t + 1) (by omega)).1

/-- Every SPGM-IHT trajectory satisfies the shared proximal `y`-update predicate `IsProxYSeq`. -/
theorem IsSPGMIHTTraj.toIsProxYSeq
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {s : ℕ} {A_s M_s θ : ℝ} {μ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) :
    IsProxYSeq h A b μ x y where
  mu_pos := htraj.mu_pos
  mu_antitone := htraj.mu_antitone
  y_eq t ht := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    cases k with
    | zero => simpa using htraj.y1_init
    | succ j => simpa using (htraj.step (j + 1) (by omega)).2.2

/-- Working set `B ⊆ Fin n` of size `k` (`\Omega_n^k`, `main.tex:190`). -/
abbrev Block (n k : ℕ) : Type := {B : Finset (Fin n) // B.card = k}

/-- Orthogonal coordinate projection `\mathbf{U}_B \mathbf{U}_B^\top` onto coordinates in `B`
(`main.tex:326-338`). -/
@[expose] def blockProj (B : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ B then x i else 0)
      map_add' := fun x y ↦ by ext i; by_cases hi : i ∈ B <;> simp [hi]
      map_smul' := fun c x ↦ by ext i; by_cases hi : i ∈ B <;> simp [hi] }

/-- Coordinate formula for `blockProj`. -/
@[simp]
theorem blockProj_apply (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    blockProj B x i = if i ∈ B then x i else 0 := rfl

/-- `blockProj B` is idempotent. -/
@[simp]
theorem blockProj_idem (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    blockProj B (blockProj B x) = blockProj B x := by
  ext i; by_cases hi : i ∈ B <;> simp [hi]

/-- `blockProj B` is self-adjoint. -/
theorem blockProj_selfAdjoint (B : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪blockProj B u, v⟫ = ⟪u, blockProj B v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockProj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ B <;> simp [hi]

/-- Inner product of `blockProj B u` and `blockProj B v` restricts to `B`. -/
theorem inner_blockProj (B : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪blockProj B u, blockProj B v⟫ = ∑ i ∈ B, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockProj_apply]
  have hterm : ∀ i : Fin n,
      (if i ∈ B then v i else 0) * (if i ∈ B then u i else 0) =
        if i ∈ B then u i * v i else 0 := fun i ↦ by
    by_cases hi : i ∈ B <;> simp [hi, mul_comm]
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (· ∈ B) = B := by ext i; simp
  rw [hfilt]

/-- Squared norm of `blockProj B x` is `∑ i ∈ B, (x i)^2`. -/
theorem norm_sq_blockProj (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖blockProj B x‖ ^ 2 = ∑ i ∈ B, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_blockProj]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Block-projected Hessian `\mathbf{H}_*^t = U_B U_B^\top H^t U_B U_B^\top`
(`main.tex:1078, 2128`). -/
@[expose] def bcdBlockHessian (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ μ : ℝ) (B : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (blockProj B).comp ((bcdHessian A Mtilde θ₁ θ₂ μ).comp (blockProj B))

/-- Definitional unfolding of `bcdBlockHessian`. -/
theorem bcdBlockHessian_def (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ μ : ℝ) (B : Finset (Fin n)) :
    bcdBlockHessian A Mtilde θ₁ θ₂ μ B =
      (blockProj B).comp ((bcdHessian A Mtilde θ₁ θ₂ μ).comp (blockProj B)) := rfl

/-- Quadratic form of `bcdBlockHessian`:
`⟪u, H_* u⟫ = ⟪blockProj B u, H (blockProj B u)⟫`. -/
theorem inner_bcdBlockHessian (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ μ : ℝ) (B : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, bcdBlockHessian A Mtilde θ₁ θ₂ μ B v⟫ =
      ⟪blockProj B u, bcdHessian A Mtilde θ₁ θ₂ μ (blockProj B v)⟫ := by
  rw [bcdBlockHessian_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← blockProj_selfAdjoint]

/-- Symmetry of `bcdBlockHessian` whenever `Mtilde` is self-adjoint. -/
theorem bcdBlockHessian_selfAdjoint
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫) (θ₁ θ₂ μ : ℝ) (B : Finset (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪bcdBlockHessian A Mtilde θ₁ θ₂ μ B u, v⟫ =
      ⟪u, bcdBlockHessian A Mtilde θ₁ θ₂ μ B v⟫ := by
  rw [real_inner_comm, inner_bcdBlockHessian, real_inner_comm, bcdHessian_selfAdjoint A hM,
    ← inner_bcdBlockHessian]

/-- Single iteration `(S1)` Option II (`SPGM-BCD`) and `(S2)` of Algorithm 1 for working set `B`
(`eq:subprob:x:2`, `eq:BCD:2`, `eq:subprob:y`, `main.tex:274-297`). -/
@[expose] def IsSPGMBCDStep (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s : ℕ) (θ₁ θ₂ μ : ℝ)
    (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) (yNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  let H := bcdHessian A Mtilde θ₁ θ₂ μ
  let r := penalizedSmoothGrad gradF A b y μ x
  (∀ i, i ∉ B → xNext i = x i) ∧
    l0Norm xNext ≤ s ∧
    (∀ z : EuclideanSpace ℝ (Fin n),
      (∀ i, i ∉ B → z i = x i) → l0Norm z ≤ s →
        (1 / 2) * ⟪xNext - x, H (xNext - x)⟫ + ⟪xNext - x, r⟫ ≤
          (1 / 2) * ⟪z - x, H (z - x)⟫ + ⟪z - x, r⟫) ∧
    yNext = moreauProx h μ (A xNext - b)

/-- Characterization of `IsSPGMBCDStep`. -/
theorem isSPGMBCDStep_iff {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)}
    {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {s : ℕ} {θ₁ θ₂ μ : ℝ} {B : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {xNext : EuclideanSpace ℝ (Fin n)} {yNext : EuclideanSpace ℝ (Fin m)} :
    IsSPGMBCDStep gradF h A b Mtilde s θ₁ θ₂ μ B x y xNext yNext ↔
      (∀ i, i ∉ B → xNext i = x i) ∧
        l0Norm xNext ≤ s ∧
        (∀ z : EuclideanSpace ℝ (Fin n),
          (∀ i, i ∉ B → z i = x i) → l0Norm z ≤ s →
            (1 / 2) * ⟪xNext - x, bcdHessian A Mtilde θ₁ θ₂ μ (xNext - x)⟫ +
                ⟪xNext - x, penalizedSmoothGrad gradF A b y μ x⟫ ≤
              (1 / 2) * ⟪z - x, bcdHessian A Mtilde θ₁ θ₂ μ (z - x)⟫ +
                ⟪z - x, penalizedSmoothGrad gradF A b y μ x⟫) ∧
        yNext = moreauProx h μ (A xNext - b) := Iff.rfl

/-- Equivalence of `IsSPGMBCDStep` with minimizing `bcdMajorizer` (`eq:subprob:x:2`). -/
theorem isSPGMBCDStep_iff_bcdMajorizer
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)}
    {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {s : ℕ} {θ₁ θ₂ μ : ℝ} {B : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {xNext : EuclideanSpace ℝ (Fin n)} {yNext : EuclideanSpace ℝ (Fin m)} :
    IsSPGMBCDStep gradF h A b Mtilde s θ₁ θ₂ μ B x y xNext yNext ↔
      (∀ i, i ∉ B → xNext i = x i) ∧
        l0Norm xNext ≤ s ∧
        (∀ z : EuclideanSpace ℝ (Fin n),
          (∀ i, i ∉ B → z i = x i) → l0Norm z ≤ s →
            bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ x y xNext ≤
              bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ x y z) ∧
        yNext = moreauProx h μ (A xNext - b) := by
  rw [isSPGMBCDStep_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₃_congr fun z _ _ ↦ ?_
  simp only [bcdMajorizer_def]
  constructor <;> intro hle <;> linarith

end MajorizersAndAlgorithms

section AppendixUsefulLemmas

variable {n : ℕ}

/-- **Appendix Lemma (Pythagoras Relation)** (`lemma:relation`, `main.tex:1216-1222`):
for any symmetric linear operator `H` and vectors `a, b, c`,
`\frac{1}{2} ⟪a - b, H(a - b)⟫ - \frac{1}{2} ⟪c - b, H(c - b)⟫ =
  \frac{1}{2} ⟪a - c, H(a - c)⟫ - ⟪a - c, H(b - c)⟫`. -/
theorem pythagoras_quadForm
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hH : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫)
    (a b c : EuclideanSpace ℝ (Fin n)) :
    (1 / 2) * ⟪a - b, H (a - b)⟫ - (1 / 2) * ⟪c - b, H (c - b)⟫ =
      (1 / 2) * ⟪a - c, H (a - c)⟫ - ⟪a - c, H (b - c)⟫ := by
  have hsplit : a - b = (a - c) - (b - c) := by abel
  have hcb : c - b = -(b - c) := by abel
  have hsym : ⟪b - c, H (a - c)⟫ = ⟪a - c, H (b - c)⟫ := by
    rw [← hH (b - c) (a - c), real_inner_comm]
  rw [hsplit, hcb, map_sub, map_neg, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_neg_left, inner_neg_right, neg_neg, hsym]
  ring

/-- **Exact Geometric Sequence Unrolling** (valid for arbitrary real `Λ`, without dropping
`1 - γ^T`): if `0 < γ < 1` and `Φ (t + 1) ≤ γ * Φ t + Λ t` for `1 ≤ t ≤ T`, then
`Φ (T + 1) ≤ γ ^ T * Φ 1 + ((1 - γ ^ T) / (1 - γ)) * M` whenever `Λ t ≤ M` for `1 ≤ t ≤ T`. -/
theorem seq_geom_bound_exact {γ M : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {Φ Λ : ℕ → ℝ} {T : ℕ}
    (hrec : ∀ t, 1 ≤ t → t ≤ T → Φ (t + 1) ≤ γ * Φ t + Λ t)
    (hM : ∀ t, 1 ≤ t → t ≤ T → Λ t ≤ M) :
    Φ (T + 1) ≤ γ ^ T * Φ 1 + ((1 - γ ^ T) / (1 - γ)) * M := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun t ht1 htk ↦ hrec t ht1 (by omega)) (fun t ht1 htk ↦ hM t ht1 (by omega))
    have hstep := hrec (k + 1) (by omega) le_rfl
    have hMk := hM (k + 1) (by omega) le_rfl
    have hmul := mul_le_mul_of_nonneg_left hprev hγ0
    have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
    have halg : γ * (γ ^ k * Φ 1 + (1 - γ ^ k) / (1 - γ) * M) + M =
        γ ^ (k + 1) * Φ 1 + (1 - γ ^ (k + 1)) / (1 - γ) * M := by
      field_simp [h1γ.ne']
      ring
    linarith

/-- **Appendix Lemma** (`lemma:two:non:negative:sequences`, `main.tex:1226-1255`):
for `γ ∈ (0, 1)` and nonnegative sequences `Φ, Λ`, if `Φ (t + 1) ≤ γ * Φ t + Λ t` for all
`1 ≤ t ≤ T` (`T ≥ 1`), then `Φ (T + 1) ≤ γ ^ T * Φ 1 + (max_{i=1}^T Λ i) / (1 - γ)`. -/
theorem nonneg_seq_geom_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {Φ Λ : ℕ → ℝ} (hΛ_nonneg : ∀ t, 1 ≤ t → 0 ≤ Λ t)
    {T : ℕ} (hT : 1 ≤ T)
    (hrec : ∀ t, 1 ≤ t → t ≤ T → Φ (t + 1) ≤ γ * Φ t + Λ t) :
    let hne : (Finset.Icc 1 T).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
    Φ (T + 1) ≤ γ ^ T * Φ 1 + (Finset.Icc 1 T).sup' hne Λ / (1 - γ) := by
  intro hne
  set M := (Finset.Icc 1 T).sup' hne Λ
  have hM_ge : ∀ t, 1 ≤ t → t ≤ T → Λ t ≤ M := fun t ht1 htT ↦
    Finset.le_sup' Λ (Finset.mem_Icc.2 ⟨ht1, htT⟩)
  have hM_nonneg : 0 ≤ M := (hΛ_nonneg 1 le_rfl).trans (hM_ge 1 le_rfl hT)
  have hexact := seq_geom_bound_exact hγ0.le hγ1 hrec hM_ge
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hγT : 0 ≤ γ ^ T := pow_nonneg hγ0.le T
  have hfrac : (1 - γ ^ T) / (1 - γ) * M ≤ M / (1 - γ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) h1γ.le
  linarith

end AppendixUsefulLemmas

end Papers.arxiv_2104_13782
