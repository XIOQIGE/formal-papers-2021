module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Youngdae Kim, Michel
   Schanen, François Pacaud, Mihai Anitescu, "A Globally Convergent Distributed Jacobi Scheme
   for Block-Structured Nonconvex Constrained Optimization Problems", arXiv:2112.09027,
   https://arxiv.org/abs/2112.09027. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Problem Definitions, Operators, and Lyapunov Sequence for Distributed Proximal Jacobi

Core definitions and foundational API for linearly-coupled block-structured nonconvex constrained
optimization problems and the distributed proximal Jacobi augmented Lagrangian algorithm:

1. **Carriers and problem data**: `BlockVec`, `DualVec`, and `BlockProblem`.
2. **Linear coupling operators**: `BlockProblem.couplingMap`, `BlockProblem.couplingMapExcept`,
   `blockUpdate`, `BlockProblem.blockDiagMap`, and `adjointMulVec`, together with splitting and
   adjoint/norm estimates.
3. **Feasibility and standing assumptions**: `BlockProblem.IsFeasible`,
   `BlockProblem.HasStandingAssumptions`, and row linear independence equivalence
   `BlockProblem.surjective_couplingMap_iff_linearIndependent_rows`.
4. **Stationarity and augmented Lagrangians**: `BlockProblem.IsStationary`,
   `BlockProblem.primalResidual`, `BlockProblem.dualResidual`, `BlockProblem.augLag`, and
   `BlockProblem.blockAugLag`, with block-update identities.
5. **Proximal Jacobi algorithm and Lyapunov sequence**: `etaX`, `etaZ`, `BlockIterate`,
   `BlockProblem.IsJacobiStep`, `BlockProblem.IsJacobiSeq`, `BlockProblem.lyapunov`,
   `BlockProblem.lyapunovSeq`, `BlockProblem.lyapunovLowerBound`, and
   `BlockProblem.sum_f_ge_lyapunovLowerBound`.
-/

public section

namespace Papers.arxiv_2112_09027

open Filter Set
open scoped Matrix InnerProductSpace Pointwise

noncomputable section

/-! ### 1. Carriers, Problem Data, and Linear Coupling Operators -/

section CarriersAndOperators

/-- Block decision vector space `ℝ^{n₁} × ⋯ × ℝ^{n_T}` equipped with the Euclidean `ℓ²` product
inner product and norm. -/
abbrev BlockVec {T : ℕ} (n : Fin T → ℕ) : Type :=
  PiLp 2 (fun t : Fin T ↦ EuclideanSpace ℝ (Fin (n t)))

/-- Dual / coupling space `ℝ^m` equipped with the standard Euclidean inner product and norm. -/
abbrev DualVec (m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin m)

/-- A linearly-coupled block-structured constrained optimization problem minimizing
`∑ t, f t (x t)` subject to `x t ∈ X t` and `∑ t, A t *ᵥ x t = b`. -/
@[ext]
structure BlockProblem (T : ℕ) (n : Fin T → ℕ) (m : ℕ) where
  /-- Block objective functions `f_t : ℝ^{n_t} → ℝ`. -/
  f : ∀ t : Fin T, EuclideanSpace ℝ (Fin (n t)) → ℝ
  /-- Block constraint sets `X_t ⊆ ℝ^{n_t}`. -/
  X : ∀ t : Fin T, Set (EuclideanSpace ℝ (Fin (n t)))
  /-- Linear coupling matrices `A_t ∈ ℝ^{m × n_t}`. -/
  A : ∀ t : Fin T, Matrix (Fin m) (Fin (n t)) ℝ
  /-- Coupling right-hand side vector `b ∈ ℝ^m`. -/
  b : DualVec m

variable {T : ℕ} {n : Fin T → ℕ} {m : ℕ}

/-- Full linear coupling operator `x ↦ ∑ t, A_t x_t` as a continuous linear map. -/
@[expose] def BlockProblem.couplingMap (P : BlockProblem T n m) : BlockVec n →L[ℝ] DualVec m :=
  ∑ t : Fin T, (P.A t).toEuclideanLin.toContinuousLinearMap.comp (PiLp.proj 2 _ t)

/-- Definitional unfolding of `BlockProblem.couplingMap`. -/
theorem BlockProblem.couplingMap_def (P : BlockProblem T n m) :
    P.couplingMap =
      ∑ t : Fin T, (P.A t).toEuclideanLin.toContinuousLinearMap.comp (PiLp.proj 2 _ t) :=
  rfl

/-- Applying `P.couplingMap` yields the sum `∑ t, (P.A t).toEuclideanLin (x t)`. -/
@[simp]
theorem BlockProblem.couplingMap_apply (P : BlockProblem T n m) (x : BlockVec n) :
    P.couplingMap x = ∑ t : Fin T, (P.A t).toEuclideanLin (x t) := by
  simp [BlockProblem.couplingMap_def]

/-- Coupling sum excluding block `t`: `x ↦ ∑ s ≠ t, A_s x_s`. -/
@[expose] def BlockProblem.couplingMapExcept (P : BlockProblem T n m) (t : Fin T)
    (x : BlockVec n) : DualVec m :=
  ∑ s ∈ Finset.univ.erase t, (P.A s).toEuclideanLin (x s)

/-- Definitional unfolding of `BlockProblem.couplingMapExcept`. -/
theorem BlockProblem.couplingMapExcept_def (P : BlockProblem T n m) (t : Fin T) :
    P.couplingMapExcept t = fun x ↦ ∑ s ∈ Finset.univ.erase t, (P.A s).toEuclideanLin (x s) :=
  rfl

/-- Evaluation formula for `BlockProblem.couplingMapExcept`. -/
@[simp]
theorem BlockProblem.couplingMapExcept_apply (P : BlockProblem T n m) (t : Fin T)
    (x : BlockVec n) :
    P.couplingMapExcept t x = ∑ s ∈ Finset.univ.erase t, (P.A s).toEuclideanLin (x s) :=
  rfl

/-- `couplingMapExcept` vanishes at `0`. -/
theorem BlockProblem.couplingMapExcept_zero (P : BlockProblem T n m) (t : Fin T) :
    P.couplingMapExcept t 0 = 0 := by
  simp

/-- `couplingMapExcept` is additive. -/
theorem BlockProblem.couplingMapExcept_add (P : BlockProblem T n m) (t : Fin T)
    (x y : BlockVec n) :
    P.couplingMapExcept t (x + y) = P.couplingMapExcept t x + P.couplingMapExcept t y := by
  simp [Finset.sum_add_distrib]

/-- `couplingMapExcept` preserves subtraction. -/
theorem BlockProblem.couplingMapExcept_sub (P : BlockProblem T n m) (t : Fin T)
    (x y : BlockVec n) :
    P.couplingMapExcept t (x - y) = P.couplingMapExcept t x - P.couplingMapExcept t y := by
  simp [Finset.sum_sub_distrib]

/-- `couplingMapExcept` is homogeneous under scalar multiplication. -/
theorem BlockProblem.couplingMapExcept_smul (P : BlockProblem T n m) (t : Fin T)
    (c : ℝ) (x : BlockVec n) :
    P.couplingMapExcept t (c • x) = c • P.couplingMapExcept t x := by
  simp [Finset.smul_sum, smul_sub]

/-- `couplingMapExcept` depends only on the coordinates `s ≠ t`. -/
theorem BlockProblem.couplingMapExcept_eq_of_forall_ne (P : BlockProblem T n m) (t : Fin T)
    {x y : BlockVec n} (hxy : ∀ s ≠ t, x s = y s) :
    P.couplingMapExcept t x = P.couplingMapExcept t y := by
  rw [BlockProblem.couplingMapExcept_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hxy s (Finset.ne_of_mem_erase hs)]

/-- Key splitting identity separating block `t` from the remaining blocks in `couplingMap`. -/
theorem BlockProblem.add_couplingMapExcept (P : BlockProblem T n m) (t : Fin T)
    (x : BlockVec n) :
    (P.A t).toEuclideanLin (x t) + P.couplingMapExcept t x = P.couplingMap x := by
  rw [BlockProblem.couplingMap_apply, BlockProblem.couplingMapExcept_apply]
  exact Finset.add_sum_erase Finset.univ (fun s ↦ (P.A s).toEuclideanLin (x s)) (Finset.mem_univ t)

/-- Expressing `couplingMapExcept` as `couplingMap` minus the `t`-th block term. -/
theorem BlockProblem.couplingMapExcept_eq_couplingMap_sub (P : BlockProblem T n m) (t : Fin T)
    (x : BlockVec n) :
    P.couplingMapExcept t x = P.couplingMap x - (P.A t).toEuclideanLin (x t) :=
  eq_sub_of_add_eq' (P.add_couplingMapExcept t x)

/-- Replace the `t`-th block of `x : BlockVec n` with `v`. -/
@[expose] def blockUpdate (x : BlockVec n) (t : Fin T) (v : EuclideanSpace ℝ (Fin (n t))) :
    BlockVec n :=
  WithLp.toLp 2 (Function.update x.ofLp t v)

/-- Definitional unfolding of `blockUpdate`. -/
theorem blockUpdate_def (x : BlockVec n) (t : Fin T) (v : EuclideanSpace ℝ (Fin (n t))) :
    blockUpdate x t v = WithLp.toLp 2 (Function.update x.ofLp t v) :=
  rfl

/-- Evaluating `blockUpdate x t v` at the updated block `t` yields `v`. -/
@[simp]
theorem blockUpdate_self (x : BlockVec n) (t : Fin T) (v : EuclideanSpace ℝ (Fin (n t))) :
    blockUpdate x t v t = v := by
  rw [blockUpdate_def, PiLp.toLp_apply, Function.update_self]

/-- Evaluating `blockUpdate x t v` at any block `s ≠ t` leaves `x s` unchanged. -/
@[simp]
theorem blockUpdate_of_ne (x : BlockVec n) {s t : Fin T} (hst : s ≠ t)
    (v : EuclideanSpace ℝ (Fin (n t))) :
    blockUpdate x t v s = x s := by
  rw [blockUpdate_def, PiLp.toLp_apply, Function.update_of_ne hst]

/-- Updating block `t` of `x` with its existing value `x t` returns `x`. -/
@[simp]
theorem blockUpdate_eq_self (x : BlockVec n) (t : Fin T) :
    blockUpdate x t (x t) = x := by
  ext s i
  by_cases hst : s = t
  · subst hst; simp
  · simp [hst]

/-- `couplingMapExcept t` is invariant under updating block `t`. -/
theorem BlockProblem.couplingMapExcept_blockUpdate (P : BlockProblem T n m) (x : BlockVec n)
    (t : Fin T) (v : EuclideanSpace ℝ (Fin (n t))) :
    P.couplingMapExcept t (blockUpdate x t v) = P.couplingMapExcept t x :=
  P.couplingMapExcept_eq_of_forall_ne t fun _ hs ↦ blockUpdate_of_ne x hs v

/-- `couplingMap` on a single-block update splits as `A_t v + A_{≠ t} x`. -/
theorem BlockProblem.couplingMap_blockUpdate (P : BlockProblem T n m) (x : BlockVec n)
    (t : Fin T) (v : EuclideanSpace ℝ (Fin (n t))) :
    P.couplingMap (blockUpdate x t v) =
      (P.A t).toEuclideanLin v + P.couplingMapExcept t x := by
  rw [← P.add_couplingMapExcept t (blockUpdate x t v), blockUpdate_self,
    P.couplingMapExcept_blockUpdate]

/-- Block-diagonal operator `D = diag(A₁, …, A_T)` mapping `x` to `(t ↦ A_t x_t)`. -/
@[expose] def BlockProblem.blockDiagMap (P : BlockProblem T n m) :
    BlockVec n →L[ℝ] PiLp 2 (fun _ : Fin T ↦ DualVec m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ DualVec m)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun t ↦
      (P.A t).toEuclideanLin.toContinuousLinearMap.comp (PiLp.proj 2 _ t))

/-- Definitional unfolding of `BlockProblem.blockDiagMap`. -/
theorem BlockProblem.blockDiagMap_def (P : BlockProblem T n m) :
    P.blockDiagMap =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ DualVec m)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun t ↦
          (P.A t).toEuclideanLin.toContinuousLinearMap.comp (PiLp.proj 2 _ t)) :=
  rfl

/-- Componentwise evaluation of `BlockProblem.blockDiagMap`. -/
@[simp]
theorem BlockProblem.blockDiagMap_apply (P : BlockProblem T n m) (x : BlockVec n) (t : Fin T) :
    P.blockDiagMap x t = (P.A t).toEuclideanLin (x t) := by
  simp [BlockProblem.blockDiagMap_def]

/-- Summing the blocks of `P.blockDiagMap x` recovers `P.couplingMap x`. -/
theorem BlockProblem.sum_blockDiagMap_eq_couplingMap (P : BlockProblem T n m) (x : BlockVec n) :
    ∑ t : Fin T, P.blockDiagMap x t = P.couplingMap x := by
  simp

/-- Squared `ℓ²`-norm identity for `P.blockDiagMap x`. -/
theorem BlockProblem.norm_sq_blockDiagMap (P : BlockProblem T n m) (x : BlockVec n) :
    ‖P.blockDiagMap x‖ ^ 2 = ∑ t : Fin T, ‖(P.A t).toEuclideanLin (x t)‖ ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2]

/-- Transpose-multiplication operator `w ↦ Aᵀ w` as a continuous linear map on Euclidean spaces. -/
@[expose] def adjointMulVec {d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    DualVec m →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Aᵀ.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `adjointMulVec`. -/
theorem adjointMulVec_def {d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    adjointMulVec A = Aᵀ.toEuclideanLin.toContinuousLinearMap :=
  rfl

/-- Applying `adjointMulVec A` computes `Aᵀ.toEuclideanLin w`. -/
@[simp]
theorem adjointMulVec_apply {d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (w : DualVec m) :
    adjointMulVec A w = Aᵀ.toEuclideanLin w :=
  rfl

/-- Hilbert-space adjoint identity `⟪A v, w⟫ = ⟪v, Aᵀ w⟫`. -/
theorem inner_toEuclideanLin_eq_adjointMulVec {d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (w : DualVec m) :
    ⟪A.toEuclideanLin v, w⟫_ℝ = ⟪v, adjointMulVec A w⟫_ℝ := by
  have hconj : Aᴴ = Aᵀ := rfl
  have hadj : Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
    rw [← hconj]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [adjointMulVec_apply, hadj, LinearMap.adjoint_inner_right]

/-- Symmetric adjoint identity `⟪Aᵀ w, v⟫ = ⟪w, A v⟫`. -/
theorem inner_adjointMulVec_left {d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (w : DualVec m)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪adjointMulVec A w, v⟫_ℝ = ⟪w, A.toEuclideanLin v⟫_ℝ := by
  rw [real_inner_comm, ← inner_toEuclideanLin_eq_adjointMulVec, real_inner_comm]

section L2OperatorBounds

open scoped Matrix.Norms.L2Operator

/-- Spectral operator norm bound `‖A v‖ ≤ ‖A‖ * ‖v‖`. -/
theorem norm_toEuclideanLin_le {d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have hdef : ‖A‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := Matrix.l2_opNorm_def A
  rw [hdef]
  exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm v

/-- Spectral operator norm bound `‖Aᵀ w‖ ≤ ‖A‖ * ‖w‖`. -/
theorem norm_adjointMulVec_le {d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (w : DualVec m) :
    ‖adjointMulVec A w‖ ≤ ‖A‖ * ‖w‖ := by
  have hnorm : ‖Aᵀ‖ = ‖A‖ := by
    change ‖Aᴴ‖ = ‖A‖
    exact Matrix.l2_opNorm_conjTranspose A
  rw [adjointMulVec_apply, ← hnorm]
  exact norm_toEuclideanLin_le Aᵀ w

end L2OperatorBounds

end CarriersAndOperators

/-! ### 2. Feasibility and Standing Assumptions -/

section Assumptions

variable {T : ℕ} {n : Fin T → ℕ} {m : ℕ}

/-- Feasibility predicate: `x_t ∈ X_t` for every block `t` and `∑ t, A_t x_t = b`. -/
@[expose] def BlockProblem.IsFeasible (P : BlockProblem T n m) (x : BlockVec n) : Prop :=
  (∀ t, x t ∈ P.X t) ∧ P.couplingMap x = P.b

/-- Definitional unfolding of `BlockProblem.IsFeasible`. -/
theorem BlockProblem.isFeasible_def (P : BlockProblem T n m) (x : BlockVec n) :
    P.IsFeasible x = ((∀ t, x t ∈ P.X t) ∧ P.couplingMap x = P.b) :=
  rfl

/-- Logical characterization of `BlockProblem.IsFeasible`. -/
@[simp]
theorem BlockProblem.isFeasible_iff (P : BlockProblem T n m) (x : BlockVec n) :
    P.IsFeasible x ↔ (∀ t, x t ∈ P.X t) ∧ P.couplingMap x = P.b :=
  Iff.rfl

/-- Standing assumptions for global convergence: nonempty block count (`1 ≤ T`), nonempty compact
constraint sets `X_t`, `C²` objectives `f_t`, full row rank of the coupling matrix (surjectivity
of `couplingMap`), and existence of a feasible point. -/
@[expose] def BlockProblem.HasStandingAssumptions (P : BlockProblem T n m) : Prop :=
  1 ≤ T ∧
    (∀ t, (P.X t).Nonempty ∧ IsCompact (P.X t)) ∧
    (∀ t, ContDiff ℝ 2 (P.f t)) ∧
    Function.Surjective P.couplingMap ∧
    (∃ x, P.IsFeasible x)

/-- Definitional unfolding of `BlockProblem.HasStandingAssumptions`. -/
theorem BlockProblem.hasStandingAssumptions_def (P : BlockProblem T n m) :
    P.HasStandingAssumptions =
      (1 ≤ T ∧
        (∀ t, (P.X t).Nonempty ∧ IsCompact (P.X t)) ∧
        (∀ t, ContDiff ℝ 2 (P.f t)) ∧
        Function.Surjective P.couplingMap ∧
        (∃ x, P.IsFeasible x)) :=
  rfl

/-- Logical characterization of `BlockProblem.HasStandingAssumptions`. -/
@[simp]
theorem BlockProblem.hasStandingAssumptions_iff (P : BlockProblem T n m) :
    P.HasStandingAssumptions ↔
      1 ≤ T ∧
        (∀ t, (P.X t).Nonempty ∧ IsCompact (P.X t)) ∧
        (∀ t, ContDiff ℝ 2 (P.f t)) ∧
        Function.Surjective P.couplingMap ∧
        (∃ x, P.IsFeasible x) :=
  Iff.rfl

/-- Under standing assumptions, the number of blocks satisfies `1 ≤ T`. -/
theorem BlockProblem.HasStandingAssumptions.one_le_blocks {P : BlockProblem T n m}
    (hP : P.HasStandingAssumptions) : 1 ≤ T :=
  hP.1

/-- Under standing assumptions, each block constraint set `X_t` is nonempty. -/
theorem BlockProblem.HasStandingAssumptions.nonempty_X {P : BlockProblem T n m}
    (hP : P.HasStandingAssumptions) (t : Fin T) : (P.X t).Nonempty :=
  (hP.2.1 t).1

/-- Under standing assumptions, each block constraint set `X_t` is compact. -/
theorem BlockProblem.HasStandingAssumptions.isCompact_X {P : BlockProblem T n m}
    (hP : P.HasStandingAssumptions) (t : Fin T) : IsCompact (P.X t) :=
  (hP.2.1 t).2

/-- Under standing assumptions, each block objective `f_t` is twice continuously
differentiable. -/
theorem BlockProblem.HasStandingAssumptions.contDiff_f {P : BlockProblem T n m}
    (hP : P.HasStandingAssumptions) (t : Fin T) :
    ContDiff ℝ 2 (P.f t) :=
  hP.2.2.1 t

/-- Under standing assumptions, `P.couplingMap` is surjective. -/
theorem BlockProblem.HasStandingAssumptions.surjective_couplingMap {P : BlockProblem T n m}
    (hP : P.HasStandingAssumptions) : Function.Surjective P.couplingMap :=
  hP.2.2.2.1

/-- Under standing assumptions, `P` admits at least one feasible point. -/
theorem BlockProblem.HasStandingAssumptions.exists_isFeasible {P : BlockProblem T n m}
    (hP : P.HasStandingAssumptions) : ∃ x, P.IsFeasible x :=
  hP.2.2.2.2

/-- Surjectivity of `P.couplingMap` is equivalent to linear independence of the rows of the
concatenated block matrix `[A₁ … A_T]`. -/
theorem BlockProblem.surjective_couplingMap_iff_linearIndependent_rows
    (P : BlockProblem T n m) :
    Function.Surjective P.couplingMap ↔
      LinearIndependent ℝ (fun (i : Fin m) (k : Σ t : Fin T, Fin (n t)) ↦ P.A k.1 i k.2) := by
  classical
  constructor
  · intro hsurj
    refine Fintype.linearIndependent_iff.2 fun c hc i₀ ↦ ?_
    obtain ⟨x, hx⟩ := hsurj (PiLp.single 2 i₀ (1 : ℝ))
    have hentry : ∀ t : Fin T, ∀ j : Fin (n t), ∑ i : Fin m, c i * P.A t i j = 0 := fun t j ↦ by
      have hk := congrFun hc ⟨t, j⟩
      simpa [Finset.sum_apply, smul_eq_mul] using hk
    have hsum_zero : ∑ i : Fin m, c i * P.couplingMap x i = 0 := by
      have hexp : ∀ i : Fin m, P.couplingMap x i =
          ∑ t : Fin T, ∑ j : Fin (n t), P.A t i j * x t j := fun i ↦ by
        simp [BlockProblem.couplingMap_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      calc
        ∑ i : Fin m, c i * P.couplingMap x i
            = ∑ i : Fin m, c i * ∑ t : Fin T, ∑ j : Fin (n t), P.A t i j * x t j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hexp i]
        _ = ∑ i : Fin m, ∑ t : Fin T, ∑ j : Fin (n t), (c i * P.A t i j) * x t j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp_rw [Finset.mul_sum, mul_assoc]
        _ = ∑ t : Fin T, ∑ i : Fin m, ∑ j : Fin (n t), (c i * P.A t i j) * x t j :=
                Finset.sum_comm
        _ = ∑ t : Fin T, ∑ j : Fin (n t), (∑ i : Fin m, c i * P.A t i j) * x t j := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_mul]
        _ = 0 := by simp [hentry]
    have hsingle : ∑ i : Fin m, c i * P.couplingMap x i = c i₀ := by
      rw [hx]
      simp [PiLp.single_apply]
    linarith
  · intro hind
    change Function.Surjective P.couplingMap.toLinearMap
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨Λ, hΛ0, hker⟩ :=
      Submodule.exists_le_ker_of_lt_top (LinearMap.range P.couplingMap.toLinearMap)
        (lt_top_iff_ne_top.2 hne)
    let c : Fin m → ℝ := fun i ↦ Λ (PiLp.single 2 i (1 : ℝ))
    have hΛ_eval : ∀ w : DualVec m, Λ w = ∑ i : Fin m, w i * c i := fun w ↦ by
      have hw : w = ∑ i : Fin m, w i • PiLp.single 2 i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp [map_sum, map_smul, smul_eq_mul, c]
    have hcomb : ∑ i : Fin m, c i • (fun k : Σ t : Fin T, Fin (n t) ↦ P.A k.1 i k.2) = 0 := by
      ext ⟨t, j⟩
      let v : BlockVec n := PiLp.single 2 t (PiLp.single 2 j (1 : ℝ))
      have hxker : Λ (P.couplingMap v) = 0 :=
        LinearMap.mem_ker.1 (hker ⟨v, rfl⟩)
      have hcoord : ∀ i : Fin m, P.couplingMap v i = P.A t i j := fun i ↦ by
        have hexp : P.couplingMap v i =
            ∑ t_1 : Fin T, ∑ x : Fin (n t_1), P.A t_1 i x * v t_1 x := by
          simp [BlockProblem.couplingMap_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [hexp, Finset.sum_eq_single t]
        · rw [Finset.sum_eq_single j]
          · simp [v]
          · intro x _ hxj
            simp [v, hxj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro c _ hct
          simp [v, hct]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      have hsum := hΛ_eval (P.couplingMap v)
      rw [hxker] at hsum
      have hsum' : ∑ i : Fin m, c i * P.A t i j = 0 := by
        calc
          ∑ i : Fin m, c i * P.A t i j
              = ∑ i : Fin m, P.couplingMap v i * c i := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [hcoord i, mul_comm]
          _ = 0 := hsum.symm
      simpa [Finset.sum_apply, smul_eq_mul] using hsum'
    have hc_zero : ∀ i : Fin m, c i = 0 := (Fintype.linearIndependent_iff.1 hind) c hcomb
    apply hΛ0
    ext w
    simp [hΛ_eval w, hc_zero]

end Assumptions

/-! ### 3. Stationarity, Residuals, and Augmented Lagrangians -/

section StationarityAndAugLag

variable {T : ℕ} {n : Fin T → ℕ} {m : ℕ}

/-- First-order stationarity of `(x, lam)` for `P`: `x` is feasible and for every block `t`,
`∇ f_t(x_t) + A_tᵀ lam ∈ -N_{X_t}(x_t)` using the limiting normal cone. -/
@[expose] def BlockProblem.IsStationary (P : BlockProblem T n m) (x : BlockVec n)
    (lam : DualVec m) : Prop :=
  P.IsFeasible x ∧
    ∀ t, gradient (P.f t) (x t) + adjointMulVec (P.A t) lam ∈
      -VariationalAnalysis.innerLimitingNormalCone (P.X t) (x t)

/-- Definitional unfolding of `BlockProblem.IsStationary`. -/
theorem BlockProblem.isStationary_def (P : BlockProblem T n m) (x : BlockVec n)
    (lam : DualVec m) :
    P.IsStationary x lam =
      (P.IsFeasible x ∧
        ∀ t, gradient (P.f t) (x t) + adjointMulVec (P.A t) lam ∈
          -VariationalAnalysis.innerLimitingNormalCone (P.X t) (x t)) :=
  rfl

/-- Logical characterization of `BlockProblem.IsStationary`. -/
@[simp]
theorem BlockProblem.isStationary_iff (P : BlockProblem T n m) (x : BlockVec n) (lam : DualVec m) :
    P.IsStationary x lam ↔
      P.IsFeasible x ∧
        ∀ t, gradient (P.f t) (x t) + adjointMulVec (P.A t) lam ∈
          -VariationalAnalysis.innerLimitingNormalCone (P.X t) (x t) :=
  Iff.rfl

/-- Primal residual `‖A x - b‖`. -/
@[expose] def BlockProblem.primalResidual (P : BlockProblem T n m) (x : BlockVec n) : ℝ :=
  ‖P.couplingMap x - P.b‖

/-- Definitional unfolding of `BlockProblem.primalResidual`. -/
theorem BlockProblem.primalResidual_def (P : BlockProblem T n m) :
    P.primalResidual = fun x ↦ ‖P.couplingMap x - P.b‖ :=
  rfl

/-- Evaluation formula for `BlockProblem.primalResidual`. -/
@[simp]
theorem BlockProblem.primalResidual_apply (P : BlockProblem T n m) (x : BlockVec n) :
    P.primalResidual x = ‖P.couplingMap x - P.b‖ :=
  rfl

/-- The primal residual is nonnegative. -/
theorem BlockProblem.primalResidual_nonneg (P : BlockProblem T n m) (x : BlockVec n) :
    0 ≤ P.primalResidual x :=
  norm_nonneg _

/-- The primal residual vanishes iff `P.couplingMap x = P.b`. -/
theorem BlockProblem.primalResidual_eq_zero_iff (P : BlockProblem T n m) (x : BlockVec n) :
    P.primalResidual x = 0 ↔ P.couplingMap x = P.b := by
  rw [BlockProblem.primalResidual_apply, norm_eq_zero, sub_eq_zero]

/-- Dual residual `dist(∇ f_t(x_t) + A_tᵀ lam, -N_{X_t}(x_t))`. -/
@[expose] def BlockProblem.dualResidual (P : BlockProblem T n m) (t : Fin T)
    (x_t : EuclideanSpace ℝ (Fin (n t))) (lam : DualVec m) : ℝ :=
  Metric.infDist (gradient (P.f t) x_t + adjointMulVec (P.A t) lam)
    (-VariationalAnalysis.innerLimitingNormalCone (P.X t) x_t)

/-- Definitional unfolding of `BlockProblem.dualResidual`. -/
theorem BlockProblem.dualResidual_def (P : BlockProblem T n m) (t : Fin T) :
    P.dualResidual t = fun x_t lam ↦
      Metric.infDist (gradient (P.f t) x_t + adjointMulVec (P.A t) lam)
        (-VariationalAnalysis.innerLimitingNormalCone (P.X t) x_t) :=
  rfl

/-- Evaluation formula for `BlockProblem.dualResidual`. -/
@[simp]
theorem BlockProblem.dualResidual_apply (P : BlockProblem T n m) (t : Fin T)
    (x_t : EuclideanSpace ℝ (Fin (n t))) (lam : DualVec m) :
    P.dualResidual t x_t lam =
      Metric.infDist (gradient (P.f t) x_t + adjointMulVec (P.A t) lam)
        (-VariationalAnalysis.innerLimitingNormalCone (P.X t) x_t) :=
  rfl

/-- The dual residual is nonnegative. -/
theorem BlockProblem.dualResidual_nonneg (P : BlockProblem T n m) (t : Fin T)
    (x_t : EuclideanSpace ℝ (Fin (n t))) (lam : DualVec m) :
    0 ≤ P.dualResidual t x_t lam :=
  Metric.infDist_nonneg

/-- Bounding the dual residual by the norm difference to any element of `-N_{X_t}(x_t)`. -/
theorem BlockProblem.dualResidual_le_norm_sub (P : BlockProblem T n m) (t : Fin T)
    (x_t : EuclideanSpace ℝ (Fin (n t))) (lam : DualVec m)
    {v : EuclideanSpace ℝ (Fin (n t))}
    (hv : v ∈ -VariationalAnalysis.innerLimitingNormalCone (P.X t) x_t) :
    P.dualResidual t x_t lam ≤ ‖gradient (P.f t) x_t + adjointMulVec (P.A t) lam - v‖ := by
  rw [BlockProblem.dualResidual_apply, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hv

/-- When `x_t ∈ X_t`, the dual residual vanishes iff `∇ f_t(x_t) + A_tᵀ lam ∈ -N_{X_t}(x_t)`. -/
theorem BlockProblem.dualResidual_eq_zero_iff (P : BlockProblem T n m) (t : Fin T)
    {x_t : EuclideanSpace ℝ (Fin (n t))} (hx : x_t ∈ P.X t) (lam : DualVec m) :
    P.dualResidual t x_t lam = 0 ↔
      gradient (P.f t) x_t + adjointMulVec (P.A t) lam ∈
        -VariationalAnalysis.innerLimitingNormalCone (P.X t) x_t := by
  have hclosed : IsClosed (-VariationalAnalysis.innerLimitingNormalCone (P.X t) x_t) :=
    (VariationalAnalysis.isClosed_innerLimitingNormalCone (P.X t) x_t).neg
  have hne : (-VariationalAnalysis.innerLimitingNormalCone (P.X t) x_t).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Set.mem_neg, neg_zero]
    exact VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone (P.X t) x_t
      (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 hx)
  rw [BlockProblem.dualResidual_apply]
  exact (hclosed.mem_iff_infDist_zero hne).symm

/-- Stationarity equivalence in terms of vanishing primal and dual residuals. -/
theorem BlockProblem.isStationary_iff_residuals_zero (P : BlockProblem T n m) {x : BlockVec n}
    (hx : ∀ t, x t ∈ P.X t) (lam : DualVec m) :
    P.IsStationary x lam ↔ P.primalResidual x = 0 ∧ ∀ t, P.dualResidual t (x t) lam = 0 := by
  rw [BlockProblem.isStationary_iff, BlockProblem.isFeasible_iff,
    BlockProblem.primalResidual_eq_zero_iff]
  constructor
  · rintro ⟨⟨_, hc⟩, hd⟩
    exact ⟨hc, fun t ↦ (P.dualResidual_eq_zero_iff t (hx t) lam).2 (hd t)⟩
  · rintro ⟨hc, hd⟩
    exact ⟨⟨hx, hc⟩, fun t ↦ (P.dualResidual_eq_zero_iff t (hx t) lam).1 (hd t)⟩

/-- Augmented Lagrangian function `ℒ(x, z, λ)` of the slack-penalized problem. -/
@[expose] def BlockProblem.augLag (P : BlockProblem T n m) (ρ θ : ℝ) (x : BlockVec n)
    (z lam : DualVec m) : ℝ :=
  (∑ t, P.f t (x t)) + (θ / 2) * ‖z‖ ^ 2 +
    ⟪lam, P.couplingMap x + z - P.b⟫_ℝ + (ρ / 2) * ‖P.couplingMap x + z - P.b‖ ^ 2

/-- Definitional unfolding of `BlockProblem.augLag`. -/
theorem BlockProblem.augLag_def (P : BlockProblem T n m) (ρ θ : ℝ) :
    P.augLag ρ θ = fun x z lam ↦
      (∑ t, P.f t (x t)) + (θ / 2) * ‖z‖ ^ 2 +
        ⟪lam, P.couplingMap x + z - P.b⟫_ℝ + (ρ / 2) * ‖P.couplingMap x + z - P.b‖ ^ 2 :=
  rfl

/-- Evaluation formula for `BlockProblem.augLag`. -/
@[simp]
theorem BlockProblem.augLag_apply (P : BlockProblem T n m) (ρ θ : ℝ) (x : BlockVec n)
    (z lam : DualVec m) :
    P.augLag ρ θ x z lam =
      (∑ t, P.f t (x t)) + (θ / 2) * ‖z‖ ^ 2 +
        ⟪lam, P.couplingMap x + z - P.b⟫_ℝ + (ρ / 2) * ‖P.couplingMap x + z - P.b‖ ^ 2 :=
  rfl

/-- Block augmented Lagrangian `ℒ(x_t; xBar_{≠ t}, zBar, lamBar)` with the other variables
fixed. -/
@[expose] def BlockProblem.blockAugLag (P : BlockProblem T n m) (ρ : ℝ) (t : Fin T)
    (xBar : BlockVec n) (zBar lamBar : DualVec m) (x_t : EuclideanSpace ℝ (Fin (n t))) : ℝ :=
  P.f t x_t + ⟪lamBar, (P.A t).toEuclideanLin x_t⟫_ℝ +
    (ρ / 2) * ‖(P.A t).toEuclideanLin x_t + P.couplingMapExcept t xBar + zBar - P.b‖ ^ 2

/-- Definitional unfolding of `BlockProblem.blockAugLag`. -/
theorem BlockProblem.blockAugLag_def (P : BlockProblem T n m) (ρ : ℝ) (t : Fin T)
    (xBar : BlockVec n) (zBar lamBar : DualVec m) :
    P.blockAugLag ρ t xBar zBar lamBar = fun x_t ↦
      P.f t x_t + ⟪lamBar, (P.A t).toEuclideanLin x_t⟫_ℝ +
        (ρ / 2) * ‖(P.A t).toEuclideanLin x_t + P.couplingMapExcept t xBar + zBar - P.b‖ ^ 2 :=
  rfl

/-- Evaluation formula for `BlockProblem.blockAugLag`. -/
@[simp]
theorem BlockProblem.blockAugLag_apply (P : BlockProblem T n m) (ρ : ℝ) (t : Fin T)
    (xBar : BlockVec n) (zBar lamBar : DualVec m) (x_t : EuclideanSpace ℝ (Fin (n t))) :
    P.blockAugLag ρ t xBar zBar lamBar x_t =
      P.f t x_t + ⟪lamBar, (P.A t).toEuclideanLin x_t⟫_ℝ +
        (ρ / 2) * ‖(P.A t).toEuclideanLin x_t + P.couplingMapExcept t xBar + zBar - P.b‖ ^ 2 :=
  rfl

/-- Exact algebraic relation between `augLag` on `blockUpdate xBar t x_t` and `blockAugLag`,
up to a constant independent of `x_t`. -/
theorem BlockProblem.augLag_blockUpdate (P : BlockProblem T n m) (ρ θ : ℝ) (t : Fin T)
    (xBar : BlockVec n) (zBar lamBar : DualVec m) (x_t : EuclideanSpace ℝ (Fin (n t))) :
    P.augLag ρ θ (blockUpdate xBar t x_t) zBar lamBar =
      P.blockAugLag ρ t xBar zBar lamBar x_t +
        ((∑ s ∈ Finset.univ.erase t, P.f s (xBar s)) + (θ / 2) * ‖zBar‖ ^ 2 +
          ⟪lamBar, P.couplingMapExcept t xBar + zBar - P.b⟫_ℝ) := by
  have hsum :
      ∑ s : Fin T, P.f s (blockUpdate xBar t x_t s) =
        P.f t x_t + ∑ s ∈ Finset.univ.erase t, P.f s (xBar s) := by
    rw [← Finset.add_sum_erase Finset.univ (fun s ↦ P.f s (blockUpdate xBar t x_t s))
      (Finset.mem_univ t), blockUpdate_self]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [blockUpdate_of_ne xBar (Finset.ne_of_mem_erase hs)]
  have hcoup :
      P.couplingMap (blockUpdate xBar t x_t) + zBar - P.b =
        (P.A t).toEuclideanLin x_t + P.couplingMapExcept t xBar + zBar - P.b := by
    rw [P.couplingMap_blockUpdate]
  have hinner :
      ⟪lamBar, P.couplingMap (blockUpdate xBar t x_t) + zBar - P.b⟫_ℝ =
        ⟪lamBar, (P.A t).toEuclideanLin x_t⟫_ℝ +
          ⟪lamBar, P.couplingMapExcept t xBar + zBar - P.b⟫_ℝ := by
    rw [hcoup, show (P.A t).toEuclideanLin x_t + P.couplingMapExcept t xBar + zBar - P.b =
        (P.A t).toEuclideanLin x_t + (P.couplingMapExcept t xBar + zBar - P.b) by abel,
      inner_add_right]
  rw [BlockProblem.augLag_apply, BlockProblem.blockAugLag_apply, hsum, hinner, hcoup]
  ring

/-- Difference of `augLag` along any two vectors agreeing with `xBar` off block `t` equals the
corresponding difference of `blockAugLag`. -/
theorem BlockProblem.augLag_sub_augLag_eq_blockAugLag_sub (P : BlockProblem T n m) (ρ θ : ℝ)
    (t : Fin T) (xBar x y : BlockVec n) (zBar lamBar : DualVec m)
    (hx : ∀ s ≠ t, x s = xBar s) (hy : ∀ s ≠ t, y s = xBar s) :
    P.augLag ρ θ x zBar lamBar - P.augLag ρ θ y zBar lamBar =
      P.blockAugLag ρ t xBar zBar lamBar (x t) -
        P.blockAugLag ρ t xBar zBar lamBar (y t) := by
  have hx_upd : x = blockUpdate xBar t (x t) := by
    ext s i
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst, hx s hst]
  have hy_upd : y = blockUpdate xBar t (y t) := by
    ext s i
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst, hy s hst]
  conv_lhs => rw [hx_upd, hy_upd]
  rw [P.augLag_blockUpdate, P.augLag_blockUpdate]
  ring

end StationarityAndAugLag

/-! ### 4. Proximal Jacobi Algorithm and Lyapunov Sequence -/

section AlgorithmAndLyapunov

/-- Primal Lyapunov descent coefficient `η_x = τ_x / 4 - (T - 1) ρ / 2`. -/
@[expose] def etaX (T : ℕ) (ρ τ_x : ℝ) : ℝ :=
  τ_x / 4 - ((T : ℝ) - 1) * ρ / 2

/-- Definitional unfolding of `etaX`. -/
theorem etaX_def (T : ℕ) :
    etaX T = fun ρ τ_x ↦ τ_x / 4 - ((T : ℝ) - 1) * ρ / 2 :=
  rfl

/-- Evaluation formula for `etaX`. -/
@[simp]
theorem etaX_apply (T : ℕ) (ρ τ_x : ℝ) :
    etaX T ρ τ_x = τ_x / 4 - ((T : ℝ) - 1) * ρ / 2 :=
  rfl

/-- Slack/dual Lyapunov descent coefficient `η_z = τ_z / 4 - 2 (θ + τ_z)² / ρ`. -/
@[expose] def etaZ (θ ρ τ_z : ℝ) : ℝ :=
  τ_z / 4 - 2 * (θ + τ_z) ^ 2 / ρ

/-- Definitional unfolding of `etaZ`. -/
theorem etaZ_def :
    etaZ = fun θ ρ τ_z ↦ τ_z / 4 - 2 * (θ + τ_z) ^ 2 / ρ :=
  rfl

/-- Evaluation formula for `etaZ`. -/
@[simp]
theorem etaZ_apply (θ ρ τ_z : ℝ) :
    etaZ θ ρ τ_z = τ_z / 4 - 2 * (θ + τ_z) ^ 2 / ρ :=
  rfl

/-- State tuple `(x, z, λ)` of the distributed proximal Jacobi scheme. -/
@[ext]
structure BlockIterate (T : ℕ) (n : Fin T → ℕ) (m : ℕ) where
  /-- Block primal iterate `x = (x₁, …, x_T)`. -/
  x : BlockVec n
  /-- Slack variable `z ∈ ℝ^m`. -/
  z : DualVec m
  /-- Coupling multiplier `λ ∈ ℝ^m`. -/
  lam : DualVec m

variable {T : ℕ} {n : Fin T → ℕ} {m : ℕ}

/-- One iteration step of the distributed proximal Jacobi scheme from `prev` to `curr`: each block
`curr.x t` is a warm-started local minimizer of the proximal block augmented Lagrangian subproblem,
followed by the closed-form `z`-update and dual `λ`-update. -/
@[expose] def BlockProblem.IsJacobiStep (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (prev curr : BlockIterate T n m) : Prop :=
  (∀ t, curr.x t ∈ P.X t) ∧
    (∀ t, IsLocalMinOn
      (fun x_t ↦ P.blockAugLag ρ t prev.x prev.z prev.lam x_t +
        (τ_x / 2) * ‖(P.A t).toEuclideanLin (x_t - prev.x t)‖ ^ 2)
      (P.X t) (curr.x t)) ∧
    (∀ t, P.blockAugLag ρ t prev.x prev.z prev.lam (curr.x t) +
        (τ_x / 2) * ‖(P.A t).toEuclideanLin (curr.x t - prev.x t)‖ ^ 2 ≤
      P.blockAugLag ρ t prev.x prev.z prev.lam (prev.x t)) ∧
    curr.z = (τ_z + ρ + θ)⁻¹ • (τ_z • prev.z - ρ • (P.couplingMap curr.x - P.b) - prev.lam) ∧
    curr.lam = prev.lam + ρ • (P.couplingMap curr.x + curr.z - P.b)

/-- Definitional unfolding of `BlockProblem.IsJacobiStep`. -/
theorem BlockProblem.isJacobiStep_def (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (prev curr : BlockIterate T n m) :
    P.IsJacobiStep ρ θ τ_x τ_z prev curr =
      ((∀ t, curr.x t ∈ P.X t) ∧
        (∀ t, IsLocalMinOn
          (fun x_t ↦ P.blockAugLag ρ t prev.x prev.z prev.lam x_t +
            (τ_x / 2) * ‖(P.A t).toEuclideanLin (x_t - prev.x t)‖ ^ 2)
          (P.X t) (curr.x t)) ∧
        (∀ t, P.blockAugLag ρ t prev.x prev.z prev.lam (curr.x t) +
            (τ_x / 2) * ‖(P.A t).toEuclideanLin (curr.x t - prev.x t)‖ ^ 2 ≤
          P.blockAugLag ρ t prev.x prev.z prev.lam (prev.x t)) ∧
        curr.z = (τ_z + ρ + θ)⁻¹ •
          (τ_z • prev.z - ρ • (P.couplingMap curr.x - P.b) - prev.lam) ∧
        curr.lam = prev.lam + ρ • (P.couplingMap curr.x + curr.z - P.b)) :=
  rfl

/-- Logical characterization of `BlockProblem.IsJacobiStep`. -/
@[simp]
theorem BlockProblem.isJacobiStep_iff (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (prev curr : BlockIterate T n m) :
    P.IsJacobiStep ρ θ τ_x τ_z prev curr ↔
      (∀ t, curr.x t ∈ P.X t) ∧
        (∀ t, IsLocalMinOn
          (fun x_t ↦ P.blockAugLag ρ t prev.x prev.z prev.lam x_t +
            (τ_x / 2) * ‖(P.A t).toEuclideanLin (x_t - prev.x t)‖ ^ 2)
          (P.X t) (curr.x t)) ∧
        (∀ t, P.blockAugLag ρ t prev.x prev.z prev.lam (curr.x t) +
            (τ_x / 2) * ‖(P.A t).toEuclideanLin (curr.x t - prev.x t)‖ ^ 2 ≤
          P.blockAugLag ρ t prev.x prev.z prev.lam (prev.x t)) ∧
        curr.z = (τ_z + ρ + θ)⁻¹ •
          (τ_z • prev.z - ρ • (P.couplingMap curr.x - P.b) - prev.lam) ∧
        curr.lam = prev.lam + ρ • (P.couplingMap curr.x + curr.z - P.b) :=
  Iff.rfl

/-- Each updated block `curr.x t` belongs to `P.X t`. -/
theorem BlockProblem.IsJacobiStep.mem_X {P : BlockProblem T n m} {ρ θ τ_x τ_z : ℝ}
    {prev curr : BlockIterate T n m} (h : P.IsJacobiStep ρ θ τ_x τ_z prev curr) (t : Fin T) :
    curr.x t ∈ P.X t :=
  h.1 t

/-- Each updated block `curr.x t` is a local minimizer of the proximal block subproblem. -/
theorem BlockProblem.IsJacobiStep.isLocalMinOn {P : BlockProblem T n m} {ρ θ τ_x τ_z : ℝ}
    {prev curr : BlockIterate T n m} (h : P.IsJacobiStep ρ θ τ_x τ_z prev curr) (t : Fin T) :
    IsLocalMinOn
      (fun x_t ↦ P.blockAugLag ρ t prev.x prev.z prev.lam x_t +
        (τ_x / 2) * ‖(P.A t).toEuclideanLin (x_t - prev.x t)‖ ^ 2)
      (P.X t) (curr.x t) :=
  h.2.1 t

/-- Warm-start descent inequality for the proximal block subproblem. -/
theorem BlockProblem.IsJacobiStep.descent_obj {P : BlockProblem T n m} {ρ θ τ_x τ_z : ℝ}
    {prev curr : BlockIterate T n m} (h : P.IsJacobiStep ρ θ τ_x τ_z prev curr) (t : Fin T) :
    P.blockAugLag ρ t prev.x prev.z prev.lam (curr.x t) +
        (τ_x / 2) * ‖(P.A t).toEuclideanLin (curr.x t - prev.x t)‖ ^ 2 ≤
      P.blockAugLag ρ t prev.x prev.z prev.lam (prev.x t) :=
  h.2.2.1 t

/-- Closed-form `z`-update equation of a proximal Jacobi step. -/
theorem BlockProblem.IsJacobiStep.z_eq {P : BlockProblem T n m} {ρ θ τ_x τ_z : ℝ}
    {prev curr : BlockIterate T n m} (h : P.IsJacobiStep ρ θ τ_x τ_z prev curr) :
    curr.z = (τ_z + ρ + θ)⁻¹ •
      (τ_z • prev.z - ρ • (P.couplingMap curr.x - P.b) - prev.lam) :=
  h.2.2.2.1

/-- Dual `λ`-update equation of a proximal Jacobi step. -/
theorem BlockProblem.IsJacobiStep.lam_eq {P : BlockProblem T n m} {ρ θ τ_x τ_z : ℝ}
    {prev curr : BlockIterate T n m} (h : P.IsJacobiStep ρ θ τ_x τ_z prev curr) :
    curr.lam = prev.lam + ρ • (P.couplingMap curr.x + curr.z - P.b) :=
  h.2.2.2.2

/-- A full iterate sequence `seq : ℕ → BlockIterate T n m` generated by the distributed proximal
Jacobi algorithm starting from a feasible block iterate `(seq 0).x ∈ X`. -/
@[expose] def BlockProblem.IsJacobiSeq (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) : Prop :=
  (∀ t, (seq 0).x t ∈ P.X t) ∧ ∀ k, P.IsJacobiStep ρ θ τ_x τ_z (seq k) (seq (k + 1))

/-- Definitional unfolding of `BlockProblem.IsJacobiSeq`. -/
theorem BlockProblem.isJacobiSeq_def (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) :
    P.IsJacobiSeq ρ θ τ_x τ_z seq =
      ((∀ t, (seq 0).x t ∈ P.X t) ∧ ∀ k, P.IsJacobiStep ρ θ τ_x τ_z (seq k) (seq (k + 1))) :=
  rfl

/-- Logical characterization of `BlockProblem.IsJacobiSeq`. -/
@[simp]
theorem BlockProblem.isJacobiSeq_iff (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) :
    P.IsJacobiSeq ρ θ τ_x τ_z seq ↔
      (∀ t, (seq 0).x t ∈ P.X t) ∧ ∀ k, P.IsJacobiStep ρ θ τ_x τ_z (seq k) (seq (k + 1)) :=
  Iff.rfl

/-- Every iterate in a proximal Jacobi sequence satisfies `(seq k).x t ∈ P.X t`. -/
theorem BlockProblem.IsJacobiSeq.mem_X {P : BlockProblem T n m} {ρ θ τ_x τ_z : ℝ}
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    (k : ℕ) (t : Fin T) :
    (seq k).x t ∈ P.X t := by
  cases k with
  | zero => exact hseq.1 t
  | succ j => exact (hseq.2 j).mem_X t

/-- Every consecutive pair `(seq k, seq (k + 1))` satisfies `IsJacobiStep`. -/
theorem BlockProblem.IsJacobiSeq.step {P : BlockProblem T n m} {ρ θ τ_x τ_z : ℝ}
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq) (k : ℕ) :
    P.IsJacobiStep ρ θ τ_x τ_z (seq k) (seq (k + 1)) :=
  hseq.2 k

/-- Candidate Lyapunov function `Φ(x, z, λ, x̂, ẑ)`. -/
@[expose] def BlockProblem.lyapunov (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (x : BlockVec n) (z lam : DualVec m) (xHat : BlockVec n) (zHat : DualVec m) : ℝ :=
  P.augLag ρ θ x z lam + (τ_z / 4) * ‖z - zHat‖ ^ 2 +
    ∑ t : Fin T, (τ_x / 4) * ‖(P.A t).toEuclideanLin (x t - xHat t)‖ ^ 2

/-- Definitional unfolding of `BlockProblem.lyapunov`. -/
theorem BlockProblem.lyapunov_def (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ) :
    P.lyapunov ρ θ τ_x τ_z = fun x z lam xHat zHat ↦
      P.augLag ρ θ x z lam + (τ_z / 4) * ‖z - zHat‖ ^ 2 +
        ∑ t : Fin T, (τ_x / 4) * ‖(P.A t).toEuclideanLin (x t - xHat t)‖ ^ 2 :=
  rfl

/-- Evaluation formula for `BlockProblem.lyapunov`. -/
@[simp]
theorem BlockProblem.lyapunov_apply (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (x : BlockVec n) (z lam : DualVec m) (xHat : BlockVec n) (zHat : DualVec m) :
    P.lyapunov ρ θ τ_x τ_z x z lam xHat zHat =
      P.augLag ρ θ x z lam + (τ_z / 4) * ‖z - zHat‖ ^ 2 +
        ∑ t : Fin T, (τ_x / 4) * ‖(P.A t).toEuclideanLin (x t - xHat t)‖ ^ 2 :=
  rfl

/-- Lyapunov sequence `Φ^k` along an iterate sequence `seq`, using the auxiliary initial increment
`Δz⁰ = -τ_z⁻¹ (λ⁰ + θ z⁰)` at `k = 0`. -/
@[expose] def BlockProblem.lyapunovSeq (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) : ℕ → ℝ
  | 0 => P.augLag ρ θ (seq 0).x (seq 0).z (seq 0).lam +
      (τ_z / 4) * ‖-(τ_z⁻¹) • ((seq 0).lam + θ • (seq 0).z)‖ ^ 2
  | j + 1 => P.lyapunov ρ θ τ_x τ_z
      (seq (j + 1)).x (seq (j + 1)).z (seq (j + 1)).lam (seq j).x (seq j).z

/-- Definitional unfolding of `BlockProblem.lyapunovSeq`. -/
theorem BlockProblem.lyapunovSeq_def (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) :
    P.lyapunovSeq ρ θ τ_x τ_z seq = fun k ↦ match k with
      | 0 => P.augLag ρ θ (seq 0).x (seq 0).z (seq 0).lam +
          (τ_z / 4) * ‖-(τ_z⁻¹) • ((seq 0).lam + θ • (seq 0).z)‖ ^ 2
      | j + 1 => P.lyapunov ρ θ τ_x τ_z
          (seq (j + 1)).x (seq (j + 1)).z (seq (j + 1)).lam (seq j).x (seq j).z :=
  rfl

/-- Evaluation of `BlockProblem.lyapunovSeq` at `k = 0`. -/
@[simp]
theorem BlockProblem.lyapunovSeq_zero (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) :
    P.lyapunovSeq ρ θ τ_x τ_z seq 0 =
      P.augLag ρ θ (seq 0).x (seq 0).z (seq 0).lam +
        (τ_z / 4) * ‖-(τ_z⁻¹) • ((seq 0).lam + θ • (seq 0).z)‖ ^ 2 :=
  rfl

/-- Evaluation of `BlockProblem.lyapunovSeq` at `k = j + 1`. -/
@[simp]
theorem BlockProblem.lyapunovSeq_succ (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) (j : ℕ) :
    P.lyapunovSeq ρ θ τ_x τ_z seq (j + 1) =
      P.lyapunov ρ θ τ_x τ_z
        (seq (j + 1)).x (seq (j + 1)).z (seq (j + 1)).lam (seq j).x (seq j).z :=
  rfl

/-- Lower bound `Φ̂ = inf_{x ∈ X} ∑ t, f_t(x_t)` for the Lyapunov sequence. -/
@[expose] def BlockProblem.lyapunovLowerBound (P : BlockProblem T n m) : ℝ :=
  sInf {v | ∃ x : BlockVec n, (∀ t, x t ∈ P.X t) ∧ v = ∑ t, P.f t (x t)}

/-- Definitional unfolding of `BlockProblem.lyapunovLowerBound`. -/
theorem BlockProblem.lyapunovLowerBound_def (P : BlockProblem T n m) :
    P.lyapunovLowerBound =
      sInf {v | ∃ x : BlockVec n, (∀ t, x t ∈ P.X t) ∧ v = ∑ t, P.f t (x t)} :=
  rfl

private theorem isCompact_feasibleBox (P : BlockProblem T n m) (hX : ∀ t, IsCompact (P.X t)) :
    IsCompact {y : BlockVec n | ∀ t, y t ∈ P.X t} := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ
    (fun t : Fin T ↦ EuclideanSpace ℝ (Fin (n t)))).toHomeomorph
  have hpi : IsCompact (Set.univ.pi P.X) := isCompact_univ_pi hX
  have him : e.symm '' Set.univ.pi P.X = {y : BlockVec n | ∀ t, y t ∈ P.X t} := by
    ext y
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩ t
      simpa [e] using hw t
    · intro hy
      refine ⟨e y, fun t ↦ by simpa [e] using hy t, e.symm_apply_apply y⟩
  rw [← him]
  exact hpi.image e.symm.continuous

private theorem continuousOn_sum_f (P : BlockProblem T n m)
    (hf : ∀ t, ContinuousOn (P.f t) (P.X t)) :
    ContinuousOn (fun y : BlockVec n ↦ ∑ t : Fin T, P.f t (y t))
      {y : BlockVec n | ∀ t, y t ∈ P.X t} := by
  have hterm : ∀ t : Fin T,
      ContinuousOn (fun y : BlockVec n ↦ P.f t (y t))
        {y : BlockVec n | ∀ s, y s ∈ P.X s} := by
    intro t
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun s : Fin T ↦ EuclideanSpace ℝ (Fin (n s)))
    have hproj : ContinuousOn (fun y : BlockVec n ↦ y t)
        {y : BlockVec n | ∀ s, y s ∈ P.X s} :=
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun s : Fin T ↦ EuclideanSpace ℝ (Fin (n s))) t).comp
        e.toContinuousLinearMap).continuous.continuousOn
    exact (hf t).comp hproj fun y hy ↦ hy t
  suffices h : ∀ s : Finset (Fin T),
      ContinuousOn (fun y : BlockVec n ↦ ∑ t ∈ s, P.f t (y t))
        {y : BlockVec n | ∀ t, y t ∈ P.X t} from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert t s hts ih =>
      simp only [Finset.sum_insert hts]
      exact (hterm t).add ih

/-- Compactness of `X_t` and continuity of `f_t` imply that `lyapunovLowerBound` is attained on
`X`. -/
theorem BlockProblem.exists_isMinOn_sum_f (P : BlockProblem T n m)
    (hX : ∀ t, (P.X t).Nonempty ∧ IsCompact (P.X t))
    (hf : ∀ t, ContinuousOn (P.f t) (P.X t)) :
    ∃ x : BlockVec n, (∀ t, x t ∈ P.X t) ∧ ∑ t, P.f t (x t) = P.lyapunovLowerBound := by
  let S : Set (BlockVec n) := {y : BlockVec n | ∀ t, y t ∈ P.X t}
  have hne : S.Nonempty := by
    choose x₀ hx₀ using fun t ↦ (hX t).1
    exact ⟨WithLp.toLp 2 x₀, fun t ↦ by simpa using hx₀ t⟩
  obtain ⟨xMin, hxMin, hmin⟩ :=
    (isCompact_feasibleBox P fun t ↦ (hX t).2).exists_isMinOn hne (continuousOn_sum_f P hf)
  refine ⟨xMin, hxMin, ?_⟩
  rw [BlockProblem.lyapunovLowerBound_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨∑ t, P.f t (xMin t), xMin, hxMin, rfl⟩ ?_
    rintro v ⟨y, hy, rfl⟩
    exact hmin hy
  · exact csInf_le ⟨∑ t, P.f t (xMin t), fun _ ⟨y, hy, hv⟩ ↦ hv ▸ hmin hy⟩
      ⟨xMin, hxMin, rfl⟩

/-- Every point `x` in the Cartesian box `∏ t, X_t` satisfies `P.lyapunovLowerBound ≤ ∑ t, f_t(x_t)`
under compactness of `X_t` and continuity of `f_t`. -/
theorem BlockProblem.sum_f_ge_lyapunovLowerBound_of_continuousOn (P : BlockProblem T n m)
    (hX : ∀ t, IsCompact (P.X t)) (hf : ∀ t, ContinuousOn (P.f t) (P.X t))
    {x : BlockVec n} (hx : ∀ t, x t ∈ P.X t) :
    P.lyapunovLowerBound ≤ ∑ t, P.f t (x t) := by
  let S : Set (BlockVec n) := {y : BlockVec n | ∀ t, y t ∈ P.X t}
  obtain ⟨xMin, _, hmin⟩ :=
    (isCompact_feasibleBox P hX).exists_isMinOn ⟨x, hx⟩ (continuousOn_sum_f P hf)
  rw [BlockProblem.lyapunovLowerBound_def]
  exact csInf_le ⟨∑ t, P.f t (xMin t), fun _ ⟨y, hy, hv⟩ ↦ hv ▸ hmin hy⟩ ⟨x, hx, rfl⟩

/-- Every point `x` in the Cartesian box `∏ t, X_t` satisfies `P.lyapunovLowerBound ≤ ∑ t, f_t(x_t)`
under compactness of `X_t` and `C²` regularity of `f_t`. -/
theorem BlockProblem.sum_f_ge_lyapunovLowerBound (P : BlockProblem T n m)
    (hX : ∀ t, IsCompact (P.X t)) (hf : ∀ t, ContDiff ℝ 2 (P.f t))
    {x : BlockVec n} (hx : ∀ t, x t ∈ P.X t) :
    P.lyapunovLowerBound ≤ ∑ t, P.f t (x t) :=
  P.sum_f_ge_lyapunovLowerBound_of_continuousOn hX
    (fun t ↦ (hf t).continuous.continuousOn) hx

/-- Under standing assumptions, `P.lyapunovLowerBound ≤ ∑ t, f_t(x_t)` for any `x` with
`∀ t, x t ∈ P.X t`. -/
theorem BlockProblem.HasStandingAssumptions.lyapunovLowerBound_le {P : BlockProblem T n m}
    (hP : P.HasStandingAssumptions) {x : BlockVec n} (hx : ∀ t, x t ∈ P.X t) :
    P.lyapunovLowerBound ≤ ∑ t, P.f t (x t) :=
  P.sum_f_ge_lyapunovLowerBound hP.isCompact_X hP.contDiff_f hx

end AlgorithmAndLyapunov

end

end Papers.arxiv_2112_09027
