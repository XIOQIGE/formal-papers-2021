module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2103_12172.CompactScheme

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Discrete Auxiliary Problem Solver via DST-I Decoupling and Wronskian Uniqueness

This module establishes the complete unconditional theory of the fourth-order discrete auxiliary
problem (AP) on Cartesian grids `Fin (M + 2) × Fin (N + 2)` under standard Lean axioms:
1. Homogeneous auxiliary boundary space `SatisfiesDiscreteAPBounds` (top/bottom Dirichlet conditions
   together with left/right fourth-order half-node Sommerfeld conditions), the discrete AP solution
   predicate `IsDiscreteAPSol`, and unconditional boundary satisfaction for grid functions vanishing
   on the outer boundary collar.
2. Vertical Discrete Sine Transform Type I (`dstOneMatrixC`) decoupling of the nine-point compact
   Helmholtz operator `compactHelmholtzLHS` and the fourth-order Sommerfeld operators
   `sommerfeldRight4` and `sommerfeldLeft4` into `N` independent one-dimensional horizontal
   tridiagonal boundary value problems `horizModeOp`.
3. Unconditional positivity and nonvanishing of the horizontal modal coefficients across the entire
   vertical Dirichlet spectrum `0 < σ_ℓ < 4`, discrete Wronskian injectivity and bijectivity of
   `horizModeOp` for every `h > 0` and real `k ≠ 0`, and construction of the linear discrete
   auxiliary Green operator `auxGreenOp` ($\mathcal{G}^{(h)}$) together with exterior-source
   nonvanishing response witnesses.

## Main declarations

* `Papers.arxiv_2103_12172.SatisfiesDiscreteAPBounds`,
  `Papers.arxiv_2103_12172.discreteAPBoundsSubmodule`,
  `Papers.arxiv_2103_12172.satisfiesDiscreteAPBounds_of_vanish_outer`,
  `Papers.arxiv_2103_12172.IsDiscreteAPSol`:
  homogeneous boundary space and solution predicate for the discrete auxiliary problem.
* `Papers.arxiv_2103_12172.dstOneMatrixC`,
  `Papers.arxiv_2103_12172.poissonTridiagEig_bounds`,
  `Papers.arxiv_2103_12172.vertSineModes`, `Papers.arxiv_2103_12172.fromVertSineModes`,
  `Papers.arxiv_2103_12172.vertSineTransformInt`:
  complex-lifted involutive DST-I transform, vertical eigenvalue bounds `0 < σ_ℓ < 4`, and modal
  synthesis/analysis operators.
* `Papers.arxiv_2103_12172.horizModeA`, `Papers.arxiv_2103_12172.horizModeB`,
  `Papers.arxiv_2103_12172.horizModeAlpha`, `Papers.arxiv_2103_12172.horizModeBeta`,
  `Papers.arxiv_2103_12172.horizModeOp`,
  `Papers.arxiv_2103_12172.isDiscreteAPSol_iff_horizModeOp`:
  one-dimensional horizontal tridiagonal mode operator and exact modal equivalence with the
  two-dimensional discrete auxiliary problem.
* `Papers.arxiv_2103_12172.discreteWronskian`,
  `Papers.arxiv_2103_12172.horizModeOp_injective`,
  `Papers.arxiv_2103_12172.horizModeOp_bijective`,
  `Papers.arxiv_2103_12172.horizModeEquiv`:
  discrete Wronskian conservation, boundary flux dissipation, and unconditional bijectivity of each
  horizontal mode operator.
* `Papers.arxiv_2103_12172.auxGreenOp`,
  `Papers.arxiv_2103_12172.satisfiesDiscreteAPBounds_auxGreenOp`,
  `Papers.arxiv_2103_12172.compactHelmholtzLHS_auxGreenOp`,
  `Papers.arxiv_2103_12172.isDiscreteAPSol_iff_eq_auxGreenOp`,
  `Papers.arxiv_2103_12172.auxGreenOp_compactHelmholtzLHS`,
  `Papers.arxiv_2103_12172.auxGreenOp_single_ne_zero`,
  `Papers.arxiv_2103_12172.exists_exterior_source_auxGreenOp_nonzero_on_adj_cols`,
  `Papers.arxiv_2103_12172.exists_exterior_source_auxGreenOp_nonzero_on_pair`:
  the discrete auxiliary Green operator $\mathcal{G}^{(h)}$, two-sided inverse identities, unique
  solvability, and exterior-source nonvanishing response on adjacent interior columns.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  * ``, ``, ``,
    ``, ``, ``,
    `` (lines 455--494): discrete auxiliary problem, homogeneous Dirichlet and
    Sommerfeld boundary conditions, unique solvability for arbitrary interior right-hand sides `g`,
    and inverse operator $\mathcal{G}^{(h)}$.
  * `` (line 906): decoupling of $\mathcal{G}^{(h)}$ into a vertical sine
    transform in the $y$-direction and one-dimensional tridiagonal solves in the $x$-direction.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2103_12172

/-! ### 1. Discrete Auxiliary Problem Boundary Space and Solution Predicate -/

@[simp]
private lemma halfNodeAvgX_zero {M N : ℕ} (m : Fin (M + 1)) (n : Fin (N + 2)) :
    halfNodeAvgX (0 : Fin (M + 2) × Fin (N + 2) → ℂ) m n = 0 := by
  simp [halfNodeAvgX_def]

private lemma halfNodeAvgX_add {M N : ℕ} (u v : Fin (M + 2) × Fin (N + 2) → ℂ)
    (m : Fin (M + 1)) (n : Fin (N + 2)) :
    halfNodeAvgX (u + v) m n = halfNodeAvgX u m n + halfNodeAvgX v m n := by
  simp only [halfNodeAvgX_def, Pi.add_apply]; ring

private lemma halfNodeAvgX_smul {M N : ℕ} (c : ℂ) (u : Fin (M + 2) × Fin (N + 2) → ℂ)
    (m : Fin (M + 1)) (n : Fin (N + 2)) :
    halfNodeAvgX (c • u) m n = c * halfNodeAvgX u m n := by
  simp only [halfNodeAvgX_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Zero grid function satisfies the homogeneous right fourth-order Sommerfeld condition. -/
@[simp]
theorem sommerfeldRight4_zero {M N : ℕ} (h : ℝ) (k : ℂ) :
    sommerfeldRight4 h k (0 : Fin (M + 2) × Fin (N + 2) → ℂ) = 0 := by
  ext n; simp [sommerfeldRight4_def]

/-- Additivity of the right fourth-order Sommerfeld boundary operator. -/
@[simp]
theorem sommerfeldRight4_add {M N : ℕ} (h : ℝ) (k : ℂ)
    (u v : Fin (M + 2) × Fin (N + 2) → ℂ) :
    sommerfeldRight4 h k (u + v) = sommerfeldRight4 h k u + sommerfeldRight4 h k v := by
  ext n
  simp only [sommerfeldRight4_def, halfNodeAvgX_add, Pi.add_apply]
  ring

/-- Scalar homogeneity of the right fourth-order Sommerfeld boundary operator. -/
@[simp]
theorem sommerfeldRight4_smul {M N : ℕ} (h : ℝ) (k c : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    sommerfeldRight4 h k (c • u) = c • sommerfeldRight4 h k u := by
  ext n
  simp only [sommerfeldRight4_def, halfNodeAvgX_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Zero grid function satisfies the homogeneous left fourth-order Sommerfeld condition. -/
@[simp]
theorem sommerfeldLeft4_zero {M N : ℕ} (h : ℝ) (k : ℂ) :
    sommerfeldLeft4 h k (0 : Fin (M + 2) × Fin (N + 2) → ℂ) = 0 := by
  ext n; simp [sommerfeldLeft4_def]

/-- Additivity of the left fourth-order Sommerfeld boundary operator. -/
@[simp]
theorem sommerfeldLeft4_add {M N : ℕ} (h : ℝ) (k : ℂ)
    (u v : Fin (M + 2) × Fin (N + 2) → ℂ) :
    sommerfeldLeft4 h k (u + v) = sommerfeldLeft4 h k u + sommerfeldLeft4 h k v := by
  ext n
  simp only [sommerfeldLeft4_def, halfNodeAvgX_add, Pi.add_apply]
  ring

/-- Scalar homogeneity of the left fourth-order Sommerfeld boundary operator. -/
@[simp]
theorem sommerfeldLeft4_smul {M N : ℕ} (h : ℝ) (k c : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    sommerfeldLeft4 h k (c • u) = c • sommerfeldLeft4 h k u := by
  ext n
  simp only [sommerfeldLeft4_def, halfNodeAvgX_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Homogeneous boundary conditions for the discrete auxiliary problem on
`Fin (M + 2) × Fin (N + 2)`: top and bottom Dirichlet conditions `u(m, 0) = u(m, N + 1) = 0`
together with fourth-order right and left Sommerfeld conditions `sommerfeldRight4 h k u = 0` and
`sommerfeldLeft4 h k u = 0`. -/
def SatisfiesDiscreteAPBounds {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) : Prop :=
  (∀ m : Fin (M + 2), u (m, 0) = 0) ∧
    (∀ m : Fin (M + 2), u (m, Fin.last (N + 1)) = 0) ∧
    sommerfeldRight4 h k u = 0 ∧
    sommerfeldLeft4 h k u = 0

/-- Definitional unfolding of `SatisfiesDiscreteAPBounds`. -/
theorem satisfiesDiscreteAPBounds_def {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    SatisfiesDiscreteAPBounds h k u =
      ((∀ m : Fin (M + 2), u (m, 0) = 0) ∧
        (∀ m : Fin (M + 2), u (m, Fin.last (N + 1)) = 0) ∧
        sommerfeldRight4 h k u = 0 ∧
        sommerfeldLeft4 h k u = 0) :=
  by rfl

/-- Logical equivalence unfolding of `SatisfiesDiscreteAPBounds`. -/
@[grind =]
theorem satisfiesDiscreteAPBounds_iff {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    SatisfiesDiscreteAPBounds h k u ↔
      (∀ m : Fin (M + 2), u (m, 0) = 0) ∧
        (∀ m : Fin (M + 2), u (m, Fin.last (N + 1)) = 0) ∧
        sommerfeldRight4 h k u = 0 ∧
        sommerfeldLeft4 h k u = 0 :=
  by rfl

/-- The identically zero grid function satisfies `SatisfiesDiscreteAPBounds`. -/
@[simp]
theorem satisfiesDiscreteAPBounds_zero {M N : ℕ} (h : ℝ) (k : ℂ) :
    SatisfiesDiscreteAPBounds h k (0 : Fin (M + 2) × Fin (N + 2) → ℂ) := by
  simp [SatisfiesDiscreteAPBounds]

/-- Closure of `SatisfiesDiscreteAPBounds` under pointwise addition. -/
theorem SatisfiesDiscreteAPBounds.add {M N : ℕ} {h : ℝ} {k : ℂ}
    {u v : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hu : SatisfiesDiscreteAPBounds h k u) (hv : SatisfiesDiscreteAPBounds h k v) :
    SatisfiesDiscreteAPBounds h k (u + v) := by
  rcases hu with ⟨hu0, huN, huR, huL⟩
  rcases hv with ⟨hv0, hvN, hvR, hvL⟩
  refine ⟨fun m ↦ by simp [hu0 m, hv0 m], fun m ↦ by simp [huN m, hvN m], ?_, ?_⟩
  · rw [sommerfeldRight4_add, huR, hvR, add_zero]
  · rw [sommerfeldLeft4_add, huL, hvL, add_zero]

/-- Closure of `SatisfiesDiscreteAPBounds` under scalar multiplication. -/
theorem SatisfiesDiscreteAPBounds.smul {M N : ℕ} {h : ℝ} {k : ℂ} (c : ℂ)
    {u : Fin (M + 2) × Fin (N + 2) → ℂ} (hu : SatisfiesDiscreteAPBounds h k u) :
    SatisfiesDiscreteAPBounds h k (c • u) := by
  rcases hu with ⟨hu0, huN, huR, huL⟩
  refine ⟨fun m ↦ by simp [hu0 m], fun m ↦ by simp [huN m], ?_, ?_⟩
  · rw [sommerfeldRight4_smul, huR, smul_zero]
  · rw [sommerfeldLeft4_smul, huL, smul_zero]

/-- Closure of `SatisfiesDiscreteAPBounds` under subtraction. -/
theorem SatisfiesDiscreteAPBounds.sub {M N : ℕ} {h : ℝ} {k : ℂ}
    {u v : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hu : SatisfiesDiscreteAPBounds h k u) (hv : SatisfiesDiscreteAPBounds h k v) :
    SatisfiesDiscreteAPBounds h k (u - v) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ v]
  exact hu.add (hv.smul (-1))

/-- The `ℂ`-submodule of grid functions satisfying the homogeneous discrete auxiliary problem
boundary conditions. -/
noncomputable def discreteAPBoundsSubmodule (M N : ℕ) (h : ℝ) (k : ℂ) :
    Submodule ℂ (Fin (M + 2) × Fin (N + 2) → ℂ) where
  carrier := {u | SatisfiesDiscreteAPBounds h k u}
  zero_mem' := satisfiesDiscreteAPBounds_zero h k
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

/-- Definitional unfolding of `discreteAPBoundsSubmodule` membership. -/
@[simp, grind =]
theorem mem_discreteAPBoundsSubmodule {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    u ∈ discreteAPBoundsSubmodule M N h k ↔ SatisfiesDiscreteAPBounds h k u :=
  by rfl

/-- Unconditional boundary-membership lemma for Ryaben'kii difference potentials: any grid function
`u` on `Fin (M + 2) × Fin (N + 2)` that vanishes on the two leftmost columns (`m ≤ 1`), the two
rightmost columns (`M ≤ m`), and the bottom/top rows (`n = 0` or `n = N + 1`) automatically
satisfies `SatisfiesDiscreteAPBounds h k u` for every `h` and `k`. -/
theorem satisfiesDiscreteAPBounds_of_vanish_outer {M N : ℕ} (h : ℝ) (k : ℂ)
    {u : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hx : ∀ (m : Fin (M + 2)) (n : Fin (N + 2)), m.1 ≤ 1 ∨ M ≤ m.1 → u (m, n) = 0)
    (hy : ∀ (m : Fin (M + 2)) (n : Fin (N + 2)),
      n = 0 ∨ n = Fin.last (N + 1) → u (m, n) = 0) :
    SatisfiesDiscreteAPBounds h k u := by
  refine ⟨fun m ↦ hy m 0 (Or.inl rfl), fun m ↦ hy m (Fin.last (N + 1)) (Or.inr rfl), ?_, ?_⟩
  · ext n
    have hm1 : ∀ n', u (Fin.last (M + 1), n') = 0 := fun n' ↦ hx _ n' (Or.inr (by simp))
    have hm0 : ∀ n', u ((Fin.last M).castSucc, n') = 0 := fun n' ↦ hx _ n' (Or.inr (by simp))
    have havg : ∀ n', halfNodeAvgX u (Fin.last M) n' = 0 := fun n' ↦ by
      rw [halfNodeAvgX_def, Fin.succ_last, hm1, hm0, add_zero, zero_div]
    simp only [sommerfeldRight4_def, hm1, hm0, havg, Pi.zero_apply]
    ring
  · ext n
    have hm0 : ∀ n', u (0, n') = 0 := fun n' ↦ hx _ n' (Or.inl (by simp))
    have hm1 : ∀ n', u (Fin.succ 0, n') = 0 := fun n' ↦ hx _ n' (Or.inl (by simp))
    have havg : ∀ n', halfNodeAvgX u 0 n' = 0 := fun n' ↦ by
      rw [halfNodeAvgX_def]
      change (u (Fin.succ 0, n') + u (0, n')) / 2 = 0
      rw [hm1, hm0, add_zero, zero_div]
    simp only [sommerfeldLeft4_def, hm0, hm1, havg, Pi.zero_apply]
    ring

/-- Solution predicate for the discrete auxiliary problem $\mathcal{L}^{(h)} u = g$ on
`Fin (M + 2) × Fin (N + 2)` subject to homogeneous Dirichlet top/bottom and fourth-order
left/right Sommerfeld boundary conditions. -/
def IsDiscreteAPSol {M N : ℕ} (h : ℝ) (k : ℂ) (g : Fin M × Fin N → ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) : Prop :=
  SatisfiesDiscreteAPBounds h k u ∧ compactHelmholtzLHS h k u = g

/-- Definitional unfolding of `IsDiscreteAPSol`. -/
theorem isDiscreteAPSol_def {M N : ℕ} (h : ℝ) (k : ℂ) (g : Fin M × Fin N → ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    IsDiscreteAPSol h k g u =
      (SatisfiesDiscreteAPBounds h k u ∧ compactHelmholtzLHS h k u = g) :=
  by rfl

/-- Logical equivalence unfolding of `IsDiscreteAPSol`. -/
@[grind =]
theorem isDiscreteAPSol_iff {M N : ℕ} (h : ℝ) (k : ℂ) (g : Fin M × Fin N → ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    IsDiscreteAPSol h k g u ↔
      SatisfiesDiscreteAPBounds h k u ∧ compactHelmholtzLHS h k u = g :=
  by rfl

/-- Zero solves the homogeneous discrete auxiliary problem (`g = 0`). -/
@[simp]
theorem isDiscreteAPSol_zero {M N : ℕ} (h : ℝ) (k : ℂ) :
    IsDiscreteAPSol h k (0 : Fin M × Fin N → ℂ) (0 : Fin (M + 2) × Fin (N + 2) → ℂ) := by
  exact ⟨satisfiesDiscreteAPBounds_zero h k, compactHelmholtzLHS_zero h k⟩

/-! ### 2. Complex-Lifted Orthonormal DST-I and Vertical Eigenvalue Bounds -/

/-- Complex-lifted `N × N` orthonormal Discrete Sine Transform Type I (DST-I) matrix
`dstOneMatrixC N = (Matrix.dstOneMatrix N).map Complex.ofReal`. -/
noncomputable def dstOneMatrixC (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.dstOneMatrix N).map Complex.ofReal

/-- Definitional unfolding of `dstOneMatrixC`. -/
theorem dstOneMatrixC_def (N : ℕ) :
    dstOneMatrixC N = (Matrix.dstOneMatrix N).map Complex.ofReal :=
  by rfl

/-- Entry formula for `dstOneMatrixC`. -/
@[simp, grind =]
theorem dstOneMatrixC_apply (N : ℕ) (i j : Fin N) :
    dstOneMatrixC N i j = (Matrix.dstOneMatrix N i j : ℂ) :=
  by rfl

/-- `dstOneMatrixC N` is complex-symmetric. -/
theorem isSymm_dstOneMatrixC (N : ℕ) : (dstOneMatrixC N).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [dstOneMatrixC_apply, (Matrix.isSymm_dstOneMatrix N).apply]

/-- `dstOneMatrixC N` is an involution: `dstOneMatrixC N * dstOneMatrixC N = 1`. -/
@[simp]
theorem dstOneMatrixC_mul_self (N : ℕ) : dstOneMatrixC N * dstOneMatrixC N = 1 := by
  ext i j
  have h := congr_fun (congr_fun (Matrix.dstOneMatrix_mul_self N) i) j
  simp only [Matrix.mul_apply, Matrix.one_apply, dstOneMatrixC_apply] at h ⊢
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero] using congr_arg Complex.ofReal h

/-- Applying `dstOneMatrixC N` twice to any vector `w : Fin N → ℂ` recovers `w`. -/
theorem dstOneMatrixC_mulVec_mulVec (N : ℕ) (w : Fin N → ℂ) :
    dstOneMatrixC N *ᵥ (dstOneMatrixC N *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, dstOneMatrixC_mul_self, Matrix.one_mulVec]

/-- Involutive inversion equivalence for `dstOneMatrixC N *ᵥ ·`. -/
theorem dstOneMatrixC_mulVec_eq_iff (N : ℕ) (v w : Fin N → ℂ) :
    dstOneMatrixC N *ᵥ v = w ↔ v = dstOneMatrixC N *ᵥ w := by
  constructor
  · rintro rfl; rw [dstOneMatrixC_mulVec_mulVec]
  · rintro rfl; rw [dstOneMatrixC_mulVec_mulVec]

/-- Kernel triviality of `dstOneMatrixC N *ᵥ ·`. -/
@[simp]
theorem dstOneMatrixC_mulVec_eq_zero_iff (N : ℕ) (v : Fin N → ℂ) :
    dstOneMatrixC N *ᵥ v = 0 ↔ v = 0 := by
  rw [dstOneMatrixC_mulVec_eq_iff, Matrix.mulVec_zero]

/-- Every entry in column `0` (the fundamental discrete sine mode) of `dstOneMatrixC N` is strictly
nonzero because `sin(((n + 1) π) / (N + 1)) > 0` for all `n : Fin N`. -/
theorem dstOneMatrixC_col_zero_ne_zero {N : ℕ} (hN : 1 ≤ N) (n : Fin N) :
    dstOneMatrixC N n ⟨0, hN⟩ ≠ 0 := by
  rw [dstOneMatrixC_apply, Complex.ofReal_ne_zero, Matrix.dstOneMatrix_apply,
    Matrix.discreteSineMode_apply]
  simp only [zero_add, mul_one]
  have hsqrt : 0 < Real.sqrt (2 / ((N : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hθ0 : 0 < ((n.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1) := by positivity
  have hθpi : ((n.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hn : ((n.1 + 1 : ℕ) : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ n.isLt
    nlinarith [Real.pi_pos]
  exact (mul_pos hsqrt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi)).ne'

/-- Upper bound `poissonTridiagEig N ℓ < 4` for every 1D Dirichlet Laplacian eigenvalue. -/
theorem poissonTridiagEig_lt_four (N : ℕ) (ℓ : Fin N) :
    Matrix.poissonTridiagEig N ℓ < 4 := by
  rw [Matrix.poissonTridiagEig_eq_two_sub_two_cos]
  let θ : ℝ := ((ℓ.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθpi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hℓ : (ℓ.1 : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ ℓ.isLt
    nlinarith [Real.pi_pos]
  have hcos : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθpi
  change 2 - 2 * Real.cos θ < 4
  linarith

/-- Sharp two-sided spectral enclosure `0 < σ_ℓ < 4` for every vertical sine mode `ℓ : Fin N`. -/
theorem poissonTridiagEig_bounds (N : ℕ) (ℓ : Fin N) :
    0 < Matrix.poissonTridiagEig N ℓ ∧ Matrix.poissonTridiagEig N ℓ < 4 :=
  ⟨Matrix.poissonTridiagEig_pos N ℓ, poissonTridiagEig_lt_four N ℓ⟩

private lemma vertDiff2_eq_neg_poissonTridiag_mulVec {N : ℕ} {w : Fin (N + 2) → ℂ}
    (hw0 : w 0 = 0) (hwN : w (Fin.last (N + 1)) = 0) (n : Fin N) :
    w n.succ.succ - 2 * w n.succ.castSucc + w n.castSucc.castSucc =
      -(((Matrix.poissonTridiag N).map Complex.ofReal *ᵥ fun j : Fin N ↦ w j.succ.castSucc) n) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.poissonTridiag_apply]
  have hpt : ∀ j : Fin N,
      ((if n.1 = j.1 then (2 : ℝ)
        else if n.1 + 1 = j.1 ∨ j.1 + 1 = n.1 then -1 else 0 : ℝ) : ℂ) * w j.succ.castSucc =
      (if j = n then 2 * w n.succ.castSucc else 0) -
        (if n.1 + 1 = j.1 then w j.succ.castSucc else 0) -
        (if j.1 + 1 = n.1 then w j.succ.castSucc else 0) := fun j ↦ by
    by_cases h1 : n.1 = j.1
    · have hjn : j = n := Fin.ext h1.symm
      subst hjn
      simp
    · have hjn : j ≠ n := fun h ↦ h1 (congr_arg Fin.val h).symm
      by_cases h2 : n.1 + 1 = j.1
      · have h3 : ¬ (j.1 + 1 = n.1) := by omega
        simp [h1, hjn, h2, h3]
      · by_cases h3 : j.1 + 1 = n.1 <;> simp [h1, hjn, h2, h3]
  simp_rw [hpt, Finset.sum_sub_distrib]
  have hs0 : (∑ j : Fin N, if j = n then 2 * w n.succ.castSucc else 0) =
      2 * w n.succ.castSucc := by simp
  have hs1 : (∑ j : Fin N, if n.1 + 1 = j.1 then w j.succ.castSucc else 0) = w n.succ.succ := by
    by_cases hn : n.1 + 1 < N
    · let j₁ : Fin N := ⟨n.1 + 1, hn⟩
      have hpt1 : ∀ j : Fin N,
          (if n.1 + 1 = j.1 then w j.succ.castSucc else 0) =
            if j = j₁ then w n.succ.succ else 0 := fun j ↦ by
        by_cases hj : j = j₁
        · subst hj
          have heq : j₁.succ.castSucc = n.succ.succ := Fin.ext (by simp [j₁, Fin.val_succ])
          have hval : n.1 + 1 = j₁.1 := rfl
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hval).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), heq]
        · have hne : n.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [hj, hne]
      simp_rw [hpt1]; simp
    · have h0 : ∀ j : Fin N, (if n.1 + 1 = j.1 then w j.succ.castSucc else 0) = 0 := fun j ↦ by
        simp [show n.1 + 1 ≠ j.1 by omega]
      have hlast : n.succ.succ = Fin.last (N + 1) :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      simp_rw [h0]; simp [hlast, hwN]
  have hs2 : (∑ j : Fin N, if j.1 + 1 = n.1 then w j.succ.castSucc else 0) =
      w n.castSucc.castSucc := by
    by_cases hn0 : n.1 = 0
    · have h0 : ∀ j : Fin N, (if j.1 + 1 = n.1 then w j.succ.castSucc else 0) = 0 := fun j ↦ by
        simp [show j.1 + 1 ≠ n.1 by omega]
      have hzero : n.castSucc.castSucc = 0 := Fin.ext (by simp [hn0])
      simp_rw [h0]; simp [hzero, hw0]
    · let j₀ : Fin N := ⟨n.1 - 1, by omega⟩
      have hpt2 : ∀ j : Fin N,
          (if j.1 + 1 = n.1 then w j.succ.castSucc else 0) =
            if j = j₀ then w n.castSucc.castSucc else 0 := fun j ↦ by
        by_cases hj : j = j₀
        · subst hj
          have heq : j₀.succ.castSucc = n.castSucc.castSucc :=
            Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ, j₀]; omega)
          have hval : j₀.1 + 1 = n.1 := by dsimp [j₀]; omega
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hval).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), heq]
        · have hne : j.1 + 1 ≠ n.1 := fun h ↦ hj (Fin.ext (by dsimp [j₀]; omega))
          simp [hj, hne]
      simp_rw [hpt2]; simp
  rw [hs0, hs1, hs2]; ring

private lemma dstOneMatrixC_mulVec_vertDiff2 {N : ℕ} {w : Fin (N + 2) → ℂ}
    (hw0 : w 0 = 0) (hwN : w (Fin.last (N + 1)) = 0) (ℓ : Fin N) :
    (dstOneMatrixC N *ᵥ fun n : Fin N ↦
        w n.succ.succ - 2 * w n.succ.castSucc + w n.castSucc.castSucc) ℓ =
      -(Matrix.poissonTridiagEig N ℓ : ℂ) *
        (dstOneMatrixC N *ᵥ fun n : Fin N ↦ w n.succ.castSucc) ℓ := by
  have hvec : (fun n : Fin N ↦ w n.succ.succ - 2 * w n.succ.castSucc + w n.castSucc.castSucc) =
      -((Matrix.poissonTridiag N).map Complex.ofReal *ᵥ fun j : Fin N ↦ w j.succ.castSucc) := by
    ext n; exact vertDiff2_eq_neg_poissonTridiag_mulVec hw0 hwN n
  have hTC : (Matrix.poissonTridiag N).map Complex.ofReal =
      dstOneMatrixC N * Matrix.diagonal (fun r : Fin N ↦ (Matrix.poissonTridiagEig N r : ℂ)) *
        dstOneMatrixC N := by
    ext i j
    have h := congr_fun (congr_fun (Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal N) i) j
    simp only [Matrix.map_apply, Matrix.mul_apply, dstOneMatrixC_apply,
      Matrix.diagonal_apply] at h ⊢
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
      Complex.ofReal_zero] using congr_arg Complex.ofReal h
  have hmul : dstOneMatrixC N * (Matrix.poissonTridiag N).map Complex.ofReal =
      Matrix.diagonal (fun r : Fin N ↦ (Matrix.poissonTridiagEig N r : ℂ)) * dstOneMatrixC N := by
    rw [hTC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, dstOneMatrixC_mul_self, Matrix.one_mul]
  rw [hvec, Matrix.mulVec_neg, Pi.neg_apply, Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, neg_mul]

/-! ### 3. Vertical Sine Modal Profiles and Horizontal Tridiagonal Mode Operator -/

/-- Vertical DST-I modal profiles `û ℓ m` of a grid function `u : Fin (M + 2) × Fin (N + 2) → ℂ`
across the `N` interior rows `n.succ.castSucc`. -/
noncomputable def vertSineModes {M N : ℕ} (u : Fin (M + 2) × Fin (N + 2) → ℂ)
    (ℓ : Fin N) (m : Fin (M + 2)) : ℂ :=
  (dstOneMatrixC N *ᵥ fun n : Fin N ↦ u (m, n.succ.castSucc)) ℓ

/-- Definitional unfolding of `vertSineModes`. -/
theorem vertSineModes_def {M N : ℕ} (u : Fin (M + 2) × Fin (N + 2) → ℂ)
    (ℓ : Fin N) (m : Fin (M + 2)) :
    vertSineModes u ℓ m = (dstOneMatrixC N *ᵥ fun n : Fin N ↦ u (m, n.succ.castSucc)) ℓ :=
  by rfl

/-- Synthesis of a grid function on `Fin (M + 2) × Fin (N + 2)` with zero bottom/top rows from
vertical DST-I modal profiles `uHat : Fin N → Fin (M + 2) → ℂ`. -/
noncomputable def fromVertSineModes {M N : ℕ}
    (uHat : Fin N → Fin (M + 2) → ℂ) : Fin (M + 2) × Fin (N + 2) → ℂ :=
  fun p ↦
    if hn : 1 ≤ p.2.1 ∧ p.2.1 ≤ N then
      (dstOneMatrixC N *ᵥ fun ℓ : Fin N ↦ uHat ℓ p.1) ⟨p.2.1 - 1, by omega⟩
    else 0

/-- Definitional unfolding of `fromVertSineModes`. -/
theorem fromVertSineModes_def {M N : ℕ} (uHat : Fin N → Fin (M + 2) → ℂ)
    (p : Fin (M + 2) × Fin (N + 2)) :
    fromVertSineModes uHat p =
      if hn : 1 ≤ p.2.1 ∧ p.2.1 ≤ N then
        (dstOneMatrixC N *ᵥ fun ℓ : Fin N ↦ uHat ℓ p.1) ⟨p.2.1 - 1, by omega⟩
      else 0 :=
  by rfl

/-- `fromVertSineModes uHat` vanishes on the bottom boundary row `n = 0`. -/
@[simp]
theorem fromVertSineModes_zero_right {M N : ℕ} (uHat : Fin N → Fin (M + 2) → ℂ)
    (m : Fin (M + 2)) :
    fromVertSineModes uHat (m, 0) = 0 := by
  simp [fromVertSineModes_def]

/-- `fromVertSineModes uHat` vanishes on the top boundary row `n = Fin.last (N + 1)`. -/
@[simp]
theorem fromVertSineModes_last_right {M N : ℕ} (uHat : Fin N → Fin (M + 2) → ℂ)
    (m : Fin (M + 2)) :
    fromVertSineModes uHat (m, Fin.last (N + 1)) = 0 := by
  simp [fromVertSineModes_def]

/-- Evaluation of `fromVertSineModes uHat` on an interior row `n.succ.castSucc`. -/
theorem fromVertSineModes_succ_castSucc {M N : ℕ} (uHat : Fin N → Fin (M + 2) → ℂ)
    (m : Fin (M + 2)) (n : Fin N) :
    fromVertSineModes uHat (m, n.succ.castSucc) =
      (dstOneMatrixC N *ᵥ fun ℓ : Fin N ↦ uHat ℓ m) n := by
  have hn : 1 ≤ (n.succ.castSucc : Fin (N + 2)).1 ∧ (n.succ.castSucc : Fin (N + 2)).1 ≤ N := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    exact ⟨by omega, by omega⟩
  rw [fromVertSineModes_def]
  split_ifs with h2
  · rfl
  · exact (h2 hn).elim

/-- Simp-normal evaluation of `fromVertSineModes uHat` on `n.castSucc.succ`. -/
@[simp]
theorem fromVertSineModes_castSucc_succ {M N : ℕ} (uHat : Fin N → Fin (M + 2) → ℂ)
    (m : Fin (M + 2)) (n : Fin N) :
    fromVertSineModes uHat (m, n.castSucc.succ) =
      (dstOneMatrixC N *ᵥ fun ℓ : Fin N ↦ uHat ℓ m) n := by
  rw [← Fin.castSucc_succ, fromVertSineModes_succ_castSucc]

/-- `vertSineModes` is a left inverse to `fromVertSineModes` for every modal profile `uHat`. -/
@[simp]
theorem vertSineModes_fromVertSineModes {M N : ℕ} (uHat : Fin N → Fin (M + 2) → ℂ) :
    vertSineModes (fromVertSineModes uHat) = uHat := by
  ext ℓ m
  rw [vertSineModes_def]
  simp only [fromVertSineModes_succ_castSucc]
  exact congr_fun (dstOneMatrixC_mulVec_mulVec N (fun r ↦ uHat r m)) ℓ

/-- `fromVertSineModes` reconstructs any grid function `u` that vanishes on rows `0` and `N + 1`. -/
theorem fromVertSineModes_vertSineModes {M N : ℕ} {u : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hu0 : ∀ m : Fin (M + 2), u (m, 0) = 0)
    (huN : ∀ m : Fin (M + 2), u (m, Fin.last (N + 1)) = 0) :
    fromVertSineModes (vertSineModes u) = u := by
  ext ⟨m, n'⟩
  by_cases hn : 1 ≤ n'.1 ∧ n'.1 ≤ N
  · let n : Fin N := ⟨n'.1 - 1, by omega⟩
    have hn' : n' = n.succ.castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ, n]; omega)
    rw [hn', fromVertSineModes_succ_castSucc]
    exact congr_fun (dstOneMatrixC_mulVec_mulVec N (fun r : Fin N ↦ u (m, r.succ.castSucc))) n
  · rw [fromVertSineModes_def, dite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]
    have hbd : n'.1 = 0 ∨ n'.1 = N + 1 := by omega
    rcases hbd with h0 | hlast
    · rw [show n' = 0 from Fin.ext h0, hu0 m]
    · rw [show n' = Fin.last (N + 1) from Fin.ext hlast, huN m]

/-- `fromVertSineModes` bundled as a `ℂ`-linear map. -/
noncomputable def fromVertSineModesLinearMap (M N : ℕ) :
    (Fin N → Fin (M + 2) → ℂ) →ₗ[ℂ] (Fin (M + 2) × Fin (N + 2) → ℂ) where
  toFun := fromVertSineModes
  map_add' uHat vHat := by
    ext p
    simp only [fromVertSineModes_def, Pi.add_apply]
    split_ifs with hn
    · change (dstOneMatrixC N *ᵥ ((fun ℓ ↦ uHat ℓ p.1) + (fun ℓ ↦ vHat ℓ p.1))) _ = _
      rw [Matrix.mulVec_add, Pi.add_apply]
    · simp
  map_smul' c uHat := by
    ext p
    simp only [fromVertSineModes_def, Pi.smul_apply, RingHom.id_apply]
    split_ifs with hn
    · change (dstOneMatrixC N *ᵥ (c • fun ℓ ↦ uHat ℓ p.1)) _ = _
      rw [Matrix.mulVec_smul, Pi.smul_apply]
    · simp

/-- Vertical DST-I transform on interior grid functions `g : Fin M × Fin N → ℂ`. -/
noncomputable def vertSineTransformInt {M N : ℕ} (g : Fin M × Fin N → ℂ)
    (ℓ : Fin N) (m : Fin M) : ℂ :=
  (dstOneMatrixC N *ᵥ fun n : Fin N ↦ g (m, n)) ℓ

/-- Definitional unfolding of `vertSineTransformInt`. -/
theorem vertSineTransformInt_def {M N : ℕ} (g : Fin M × Fin N → ℂ) (ℓ : Fin N) (m : Fin M) :
    vertSineTransformInt g ℓ m = (dstOneMatrixC N *ᵥ fun n : Fin N ↦ g (m, n)) ℓ :=
  by rfl

/-- `vertSineTransformInt` bundled as a `ℂ`-linear map. -/
noncomputable def vertSineTransformIntLinearMap (M N : ℕ) :
    (Fin M × Fin N → ℂ) →ₗ[ℂ] (Fin N → Fin M → ℂ) where
  toFun := vertSineTransformInt
  map_add' f g := by
    ext ℓ m
    change (dstOneMatrixC N *ᵥ ((fun n ↦ f (m, n)) + (fun n ↦ g (m, n)))) ℓ = _
    rw [Matrix.mulVec_add, Pi.add_apply]; rfl
  map_smul' c g := by
    ext ℓ m
    change (dstOneMatrixC N *ᵥ (c • fun n ↦ g (m, n))) ℓ = _
    rw [Matrix.mulVec_smul, Pi.smul_apply]; rfl

/-- Injectivity of `vertSineTransformInt` via involutivity of `dstOneMatrixC N`. -/
theorem vertSineTransformInt_injective (M N : ℕ) :
    Function.Injective (vertSineTransformInt (M := M) (N := N)) := by
  intro f g hfg
  ext ⟨m, n⟩
  have hm : dstOneMatrixC N *ᵥ (fun r ↦ f (m, r)) = dstOneMatrixC N *ᵥ (fun r ↦ g (m, r)) := by
    ext ℓ; exact congr_fun (congr_fun hfg ℓ) m
  have heq := congr_arg (dstOneMatrixC N *ᵥ ·) hm
  rw [dstOneMatrixC_mulVec_mulVec, dstOneMatrixC_mulVec_mulVec] at heq
  exact congr_fun heq n

/-- Second-difference coefficient `A = h⁻² * (1 - σ / 6 + k² h² / 12)` of the 1D horizontal
tridiagonal mode operator at vertical eigenvalue `σ`. -/
noncomputable def horizModeA (h k σ : ℝ) : ℝ :=
  h⁻¹ ^ 2 * (1 - σ / 6 + k ^ 2 * h ^ 2 / 12)

/-- Definitional unfolding of `horizModeA`. -/
theorem horizModeA_def (h k σ : ℝ) :
    horizModeA h k σ = h⁻¹ ^ 2 * (1 - σ / 6 + k ^ 2 * h ^ 2 / 12) :=
  by rfl

/-- Zero-order coefficient `B = -σ / h² + k² * (1 - σ / 12)` of the 1D horizontal tridiagonal mode
operator at vertical eigenvalue `σ`. -/
noncomputable def horizModeB (h k σ : ℝ) : ℝ :=
  -σ / h ^ 2 + k ^ 2 * (1 - σ / 12)

/-- Definitional unfolding of `horizModeB`. -/
theorem horizModeB_def (h k σ : ℝ) :
    horizModeB h k σ = -σ / h ^ 2 + k ^ 2 * (1 - σ / 12) :=
  by rfl

/-- Difference weight `α = h⁻¹ * (1 - σ / 24 + k² h² / 24)` in the modal Sommerfeld boundary
conditions at vertical eigenvalue `σ`. -/
noncomputable def horizModeAlpha (h k σ : ℝ) : ℝ :=
  h⁻¹ * (1 - σ / 24 + k ^ 2 * h ^ 2 / 24)

/-- Definitional unfolding of `horizModeAlpha`. -/
theorem horizModeAlpha_def (h k σ : ℝ) :
    horizModeAlpha h k σ = h⁻¹ * (1 - σ / 24 + k ^ 2 * h ^ 2 / 24) :=
  by rfl

/-- Half-node average weight `β = k * (1 - σ / 8 + k² h² / 8)` in the modal Sommerfeld boundary
conditions at vertical eigenvalue `σ`. -/
noncomputable def horizModeBeta (h k σ : ℝ) : ℝ :=
  k * (1 - σ / 8 + k ^ 2 * h ^ 2 / 8)

/-- Definitional unfolding of `horizModeBeta`. -/
theorem horizModeBeta_def (h k σ : ℝ) :
    horizModeBeta h k σ = k * (1 - σ / 8 + k ^ 2 * h ^ 2 / 8) :=
  by rfl

/-- One-dimensional horizontal tridiagonal mode operator
`horizModeOp M h k σ : (Fin (M + 2) → ℂ) →ₗ[ℂ] (Fin M → ℂ) × ℂ × ℂ` mapping a horizontal profile
`v : Fin (M + 2) → ℂ` to its `M` interior equations
`A * (v_{m+2} - 2 v_{m+1} + v_m) + B * v_{m+1}`, right Sommerfeld residual
`α * (v_{M+1} - v_M) + i β * (v_{M+1} + v_M) / 2`, and left Sommerfeld residual
`α * (v_1 - v_0) - i β * (v_1 + v_0) / 2`. -/
noncomputable def horizModeOp (M : ℕ) (h k σ : ℝ) :
    (Fin (M + 2) → ℂ) →ₗ[ℂ] (Fin M → ℂ) × ℂ × ℂ where
  toFun v :=
    (fun m : Fin M ↦
        (horizModeA h k σ : ℂ) *
            (v m.succ.succ - 2 * v m.succ.castSucc + v m.castSucc.castSucc) +
          (horizModeB h k σ : ℂ) * v m.succ.castSucc,
      (horizModeAlpha h k σ : ℂ) * (v (Fin.last (M + 1)) - v (Fin.last M).castSucc) +
        Complex.I * (horizModeBeta h k σ : ℂ) *
          (v (Fin.last (M + 1)) + v (Fin.last M).castSucc) / 2,
      (horizModeAlpha h k σ : ℂ) * (v (Fin.succ 0) - v 0) -
        Complex.I * (horizModeBeta h k σ : ℂ) * (v (Fin.succ 0) + v 0) / 2)
  map_add' u v := by
    refine Prod.ext (funext fun m ↦ ?_) (Prod.ext ?_ ?_) <;>
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c v := by
    refine Prod.ext (funext fun m ↦ ?_) (Prod.ext ?_ ?_) <;>
      simp only [Pi.smul_apply, Prod.smul_mk, smul_eq_mul, RingHom.id_apply] <;> ring

/-- Interior component formula for `horizModeOp`. -/
@[simp, grind =]
theorem horizModeOp_apply_fst (M : ℕ) (h k σ : ℝ) (v : Fin (M + 2) → ℂ) (m : Fin M) :
    (horizModeOp M h k σ v).1 m =
      (horizModeA h k σ : ℂ) *
          (v m.succ.succ - 2 * v m.succ.castSucc + v m.castSucc.castSucc) +
        (horizModeB h k σ : ℂ) * v m.succ.castSucc :=
  by rfl

/-- Right Sommerfeld boundary component formula for `horizModeOp`. -/
@[simp, grind =]
theorem horizModeOp_apply_snd_fst (M : ℕ) (h k σ : ℝ) (v : Fin (M + 2) → ℂ) :
    (horizModeOp M h k σ v).2.1 =
      (horizModeAlpha h k σ : ℂ) * (v (Fin.last (M + 1)) - v (Fin.last M).castSucc) +
        Complex.I * (horizModeBeta h k σ : ℂ) *
          (v (Fin.last (M + 1)) + v (Fin.last M).castSucc) / 2 :=
  by rfl

/-- Left Sommerfeld boundary component formula for `horizModeOp`. -/
@[simp, grind =]
theorem horizModeOp_apply_snd_snd (M : ℕ) (h k σ : ℝ) (v : Fin (M + 2) → ℂ) :
    (horizModeOp M h k σ v).2.2 =
      (horizModeAlpha h k σ : ℂ) * (v (Fin.succ 0) - v 0) -
        Complex.I * (horizModeBeta h k σ : ℂ) * (v (Fin.succ 0) + v 0) / 2 :=
  by rfl

/-- Vertical DST-I diagonalization of `compactHelmholtzLHS`: for any `h ≠ 0` and grid function `u`
vanishing on `n = 0` and `n = N + 1`, the `ℓ`-th vertical mode of `compactHelmholtzLHS h k u`
equals the interior component of `horizModeOp M h k σ_ℓ (vertSineModes u ℓ)`. -/
theorem vertSineTransformInt_compactHelmholtzLHS {M N : ℕ} {h : ℝ} (hh : h ≠ 0) (k : ℝ)
    {u : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hu0 : ∀ m : Fin (M + 2), u (m, 0) = 0)
    (huN : ∀ m : Fin (M + 2), u (m, Fin.last (N + 1)) = 0) (ℓ : Fin N) :
    vertSineTransformInt (compactHelmholtzLHS h (k : ℂ) u) ℓ =
      (horizModeOp M h k (Matrix.poissonTridiagEig N ℓ) (vertSineModes u ℓ)).1 := by
  ext m
  let mL : Fin (M + 2) := m.castSucc.castSucc
  let mC : Fin (M + 2) := m.succ.castSucc
  let mR : Fin (M + 2) := m.succ.succ
  let δy (m' : Fin (M + 2)) : Fin N → ℂ :=
    fun n ↦ u (m', n.succ.succ) - 2 * u (m', n.succ.castSucc) + u (m', n.castSucc.castSucc)
  let c1 : ℂ := 1 / (h : ℂ) ^ 2 + (k : ℂ) ^ 2 / 12
  let c2 : ℂ := 1 / (6 * (h : ℂ) ^ 2)
  have hrow : (fun n : Fin N ↦ compactHelmholtzLHS h (k : ℂ) u (m, n)) =
      c1 • ((fun n ↦ u (mR, n.succ.castSucc)) - (2 : ℂ) • (fun n ↦ u (mC, n.succ.castSucc)) +
          (fun n ↦ u (mL, n.succ.castSucc)) + δy mC) +
        c2 • (δy mR + δy mL - (2 : ℂ) • δy mC) +
        (k : ℂ) ^ 2 • (fun n ↦ u (mC, n.succ.castSucc)) := by
    ext n
    rw [compactHelmholtzLHS_def]
    simp only [c1, c2, δy, mL, mC, mR, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [vertSineTransformInt_def, hrow]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  have hδR := dstOneMatrixC_mulVec_vertDiff2 (w := fun n' ↦ u (mR, n')) (hu0 mR) (huN mR) ℓ
  have hδL := dstOneMatrixC_mulVec_vertDiff2 (w := fun n' ↦ u (mL, n')) (hu0 mL) (huN mL) ℓ
  have hδC := dstOneMatrixC_mulVec_vertDiff2 (w := fun n' ↦ u (mC, n')) (hu0 mC) (huN mC) ℓ
  change _ = (horizModeA h k (Matrix.poissonTridiagEig N ℓ) : ℂ) *
      (vertSineModes u ℓ mR - 2 * vertSineModes u ℓ mC + vertSineModes u ℓ mL) +
    (horizModeB h k (Matrix.poissonTridiagEig N ℓ) : ℂ) * vertSineModes u ℓ mC
  dsimp only [δy] at *
  rw [hδR, hδL, hδC, ← vertSineModes_def u ℓ mR, ← vertSineModes_def u ℓ mC,
    ← vertSineModes_def u ℓ mL, horizModeA_def, horizModeB_def]
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  dsimp only [c1, c2]
  push_cast
  field_simp
  ring

private lemma dstOneMatrixC_mulVec_sommerfeld_edge {M N : ℕ} {h : ℝ} (hh : h ≠ 0) (k sgn : ℝ)
    {u : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hu0 : ∀ m : Fin (M + 2), u (m, 0) = 0)
    (huN : ∀ m : Fin (M + 2), u (m, Fin.last (N + 1)) = 0)
    (mH : Fin (M + 1)) (op : Fin N → ℂ)
    (hop : ∀ n : Fin N, op n =
      ((u (mH.succ, n.succ.castSucc) - u (mH.castSucc, n.succ.castSucc)) / (h : ℂ) +
          (1 / (24 * (h : ℂ))) *
            (u (mH.succ, n.succ.succ) - u (mH.castSucc, n.succ.succ) +
              u (mH.succ, n.castSucc.castSucc) - u (mH.castSucc, n.castSucc.castSucc) -
              2 * (u (mH.succ, n.succ.castSucc) - u (mH.castSucc, n.succ.castSucc))) +
          ((k : ℂ) ^ 2 * (h : ℂ) / 24) *
            (u (mH.succ, n.succ.castSucc) - u (mH.castSucc, n.succ.castSucc))) +
        (sgn : ℂ) * Complex.I * (k : ℂ) *
          (halfNodeAvgX u mH n.succ.castSucc +
            ((h : ℂ) ^ 2 * (k : ℂ) ^ 2 / 8) * halfNodeAvgX u mH n.succ.castSucc +
            (1 / 8 : ℂ) *
              (halfNodeAvgX u mH n.succ.succ - 2 * halfNodeAvgX u mH n.succ.castSucc +
                halfNodeAvgX u mH n.castSucc.castSucc)))
    (ℓ : Fin N) :
    (dstOneMatrixC N *ᵥ op) ℓ =
      (horizModeAlpha h k (Matrix.poissonTridiagEig N ℓ) : ℂ) *
          (vertSineModes u ℓ mH.succ - vertSineModes u ℓ mH.castSucc) +
        (sgn : ℂ) * Complex.I * (horizModeBeta h k (Matrix.poissonTridiagEig N ℓ) : ℂ) *
          (vertSineModes u ℓ mH.succ + vertSineModes u ℓ mH.castSucc) / 2 := by
  let d : Fin (N + 2) → ℂ := fun n' ↦ u (mH.succ, n') - u (mH.castSucc, n')
  let s : Fin (N + 2) → ℂ := halfNodeAvgX u mH
  have hd0 : d 0 = 0 := by simp [d, hu0]
  have hdN : d (Fin.last (N + 1)) = 0 := by simp [d, huN]
  have hs0 : s 0 = 0 := by simp [s, halfNodeAvgX_def, hu0]
  have hsN : s (Fin.last (N + 1)) = 0 := by simp [s, halfNodeAvgX_def, huN]
  have hvec : op =
      ((1 / (h : ℂ) + (k : ℂ) ^ 2 * (h : ℂ) / 24) • fun n : Fin N ↦ d n.succ.castSucc) +
        ((1 / (24 * (h : ℂ))) •
          fun n : Fin N ↦ d n.succ.succ - 2 * d n.succ.castSucc + d n.castSucc.castSucc) +
        (((sgn : ℂ) * Complex.I * (k : ℂ) * (1 + (h : ℂ) ^ 2 * (k : ℂ) ^ 2 / 8)) •
          fun n : Fin N ↦ s n.succ.castSucc) +
        (((sgn : ℂ) * Complex.I * (k : ℂ) / 8) •
          fun n : Fin N ↦ s n.succ.succ - 2 * s n.succ.castSucc + s n.castSucc.castSucc) := by
    ext n; rw [hop n]; simp only [d, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hd_eq : (fun n : Fin N ↦ d n.succ.castSucc) =
      (fun n ↦ u (mH.succ, n.succ.castSucc)) - (fun n ↦ u (mH.castSucc, n.succ.castSucc)) := rfl
  have hs_eq : (fun n : Fin N ↦ s n.succ.castSucc) =
      (2⁻¹ : ℂ) •
        ((fun n ↦ u (mH.succ, n.succ.castSucc)) + (fun n ↦ u (mH.castSucc, n.succ.castSucc))) := by
    ext n; simp only [s, halfNodeAvgX_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hd_mode : (dstOneMatrixC N *ᵥ fun n : Fin N ↦ d n.succ.castSucc) ℓ =
      vertSineModes u ℓ mH.succ - vertSineModes u ℓ mH.castSucc := by
    rw [hd_eq, Matrix.mulVec_sub, Pi.sub_apply, vertSineModes_def, vertSineModes_def]
  have hs_mode : (dstOneMatrixC N *ᵥ fun n : Fin N ↦ s n.succ.castSucc) ℓ =
      (vertSineModes u ℓ mH.succ + vertSineModes u ℓ mH.castSucc) / 2 := by
    rw [hs_eq, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      vertSineModes_def, vertSineModes_def]
    ring
  rw [hvec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [dstOneMatrixC_mulVec_vertDiff2 hd0 hdN ℓ, dstOneMatrixC_mulVec_vertDiff2 hs0 hsN ℓ,
    hd_mode, hs_mode, horizModeAlpha_def, horizModeBeta_def]
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  push_cast
  field_simp
  ring

/-- Vertical DST-I diagonalization of `sommerfeldRight4` for any `h ≠ 0` and grid function `u`
vanishing on `n = 0` and `n = N + 1`. -/
theorem dstOneMatrixC_mulVec_sommerfeldRight4 {M N : ℕ} {h : ℝ} (hh : h ≠ 0) (k : ℝ)
    {u : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hu0 : ∀ m : Fin (M + 2), u (m, 0) = 0)
    (huN : ∀ m : Fin (M + 2), u (m, Fin.last (N + 1)) = 0) (ℓ : Fin N) :
    (dstOneMatrixC N *ᵥ sommerfeldRight4 h (k : ℂ) u) ℓ =
      (horizModeOp M h k (Matrix.poissonTridiagEig N ℓ) (vertSineModes u ℓ)).2.1 := by
  rw [dstOneMatrixC_mulVec_sommerfeld_edge hh k 1 hu0 huN (Fin.last M) _
    (fun n ↦ by rw [sommerfeldRight4_def, Fin.succ_last]; push_cast; ring) ℓ,
    Fin.succ_last, horizModeOp_apply_snd_fst]
  push_cast
  ring

/-- Vertical DST-I diagonalization of `sommerfeldLeft4` for any `h ≠ 0` and grid function `u`
vanishing on `n = 0` and `n = N + 1`. -/
theorem dstOneMatrixC_mulVec_sommerfeldLeft4 {M N : ℕ} {h : ℝ} (hh : h ≠ 0) (k : ℝ)
    {u : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hu0 : ∀ m : Fin (M + 2), u (m, 0) = 0)
    (huN : ∀ m : Fin (M + 2), u (m, Fin.last (N + 1)) = 0) (ℓ : Fin N) :
    (dstOneMatrixC N *ᵥ sommerfeldLeft4 h (k : ℂ) u) ℓ =
      (horizModeOp M h k (Matrix.poissonTridiagEig N ℓ) (vertSineModes u ℓ)).2.2 := by
  rw [dstOneMatrixC_mulVec_sommerfeld_edge hh k (-1) hu0 huN 0 _
    (fun n ↦ by rw [sommerfeldLeft4_def, Fin.castSucc_zero]; push_cast; ring) ℓ,
    Fin.castSucc_zero, horizModeOp_apply_snd_snd]
  push_cast
  ring

/-- **Exact Modal Decoupling Equivalence**: for any `h ≠ 0` and real wavenumber `k : ℝ`, a grid
function `u : Fin (M + 2) × Fin (N + 2) → ℂ` solves the two-dimensional discrete auxiliary problem
`IsDiscreteAPSol h (k : ℂ) g u` if and only if `u` vanishes on rows `0` and `N + 1` and every
vertical DST-I mode `vertSineModes u ℓ` satisfies the 1D tridiagonal boundary value problem
`horizModeOp M h k σ_ℓ (vertSineModes u ℓ) = (vertSineTransformInt g ℓ, 0, 0)` where
`σ_ℓ = Matrix.poissonTridiagEig N ℓ`. -/
theorem isDiscreteAPSol_iff_horizModeOp {M N : ℕ} {h : ℝ} (hh : h ≠ 0) (k : ℝ)
    (g : Fin M × Fin N → ℂ) (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    IsDiscreteAPSol h (k : ℂ) g u ↔
      (∀ m : Fin (M + 2), u (m, 0) = 0) ∧
        (∀ m : Fin (M + 2), u (m, Fin.last (N + 1)) = 0) ∧
        ∀ ℓ : Fin N,
          horizModeOp M h k (Matrix.poissonTridiagEig N ℓ) (vertSineModes u ℓ) =
            (vertSineTransformInt g ℓ, 0, 0) := by
  rw [isDiscreteAPSol_iff, satisfiesDiscreteAPBounds_iff]
  constructor
  · rintro ⟨⟨hu0, huN, huR, huL⟩, hLHS⟩
    refine ⟨hu0, huN, fun ℓ ↦ Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · rw [← vertSineTransformInt_compactHelmholtzLHS hh k hu0 huN ℓ, hLHS]
    · rw [← dstOneMatrixC_mulVec_sommerfeldRight4 hh k hu0 huN ℓ, huR, Matrix.mulVec_zero,
        Pi.zero_apply]
    · rw [← dstOneMatrixC_mulVec_sommerfeldLeft4 hh k hu0 huN ℓ, huL, Matrix.mulVec_zero,
        Pi.zero_apply]
  · rintro ⟨hu0, huN, hmodes⟩
    refine ⟨⟨hu0, huN, ?_, ?_⟩, ?_⟩
    · rw [← dstOneMatrixC_mulVec_eq_zero_iff N]
      ext ℓ
      rw [dstOneMatrixC_mulVec_sommerfeldRight4 hh k hu0 huN ℓ, (hmodes ℓ)]
      rfl
    · rw [← dstOneMatrixC_mulVec_eq_zero_iff N]
      ext ℓ
      rw [dstOneMatrixC_mulVec_sommerfeldLeft4 hh k hu0 huN ℓ, (hmodes ℓ)]
      rfl
    · apply vertSineTransformInt_injective M N
      ext ℓ m
      rw [vertSineTransformInt_compactHelmholtzLHS hh k hu0 huN ℓ, (hmodes ℓ)]

/-! ### 4. Unconditional Coefficient Positivity and Discrete Wronskian Bijectivity -/

/-- Strict positivity of `horizModeA h k σ` whenever `0 < h` and `σ < 4`. -/
theorem horizModeA_pos {h : ℝ} (hh : 0 < h) (k : ℝ) {σ : ℝ} (hσ : σ < 4) :
    0 < horizModeA h k σ := by
  rw [horizModeA_def]
  have h1 : 0 < 1 - σ / 6 + k ^ 2 * h ^ 2 / 12 := by
    have hsq : 0 ≤ k ^ 2 * h ^ 2 / 12 := by positivity
    linarith
  exact mul_pos (by positivity) h1

/-- Strict positivity of `horizModeAlpha h k σ` whenever `0 < h` and `σ < 4`. -/
theorem horizModeAlpha_pos {h : ℝ} (hh : 0 < h) (k : ℝ) {σ : ℝ} (hσ : σ < 4) :
    0 < horizModeAlpha h k σ := by
  rw [horizModeAlpha_def]
  have h1 : 0 < 1 - σ / 24 + k ^ 2 * h ^ 2 / 24 := by
    have hsq : 0 ≤ k ^ 2 * h ^ 2 / 24 := by positivity
    linarith
  exact mul_pos (by positivity) h1

/-- Nonvanishing of `horizModeBeta h k σ` whenever `k ≠ 0` and `σ < 4`. -/
theorem horizModeBeta_ne_zero (h : ℝ) {k : ℝ} (hk : k ≠ 0) {σ : ℝ} (hσ : σ < 4) :
    horizModeBeta h k σ ≠ 0 := by
  rw [horizModeBeta_def]
  have h1 : 0 < 1 - σ / 8 + k ^ 2 * h ^ 2 / 8 := by
    have hsq : 0 ≤ k ^ 2 * h ^ 2 / 8 := by positivity
    linarith
  exact mul_ne_zero hk h1.ne'

/-- Combined unconditional coefficient validity for `0 < h`, `k ≠ 0`, and `0 < σ ∧ σ < 4`. -/
theorem horizMode_coeffs_valid {h k σ : ℝ} (hh : 0 < h) (hk : k ≠ 0) (hσ : 0 < σ ∧ σ < 4) :
    0 < horizModeA h k σ ∧ 0 < horizModeAlpha h k σ ∧ horizModeBeta h k σ ≠ 0 :=
  ⟨horizModeA_pos hh k hσ.2, horizModeAlpha_pos hh k hσ.2, horizModeBeta_ne_zero h hk hσ.2⟩

/-- Discrete Wronskian `W_m = Im(conj(v_m) * v_{m+1})` of a 1D horizontal profile
`v : Fin (M + 2) → ℂ` at edge `m : Fin (M + 1)`. -/
noncomputable def discreteWronskian {M : ℕ} (v : Fin (M + 2) → ℂ) (m : Fin (M + 1)) : ℝ :=
  (starRingEnd ℂ (v m.castSucc) * v m.succ).im

/-- Definitional unfolding of `discreteWronskian`. -/
theorem discreteWronskian_def {M : ℕ} (v : Fin (M + 2) → ℂ) (m : Fin (M + 1)) :
    discreteWronskian v m = (starRingEnd ℂ (v m.castSucc) * v m.succ).im :=
  by rfl

private lemma im_conj_mul_swap (z w : ℂ) :
    (starRingEnd ℂ z * w).im = -(starRingEnd ℂ w * z).im := by
  simp [Complex.mul_im]; ring

private lemma im_conj_mul_self (z : ℂ) : (starRingEnd ℂ z * z).im = 0 := by
  simp [Complex.mul_im]; ring

private lemma ofReal_mul_im (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by
  simp [Complex.mul_im]

private lemma I_mul_ofReal_mul_im (r : ℝ) (z : ℂ) :
    (Complex.I * (r : ℂ) * z).im = r * z.re := by
  simp [Complex.mul_im]

/-- Interior discrete Wronskian conservation: along any homogeneous 3-term recurrence with real
coefficients `A ≠ 0` and `B`, `discreteWronskian v m.succ = discreteWronskian v m.castSucc`. -/
theorem discreteWronskian_succ_eq_castSucc {M : ℕ} {A B : ℝ} (hA : A ≠ 0)
    {v : Fin (M + 2) → ℂ} (m : Fin M)
    (hint : (A : ℂ) * (v m.succ.succ - 2 * v m.succ.castSucc + v m.castSucc.castSucc) +
      (B : ℂ) * v m.succ.castSucc = 0) :
    discreteWronskian v m.succ = discreteWronskian v m.castSucc := by
  let v₀ : ℂ := v m.castSucc.castSucc
  let v₁ : ℂ := v m.succ.castSucc
  let v₂ : ℂ := v m.succ.succ
  have hprod : (A : ℂ) * (starRingEnd ℂ v₁ * v₂) + (A : ℂ) * (starRingEnd ℂ v₁ * v₀) +
      ((B - 2 * A : ℝ) : ℂ) * (starRingEnd ℂ v₁ * v₁) = 0 := by
    push_cast
    linear_combination starRingEnd ℂ v₁ * hint
  have him := congr_arg Complex.im hprod
  simp only [Complex.add_im, ofReal_mul_im, Complex.zero_im] at him
  rw [im_conj_mul_self v₁, mul_zero, add_zero, im_conj_mul_swap v₁ v₀] at him
  have hsub : A * (discreteWronskian v m.succ - discreteWronskian v m.castSucc) = 0 := by
    have hsucc : (m.castSucc : Fin (M + 1)).succ = m.succ.castSucc := Fin.succ_castSucc m
    rw [discreteWronskian_def, discreteWronskian_def, hsucc]
    change A * ((starRingEnd ℂ v₁ * v₂).im - (starRingEnd ℂ v₀ * v₁).im) = 0
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hA)

/-- Global constancy `discreteWronskian v j = discreteWronskian v 0` across all edges
`j : Fin (M + 1)` for a homogeneous solution of the interior recurrence with `A ≠ 0`. -/
theorem discreteWronskian_eq_at_zero {M : ℕ} {A B : ℝ} (hA : A ≠ 0) {v : Fin (M + 2) → ℂ}
    (hint : ∀ m : Fin M,
      (A : ℂ) * (v m.succ.succ - 2 * v m.succ.castSucc + v m.castSucc.castSucc) +
        (B : ℂ) * v m.succ.castSucc = 0)
    (j : Fin (M + 1)) :
    discreteWronskian v j = discreteWronskian v 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ m ih => exact (discreteWronskian_succ_eq_castSucc hA m (hint m)).trans ih

private lemma sommerfeld_pair_wronskian_im (α γ : ℝ) {v₀ v₁ : ℂ}
    (hbc : (α : ℂ) * (v₁ - v₀) + Complex.I * (γ : ℂ) * (v₁ + v₀) / 2 = 0) :
    2 * α * (starRingEnd ℂ v₀ * v₁).im + (γ / 2) * ‖v₁ + v₀‖ ^ 2 = 0 := by
  let s : ℂ := v₁ + v₀
  have hmul : (α : ℂ) * (starRingEnd ℂ s * (v₁ - v₀)) +
      Complex.I * ((γ / 2 : ℝ) : ℂ) * (starRingEnd ℂ s * s) = 0 := by
    dsimp only [s]
    push_cast
    linear_combination starRingEnd ℂ (v₁ + v₀) * hbc
  have hdiff : (starRingEnd ℂ s * (v₁ - v₀)).im = 2 * (starRingEnd ℂ v₀ * v₁).im := by
    have hexp : starRingEnd ℂ s * (v₁ - v₀) =
        starRingEnd ℂ v₁ * v₁ - starRingEnd ℂ v₀ * v₀ +
          starRingEnd ℂ v₀ * v₁ - starRingEnd ℂ v₁ * v₀ := by
      dsimp only [s]; rw [map_add]; ring
    rw [hexp, Complex.sub_im, Complex.add_im, Complex.sub_im, im_conj_mul_self, im_conj_mul_self,
      im_conj_mul_swap v₁ v₀]
    ring
  have hself_re : (starRingEnd ℂ s * s).re = ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have him := congr_arg Complex.im hmul
  simp only [Complex.add_im, ofReal_mul_im, I_mul_ofReal_mul_im, Complex.zero_im] at him
  rw [hdiff, hself_re] at him
  dsimp only [s] at him
  linarith

/-- **Wronskian Injectivity of `horizModeOp`**: for every `h > 0`, real `k ≠ 0`, and vertical
eigenvalue `0 < σ < 4`, the 1D horizontal tridiagonal mode operator `horizModeOp M h k σ` is
injective. -/
theorem horizModeOp_injective (M : ℕ) {h k σ : ℝ} (hh : 0 < h) (hk : k ≠ 0)
    (hσ : 0 < σ ∧ σ < 4) :
    Function.Injective (horizModeOp M h k σ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  obtain ⟨hA_pos, hα_pos, hβ_ne⟩ := horizMode_coeffs_valid hh hk hσ
  have hint : ∀ m : Fin M, (horizModeOp M h k σ v).1 m = 0 := fun m ↦ by simp [hv]
  have hR : (horizModeOp M h k σ v).2.1 = 0 := by simp [hv]
  have hL : (horizModeOp M h k σ v).2.2 = 0 := by simp [hv]
  rw [horizModeOp_apply_snd_fst] at hR
  rw [horizModeOp_apply_snd_snd] at hL
  have hW_eq : discreteWronskian v (Fin.last M) = discreteWronskian v 0 :=
    discreteWronskian_eq_at_zero hA_pos.ne' hint (Fin.last M)
  have hWR : 2 * horizModeAlpha h k σ * discreteWronskian v (Fin.last M) +
      (horizModeBeta h k σ / 2) * ‖v (Fin.last (M + 1)) + v (Fin.last M).castSucc‖ ^ 2 = 0 := by
    rw [discreteWronskian_def, Fin.succ_last]
    exact sommerfeld_pair_wronskian_im (horizModeAlpha h k σ) (horizModeBeta h k σ) hR
  have hL' : (horizModeAlpha h k σ : ℂ) * (v (Fin.succ 0) - v 0) +
      Complex.I * ((-horizModeBeta h k σ : ℝ) : ℂ) * (v (Fin.succ 0) + v 0) / 2 = 0 := by
    push_cast; linear_combination hL
  have hWL : 2 * horizModeAlpha h k σ * discreteWronskian v 0 -
      (horizModeBeta h k σ / 2) * ‖v (Fin.succ 0) + v 0‖ ^ 2 = 0 := by
    have hWL0 := sommerfeld_pair_wronskian_im (horizModeAlpha h k σ) (-horizModeBeta h k σ) hL'
    rw [discreteWronskian_def]
    change 2 * horizModeAlpha h k σ * (starRingEnd ℂ (v 0) * v (Fin.succ 0)).im - _ = 0
    linarith
  have hsum_sq : (horizModeBeta h k σ / 2) *
      (‖v (Fin.succ 0) + v 0‖ ^ 2 + ‖v (Fin.last (M + 1)) + v (Fin.last M).castSucc‖ ^ 2) = 0 := by
    rw [hW_eq] at hWR; linarith
  have hnorm_sum_zero :
      ‖v (Fin.succ 0) + v 0‖ ^ 2 + ‖v (Fin.last (M + 1)) + v (Fin.last M).castSucc‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hsum_sq).resolve_left (div_ne_zero hβ_ne two_ne_zero)
  have hsL_zero : v (Fin.succ 0) + v 0 = 0 := by
    have hsq1 : 0 ≤ ‖v (Fin.succ 0) + v 0‖ ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ ‖v (Fin.last (M + 1)) + v (Fin.last M).castSucc‖ ^ 2 := sq_nonneg _
    have h0 : ‖v (Fin.succ 0) + v 0‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hdL_zero : v (Fin.succ 0) - v 0 = 0 := by
    rw [hsL_zero, mul_zero, zero_div, sub_zero] at hL
    exact (mul_eq_zero.mp hL).resolve_left (Complex.ofReal_ne_zero.mpr hα_pos.ne')
  have hv0 : v 0 = 0 := by linear_combination (hsL_zero - hdL_zero) / 2
  have hv1 : v (Fin.succ 0) = 0 := by linear_combination (hsL_zero + hdL_zero) / 2
  have hall : ∀ r : ℕ, (hr : r < M + 2) → v ⟨r, hr⟩ = 0 := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      match r with
      | 0 => exact hv0
      | 1 => exact hv1
      | r' + 2 =>
        let m : Fin M := ⟨r', by omega⟩
        have hm := hint m
        rw [horizModeOp_apply_fst] at hm
        have hm0 : v m.castSucc.castSucc = 0 := ih r' (by omega) (by omega)
        have hm1 : v m.succ.castSucc = 0 := ih (r' + 1) (by omega) (by omega)
        rw [hm0, hm1] at hm
        simp only [mul_zero, sub_zero, add_zero] at hm
        exact (mul_eq_zero.mp hm).resolve_left (Complex.ofReal_ne_zero.mpr hA_pos.ne')
  ext ⟨r, hr⟩
  exact hall r hr

/-- **Bijectivity of `horizModeOp`**: for every `h > 0`, real `k ≠ 0`, and vertical eigenvalue
`0 < σ < 4`, `horizModeOp M h k σ` is bijective between `Fin (M + 2) → ℂ` and
`(Fin M → ℂ) × ℂ × ℂ`. -/
theorem horizModeOp_bijective (M : ℕ) {h k σ : ℝ} (hh : 0 < h) (hk : k ≠ 0)
    (hσ : 0 < σ ∧ σ < 4) :
    Function.Bijective (horizModeOp M h k σ) := by
  have hdim : Module.finrank ℂ (Fin (M + 2) → ℂ) =
      Module.finrank ℂ ((Fin M → ℂ) × ℂ × ℂ) := by
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_self]
  have hinj := horizModeOp_injective M hh hk hσ
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- `horizModeOp M h k σ` bundled as a `ℂ`-linear equivalence whenever `0 < h`, `k ≠ 0`, and
`0 < σ < 4`. -/
@[expose]
noncomputable def horizModeEquiv (M : ℕ) {h k σ : ℝ} (hh : 0 < h) (hk : k ≠ 0)
    (hσ : 0 < σ ∧ σ < 4) :
    (Fin (M + 2) → ℂ) ≃ₗ[ℂ] (Fin M → ℂ) × ℂ × ℂ :=
  LinearEquiv.ofBijective (horizModeOp M h k σ) (horizModeOp_bijective M hh hk hσ)

/-- Applying `horizModeEquiv` coincides with `horizModeOp`. -/
@[simp, grind =]
theorem horizModeEquiv_apply (M : ℕ) {h k σ : ℝ} (hh : 0 < h) (hk : k ≠ 0)
    (hσ : 0 < σ ∧ σ < 4) (v : Fin (M + 2) → ℂ) :
    horizModeEquiv M hh hk hσ v = horizModeOp M h k σ v :=
  by rfl

/-! ### 5. Discrete Auxiliary Green Operator $\mathcal{G}^{(h)}$ and Exterior-Source Response -/

/-- The discrete auxiliary Green operator $\mathcal{G}^{(h)}$ (`auxGreenOp`), mapping any interior
grid source `g : Fin M × Fin N → ℂ` linearly to the unique discrete auxiliary problem solution on
`Fin (M + 2) × Fin (N + 2)` via vertical DST-I analysis, 1D horizontal tridiagonal modal inversion,
and vertical DST-I synthesis. -/
noncomputable def auxGreenOp (M N : ℕ) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) :
    (Fin M × Fin N → ℂ) →ₗ[ℂ] (Fin (M + 2) × Fin (N + 2) → ℂ) where
  toFun g :=
    fromVertSineModes (fun ℓ : Fin N ↦
      (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).symm
        (vertSineTransformInt g ℓ, 0, 0))
  map_add' f g := by
    have hmode : (fun ℓ : Fin N ↦
          (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).symm
            (vertSineTransformInt (f + g) ℓ, 0, 0)) =
        (fun ℓ ↦ (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).symm
          (vertSineTransformInt f ℓ, 0, 0)) +
        (fun ℓ ↦ (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).symm
          (vertSineTransformInt g ℓ, 0, 0)) := by
      ext ℓ m
      have hpair : (vertSineTransformInt (f + g) ℓ, (0 : ℂ), (0 : ℂ)) =
          (vertSineTransformInt f ℓ, 0, 0) + (vertSineTransformInt g ℓ, 0, 0) := by
        refine Prod.ext (funext fun r ↦ ?_) (by simp)
        exact congr_fun (congr_fun ((vertSineTransformIntLinearMap M N).map_add f g) ℓ) r
      rw [hpair, map_add]; rfl
    change fromVertSineModesLinearMap M N _ =
      fromVertSineModesLinearMap M N _ + fromVertSineModesLinearMap M N _
    rw [hmode, map_add]
  map_smul' c g := by
    have hmode : (fun ℓ : Fin N ↦
          (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).symm
            (vertSineTransformInt (c • g) ℓ, 0, 0)) =
        c • (fun ℓ ↦ (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).symm
          (vertSineTransformInt g ℓ, 0, 0)) := by
      ext ℓ m
      have hpair : (vertSineTransformInt (c • g) ℓ, (0 : ℂ), (0 : ℂ)) =
          c • (vertSineTransformInt g ℓ, 0, 0) := by
        refine Prod.ext (funext fun r ↦ ?_) (by simp)
        exact congr_fun (congr_fun ((vertSineTransformIntLinearMap M N).map_smul c g) ℓ) r
      rw [hpair, map_smul]; rfl
    change fromVertSineModesLinearMap M N _ = c • fromVertSineModesLinearMap M N _
    rw [hmode, map_smul]

/-- Definitional modal characterization of `auxGreenOp`. -/
theorem auxGreenOp_def (M N : ℕ) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) :
    auxGreenOp M N h k hh hk g =
      fromVertSineModes (fun ℓ : Fin N ↦
        (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).symm
          (vertSineTransformInt g ℓ, 0, 0)) :=
  by rfl

/-- Vertical DST-I modes of `auxGreenOp M N h k hh hk g`. -/
@[simp]
theorem vertSineModes_auxGreenOp (M N : ℕ) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) (ℓ : Fin N) :
    vertSineModes (auxGreenOp M N h k hh hk g) ℓ =
      (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).symm
        (vertSineTransformInt g ℓ, 0, 0) := by
  rw [auxGreenOp_def, vertSineModes_fromVertSineModes]

/-- `auxGreenOp M N h k hh hk g` solves the discrete auxiliary problem for right-hand side `g`. -/
theorem isDiscreteAPSol_auxGreenOp (M N : ℕ) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) :
    IsDiscreteAPSol h (k : ℂ) g (auxGreenOp M N h k hh hk g) := by
  rw [isDiscreteAPSol_iff_horizModeOp hh.ne' k g]
  refine ⟨?_, ?_, fun ℓ ↦ ?_⟩
  · intro m; rw [auxGreenOp_def, fromVertSineModes_zero_right]
  · intro m; rw [auxGreenOp_def, fromVertSineModes_last_right]
  · rw [vertSineModes_auxGreenOp]
    exact (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).apply_symm_apply
      (vertSineTransformInt g ℓ, 0, 0)

/-- `auxGreenOp M N h k hh hk g` satisfies all homogeneous discrete AP boundary conditions. -/
theorem satisfiesDiscreteAPBounds_auxGreenOp (M N : ℕ) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) :
    SatisfiesDiscreteAPBounds h (k : ℂ) (auxGreenOp M N h k hh hk g) := by
  exact (isDiscreteAPSol_auxGreenOp M N h k hh hk g).1

/-- `auxGreenOp` is a right inverse to `compactHelmholtzLHS`:
$\mathcal{L}^{(h)}(\mathcal{G}^{(h)} g) = g$. -/
@[simp]
theorem compactHelmholtzLHS_auxGreenOp (M N : ℕ) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) :
    compactHelmholtzLHS h (k : ℂ) (auxGreenOp M N h k hh hk g) = g := by
  exact (isDiscreteAPSol_auxGreenOp M N h k hh hk g).2

/-- `auxGreenOp M N h k hh hk g` vanishes on the bottom boundary row `n = 0`. -/
@[simp]
theorem auxGreenOp_zero_right (M N : ℕ) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) (m : Fin (M + 2)) :
    auxGreenOp M N h k hh hk g (m, 0) = 0 := by
  exact (satisfiesDiscreteAPBounds_auxGreenOp M N h k hh hk g).1 m

/-- `auxGreenOp M N h k hh hk g` vanishes on the top boundary row `n = Fin.last (N + 1)`. -/
@[simp]
theorem auxGreenOp_last_right (M N : ℕ) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) (m : Fin (M + 2)) :
    auxGreenOp M N h k hh hk g (m, Fin.last (N + 1)) = 0 := by
  exact (satisfiesDiscreteAPBounds_auxGreenOp M N h k hh hk g).2.1 m

/-- `auxGreenOp M N h k hh hk g` satisfies the homogeneous right fourth-order Sommerfeld boundary
condition. -/
@[simp]
theorem sommerfeldRight4_auxGreenOp (M N : ℕ) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) :
    sommerfeldRight4 h (k : ℂ) (auxGreenOp M N h k hh hk g) = 0 := by
  exact (satisfiesDiscreteAPBounds_auxGreenOp M N h k hh hk g).2.2.1

/-- `auxGreenOp M N h k hh hk g` satisfies the homogeneous left fourth-order Sommerfeld boundary
condition. -/
@[simp]
theorem sommerfeldLeft4_auxGreenOp (M N : ℕ) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) :
    sommerfeldLeft4 h (k : ℂ) (auxGreenOp M N h k hh hk g) = 0 := by
  exact (satisfiesDiscreteAPBounds_auxGreenOp M N h k hh hk g).2.2.2

/-- **Unique Solvability Characterization of the Discrete Auxiliary Problem**: for every `h > 0`,
real `k ≠ 0`, and interior source `g : Fin M × Fin N → ℂ`, `u` satisfies
`IsDiscreteAPSol h (k : ℂ) g u` if and only if `u = auxGreenOp M N h k hh hk g`. -/
theorem isDiscreteAPSol_iff_eq_auxGreenOp {M N : ℕ} {h k : ℝ} (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    IsDiscreteAPSol h (k : ℂ) g u ↔ u = auxGreenOp M N h k hh hk g := by
  constructor
  · intro hu
    rw [isDiscreteAPSol_iff_horizModeOp hh.ne' k g] at hu
    rcases hu with ⟨hu0, huN, hmodes⟩
    have hhat : vertSineModes u = vertSineModes (auxGreenOp M N h k hh hk g) := by
      ext ℓ m
      rw [vertSineModes_auxGreenOp]
      have hℓ := congr_arg (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).symm (hmodes ℓ)
      rw [← horizModeEquiv_apply M hh hk (poissonTridiagEig_bounds N ℓ),
        LinearEquiv.symm_apply_apply] at hℓ
      exact congr_fun hℓ m
    rw [← fromVertSineModes_vertSineModes hu0 huN, hhat,
      fromVertSineModes_vertSineModes
        (auxGreenOp_zero_right M N h k hh hk g) (auxGreenOp_last_right M N h k hh hk g)]
  · rintro rfl
    exact isDiscreteAPSol_auxGreenOp M N h k hh hk g

/-- Existence and uniqueness of the discrete auxiliary problem solution for every interior source
`g : Fin M × Fin N → ℂ`. -/
theorem existsUnique_isDiscreteAPSol (M N : ℕ) {h k : ℝ} (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) :
    ∃! u : Fin (M + 2) × Fin (N + 2) → ℂ, IsDiscreteAPSol h (k : ℂ) g u := by
  exact ⟨auxGreenOp M N h k hh hk g, isDiscreteAPSol_auxGreenOp M N h k hh hk g,
    fun _ hu ↦ (isDiscreteAPSol_iff_eq_auxGreenOp hh hk g _).mp hu⟩

/-- **Left-Inverse Identity on the Homogeneous Boundary Space**: for every grid function `u`
satisfying `SatisfiesDiscreteAPBounds h (k : ℂ) u`,
$\mathcal{G}^{(h)}(\mathcal{L}^{(h)} u) = u$. -/
theorem auxGreenOp_compactHelmholtzLHS {M N : ℕ} {h k : ℝ} (hh : 0 < h) (hk : k ≠ 0)
    {u : Fin (M + 2) × Fin (N + 2) → ℂ} (hu : SatisfiesDiscreteAPBounds h (k : ℂ) u) :
    auxGreenOp M N h k hh hk (compactHelmholtzLHS h (k : ℂ) u) = u := by
  exact ((isDiscreteAPSol_iff_eq_auxGreenOp hh hk _ u).mp ⟨hu, rfl⟩).symm

/-- Nonzero impulse response: for any interior node `p : Fin M × Fin N` and nonzero amplitude
`c ≠ 0`, `auxGreenOp M N h k hh hk (Pi.single p c) ≠ 0`. -/
theorem auxGreenOp_single_ne_zero {M N : ℕ} {h k : ℝ} (hh : 0 < h) (hk : k ≠ 0)
    (p : Fin M × Fin N) {c : ℂ} (hc : c ≠ 0) :
    auxGreenOp M N h k hh hk (Pi.single p c) ≠ 0 := by
  intro hzero
  have hp := congr_fun (compactHelmholtzLHS_auxGreenOp M N h k hh hk (Pi.single p c)) p
  rw [hzero, compactHelmholtzLHS_zero, Pi.zero_apply, Pi.single_eq_same] at hp
  exact hc hp.symm

/-- **Exterior-Column Modal Green Response on Adjacent Columns**: for any adjacent column indices
`c, c + 1` with `2 ≤ c` and `c ≤ M` and any `N ≥ 1`, there exists an interior source
`g : Fin M × Fin N → ℂ` supported exclusively on column `0` of `Fin M` (grid column `1`) such that
for every interior vertical row `n : Fin N`, `auxGreenOp M N h k hh hk g` is nonzero at either
`⟨c, _⟩` or `⟨c + 1, _⟩` in row `n.succ.castSucc`. -/
theorem exists_exterior_source_auxGreenOp_nonzero_on_adj_cols {M N : ℕ} (c : ℕ)
    (hc_lo : 2 ≤ c) (hc_hi : c ≤ M) (hN : 1 ≤ N) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) :
    ∃ g : Fin M × Fin N → ℂ,
      (∀ p : Fin M × Fin N, p.1.1 ≠ 0 → g p = 0) ∧
        ∀ n : Fin N,
          auxGreenOp M N h k hh hk g (⟨c, by omega⟩, n.succ.castSucc) ≠ 0 ∨
            auxGreenOp M N h k hh hk g (⟨c + 1, by omega⟩, n.succ.castSucc) ≠ 0 := by
  let ℓ₀ : Fin N := ⟨0, hN⟩
  let m₀ : Fin M := ⟨0, by omega⟩
  let g : Fin M × Fin N → ℂ := fun p ↦ if p.1 = m₀ then dstOneMatrixC N p.2 ℓ₀ else 0
  refine ⟨g, fun p hp ↦ ?_, ?_⟩
  · have hne : p.1 ≠ m₀ := fun h ↦ hp (by simp [h, m₀])
    simp [g, hne]
  · have hgHat : ∀ ℓ : Fin N,
        vertSineTransformInt g ℓ = if ℓ = ℓ₀ then Pi.single m₀ 1 else 0 := fun ℓ ↦ by
      ext m
      rw [vertSineTransformInt_def]
      by_cases hm : m = m₀
      · subst hm
        have hcol : (fun r : Fin N ↦ g (m₀, r)) = fun r ↦ dstOneMatrixC N r ℓ₀ := by
          ext r; simp [g]
        have hprod : (dstOneMatrixC N *ᵥ fun r ↦ dstOneMatrixC N r ℓ₀) ℓ =
            (dstOneMatrixC N * dstOneMatrixC N) ℓ ℓ₀ := by
          simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        rw [hcol, hprod, dstOneMatrixC_mul_self, Matrix.one_apply]
        by_cases hℓ : ℓ = ℓ₀ <;> simp [hℓ]
      · have hcol : (fun r : Fin N ↦ g (m, r)) = 0 := by ext r; simp [g, hm]
        rw [hcol, Matrix.mulVec_zero, Pi.zero_apply]
        by_cases hℓ : ℓ = ℓ₀ <;> simp [hℓ, hm]
    let v : Fin (M + 2) → ℂ := vertSineModes (auxGreenOp M N h k hh hk g) ℓ₀
    have hv_other : ∀ ℓ : Fin N, ℓ ≠ ℓ₀ → vertSineModes (auxGreenOp M N h k hh hk g) ℓ = 0 := by
      intro ℓ hℓ
      rw [vertSineModes_auxGreenOp, hgHat ℓ, ite_eq_right_iff.mpr (fun h ↦ (hℓ h).elim)]
      exact map_zero _
    have hu_formula : ∀ (m : Fin (M + 2)) (n : Fin N),
        auxGreenOp M N h k hh hk g (m, n.succ.castSucc) = v m * dstOneMatrixC N n ℓ₀ := by
      intro m n
      have hrec := fromVertSineModes_vertSineModes
        (auxGreenOp_zero_right M N h k hh hk g) (auxGreenOp_last_right M N h k hh hk g)
      rw [← hrec, fromVertSineModes_succ_castSucc]
      simp only [Matrix.mulVec, dotProduct]
      have hterm : ∀ ℓ : Fin N,
          dstOneMatrixC N n ℓ * vertSineModes (auxGreenOp M N h k hh hk g) ℓ m =
            if ℓ = ℓ₀ then v m * dstOneMatrixC N n ℓ₀ else 0 := fun ℓ ↦ by
        by_cases hℓ : ℓ = ℓ₀
        · subst hℓ; dsimp [v]; ring
        · rw [hv_other ℓ hℓ, Pi.zero_apply, mul_zero, ite_eq_right_iff.mpr (fun h ↦ (hℓ h).elim)]
      simp_rw [hterm]
      simp
    have hv_pair_ne : v ⟨c, by omega⟩ ≠ 0 ∨ v ⟨c + 1, by omega⟩ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hvc, hvc1⟩
      let σ₀ : ℝ := Matrix.poissonTridiagEig N ℓ₀
      have hσ₀ := poissonTridiagEig_bounds N ℓ₀
      have hA_pos := horizModeA_pos hh k hσ₀.2
      have hα_pos := horizModeAlpha_pos hh k hσ₀.2
      have hv_eq : horizModeOp M h k σ₀ v = (Pi.single m₀ 1, 0, 0) := by
        dsimp only [v, σ₀]
        rw [vertSineModes_auxGreenOp, hgHat ℓ₀, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        exact (horizModeEquiv M hh hk hσ₀).apply_symm_apply (Pi.single m₀ 1, 0, 0)
      have hback : ∀ d : ℕ, d ≤ c - 1 →
          v ⟨c - d, by omega⟩ = 0 ∧ v ⟨c + 1 - d, by omega⟩ = 0 := by
        intro d
        induction d with
        | zero => simpa using ⟨hvc, hvc1⟩
        | succ d ih =>
          intro hd
          obtain ⟨hd1, hd2⟩ := ih (by omega)
          have hsub : c + 1 - (d + 1) = c - d := by omega
          refine ⟨?_, by simpa [hsub] using hd1⟩
          let m_idx : Fin M := ⟨c - (d + 1), by omega⟩
          have hm_ne : m_idx ≠ m₀ := fun h ↦ by
            have := congr_arg Fin.val h; simp only [m_idx, m₀] at this; omega
          have hint := congr_fun (congr_arg Prod.fst hv_eq) m_idx
          rw [horizModeOp_apply_fst] at hint
          dsimp only at hint
          rw [Pi.single_eq_of_ne hm_ne] at hint
          have hc1 : m_idx.succ.castSucc = ⟨c - d, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ, m_idx]; omega)
          have hc2 : m_idx.succ.succ = ⟨c + 1 - d, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ, m_idx]; omega)
          have hc0 : m_idx.castSucc.castSucc = ⟨c - (d + 1), by omega⟩ :=
            Fin.ext (by simp [m_idx])
          rw [hc1, hc2, hc0, hd1, hd2] at hint
          simp only [mul_zero, sub_zero, zero_add, add_zero] at hint
          exact (mul_eq_zero.mp hint).resolve_left (Complex.ofReal_ne_zero.mpr hA_pos.ne')
      obtain ⟨hv1, hv2⟩ := hback (c - 1) le_rfl
      have hv1_idx : (⟨c - (c - 1), by omega⟩ : Fin (M + 2)) = Fin.succ 0 :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_zero]; omega)
      have hv2_idx : (⟨c + 1 - (c - 1), by omega⟩ : Fin (M + 2)) = ⟨2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hv1_idx] at hv1
      rw [hv2_idx] at hv2
      have hint0 := congr_fun (congr_arg Prod.fst hv_eq) m₀
      rw [horizModeOp_apply_fst] at hint0
      dsimp only at hint0
      rw [Pi.single_eq_same] at hint0
      have hm0_0 : m₀.castSucc.castSucc = 0 := by rfl
      have hm0_1 : m₀.succ.castSucc = Fin.succ 0 := rfl
      have hm0_2 : m₀.succ.succ = ⟨2, by omega⟩ := rfl
      rw [hm0_0, hm0_1, hm0_2, hv1, hv2] at hint0
      simp only [mul_zero, sub_zero, zero_add, add_zero] at hint0
      have hv0_ne : v 0 ≠ 0 := right_ne_zero_of_mul (by rw [hint0]; exact one_ne_zero)
      have hL := congr_arg (fun x ↦ x.2.2) hv_eq
      rw [horizModeOp_apply_snd_snd, hv1] at hL
      dsimp only at hL
      have hcoeff : -((horizModeAlpha h k σ₀ : ℂ) +
          Complex.I * (horizModeBeta h k σ₀ : ℂ) / 2) * v 0 = 0 := by
        linear_combination hL
      have hre :=
        congr_arg Complex.re (neg_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hv0_ne))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_div,
        add_zero, Complex.zero_re] at hre
      exact hα_pos.ne' hre
    intro n
    have hsin_ne := dstOneMatrixC_col_zero_ne_zero hN n
    rcases hv_pair_ne with hne | hne
    · left; rw [hu_formula]; exact mul_ne_zero hne hsin_ne
    · right; rw [hu_formula]; exact mul_ne_zero hne hsin_ne

/-- **Exterior-Source Nonzero Green Response on Columns `{2, 3}`**: for any `M ≥ 2` (in particular
`M ≥ 4`) and `N ≥ 1`, there exists an interior source `g : Fin M × Fin N → ℂ` supported exclusively
on `p.1.1 = 0` such that `auxGreenOp M N h k hh hk g` is nonzero on `{2, 3} × Fin (N + 2)`. -/
theorem exists_exterior_source_auxGreenOp_nonzero_on_pair {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) :
    ∃ g : Fin M × Fin N → ℂ,
      (∀ p : Fin M × Fin N, p.1.1 ≠ 0 → g p = 0) ∧
        ∃ p : Fin (M + 2) × Fin (N + 2),
          (p.1.1 = 2 ∨ p.1.1 = 3) ∧ auxGreenOp M N h k hh hk g p ≠ 0 := by
  obtain ⟨g, hsupp, hresp⟩ :=
    exists_exterior_source_auxGreenOp_nonzero_on_adj_cols 2 le_rfl hM hN h k hh hk
  refine ⟨g, hsupp, ?_⟩
  rcases hresp ⟨0, hN⟩ with h2 | h3
  · exact ⟨(⟨2, by omega⟩, (⟨0, hN⟩ : Fin N).succ.castSucc), Or.inl rfl, h2⟩
  · exact ⟨(⟨3, by omega⟩, (⟨0, hN⟩ : Fin N).succ.castSucc), Or.inr rfl, h3⟩

end Papers.arxiv_2103_12172
