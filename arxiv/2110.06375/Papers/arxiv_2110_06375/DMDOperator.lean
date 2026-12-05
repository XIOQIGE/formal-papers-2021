module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Viguerie, Gabriel F. Barros, Malú
   Grave, Alessandro Reali, Alvaro L. G. A. Coutinho, "Coupled and Uncoupled Dynamic Mode
   Decomposition in Multi-Compartmental Systems with Applications to Epidemiological and
   Additive Manufacturing Problems", arXiv:2110.06375 (v1), https://arxiv.org/abs/2110.06375,
   DOI: https://doi.org/10.1016/j.cma.2022.114600. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Tactic

/-!
# Coupled and Uncoupled Dynamic Mode Decomposition Operators and Equivariance

This module formalizes the exact, reduced, projected, and modal Dynamic Mode Decomposition (DMD)
constructions from Sections 2 and 3 of Viguerie, Barros, Grave, Reali, and Coutinho
(`arXiv:2110.06375v1`), together with the sound finite-horizon / training-subspace mass
conservation lemmas and the permutation-equivariance theorems proved in Theorem 2.

All declarations live strictly in `namespace Papers.arxiv_2110_06375` and build on the
canonical upstream Moore–Penrose pseudoinverse (`Matrix.pinv`) and singular value decomposition
(`Matrix.CompactSVD`) carriers from `PaperLib`.

## Main declarations

- `snapshotLeft`, `snapshotRight`: the shifted snapshot matrices `Y₁ = [u₀ … u_{m-1}]` and
  `Y₂ = [u₁ … u_m]`.
- `exactDMDOperator`: the exact DMD linear operator `A = Y₂ * Y₁.pinv`.
- `reducedDMDOperator`, `exactDMDModes`, `initialModalCoords`: the truncated-SVD reduced operator
  `Ã = Uᵣᵀ * Y₂ * Vᵣ * Σᵣ⁻¹`, exact DMD modes `Ψ = Y₂ * Vᵣ * Σᵣ⁻¹ * W`, and initial modal
  coordinates `b = Ψ.pinv *ᵥ u₀`.
- `projectedDMDState`, `exactModalDMDState`, `uncoupledSnapshots`, `coupledSnapshots`,
  `compartmentSlice`, `discreteFlowOrbit`: coupled, uncoupled, projected, and modal trajectories.
- `dmd_oneStep_mass_conservation`, `exactDMDOperator_step_weight_conservation`,
  `exactDMDOperator_invariant_conservation`: sound one-step / training-column mass conservation and
  the invariant-subspace (`col(Y₂) ≤ col(Y₁)`) sufficient condition for all-time conservation.
- `pinv_conj_unitary`, `pinv_permMatrix_mul`, `exactDMDOperator_permute_equivariant`,
  `exactDMDOperator_permute_charpoly`, `hasEigenvector_permute`, `hasEigenvalue_permute`,
  `projectedDMDState_permute_equivariant`, `reducedDMDOperator_svd_permute`: permutation
  equivariance (`\widehat{A} = P A P⁻¹`, shared characteristic polynomial, eigenvalues, and
  reordered DMD modes/trajectories) from Theorem 2.

## Source correspondence

- `sections/2_fem_dmd.tex`: Eq. `(54)-(66)`, `(71)-(107)` (`snapshotLeft`, `snapshotRight`,
  `exactDMDOperator`, `reducedDMDOperator`, `exactDMDModes`, `initialModalCoords`,
  `projectedDMDState`, `exactModalDMDState`).
- `sections/3_methodology.tex`: Eq. `(uncoupledDMD)`, `(coupledDMD)`, `(DMDExpansion)`
  (`uncoupledSnapshots`, `coupledSnapshots`, `compartmentSlice`); Eqs. `(proofCore)` one-step
  identity (`dmd_oneStep_mass_conservation`, `exactDMDOperator_invariant_conservation`);
  Theorem 2 equivariance proof lines 99–109 (`exactDMDOperator_permute_equivariant`,
  `exactDMDOperator_permute_charpoly`, `hasEigenvector_permute`, `hasEigenvalue_permute`,
  `projectedDMDState_permute_equivariant`).

## Formalization Notes

- `sections/2_fem_dmd.tex:87`: states that `\tilde{A}` is unitarily similar to `A` in general,
  whereas this holds only when `Uᵣ` is square orthogonal (full rank / un-truncated `r = D`). Here
  we prove isometry conjugation of the pseudoinverse (`pinv_conj_unitary`) and unitary/permutation
  similarity for `A` (`exactDMDOperator_permute_equivariant`).
- `sections/2_fem_dmd.tex:100`: `\tilde{u}_{k+1} = Ψ Λ b` omits the exponent `k + 1` on `Λ`
  (compare the continuous formula `Ψ exp(Ω_eig t) b` at line 104); `exactModalDMDState` restores
  the matrix power `Λ ^ k`.
- `sections/3_methodology.tex:108`: `\widetilde{A}` is a typographic slip for `\widehat{A}`.
- `sections/3_methodology.tex:65-98,111-126`: Theorem 1, Theorem 2's subset mass conservation,
  Theorem 3, and Remark 2 do not hold in general; explicit counterexamples are formalized in
  `RefutedDMDTheorems.lean`.
-/

namespace Papers.arxiv_2110_06375

open Matrix
open scoped ComplexOrder

public section

/-! ### 1. Snapshot Matrices and DMD Operators (Section 2 & Section 3) -/

section SnapshotOperators

variable {R : Type*} {n : ℕ}

/-- Given a snapshot sequence `u : Fin (m + 1) → (n → R)`, the left snapshot matrix
`Y₁ : Matrix (Fin d) (Fin m) R` whose `j`-th column is `u j.castSucc`. -/
def snapshotLeft {d m : ℕ} (u : Fin (m + 1) → (Fin d → R)) :
    Matrix (Fin d) (Fin m) R :=
  Matrix.of fun i j ↦ u j.castSucc i

theorem snapshotLeft_def {d m : ℕ} (u : Fin (m + 1) → (Fin d → R)) :
    snapshotLeft u = Matrix.of fun i j ↦ u j.castSucc i := by rfl

@[simp]
theorem snapshotLeft_apply {d m : ℕ} (u : Fin (m + 1) → (Fin d → R))
    (i : Fin d) (j : Fin m) :
    snapshotLeft u i j = u j.castSucc i := by rfl

/-- Given a snapshot sequence `u : Fin (m + 1) → (Fin d → R)`, the shifted right snapshot matrix
`Y₂ : Matrix (Fin d) (Fin m) R` whose `j`-th column is `u j.succ`. -/
def snapshotRight {d m : ℕ} (u : Fin (m + 1) → (Fin d → R)) :
    Matrix (Fin d) (Fin m) R :=
  Matrix.of fun i j ↦ u j.succ i

theorem snapshotRight_def {d m : ℕ} (u : Fin (m + 1) → (Fin d → R)) :
    snapshotRight u = Matrix.of fun i j ↦ u j.succ i := by rfl

@[simp]
theorem snapshotRight_apply {d m : ℕ} (u : Fin (m + 1) → (Fin d → R))
    (i : Fin d) (j : Fin m) :
    snapshotRight u i j = u j.succ i := by rfl

/-- Discrete-time dynamical orbit `u_{k+1} = F (u_k)` starting at `u₀` (Eq. `(dynamical)`). -/
def discreteFlowOrbit {S : Type*} (F : S → S) (u₀ : S) : ℕ → S
  | 0 => u₀
  | k + 1 => F (discreteFlowOrbit F u₀ k)

@[simp]
theorem discreteFlowOrbit_zero {S : Type*} (F : S → S) (u₀ : S) :
    discreteFlowOrbit F u₀ 0 = u₀ := by rfl

@[simp]
theorem discreteFlowOrbit_succ {S : Type*} (F : S → S) (u₀ : S) (k : ℕ) :
    discreteFlowOrbit F u₀ (k + 1) = F (discreteFlowOrbit F u₀ k) := by rfl

/-- Coupled snapshot vector stacking `n` compartments of spatial dimension `s` into `Fin (n * s)`,
matching Eq. `(coupledDMD)`. -/
def coupledState {n s : ℕ} (u : Fin n → Fin s → R) : Fin (n * s) → R :=
  fun k ↦ u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem coupledState_def {n s : ℕ} (u : Fin n → Fin s → R) :
    coupledState u = fun k ↦ u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp]
theorem coupledState_finProdFinEquiv {n s : ℕ} (u : Fin n → Fin s → R)
    (c : Fin n) (x : Fin s) :
    coupledState u (finProdFinEquiv (c, x)) = u c x := by
  simp [coupledState]

/-- Extract the `c`-th compartment slice `[(c)*s : (c+1)*s]` from a coupled state vector
(Eq. `(DMDExpansion)`). -/
def compartmentSlice {n s : ℕ} (z : Fin (n * s) → R) (c : Fin n) : Fin s → R :=
  fun x ↦ z (finProdFinEquiv (c, x))

theorem compartmentSlice_def {n s : ℕ} (z : Fin (n * s) → R) (c : Fin n) :
    compartmentSlice z c = fun x ↦ z (finProdFinEquiv (c, x)) := by rfl

@[simp]
theorem compartmentSlice_apply {n s : ℕ} (z : Fin (n * s) → R) (c : Fin n) (x : Fin s) :
    compartmentSlice z c x = z (finProdFinEquiv (c, x)) := by rfl

@[simp]
theorem compartmentSlice_coupledState {n s : ℕ} (u : Fin n → Fin s → R) (c : Fin n) :
    compartmentSlice (coupledState u) c = u c := by
  ext x
  simp

/-- Coupled snapshot matrix `Y` across all `n` compartments and `m + 1` time instants
(Eq. `(coupledDMD)`). -/
def coupledSnapshots {n s m : ℕ} (u : Fin (m + 1) → Fin n → Fin s → R) :
    Matrix (Fin (n * s)) (Fin (m + 1)) R :=
  Matrix.of fun i k ↦ coupledState (u k) i

theorem coupledSnapshots_def {n s m : ℕ} (u : Fin (m + 1) → Fin n → Fin s → R) :
    coupledSnapshots u = Matrix.of fun i k ↦ coupledState (u k) i := by rfl

@[simp]
theorem coupledSnapshots_apply {n s m : ℕ} (u : Fin (m + 1) → Fin n → Fin s → R)
    (i : Fin (n * s)) (k : Fin (m + 1)) :
    coupledSnapshots u i k = coupledState (u k) i := by rfl

/-- Uncoupled snapshot matrix `Y_c` for compartment `c` alone (Eq. `(uncoupledDMD)`). -/
def uncoupledSnapshots {n s m : ℕ} (u : Fin (m + 1) → Fin n → Fin s → R) (c : Fin n) :
    Matrix (Fin s) (Fin (m + 1)) R :=
  Matrix.of fun x k ↦ u k c x

theorem uncoupledSnapshots_def {n s m : ℕ} (u : Fin (m + 1) → Fin n → Fin s → R) (c : Fin n) :
    uncoupledSnapshots u c = Matrix.of fun x k ↦ u k c x := by rfl

@[simp]
theorem uncoupledSnapshots_apply {n s m : ℕ} (u : Fin (m + 1) → Fin n → Fin s → R)
    (c : Fin n) (x : Fin s) (k : Fin (m + 1)) :
    uncoupledSnapshots u c x k = u k c x := by rfl

end SnapshotOperators

section ExactAndReducedDMD

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- The exact DMD linear operator `A = Y₂ * Y₁⁺` over a star-ordered field
(`sections/2_fem_dmd.tex`). -/
noncomputable def exactDMDOperator {d m : ℕ} (Y₁ Y₂ : Matrix (Fin d) (Fin m) R) :
    Matrix (Fin d) (Fin d) R :=
  Y₂ * Y₁.pinv

theorem exactDMDOperator_def {d m : ℕ} (Y₁ Y₂ : Matrix (Fin d) (Fin m) R) :
    exactDMDOperator Y₁ Y₂ = Y₂ * Y₁.pinv := by rfl

/-- Exact DMD linear trajectory `k ↦ (exactDMDOperator Y₁ Y₂) ^ k *ᵥ u₀`. -/
noncomputable def exactDMDState {d m : ℕ} (Y₁ Y₂ : Matrix (Fin d) (Fin m) R)
    (u₀ : Fin d → R) (k : ℕ) : Fin d → R :=
  (exactDMDOperator Y₁ Y₂ ^ k) *ᵥ u₀

theorem exactDMDState_def {d m : ℕ} (Y₁ Y₂ : Matrix (Fin d) (Fin m) R)
    (u₀ : Fin d → R) (k : ℕ) :
    exactDMDState Y₁ Y₂ u₀ k = (exactDMDOperator Y₁ Y₂ ^ k) *ᵥ u₀ := by rfl

@[simp]
theorem exactDMDState_zero {d m : ℕ} (Y₁ Y₂ : Matrix (Fin d) (Fin m) R)
    (u₀ : Fin d → R) :
    exactDMDState Y₁ Y₂ u₀ 0 = u₀ := by
  simp [exactDMDState]

@[simp]
theorem exactDMDState_succ {d m : ℕ} (Y₁ Y₂ : Matrix (Fin d) (Fin m) R)
    (u₀ : Fin d → R) (k : ℕ) :
    exactDMDState Y₁ Y₂ u₀ (k + 1) =
      exactDMDOperator Y₁ Y₂ *ᵥ exactDMDState Y₁ Y₂ u₀ k := by
  simp [exactDMDState, pow_succ', Matrix.mulVec_mulVec]

/-- Uncoupled exact DMD trajectory for compartment `c`: run `exactDMDOperator` on compartment `c`'s
own snapshots `(Y_c)₁, (Y_c)₂`. -/
noncomputable def uncoupledExactDMD {n s m : ℕ} (u : Fin (m + 1) → Fin n → Fin s → R)
    (c : Fin n) (k : ℕ) : Fin s → R :=
  exactDMDState (snapshotLeft fun t ↦ u t c) (snapshotRight fun t ↦ u t c) (u 0 c) k

theorem uncoupledExactDMD_def {n s m : ℕ} (u : Fin (m + 1) → Fin n → Fin s → R)
    (c : Fin n) (k : ℕ) :
    uncoupledExactDMD u c k =
      exactDMDState (snapshotLeft fun t ↦ u t c) (snapshotRight fun t ↦ u t c) (u 0 c) k := by
  rfl

end ExactAndReducedDMD

section RealSVDDMD

/-- Reduced rank-`r` DMD operator `Ã = Uᵣᵀ * Y₂ * Vᵣ * Σᵣ⁻¹` from Eq. `(84)`. -/
noncomputable def reducedDMDOperator {d m r : ℕ} (D : CompactSVD d m r)
    (Y₂ : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  D.Uᵀ * Y₂ * D.V * (Matrix.diagonal D.s)⁻¹

theorem reducedDMDOperator_def {d m r : ℕ} (D : CompactSVD d m r)
    (Y₂ : Matrix (Fin d) (Fin m) ℝ) :
    reducedDMDOperator D Y₂ = D.Uᵀ * Y₂ * D.V * (Matrix.diagonal D.s)⁻¹ := by rfl

/-- Projected DMD state reconstruction `ũ_{k} = Uᵣ * Ã^k * Uᵣᵀ * u₀` in the POD basis `Uᵣ`. -/
noncomputable def projectedDMDState {d m r : ℕ} (D : CompactSVD d m r)
    (Y₂ : Matrix (Fin d) (Fin m) ℝ) (u₀ : Fin d → ℝ) (k : ℕ) : Fin d → ℝ :=
  D.U *ᵥ ((reducedDMDOperator D Y₂ ^ k) *ᵥ (D.Uᵀ *ᵥ u₀))

theorem projectedDMDState_def {d m r : ℕ} (D : CompactSVD d m r)
    (Y₂ : Matrix (Fin d) (Fin m) ℝ) (u₀ : Fin d → ℝ) (k : ℕ) :
    projectedDMDState D Y₂ u₀ k = D.U *ᵥ ((reducedDMDOperator D Y₂ ^ k) *ᵥ (D.Uᵀ *ᵥ u₀)) := by
  rfl

/-- Exact DMD mode matrix `Ψ = Y₂ * Vᵣ * Σᵣ⁻¹ * W` from Eq. `(94)`. -/
noncomputable def exactDMDModes {d m r : ℕ} (D : CompactSVD d m r)
    (Y₂ : Matrix (Fin d) (Fin m) ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin d) (Fin r) ℝ :=
  Y₂ * D.V * (Matrix.diagonal D.s)⁻¹ * W

theorem exactDMDModes_def {d m r : ℕ} (D : CompactSVD d m r)
    (Y₂ : Matrix (Fin d) (Fin m) ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    exactDMDModes D Y₂ W = Y₂ * D.V * (Matrix.diagonal D.s)⁻¹ * W := by rfl

/-- Initial modal amplitude vector `b = Ψ⁺ *ᵥ u₀` from `sections/2_fem_dmd.tex:107`. -/
noncomputable def initialModalCoords {d r : ℕ} (Psi : Matrix (Fin d) (Fin r) ℝ)
    (u₀ : Fin d → ℝ) : Fin r → ℝ :=
  Psi.pinv *ᵥ u₀

theorem initialModalCoords_def {d r : ℕ} (Psi : Matrix (Fin d) (Fin r) ℝ) (u₀ : Fin d → ℝ) :
    initialModalCoords Psi u₀ = Psi.pinv *ᵥ u₀ := by rfl

/-- Exact modal DMD state reconstruction `ũ_k = Ψ * Λ^k * (Ψ⁺ *ᵥ u₀)`
(correcting the omitted exponent `k + 1` in Eq. `(100)`). -/
noncomputable def exactModalDMDState {d r : ℕ} (Psi : Matrix (Fin d) (Fin r) ℝ)
    (Lambda : Matrix (Fin r) (Fin r) ℝ) (u₀ : Fin d → ℝ) (k : ℕ) : Fin d → ℝ :=
  Psi *ᵥ ((Lambda ^ k) *ᵥ initialModalCoords Psi u₀)

theorem exactModalDMDState_def {d r : ℕ} (Psi : Matrix (Fin d) (Fin r) ℝ)
    (Lambda : Matrix (Fin r) (Fin r) ℝ) (u₀ : Fin d → ℝ) (k : ℕ) :
    exactModalDMDState Psi Lambda u₀ k = Psi *ᵥ ((Lambda ^ k) *ᵥ initialModalCoords Psi u₀) := by
  rfl

end RealSVDDMD

/-! ### 2. Sound Mass Conservation & Invariant-Subspace Lemmas (Section 3.1) -/

section MassConservation

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- On any vector `u` in the column range of `Y₁`, `Y₁ * Y₁.pinv *ᵥ u = u`. -/
theorem mul_pinv_mulVec_of_mem_range {d m : ℕ} (Y₁ : Matrix (Fin d) (Fin m) R)
    {u : Fin d → R} (hu : ∃ c : Fin m → R, Y₁ *ᵥ c = u) :
    (Y₁ * Y₁.pinv) *ᵥ u = u := by
  rcases hu with ⟨c, rfl⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

/-- **One-step / training-subspace conservation identity**: whenever every column of `Y₁` and
`Y₂` has weight-vector inner product `w ⬝ᵥ col = C` (`w ᵥ* Y₁ = const C` and `w ᵥ* Y₂ = const C`)
and `u` lies in the column space of `Y₁`, one application of `A = Y₂ * Y₁.pinv` preserves `w ⬝ᵥ ·`
(extending Eqs. `(proofCore)` lines 86–91 to arbitrary weight vectors `w`, including `1` and subset
indicators `1̃`). -/
theorem exactDMDOperator_step_weight_conservation {d m : ℕ}
    (Y₁ Y₂ : Matrix (Fin d) (Fin m) R) (w : Fin d → R) (C : R)
    (hY₁ : w ᵥ* Y₁ = fun _ ↦ C) (hY₂ : w ᵥ* Y₂ = fun _ ↦ C)
    {u : Fin d → R} (hu : ∃ c : Fin m → R, Y₁ *ᵥ c = u) :
    w ⬝ᵥ (exactDMDOperator Y₁ Y₂ *ᵥ u) = w ⬝ᵥ u := by
  rw [exactDMDOperator_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  calc
    (w ᵥ* Y₂) ⬝ᵥ (Y₁.pinv *ᵥ u)
        = (w ᵥ* Y₁) ⬝ᵥ (Y₁.pinv *ᵥ u) := by rw [hY₂, hY₁]
    _ = w ⬝ᵥ ((Y₁ * Y₁.pinv) *ᵥ u) := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = w ⬝ᵥ u := by rw [mul_pinv_mulVec_of_mem_range Y₁ hu]

/-- Specialization of `exactDMDOperator_step_weight_conservation` to `w = 1` and `u = u₀`,
formalizing the valid one-step content of Eq. `(proofCore)` when `u₀` is a column of `Y₁`. -/
theorem dmd_oneStep_mass_conservation {d m : ℕ} [NeZero m]
    (u : Fin (m + 1) → Fin d → R) (C : R)
    (hu : ∀ k : Fin (m + 1), (∑ i : Fin d, u k i) = C) :
    ∑ i : Fin d, exactDMDState (snapshotLeft u) (snapshotRight u) (u 0) 1 i = C := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have honeLeft : (fun _ : Fin d ↦ (1 : R)) ᵥ* snapshotLeft u = fun _ ↦ C := by
    ext j
    simp only [Matrix.vecMul, dotProduct, one_mul, snapshotLeft_apply]
    exact hu j.castSucc
  have honeRight : (fun _ : Fin d ↦ (1 : R)) ᵥ* snapshotRight u = fun _ ↦ C := by
    ext j
    simp only [Matrix.vecMul, dotProduct, one_mul, snapshotRight_apply]
    exact hu j.succ
  have hu₀ : ∃ c : Fin m → R, snapshotLeft u *ᵥ c = u 0 := by
    refine ⟨Pi.single ⟨0, hm⟩ 1, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hstep := exactDMDOperator_step_weight_conservation (snapshotLeft u) (snapshotRight u)
    (fun _ ↦ 1) C honeLeft honeRight hu₀
  have h0 : (fun _ : Fin d ↦ (1 : R)) ⬝ᵥ u 0 = C := by
    simpa [dotProduct] using hu 0
  rw [h0] at hstep
  simpa [exactDMDState, dotProduct] using hstep

/-- **Sufficient condition for Theorem 1 (invariant column subspace)**: if all columns of `Y₁` and
`Y₂` have constant weight `C`, `u₀` lies in `col(Y₁)`, and `col(Y₂) ≤ col(Y₁)`, then `col(Y₁)`
is `exactDMDOperator Y₁ Y₂`-invariant and all-time `exactDMDState` preserves `w ⬝ᵥ ·`. -/
theorem exactDMDOperator_invariant_conservation {d m : ℕ}
    (Y₁ Y₂ : Matrix (Fin d) (Fin m) R) (w : Fin d → R) (C : R)
    (hY₁ : w ᵥ* Y₁ = fun _ ↦ C) (hY₂ : w ᵥ* Y₂ = fun _ ↦ C)
    (hInv : ∀ j : Fin m, ∃ c : Fin m → R, Y₁ *ᵥ c = Y₂.col j)
    {u₀ : Fin d → R} (hu₀ : ∃ c : Fin m → R, Y₁ *ᵥ c = u₀) (k : ℕ) :
    (∃ c : Fin m → R, Y₁ *ᵥ c = exactDMDState Y₁ Y₂ u₀ k) ∧
      w ⬝ᵥ exactDMDState Y₁ Y₂ u₀ k = w ⬝ᵥ u₀ := by
  induction k with
  | zero => exact ⟨by simpa using hu₀, by simp⟩
  | succ k ih =>
    rcases ih with ⟨hk_mem, hk_mass⟩
    have hstep_mem : ∃ c : Fin m → R, Y₁ *ᵥ c = exactDMDState Y₁ Y₂ u₀ (k + 1) := by
      let hv := Y₁.pinv *ᵥ exactDMDState Y₁ Y₂ u₀ k
      have hcol : ∀ j : Fin m, ∃ c : Fin m → R, Y₁ *ᵥ c = fun i ↦ Y₂ i j := hInv
      choose c hc using hcol
      refine ⟨∑ j : Fin m, hv j • c j, ?_⟩
      ext i
      rw [Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul]
      have hsum : (∑ j : Fin m, hv j • (Y₁ *ᵥ c j)) i =
          ∑ j : Fin m, hv j * (Y₁ *ᵥ c j) i := by
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum]
      simp_rw [hc]
      rw [exactDMDState_succ, exactDMDOperator_def, ← Matrix.mulVec_mulVec]
      simp [hv, Matrix.mulVec, dotProduct, mul_comm]
    have hstep_mass : w ⬝ᵥ exactDMDState Y₁ Y₂ u₀ (k + 1) = w ⬝ᵥ exactDMDState Y₁ Y₂ u₀ k := by
      rw [exactDMDState_succ]
      exact exactDMDOperator_step_weight_conservation Y₁ Y₂ w C hY₁ hY₂ hk_mem
    exact ⟨hstep_mem, hstep_mass.trans hk_mass⟩

/-- If `D` is a compact SVD of `Y₁` with strictly nonzero singular values `D.s` and
`Ã * W = W * Λ`, then `A * Ψ = Ψ * Λ` (`sections/2_fem_dmd.tex`, `sections/3_methodology.tex`).
Notice that when `Ψ` is not square/invertible, Eq. `(85)` (`Ψ Λ Ψ⁻¹ = A`) need not hold. -/
theorem exactDMDOperator_modal_relation {d m r : ℕ}
    {Y₁ Y₂ : Matrix (Fin d) (Fin m) ℝ} {D : CompactSVD d m r}
    (hD : D.IsCompactSVD Y₁)
    {W Lambda : Matrix (Fin r) (Fin r) ℝ}
    (hEig : reducedDMDOperator D Y₂ * W = W * Lambda)
    (hs_pos : ∀ i : Fin r, D.s i ≠ 0) :
    exactDMDOperator Y₁ Y₂ * exactDMDModes D Y₂ W = exactDMDModes D Y₂ W * Lambda := by
  have hU : D.Uᵀ * D.U = 1 := by simpa [Matrix.isOrthonormalCols_iff] using hD.1
  have hV : D.Vᵀ * D.V = 1 := by simpa [Matrix.isOrthonormalCols_iff] using hD.2.1
  have hY₁eval : Y₁ = D.U * Matrix.diagonal D.s * D.Vᵀ := hD.2.2.2
  have hsinv : Matrix.diagonal D.s * (Matrix.diagonal D.s)⁻¹ = 1 := by
    rw [Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Matrix.one_apply_eq]
      exact congrFun (Ring.mul_inverse_cancel D.s (Pi.isUnit_iff.mpr fun k ↦ (hs_pos k).isUnit)) i
    · simp [hij]
  have hinv_s : (Matrix.diagonal D.s)⁻¹ * Matrix.diagonal D.s = 1 := by
    rw [Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Matrix.one_apply_eq]
      exact congrFun (Ring.inverse_mul_cancel D.s (Pi.isUnit_iff.mpr fun k ↦ (hs_pos k).isUnit)) i
    · simp [hij]
  have hMP : IsMoorePenroseInverse Y₁ (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        Y₁ * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * Y₁
            = (D.U * Matrix.diagonal D.s * D.Vᵀ) * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) *
                (D.U * Matrix.diagonal D.s * D.Vᵀ) := by rw [hY₁eval]
        _ = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * (Matrix.diagonal D.s)⁻¹ *
                (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = D.U * (Matrix.diagonal D.s * (Matrix.diagonal D.s)⁻¹) *
                Matrix.diagonal D.s * D.Vᵀ := by
              rw [hV, Matrix.mul_one, hU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = Y₁ := by rw [hsinv, Matrix.mul_one, hY₁eval]
    · calc
        (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * Y₁ *
            (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ)
            = (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ) *
                (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) := by rw [hY₁eval]
        _ = D.V * (Matrix.diagonal D.s)⁻¹ * (D.Uᵀ * D.U) * Matrix.diagonal D.s *
                (D.Vᵀ * D.V) * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = D.V * ((Matrix.diagonal D.s)⁻¹ * Matrix.diagonal D.s) *
                (Matrix.diagonal D.s)⁻¹ * D.Uᵀ := by
              rw [hU, Matrix.mul_one, hV, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ := by rw [hinv_s, Matrix.mul_one]
    · have hprod : Y₁ * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) = D.U * D.Uᵀ := by
        calc
          Y₁ * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ)
              = (D.U * Matrix.diagonal D.s * D.Vᵀ) * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) :=
                by rw [hY₁eval]
          _ = D.U * (Matrix.diagonal D.s * ((D.Vᵀ * D.V) * (Matrix.diagonal D.s)⁻¹)) * D.Uᵀ :=
                by simp only [Matrix.mul_assoc]
          _ = D.U * D.Uᵀ := by rw [hV, Matrix.one_mul, hsinv, Matrix.mul_one]
      rw [hprod]
      exact Matrix.isHermitian_mul_conjTranspose_self D.U
    · have hprod : (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * Y₁ = D.V * D.Vᵀ := by
        calc
          (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * Y₁
              = (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ) :=
                by rw [hY₁eval]
          _ = D.V * ((Matrix.diagonal D.s)⁻¹ * ((D.Uᵀ * D.U) * Matrix.diagonal D.s)) * D.Vᵀ :=
                by simp only [Matrix.mul_assoc]
          _ = D.V * D.Vᵀ := by rw [hU, Matrix.one_mul, hinv_s, Matrix.mul_one]
      rw [hprod]
      exact Matrix.isHermitian_mul_conjTranspose_self D.V
  have hpinv_eq : Y₁.pinv = D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ :=
    (IsMoorePenroseInverse.eq_pinv hMP).symm
  have hLeft : exactDMDOperator Y₁ Y₂ * exactDMDModes D Y₂ W =
      Y₂ * D.V * (Matrix.diagonal D.s)⁻¹ * reducedDMDOperator D Y₂ * W := by
    calc
      exactDMDOperator Y₁ Y₂ * exactDMDModes D Y₂ W
          = Y₂ * (Y₁.pinv * (Y₂ * D.V * (Matrix.diagonal D.s)⁻¹ * W)) := by
            simp [exactDMDOperator, exactDMDModes, Matrix.mul_assoc]
      _ = Y₂ * D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ * Y₂ * D.V * (Matrix.diagonal D.s)⁻¹ * W := by
            rw [hpinv_eq]
            simp only [Matrix.mul_assoc]
      _ = Y₂ * D.V * (Matrix.diagonal D.s)⁻¹ * reducedDMDOperator D Y₂ * W := by
            simp only [reducedDMDOperator, Matrix.mul_assoc]
  calc
    exactDMDOperator Y₁ Y₂ * exactDMDModes D Y₂ W
        = Y₂ * D.V * (Matrix.diagonal D.s)⁻¹ * (reducedDMDOperator D Y₂ * W) := by
          rw [hLeft]; simp only [Matrix.mul_assoc]
    _ = Y₂ * D.V * (Matrix.diagonal D.s)⁻¹ * (W * Lambda) := by rw [hEig]
    _ = exactDMDModes D Y₂ W * Lambda := by simp only [exactDMDModes, Matrix.mul_assoc]

/-- Under the hypotheses `A * Ψ = Ψ * Λ` and invertible `Ψ` (`IsUnit Ψ`), the modal DMD trajectory
coincides with the exact operator trajectory `k ↦ A ^ k *ᵥ u₀` (justifying Eq. `(85)` when `Ψ`
is square and invertible). -/
theorem modal_reconstruction_eq_operator_of_unit {d : ℕ}
    {A Psi Lambda : Matrix (Fin d) (Fin d) ℝ}
    (hPsi : IsUnit Psi) (hAPsi : A * Psi = Psi * Lambda) (u₀ : Fin d → ℝ) (k : ℕ) :
    exactModalDMDState Psi Lambda u₀ k = (A ^ k) *ᵥ u₀ := by
  have hPow : ∀ n : ℕ, A ^ n * Psi = Psi * Lambda ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        A ^ (n + 1) * Psi = A ^ n * (A * Psi) := by rw [pow_succ, Matrix.mul_assoc]
        _ = (A ^ n * Psi) * Lambda := by rw [hAPsi, Matrix.mul_assoc]
        _ = Psi * Lambda ^ (n + 1) := by rw [ih, Matrix.mul_assoc, pow_succ]
  have hpinv : Psi.pinv = Psi⁻¹ := hPsi.pinv_eq_inv
  have hdet : IsUnit Psi.det := (Matrix.isUnit_iff_isUnit_det Psi).mp hPsi
  have hmul : Psi * Psi⁻¹ = 1 := Psi.mul_nonsing_inv hdet
  rw [exactModalDMDState_def, initialModalCoords_def, hpinv, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← hPow k, Matrix.mul_assoc, hmul, Matrix.mul_one]

end MassConservation

/-! ### 3. Unitary / Permutation Conjugation & Theorem 2 Equivariance (Section 3.1) -/

section PermutationEquivariance

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- **Isometry conjugation of the Moore–Penrose pseudoinverse**: if `P` has orthonormal columns
(`Pᴴ * P = 1`) and `Q` has orthonormal rows (`Q * Qᴴ = 1`), then
`(P * A * Q).pinv = Qᴴ * A.pinv * Pᴴ`. -/
theorem pinv_conj_unitary {l m n p : ℕ}
    (P : Matrix (Fin l) (Fin m) R) (A : Matrix (Fin m) (Fin n) R) (Q : Matrix (Fin n) (Fin p) R)
    (hP₁ : Pᴴ * P = 1) (hQ₂ : Q * Qᴴ = 1) :
    (P * A * Q).pinv = Qᴴ * A.pinv * Pᴴ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (P * A * Q) * (Qᴴ * A.pinv * Pᴴ) * (P * A * Q)
          = P * A * (Q * Qᴴ) * A.pinv * (Pᴴ * P) * A * Q := by simp only [Matrix.mul_assoc]
      _ = P * (A * A.pinv * A) * Q := by
            rw [hQ₂, Matrix.mul_one, hP₁, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = P * A * Q := by rw [Matrix.mul_pinv_mul_self]
  · calc
      (Qᴴ * A.pinv * Pᴴ) * (P * A * Q) * (Qᴴ * A.pinv * Pᴴ)
          = Qᴴ * A.pinv * (Pᴴ * P) * A * (Q * Qᴴ) * A.pinv * Pᴴ := by
            simp only [Matrix.mul_assoc]
      _ = Qᴴ * (A.pinv * A * A.pinv) * Pᴴ := by
            rw [hP₁, Matrix.mul_one, hQ₂, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Qᴴ * A.pinv * Pᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · have hEq : (P * A * Q) * (Qᴴ * A.pinv * Pᴴ) = P * (A * A.pinv) * Pᴴ := by
      calc
        (P * A * Q) * (Qᴴ * A.pinv * Pᴴ)
            = P * A * (Q * Qᴴ) * A.pinv * Pᴴ := by simp only [Matrix.mul_assoc]
        _ = P * (A * A.pinv) * Pᴴ := by rw [hQ₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hEq, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.isHermitian_mul_pinv A]
    simp only [Matrix.mul_assoc]
  · have hEq : (Qᴴ * A.pinv * Pᴴ) * (P * A * Q) = Qᴴ * (A.pinv * A) * Q := by
      calc
        (Qᴴ * A.pinv * Pᴴ) * (P * A * Q)
            = Qᴴ * A.pinv * (Pᴴ * P) * A * Q := by simp only [Matrix.mul_assoc]
        _ = Qᴴ * (A.pinv * A) * Q := by rw [hP₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hEq, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.isHermitian_pinv_mul A]
    simp only [Matrix.mul_assoc]

omit [PartialOrder R] [StarOrderedRing R] in
private lemma permMatrix_mul_conjTranspose {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    σ.permMatrix R * (σ.permMatrix R)ᴴ = 1 := by
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

omit [PartialOrder R] [StarOrderedRing R] in
private lemma permMatrix_conjTranspose_mul {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (σ.permMatrix R)ᴴ * σ.permMatrix R = 1 := by
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

omit [PartialOrder R] [StarOrderedRing R] in
/-- Every permutation matrix `P = σ.permMatrix R` is a unit with inverse `Pᴴ` (and `P⁻¹ = Pᵀ`). -/
theorem permMatrix_isUnit {d : ℕ} (σ : Equiv.Perm (Fin d)) : IsUnit (σ.permMatrix R) :=
  ⟨⟨σ.permMatrix R, (σ.permMatrix R)ᴴ, permMatrix_mul_conjTranspose σ,
    permMatrix_conjTranspose_mul σ⟩, rfl⟩

/-- Left multiplication by a permutation matrix preserves the Moore–Penrose pseudoinverse as
`(P * Y).pinv = Y.pinv * P⁻¹` (equivalently `Y.pinv * Pᴴ`). -/
theorem pinv_permMatrix_mul {d m : ℕ} (σ : Equiv.Perm (Fin d)) (Y : Matrix (Fin d) (Fin m) R) :
    (σ.permMatrix R * Y).pinv = Y.pinv * (σ.permMatrix R)ᴴ := by
  have hQ₂ : (1 : Matrix (Fin m) (Fin m) R) * (1 : Matrix (Fin m) (Fin m) R)ᴴ = 1 := by simp
  have h := pinv_conj_unitary (σ.permMatrix R) Y (1 : Matrix (Fin m) (Fin m) R)
    (permMatrix_conjTranspose_mul σ) hQ₂
  simpa using h

/-- **Theorem 2 permutation equivariance for exact DMD operators**
(`sections/3_methodology.tex:99-109`, Eq. `(permutation)`): reordering compartments via a
permutation matrix `P = σ.permMatrix R` sends `Y₁, Y₂` to `P * Y₁, P * Y₂` and conjugates the exact
DMD operator by `P`:
`exactDMDOperator (P * Y₁) (P * Y₂) = P * exactDMDOperator Y₁ Y₂ * P⁻¹`. -/
theorem exactDMDOperator_permute_equivariant {d m : ℕ} (σ : Equiv.Perm (Fin d))
    (Y₁ Y₂ : Matrix (Fin d) (Fin m) R) :
    exactDMDOperator (σ.permMatrix R * Y₁) (σ.permMatrix R * Y₂) =
      σ.permMatrix R * exactDMDOperator Y₁ Y₂ * (σ.permMatrix R)ᴴ := by
  rw [exactDMDOperator_def, pinv_permMatrix_mul σ Y₁, exactDMDOperator_def]
  simp only [Matrix.mul_assoc]

/-- Inverse-notation form `P * A * P⁻¹` of `exactDMDOperator_permute_equivariant`, matching
Eq. `(permutation)` line 106 verbatim (`P A P⁻¹ = \widehat{A}`). -/
theorem exactDMDOperator_permute_equivariant_inv {d m : ℕ} (σ : Equiv.Perm (Fin d))
    (Y₁ Y₂ : Matrix (Fin d) (Fin m) R) :
    exactDMDOperator (σ.permMatrix R * Y₁) (σ.permMatrix R * Y₂) =
      σ.permMatrix R * exactDMDOperator Y₁ Y₂ * (σ.permMatrix R)⁻¹ := by
  have hinv : (σ.permMatrix R)⁻¹ = (σ.permMatrix R)ᴴ :=
    Matrix.inv_eq_right_inv (permMatrix_mul_conjTranspose σ)
  rw [hinv]
  exact exactDMDOperator_permute_equivariant σ Y₁ Y₂

/-- Reordered exact DMD operator `P * A * P⁻¹` has the exact same characteristic polynomial as `A`,
hence the same eigenvalues (`sections/3_methodology.tex:108`). -/
theorem exactDMDOperator_permute_charpoly {d m : ℕ} (σ : Equiv.Perm (Fin d))
    (Y₁ Y₂ : Matrix (Fin d) (Fin m) R) :
    (exactDMDOperator (σ.permMatrix R * Y₁) (σ.permMatrix R * Y₂)).charpoly =
      (exactDMDOperator Y₁ Y₂).charpoly := by
  rw [exactDMDOperator_permute_equivariant σ Y₁ Y₂]
  let P := σ.permMatrix R
  let A := exactDMDOperator Y₁ Y₂
  change (P * A * Pᴴ).charpoly = A.charpoly
  rw [Matrix.charpoly_mul_comm (P * A) Pᴴ, ← Matrix.mul_assoc,
    permMatrix_conjTranspose_mul σ, Matrix.one_mul]

/-- If `w` is an eigenvector of `A = exactDMDOperator Y₁ Y₂` with eigenvalue `lam`, then `P *ᵥ w`
is an eigenvector of `Â = exactDMDOperator (P * Y₁) (P * Y₂)` with the same eigenvalue `lam`
(`sections/3_methodology.tex:108-109`). -/
theorem hasEigenvector_permute {d m : ℕ} (σ : Equiv.Perm (Fin d))
    (Y₁ Y₂ : Matrix (Fin d) (Fin m) R) {lam : R} {w : Fin d → R}
    (hw : Module.End.HasEigenvector (exactDMDOperator Y₁ Y₂).mulVecLin lam w) :
    Module.End.HasEigenvector
      (exactDMDOperator (σ.permMatrix R * Y₁) (σ.permMatrix R * Y₂)).mulVecLin
      lam (σ.permMatrix R *ᵥ w) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hw ⊢
  rcases hw with ⟨hwEig, hwNe⟩
  refine ⟨?_, ?_⟩
  · rw [exactDMDOperator_permute_equivariant σ Y₁ Y₂]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc, permMatrix_conjTranspose_mul σ, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    have hmul : exactDMDOperator Y₁ Y₂ *ᵥ w = lam • w := hwEig
    rw [hmul, Matrix.mulVec_smul]
  · intro hzero
    apply hwNe
    calc
      w = ((σ.permMatrix R)ᴴ * σ.permMatrix R) *ᵥ w := by
        rw [permMatrix_conjTranspose_mul σ, Matrix.one_mulVec]
      _ = (σ.permMatrix R)ᴴ *ᵥ (σ.permMatrix R *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]

/-- Reordering compartments preserves all eigenvalues of the exact DMD operator. -/
theorem hasEigenvalue_permute {d m : ℕ} (σ : Equiv.Perm (Fin d))
    (Y₁ Y₂ : Matrix (Fin d) (Fin m) R) (lam : R) :
    Module.End.HasEigenvalue
      (exactDMDOperator (σ.permMatrix R * Y₁) (σ.permMatrix R * Y₂)).mulVecLin lam ↔
      Module.End.HasEigenvalue (exactDMDOperator Y₁ Y₂).mulVecLin lam := by
  constructor
  · intro h
    obtain ⟨w', hw'⟩ := h.exists_hasEigenvector
    have hback := hasEigenvector_permute σ⁻¹ (σ.permMatrix R * Y₁) (σ.permMatrix R * Y₂) hw'
    have hback₁ : σ⁻¹.permMatrix R * (σ.permMatrix R * Y₁) = Y₁ := by
      rw [← Matrix.mul_assoc, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one,
        Matrix.one_mul]
    have hback₂ : σ⁻¹.permMatrix R * (σ.permMatrix R * Y₂) = Y₂ := by
      rw [← Matrix.mul_assoc, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one,
        Matrix.one_mul]
    rw [hback₁, hback₂] at hback
    exact Module.End.hasEigenvalue_of_hasEigenvector hback
  · intro h
    obtain ⟨w, hw⟩ := h.exists_hasEigenvector
    exact Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_permute σ Y₁ Y₂ hw)

/-- Exact DMD trajectory equivariance under permutation:
`exactDMDState (P * Y₁) (P * Y₂) (P *ᵥ u₀) k = P *ᵥ exactDMDState Y₁ Y₂ u₀ k`. -/
theorem exactDMDState_permute_equivariant {d m : ℕ} (σ : Equiv.Perm (Fin d))
    (Y₁ Y₂ : Matrix (Fin d) (Fin m) R) (u₀ : Fin d → R) (k : ℕ) :
    exactDMDState (σ.permMatrix R * Y₁) (σ.permMatrix R * Y₂) (σ.permMatrix R *ᵥ u₀) k =
      σ.permMatrix R *ᵥ exactDMDState Y₁ Y₂ u₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [exactDMDState_succ, exactDMDState_succ, ih, exactDMDOperator_permute_equivariant σ Y₁ Y₂]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, permMatrix_conjTranspose_mul σ,
      Matrix.mul_one]

/-- Reindexing left singular vectors of a compact SVD by a permutation `σ` leaves
`reducedDMDOperator` invariant. -/
theorem reducedDMDOperator_svd_permute {d m r : ℕ} (σ : Equiv.Perm (Fin d))
    (D : CompactSVD d m r) (Y₂ : Matrix (Fin d) (Fin m) ℝ) :
    let D' : CompactSVD d m r := ⟨σ.permMatrix ℝ * D.U, D.s, D.V⟩
    reducedDMDOperator D' (σ.permMatrix ℝ * Y₂) = reducedDMDOperator D Y₂ := by
  intro D'
  have hP : (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
    have h := permMatrix_conjTranspose_mul (R := ℝ) σ
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  calc
    reducedDMDOperator D' (σ.permMatrix ℝ * Y₂)
        = (D.Uᵀ * ((σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ) * Y₂) * D.V *
            (Matrix.diagonal D.s)⁻¹ := by
          simp [reducedDMDOperator, D', Matrix.transpose_mul, Matrix.mul_assoc]
    _ = reducedDMDOperator D Y₂ := by
          rw [hP, Matrix.mul_one]
          simp [reducedDMDOperator, Matrix.mul_assoc]

/-- Projected DMD state equivariance under permutation of coordinates:
`projectedDMDState ⟨P * D.U, D.s, D.V⟩ (P * Y₂) (P *ᵥ u₀) k = P *ᵥ projectedDMDState D Y₂ u₀ k`. -/
theorem projectedDMDState_permute_equivariant {d m r : ℕ} (σ : Equiv.Perm (Fin d))
    (D : CompactSVD d m r) (Y₂ : Matrix (Fin d) (Fin m) ℝ) (u₀ : Fin d → ℝ) (k : ℕ) :
    let D' : CompactSVD d m r := ⟨σ.permMatrix ℝ * D.U, D.s, D.V⟩
    projectedDMDState D' (σ.permMatrix ℝ * Y₂) (σ.permMatrix ℝ *ᵥ u₀) k =
      σ.permMatrix ℝ *ᵥ projectedDMDState D Y₂ u₀ k := by
  intro D'
  have hP : (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
    have h := permMatrix_conjTranspose_mul (R := ℝ) σ
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hRed := reducedDMDOperator_svd_permute σ D Y₂
  dsimp only at hRed ⊢
  rw [projectedDMDState_def, projectedDMDState_def, hRed]
  have hU : D'.Uᵀ *ᵥ (σ.permMatrix ℝ *ᵥ u₀) = D.Uᵀ *ᵥ u₀ := by
    rw [Matrix.mulVec_mulVec]
    simp only [D', Matrix.transpose_mul, Matrix.mul_assoc, hP, Matrix.mul_one]
  rw [hU]
  simp only [D', Matrix.mulVec_mulVec, Matrix.mul_assoc]

end PermutationEquivariance

end

end Papers.arxiv_2110_06375
