/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junaid Majeed Bhat, Gaëtan Cane, Cédric
   Bernardin, Abhishek Dhar, "Heat Transport in an Ordered Harmonic Chain in Presence of a
   Uniform Magnetic Field", arXiv:2106.12069, https://arxiv.org/abs/2106.12069, DOI:
   https://doi.org/10.1007/s10955-021-02848-5. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_12069.Defs
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Observability

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetric-Gauge Hamiltonian, Observability, Hurwitz Stability, and NESS

This module formalizes the dynamical, Lyapunov-dissipative, and nonequilibrium steady-state (NESS)
foundations of the charged harmonic chain in a perpendicular magnetic field under standard Lean
axioms:

1. **Symmetric-gauge Hamiltonian and conservative equations of motion**:
   `MagneticChain.hamiltonian`, `MagneticChain.hamiltonianAsWritten`, `MagneticChain.energyMatrix`,
   `MagneticChain.posDef_energyMatrix`, energy equivalence on velocity phase space, Hamilton's
   equations yielding the Lorentz force `± e B_n \dot{y}_n / \dot{x}_n`, comparison with the
   factor-of-2 discrepancy in `hamiltonianAsWritten`, and exact energy conservation under
   `MagneticChain.conservativeDrift`.
2. **Dissipation identity, Kalman observability, and Hurwitz stability**:
   `MagneticChain.conservativeDrift`, `MagneticChain.bathObsMatrix`,
   `MagneticChain.bathGainMatrix`, the observer decomposition
   `C.driftMatrix = C.conservativeDrift - C.bathGainMatrix * C.bathObsMatrix`, the exact Lyapunov
   dissipation identity, Kalman observability `MagneticChain.isObservable_conservativeDrift` for
   both free and fixed boundaries (including `N = 1`), and Hurwitz stability
   `MagneticChain.isHurwitzStable_driftMatrix`.
3. **NESS covariance and weak Gaussian convergence**:
   `MagneticChain.steadyCovariance`, the continuous Lyapunov equation, uniqueness, symmetry,
   positive semidefiniteness, transient Ornstein–Uhlenbeck covariance convergence, and weak
   convergence of transient multivariate Gaussian distributions to the Gaussian NESS.
4. **Deterministic Langevin equations-of-motion bridge**:
   `neg_stiffnessMatrix_mulVec_apply`, `MagneticChain.boundaryForceMatrix`,
   `MagneticChain.stateOfCoords`, `MagneticChain.langevin_eom_of_driftMatrix`, and
   `MagneticChain.driftMatrix_of_langevin_eom`.

## Source correspondence

`ordered_JStatPV7.tex` (`arXiv:2106.12069`):
- `\label{sec:model}` (`\eqref{xiddot}`–`\eqref{yiddot}`): symmetric-gauge Hamiltonian,
  deterministic Langevin equations of motion, conservative Lorentz equations, Lyapunov stability
  of the drift matrix, and Gaussian NESS covariance convergence.

## Formalization Notes

- Symmetric-gauge vector potential / Hamiltonian: the source omits the
  `1/2` factor in the vector potential and minimal-coupling momentum terms;
  `MagneticChain.hamiltonianAsWritten` records the literal expression and proves it yields a
  doubled Lorentz force `± 2 e B_n` (with an explicit global trajectory witness), while
  `MagneticChain.hamiltonian` restores `1/2` and reproduces `\eqref{xiddot}`–`\eqref{yiddot}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace Papers.arxiv_2106_12069

/-- Boundary-dependent `Fintype` instance for `ChainPosIdx bc N`. -/
scoped instance instFintypeChainPosIdx (bc : ChainBoundary) (N : ℕ) :
    Fintype (ChainPosIdx bc N) :=
  match bc with
  | .fixed => inferInstanceAs (Fintype (Fin N))
  | .free => inferInstanceAs (Fintype (Fin (N - 1)))

/-- Boundary-dependent `DecidableEq` instance for `ChainPosIdx bc N`. -/
scoped instance instDecidableEqChainPosIdx (bc : ChainBoundary) (N : ℕ) :
    DecidableEq (ChainPosIdx bc N) :=
  match bc with
  | .fixed => inferInstanceAs (DecidableEq (Fin N))
  | .free => inferInstanceAs (DecidableEq (Fin (N - 1)))

/-! ### 1. Symmetric-Gauge Hamiltonian, Energy Matrix, and Conservative Equations of Motion -/

private noncomputable def scaledMagneticHamiltonian (α : ℝ) (C : MagneticChain)
    (x y px py : Fin C.N → ℝ) : ℝ :=
  (∑ n : Fin C.N,
    ((px n + α * C.e * C.B n * y n) ^ 2 / (2 * C.m) +
      (py n - α * C.e * C.B n * x n) ^ 2 / (2 * C.m))) +
    (1 / 2 : ℝ) * (x ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ x +
      y ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ y)

/-- Symmetric-gauge Hamiltonian of the charged harmonic chain with vector potential
`A_n = (1/2)(-B_n y_n, B_n x_n, 0)`. -/
noncomputable def MagneticChain.hamiltonian (C : MagneticChain) (x y px py : Fin C.N → ℝ) : ℝ :=
  scaledMagneticHamiltonian (1 / 2 : ℝ) C x y px py

/-- Definitional expansion of `MagneticChain.hamiltonian`. -/
theorem MagneticChain.hamiltonian_def (C : MagneticChain) (x y px py : Fin C.N → ℝ) :
    C.hamiltonian x y px py =
      (∑ n : Fin C.N,
        ((px n + (1 / 2 : ℝ) * C.e * C.B n * y n) ^ 2 / (2 * C.m) +
          (py n - (1 / 2 : ℝ) * C.e * C.B n * x n) ^ 2 / (2 * C.m))) +
        (1 / 2 : ℝ) * (x ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ x +
          y ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ y) := by rfl

/-- Literal Hamiltonian written in the source without the symmetric-gauge `1/2` factor. -/
noncomputable def MagneticChain.hamiltonianAsWritten (C : MagneticChain)
    (x y px py : Fin C.N → ℝ) : ℝ :=
  scaledMagneticHamiltonian 1 C x y px py

/-- Definitional expansion of `MagneticChain.hamiltonianAsWritten`. -/
theorem MagneticChain.hamiltonianAsWritten_def (C : MagneticChain) (x y px py : Fin C.N → ℝ) :
    C.hamiltonianAsWritten x y px py =
      (∑ n : Fin C.N,
        ((px n + C.e * C.B n * y n) ^ 2 / (2 * C.m) +
          (py n - C.e * C.B n * x n) ^ 2 / (2 * C.m))) +
        (1 / 2 : ℝ) * (x ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ x +
          y ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ y) := by
  simp [MagneticChain.hamiltonianAsWritten, scaledMagneticHamiltonian]

/-- Quadratic Lyapunov energy matrix `P` on `ChainStateIdx C.bc C.N` satisfying
`E(z) = (1/2) z ⬝ᵥ P *ᵥ z`. -/
noncomputable def MagneticChain.energyMatrix (C : MagneticChain) :
    Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℝ :=
  Matrix.fromBlocks
    (match (motive := (bc : ChainBoundary) →
        Matrix (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N)
          (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) ℝ) C.bc with
      | .fixed =>
        Matrix.fromBlocks (stiffnessMatrix .fixed C.N C.k) 0 0 (stiffnessMatrix .fixed C.N C.k)
      | .free => C.k • (1 : Matrix (Fin (C.N - 1) ⊕ Fin (C.N - 1))
          (Fin (C.N - 1) ⊕ Fin (C.N - 1)) ℝ))
    0 0 (C.m • (1 : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℝ))

/-- Definitional expansion of `MagneticChain.energyMatrix`. -/
theorem MagneticChain.energyMatrix_def (C : MagneticChain) : C.energyMatrix =
    Matrix.fromBlocks
      (match (motive := (bc : ChainBoundary) →
          Matrix (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N)
            (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) ℝ) C.bc with
        | .fixed =>
          Matrix.fromBlocks (stiffnessMatrix .fixed C.N C.k) 0 0 (stiffnessMatrix .fixed C.N C.k)
        | .free => C.k • (1 : Matrix (Fin (C.N - 1) ⊕ Fin (C.N - 1))
            (Fin (C.N - 1) ⊕ Fin (C.N - 1)) ℝ))
      0 0 (C.m • (1 : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℝ)) := by rfl

/-- Top-left block of `MagneticChain.energyMatrix`. -/
theorem MagneticChain.energyMatrix_toBlocks₁₁ (C : MagneticChain) :
    C.energyMatrix.toBlocks₁₁ =
      match (motive := (bc : ChainBoundary) →
          Matrix (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N)
            (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) ℝ) C.bc with
        | .fixed =>
          Matrix.fromBlocks (stiffnessMatrix .fixed C.N C.k) 0 0 (stiffnessMatrix .fixed C.N C.k)
        | .free => C.k • (1 : Matrix (Fin (C.N - 1) ⊕ Fin (C.N - 1))
            (Fin (C.N - 1) ⊕ Fin (C.N - 1)) ℝ) := by rfl

/-- Top-right block of `MagneticChain.energyMatrix`. -/
@[simp, grind =]
theorem MagneticChain.energyMatrix_toBlocks₁₂ (C : MagneticChain) :
    C.energyMatrix.toBlocks₁₂ = 0 := by rfl

/-- Bottom-left block of `MagneticChain.energyMatrix`. -/
@[simp, grind =]
theorem MagneticChain.energyMatrix_toBlocks₂₁ (C : MagneticChain) :
    C.energyMatrix.toBlocks₂₁ = 0 := by rfl

/-- Bottom-right block of `MagneticChain.energyMatrix`. -/
@[simp, grind =]
theorem MagneticChain.energyMatrix_toBlocks₂₂ (C : MagneticChain) :
    C.energyMatrix.toBlocks₂₂ = C.m • 1 := by rfl

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · have hAt : Aᵀ = A := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1
    have hDt : Dᵀ = D := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hD.1
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, hAt, hDt]
  · have hsplit : star x ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ x =
        star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) +
          star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
      simp [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, Function.comp_def]
    rw [hsplit]
    have hnn₁ := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have hnn₂ := hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    by_cases h1 : x ∘ Sum.inl = 0
    · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx (funext fun i ↦ by
        rcases i with i | i
        · exact congrFun h1 i
        · exact congrFun h2 i)
      exact add_pos_of_nonneg_of_pos hnn₁ (hD.dotProduct_mulVec_pos h2)
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1) hnn₂

/-- Every energy matrix `MagneticChain.energyMatrix` is symmetric. -/
theorem MagneticChain.isSymm_energyMatrix (C : MagneticChain) : C.energyMatrix.IsSymm := by
  rcases C with ⟨N, m, k, e, γ, B, bc⟩
  cases bc
  · simp [Matrix.IsSymm, MagneticChain.energyMatrix_def, Matrix.fromBlocks_transpose,
      stiffnessMatrix_transpose]
  · simp [Matrix.IsSymm, MagneticChain.energyMatrix_def, Matrix.fromBlocks_transpose]

/-- Every energy matrix `MagneticChain.energyMatrix` is Hermitian. -/
theorem MagneticChain.isHermitian_energyMatrix (C : MagneticChain) :
    C.energyMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact C.isSymm_energyMatrix

/-- For positive mass `0 < C.m` and spring constant `0 < C.k`, `C.energyMatrix` is positive
definite. -/
theorem MagneticChain.posDef_energyMatrix (C : MagneticChain) (hm : 0 < C.m) (hk : 0 < C.k) :
    C.energyMatrix.PosDef := by
  classical
  rcases C with ⟨N, m, k, e, γ, B, bc⟩
  dsimp only at hm hk
  have hmass : (m • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hm
  cases bc <;> rw [MagneticChain.energyMatrix_def] <;> dsimp only
  · exact posDef_fromBlocks_diag
      (posDef_fromBlocks_diag (posDef_stiffnessMatrix_fixed N hk)
        (posDef_stiffnessMatrix_fixed N hk)) hmass
  · exact posDef_fromBlocks_diag (Matrix.PosDef.one.smul hk) hmass

/-- For fixed boundaries, the symmetric-gauge Hamiltonian equals the quadratic form of
`MagneticChain.energyMatrix` on `(x, y, vx, vy)`. -/
theorem MagneticChain.hamiltonian_eq_half_energyMatrix_fixed (C : MagneticChain) (hm : C.m ≠ 0)
    (x y vx vy : Fin C.N → ℝ) :
    let C' : MagneticChain := { C with bc := .fixed }
    let px : Fin C.N → ℝ := fun n ↦ C.m * vx n - (1 / 2 : ℝ) * C.e * C.B n * y n
    let py : Fin C.N → ℝ := fun n ↦ C.m * vy n + (1 / 2 : ℝ) * C.e * C.B n * x n
    let z : ChainStateIdx .fixed C.N → ℝ := Sum.elim (Sum.elim x y) (Sum.elim vx vy)
    C'.hamiltonian x y px py = (1 / 2 : ℝ) * (z ⬝ᵥ C'.energyMatrix *ᵥ z) := by
  intro C' px py z
  rw [MagneticChain.hamiltonian_def]
  have hkin : (∑ n : Fin C.N,
      ((px n + (1 / 2 : ℝ) * C.e * C.B n * y n) ^ 2 / (2 * C.m) +
        (py n - (1 / 2 : ℝ) * C.e * C.B n * x n) ^ 2 / (2 * C.m))) =
      (1 / 2 : ℝ) * (C.m * (vx ⬝ᵥ vx)) + (1 / 2 : ℝ) * (C.m * (vy ⬝ᵥ vy)) := by
    simp only [px, py, dotProduct, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun n _ ↦ ?_ <;> (field_simp; ring)
  have hquad : z ⬝ᵥ C'.energyMatrix *ᵥ z =
      (x ⬝ᵥ stiffnessMatrix .fixed C.N C.k *ᵥ x + y ⬝ᵥ stiffnessMatrix .fixed C.N C.k *ᵥ y) +
        (C.m * (vx ⬝ᵥ vx) + C.m * (vy ⬝ᵥ vy)) := by
    rw [MagneticChain.energyMatrix_def]
    simp only [dotProduct, Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul, add_right_inj, z, C']
    simp only [Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hkin, hquad]; ring

/-- For free boundaries, the symmetric-gauge Hamiltonian equals the quadratic form of
`MagneticChain.energyMatrix` on bond differences
`(freeDiffMatrix C.N *ᵥ x, freeDiffMatrix C.N *ᵥ y)` and velocities `(vx, vy)`. -/
theorem MagneticChain.hamiltonian_eq_half_energyMatrix_free (C : MagneticChain) (hm : C.m ≠ 0)
    (x y vx vy : Fin C.N → ℝ) :
    let C' : MagneticChain := { C with bc := .free }
    let px : Fin C.N → ℝ := fun n ↦ C.m * vx n - (1 / 2 : ℝ) * C.e * C.B n * y n
    let py : Fin C.N → ℝ := fun n ↦ C.m * vy n + (1 / 2 : ℝ) * C.e * C.B n * x n
    let z : ChainStateIdx .free C.N → ℝ :=
      Sum.elim (Sum.elim (freeDiffMatrix C.N *ᵥ x) (freeDiffMatrix C.N *ᵥ y)) (Sum.elim vx vy)
    C'.hamiltonian x y px py = (1 / 2 : ℝ) * (z ⬝ᵥ C'.energyMatrix *ᵥ z) := by
  intro C' px py z
  rw [MagneticChain.hamiltonian_def]
  have hkin : (∑ n : Fin C.N,
      ((px n + (1 / 2 : ℝ) * C.e * C.B n * y n) ^ 2 / (2 * C.m) +
        (py n - (1 / 2 : ℝ) * C.e * C.B n * x n) ^ 2 / (2 * C.m))) =
      (1 / 2 : ℝ) * (C.m * (vx ⬝ᵥ vx)) + (1 / 2 : ℝ) * (C.m * (vy ⬝ᵥ vy)) := by
    simp only [px, py, dotProduct, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun n _ ↦ ?_ <;> (field_simp; ring)
  have hpot (u : Fin C.N → ℝ) : u ⬝ᵥ stiffnessMatrix .free C.N C.k *ᵥ u =
      C.k * ((freeDiffMatrix C.N *ᵥ u) ⬝ᵥ (freeDiffMatrix C.N *ᵥ u)) := by
    rw [stiffnessMatrix_free_eq_mul_transpose, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hquad : z ⬝ᵥ C'.energyMatrix *ᵥ z =
      (x ⬝ᵥ stiffnessMatrix .free C.N C.k *ᵥ x + y ⬝ᵥ stiffnessMatrix .free C.N C.k *ᵥ y) +
        (C.m * (vx ⬝ᵥ vx) + C.m * (vy ⬝ᵥ vy)) := by
    rw [MagneticChain.energyMatrix_def, hpot x, hpot y]
    simp only [dotProduct, Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl,
      Matrix.smul_mulVec, Matrix.one_mulVec, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add,
      Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul, z, C']
    simp only [Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_) <;>
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hkin, hquad]; ring

private lemma sum_update_eq {N : ℕ} (F : Fin N → ℝ → ℝ) (v : Fin N → ℝ) (n : Fin N) (q : ℝ) :
    (∑ j : Fin N, F j (Function.update v n q j)) =
      F n q + ∑ j ∈ Finset.univ.erase n, F j (v j) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma hasDerivAt_update_quad {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (hK : K.IsHermitian)
    (x : Fin N → ℝ) (n : Fin N) :
    HasDerivAt (fun q ↦ (1 / 2 : ℝ) * (Function.update x n q ⬝ᵥ K *ᵥ Function.update x n q))
      ((K *ᵥ x) n) (x n) := by
  classical
  have hu : HasDerivAt (fun q ↦ Function.update x n q) (Pi.single n (1 : ℝ)) (x n) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hjn : j = n
    · subst hjn
      exact ((hasDerivAt_id (x j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ Function.update_self j q x)).congr_deriv
        (by simp)
    · simpa [Function.update_of_ne hjn, hjn] using hasDerivAt_const (x n) (x j)
  have hd := Matrix.hasDerivAt_half_dotProduct_mulVec hK hu
  rw [Function.update_eq_self] at hd
  refine hd.congr_deriv ?_
  have hKt : Kᵀ = K := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hK
  calc
    x ⬝ᵥ K *ᵥ Pi.single n (1 : ℝ) = (x ᵥ* K) ⬝ᵥ Pi.single n (1 : ℝ) :=
      Matrix.dotProduct_mulVec _ _ _
    _ = (Kᵀ *ᵥ x) ⬝ᵥ Pi.single n (1 : ℝ) := by rw [Matrix.mulVec_transpose]
    _ = (K *ᵥ x) ⬝ᵥ Pi.single n (1 : ℝ) := by rw [hKt]
    _ = (K *ᵥ x) n := by simp

private lemma hasDerivAt_scaled_px (α : ℝ) (C : MagneticChain) (x y px py : Fin C.N → ℝ)
    (n : Fin C.N) :
    HasDerivAt (fun p ↦ scaledMagneticHamiltonian α C x y (Function.update px n p) py)
      ((px n + α * C.e * C.B n * y n) / C.m) (px n) := by
  have heq : (fun p ↦ scaledMagneticHamiltonian α C x y (Function.update px n p) py) =
      fun p ↦ ((p + α * C.e * C.B n * y n) ^ 2 / (2 * C.m) +
          (py n - α * C.e * C.B n * x n) ^ 2 / (2 * C.m)) +
        ((∑ j ∈ Finset.univ.erase n, ((px j + α * C.e * C.B j * y j) ^ 2 / (2 * C.m) +
            (py j - α * C.e * C.B j * x j) ^ 2 / (2 * C.m))) +
          (1 / 2 : ℝ) * (x ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ x +
            y ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ y)) := by
    ext p; simp only [scaledMagneticHamiltonian]
    rw [sum_update_eq (fun j q ↦ (q + α * C.e * C.B j * y j) ^ 2 / (2 * C.m) +
      (py j - α * C.e * C.B j * x j) ^ 2 / (2 * C.m)) px n p, add_assoc]
  rw [heq]
  exact (((((hasDerivAt_id (px n)).add_const (α * C.e * C.B n * y n)).pow 2).div_const
    (2 * C.m)).add_const _ |>.add_const _).congr_deriv (by simp; ring)

private lemma hasDerivAt_scaled_py (α : ℝ) (C : MagneticChain) (x y px py : Fin C.N → ℝ)
    (n : Fin C.N) :
    HasDerivAt (fun p ↦ scaledMagneticHamiltonian α C x y px (Function.update py n p))
      ((py n - α * C.e * C.B n * x n) / C.m) (py n) := by
  have heq : (fun p ↦ scaledMagneticHamiltonian α C x y px (Function.update py n p)) =
      fun p ↦ ((px n + α * C.e * C.B n * y n) ^ 2 / (2 * C.m) +
          (p - α * C.e * C.B n * x n) ^ 2 / (2 * C.m)) +
        ((∑ j ∈ Finset.univ.erase n, ((px j + α * C.e * C.B j * y j) ^ 2 / (2 * C.m) +
            (py j - α * C.e * C.B j * x j) ^ 2 / (2 * C.m))) +
          (1 / 2 : ℝ) * (x ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ x +
            y ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ y)) := by
    ext p; simp only [scaledMagneticHamiltonian]
    rw [sum_update_eq (fun j q ↦ (px j + α * C.e * C.B j * y j) ^ 2 / (2 * C.m) +
      (q - α * C.e * C.B j * x j) ^ 2 / (2 * C.m)) py n p, add_assoc]
  rw [heq]
  exact (((((hasDerivAt_id (py n)).sub_const (α * C.e * C.B n * x n)).pow 2).div_const
    (2 * C.m)).const_add _ |>.add_const _).congr_deriv (by simp; ring)

private lemma hasDerivAt_scaled_x (α : ℝ) (C : MagneticChain) (x y px py : Fin C.N → ℝ)
    (n : Fin C.N) :
    HasDerivAt (fun q ↦ scaledMagneticHamiltonian α C (Function.update x n q) y px py)
      (-α * C.e * C.B n * ((py n - α * C.e * C.B n * x n) / C.m) +
        (stiffnessMatrix C.bc C.N C.k *ᵥ x) n) (x n) := by
  have hK : (stiffnessMatrix C.bc C.N C.k).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      stiffnessMatrix_transpose]
  have heq : (fun q ↦ scaledMagneticHamiltonian α C (Function.update x n q) y px py) =
      fun q ↦ ((px n + α * C.e * C.B n * y n) ^ 2 / (2 * C.m) +
          (py n - α * C.e * C.B n * q) ^ 2 / (2 * C.m) +
          ∑ j ∈ Finset.univ.erase n, ((px j + α * C.e * C.B j * y j) ^ 2 / (2 * C.m) +
            (py j - α * C.e * C.B j * x j) ^ 2 / (2 * C.m))) +
        ((1 / 2 : ℝ) * (Function.update x n q ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ
          Function.update x n q) + (1 / 2 : ℝ) * (y ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ y)) := by
    ext q; simp only [scaledMagneticHamiltonian, mul_add]
    rw [sum_update_eq (fun j q' ↦ (px j + α * C.e * C.B j * y j) ^ 2 / (2 * C.m) +
      (py j - α * C.e * C.B j * q') ^ 2 / (2 * C.m)) x n q]
  rw [heq]
  have h1 := ((((((hasDerivAt_id (x n)).const_mul (α * C.e * C.B n)).const_sub
    (py n)).pow 2).div_const (2 * C.m)).const_add
    ((px n + α * C.e * C.B n * y n) ^ 2 / (2 * C.m))).add_const
    (∑ j ∈ Finset.univ.erase n, ((px j + α * C.e * C.B j * y j) ^ 2 / (2 * C.m) +
      (py j - α * C.e * C.B j * x j) ^ 2 / (2 * C.m)))
  have h2 := (hasDerivAt_update_quad (stiffnessMatrix C.bc C.N C.k) hK x n).add_const
    ((1 / 2 : ℝ) * (y ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ y))
  exact (h1.add h2).congr_deriv (by simp; ring)

private lemma hasDerivAt_scaled_y (α : ℝ) (C : MagneticChain) (x y px py : Fin C.N → ℝ)
    (n : Fin C.N) :
    HasDerivAt (fun q ↦ scaledMagneticHamiltonian α C x (Function.update y n q) px py)
      (α * C.e * C.B n * ((px n + α * C.e * C.B n * y n) / C.m) +
        (stiffnessMatrix C.bc C.N C.k *ᵥ y) n) (y n) := by
  have hK : (stiffnessMatrix C.bc C.N C.k).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      stiffnessMatrix_transpose]
  have heq : (fun q ↦ scaledMagneticHamiltonian α C x (Function.update y n q) px py) =
      fun q ↦ ((px n + α * C.e * C.B n * q) ^ 2 / (2 * C.m) +
          (py n - α * C.e * C.B n * x n) ^ 2 / (2 * C.m) +
          ∑ j ∈ Finset.univ.erase n, ((px j + α * C.e * C.B j * y j) ^ 2 / (2 * C.m) +
            (py j - α * C.e * C.B j * x j) ^ 2 / (2 * C.m))) +
        ((1 / 2 : ℝ) * (x ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ x) +
          (1 / 2 : ℝ) * (Function.update y n q ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ
            Function.update y n q)) := by
    ext q; simp only [scaledMagneticHamiltonian, mul_add]
    rw [sum_update_eq (fun j q' ↦ (px j + α * C.e * C.B j * q') ^ 2 / (2 * C.m) +
      (py j - α * C.e * C.B j * x j) ^ 2 / (2 * C.m)) y n q]
  rw [heq]
  have h1 := ((((((hasDerivAt_id (y n)).const_mul (α * C.e * C.B n)).const_add
    (px n)).pow 2).div_const (2 * C.m)).add_const
    ((py n - α * C.e * C.B n * x n) ^ 2 / (2 * C.m))).add_const
    (∑ j ∈ Finset.univ.erase n, ((px j + α * C.e * C.B j * y j) ^ 2 / (2 * C.m) +
      (py j - α * C.e * C.B j * x j) ^ 2 / (2 * C.m)))
  have h2 := (hasDerivAt_update_quad (stiffnessMatrix C.bc C.N C.k) hK y n).const_add
    ((1 / 2 : ℝ) * (x ⬝ᵥ stiffnessMatrix C.bc C.N C.k *ᵥ x))
  exact (h1.add h2).congr_deriv (by simp; ring)

private lemma scaled_hamiltonian_eom {α : ℝ} (C : MagneticChain) (hm : C.m ≠ 0)
    {x y px py x' y' px' py' : ℝ → Fin C.N → ℝ}
    (hx : ∀ t n, HasDerivAt (fun s ↦ x s n) (x' t n) t)
    (hy : ∀ t n, HasDerivAt (fun s ↦ y s n) (y' t n) t)
    (hpx : ∀ t n, HasDerivAt (fun s ↦ px s n) (px' t n) t)
    (hpy : ∀ t n, HasDerivAt (fun s ↦ py s n) (py' t n) t)
    (hhamx : ∀ t n, x' t n = deriv (fun p ↦
      scaledMagneticHamiltonian α C (x t) (y t) (Function.update (px t) n p) (py t)) (px t n))
    (hhamy : ∀ t n, y' t n = deriv (fun p ↦
      scaledMagneticHamiltonian α C (x t) (y t) (px t) (Function.update (py t) n p)) (py t n))
    (hhamp_x : ∀ t n, px' t n = -deriv (fun q ↦
      scaledMagneticHamiltonian α C (Function.update (x t) n q) (y t) (px t) (py t)) (x t n))
    (hhamp_y : ∀ t n, py' t n = -deriv (fun q ↦
      scaledMagneticHamiltonian α C (x t) (Function.update (y t) n q) (px t) (py t)) (y t n))
    (t : ℝ) (n : Fin C.N) :
    HasDerivAt (fun s ↦ C.m * x' s n)
        (-(stiffnessMatrix C.bc C.N C.k *ᵥ x t) n + (2 * α) * C.e * C.B n * y' t n) t ∧
      HasDerivAt (fun s ↦ C.m * y' s n)
        (-(stiffnessMatrix C.bc C.N C.k *ᵥ y t) n - (2 * α) * C.e * C.B n * x' t n) t := by
  have hx_eq : (fun s ↦ C.m * x' s n) = fun s ↦ px s n + α * C.e * C.B n * y s n := by
    ext s; rw [hhamx s n, (hasDerivAt_scaled_px α C (x s) (y s) (px s) (py s) n).deriv]; field_simp
  have hy_eq : (fun s ↦ C.m * y' s n) = fun s ↦ py s n - α * C.e * C.B n * x s n := by
    ext s; rw [hhamy s n, (hasDerivAt_scaled_py α C (x s) (y s) (px s) (py s) n).deriv]; field_simp
  have hx'_val : x' t n = (px t n + α * C.e * C.B n * y t n) / C.m := by
    rw [hhamx t n, (hasDerivAt_scaled_px α C (x t) (y t) (px t) (py t) n).deriv]
  have hy'_val : y' t n = (py t n - α * C.e * C.B n * x t n) / C.m := by
    rw [hhamy t n, (hasDerivAt_scaled_py α C (x t) (y t) (px t) (py t) n).deriv]
  have hpx_val : px' t n = α * C.e * C.B n * y' t n - (stiffnessMatrix C.bc C.N C.k *ᵥ x t) n := by
    rw [hhamp_x t n, (hasDerivAt_scaled_x α C (x t) (y t) (px t) (py t) n).deriv, ← hy'_val]; ring
  have hpy_val : py' t n = -α * C.e * C.B n * x' t n - (stiffnessMatrix C.bc C.N C.k *ᵥ y t) n := by
    rw [hhamp_y t n, (hasDerivAt_scaled_y α C (x t) (y t) (px t) (py t) n).deriv, ← hx'_val]; ring
  refine ⟨?_, ?_⟩
  · rw [hx_eq]; exact ((hpx t n).add ((hy t n).const_mul _)).congr_deriv (by rw [hpx_val]; ring)
  · rw [hy_eq]; exact ((hpy t n).sub ((hx t n).const_mul _)).congr_deriv (by rw [hpy_val]; ring)

/-- Hamilton's equations for the symmetric-gauge `MagneticChain.hamiltonian` yield the conservative
Lorentz equations of motion with coupling `± C.e * C.B n`. -/
theorem MagneticChain.hamiltonian_eom (C : MagneticChain) (hm : C.m ≠ 0)
    {x y px py x' y' px' py' : ℝ → Fin C.N → ℝ}
    (hx : ∀ t n, HasDerivAt (fun s ↦ x s n) (x' t n) t)
    (hy : ∀ t n, HasDerivAt (fun s ↦ y s n) (y' t n) t)
    (hpx : ∀ t n, HasDerivAt (fun s ↦ px s n) (px' t n) t)
    (hpy : ∀ t n, HasDerivAt (fun s ↦ py s n) (py' t n) t)
    (hhamx : ∀ t n, x' t n = deriv (fun p ↦
      C.hamiltonian (x t) (y t) (Function.update (px t) n p) (py t)) (px t n))
    (hhamy : ∀ t n, y' t n = deriv (fun p ↦
      C.hamiltonian (x t) (y t) (px t) (Function.update (py t) n p)) (py t n))
    (hhamp_x : ∀ t n, px' t n = -deriv (fun q ↦
      C.hamiltonian (Function.update (x t) n q) (y t) (px t) (py t)) (x t n))
    (hhamp_y : ∀ t n, py' t n = -deriv (fun q ↦
      C.hamiltonian (x t) (Function.update (y t) n q) (px t) (py t)) (y t n))
    (t : ℝ) (n : Fin C.N) :
    HasDerivAt (fun s ↦ C.m * x' s n)
        (-(stiffnessMatrix C.bc C.N C.k *ᵥ x t) n + C.e * C.B n * y' t n) t ∧
      HasDerivAt (fun s ↦ C.m * y' s n)
        (-(stiffnessMatrix C.bc C.N C.k *ᵥ y t) n - C.e * C.B n * x' t n) t := by
  have h := scaled_hamiltonian_eom (α := (1 / 2 : ℝ)) C hm hx hy hpx hpy hhamx hhamy hhamp_x
    hhamp_y t n
  norm_num at h; exact h

/-- Hamilton's equations for `MagneticChain.hamiltonianAsWritten` yield a doubled Lorentz force
`± 2 * C.e * C.B n`. -/
theorem MagneticChain.hamiltonianAsWritten_eom (C : MagneticChain) (hm : C.m ≠ 0)
    {x y px py x' y' px' py' : ℝ → Fin C.N → ℝ}
    (hx : ∀ t n, HasDerivAt (fun s ↦ x s n) (x' t n) t)
    (hy : ∀ t n, HasDerivAt (fun s ↦ y s n) (y' t n) t)
    (hpx : ∀ t n, HasDerivAt (fun s ↦ px s n) (px' t n) t)
    (hpy : ∀ t n, HasDerivAt (fun s ↦ py s n) (py' t n) t)
    (hhamx : ∀ t n, x' t n = deriv (fun p ↦
      C.hamiltonianAsWritten (x t) (y t) (Function.update (px t) n p) (py t)) (px t n))
    (hhamy : ∀ t n, y' t n = deriv (fun p ↦
      C.hamiltonianAsWritten (x t) (y t) (px t) (Function.update (py t) n p)) (py t n))
    (hhamp_x : ∀ t n, px' t n = -deriv (fun q ↦
      C.hamiltonianAsWritten (Function.update (x t) n q) (y t) (px t) (py t)) (x t n))
    (hhamp_y : ∀ t n, py' t n = -deriv (fun q ↦
      C.hamiltonianAsWritten (x t) (Function.update (y t) n q) (px t) (py t)) (y t n))
    (t : ℝ) (n : Fin C.N) :
    HasDerivAt (fun s ↦ C.m * x' s n)
        (-(stiffnessMatrix C.bc C.N C.k *ᵥ x t) n + 2 * C.e * C.B n * y' t n) t ∧
      HasDerivAt (fun s ↦ C.m * y' s n)
        (-(stiffnessMatrix C.bc C.N C.k *ᵥ y t) n - 2 * C.e * C.B n * x' t n) t := by
  have h := scaled_hamiltonian_eom (α := 1) C hm hx hy hpx hpy hhamx hhamy hhamp_x hhamp_y t n
  norm_num at h; exact h

/-- Explicit global trajectory witness showing `MagneticChain.hamiltonianAsWritten` violates the
conservative Lorentz equation of motion when `C.e * C.B ≠ 0`, even under all standing assumptions
(`2 ≤ C.N`, `0 < C.m`, `0 < C.k`, `0 < C.e`, `0 < C.γ`, `C.B ≠ 0`). -/
theorem hamiltonianAsWritten_counterexample :
    let C := MagneticChain.uniform 2 1 1 1 1 1 .fixed
    ∃ x y px py x' y' px' py' : ℝ → Fin 2 → ℝ,
      (∀ t n, HasDerivAt (fun s ↦ x s n) (x' t n) t) ∧
      (∀ t n, HasDerivAt (fun s ↦ y s n) (y' t n) t) ∧
      (∀ t n, HasDerivAt (fun s ↦ px s n) (px' t n) t) ∧
      (∀ t n, HasDerivAt (fun s ↦ py s n) (py' t n) t) ∧
      (∀ t n, x' t n = deriv (fun p ↦
        C.hamiltonianAsWritten (x t) (y t) (Function.update (px t) n p) (py t)) (px t n)) ∧
      (∀ t n, y' t n = deriv (fun p ↦
        C.hamiltonianAsWritten (x t) (y t) (px t) (Function.update (py t) n p)) (py t n)) ∧
      (∀ t n, px' t n = -deriv (fun q ↦
        C.hamiltonianAsWritten (Function.update (x t) n q) (y t) (px t) (py t)) (x t n)) ∧
      (∀ t n, py' t n = -deriv (fun q ↦
        C.hamiltonianAsWritten (x t) (Function.update (y t) n q) (px t) (py t)) (y t n)) ∧
      ¬ HasDerivAt (fun s ↦ C.m * x' s ⟨0, by decide⟩)
        (-(stiffnessMatrix C.bc C.N C.k *ᵥ x 0) ⟨0, by decide⟩ +
          C.e * C.B ⟨0, by decide⟩ * y' 0 ⟨0, by decide⟩) 0 := by
  let C := MagneticChain.uniform 2 1 1 1 1 1 .fixed
  let ω : ℝ := 1 + Real.sqrt 2
  have hω_sq : ω ^ 2 = 2 * ω + 1 := by
    dsimp only [ω]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let x : ℝ → Fin 2 → ℝ := fun t _ ↦ Real.cos (ω * t)
  let y : ℝ → Fin 2 → ℝ := fun t _ ↦ -Real.sin (ω * t)
  let px : ℝ → Fin 2 → ℝ := fun t _ ↦ -(ω - 1) * Real.sin (ω * t)
  let py : ℝ → Fin 2 → ℝ := fun t _ ↦ -(ω - 1) * Real.cos (ω * t)
  let x' : ℝ → Fin 2 → ℝ := fun t _ ↦ -ω * Real.sin (ω * t)
  let y' : ℝ → Fin 2 → ℝ := fun t _ ↦ -ω * Real.cos (ω * t)
  let px' : ℝ → Fin 2 → ℝ := fun t _ ↦ -(ω * (ω - 1)) * Real.cos (ω * t)
  let py' : ℝ → Fin 2 → ℝ := fun t _ ↦ (ω * (ω - 1)) * Real.sin (ω * t)
  have hlin (t : ℝ) : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hx : ∀ t n, HasDerivAt (fun s ↦ x s n) (x' t n) t := fun t _ ↦
    ((hlin t).cos).congr_deriv (by dsimp [x']; ring)
  have hy : ∀ t n, HasDerivAt (fun s ↦ y s n) (y' t n) t := fun t _ ↦
    (((hlin t).sin).neg).congr_deriv (by dsimp [y']; ring)
  have hpx : ∀ t n, HasDerivAt (fun s ↦ px s n) (px' t n) t := fun t _ ↦
    (((hlin t).sin).const_mul _).congr_deriv (by dsimp [px']; ring)
  have hpy : ∀ t n, HasDerivAt (fun s ↦ py s n) (py' t n) t := fun t _ ↦
    (((hlin t).cos).const_mul _).congr_deriv (by dsimp [py']; ring)
  have hstiff (c : ℝ) (n : Fin 2) : (stiffnessMatrix .fixed 2 1 *ᵥ fun _ ↦ c) n = c := by
    fin_cases n <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stiffnessMatrix_apply,
        boundaryCoeff_fixed] <;> ring
  have hhamx : ∀ t n, x' t n = deriv (fun p ↦
      C.hamiltonianAsWritten (x t) (y t) (Function.update (px t) n p) (py t)) (px t n) :=
    fun t n ↦ by
      rw [show (fun p ↦ C.hamiltonianAsWritten (x t) (y t) (Function.update (px t) n p) (py t)) =
        fun p ↦ scaledMagneticHamiltonian 1 C (x t) (y t) (Function.update (px t) n p) (py t)
        from rfl, (hasDerivAt_scaled_px 1 C (x t) (y t) (px t) (py t) n).deriv]
      simp [C, x', px, y]; ring
  have hhamy : ∀ t n, y' t n = deriv (fun p ↦
      C.hamiltonianAsWritten (x t) (y t) (px t) (Function.update (py t) n p)) (py t n) :=
    fun t n ↦ by
      rw [show (fun p ↦ C.hamiltonianAsWritten (x t) (y t) (px t) (Function.update (py t) n p)) =
        fun p ↦ scaledMagneticHamiltonian 1 C (x t) (y t) (px t) (Function.update (py t) n p)
        from rfl, (hasDerivAt_scaled_py 1 C (x t) (y t) (px t) (py t) n).deriv]
      simp [C, y', py, x]; ring
  have hhamp_x : ∀ t n, px' t n = -deriv (fun q ↦
      C.hamiltonianAsWritten (Function.update (x t) n q) (y t) (px t) (py t)) (x t n) :=
    fun t n ↦ by
      rw [show (fun q ↦ C.hamiltonianAsWritten (Function.update (x t) n q) (y t) (px t) (py t)) =
        fun q ↦ scaledMagneticHamiltonian 1 C (Function.update (x t) n q) (y t) (px t) (py t)
        from rfl, (hasDerivAt_scaled_x 1 C (x t) (y t) (px t) (py t) n).deriv,
        show (stiffnessMatrix C.bc C.N C.k *ᵥ x t) n = Real.cos (ω * t) from hstiff _ n]
      simp only [C, MagneticChain.uniform_e, MagneticChain.uniform_B, MagneticChain.uniform_m,
        mul_one, one_mul, div_one, px', py, x]
      linear_combination -Real.cos (ω * t) * hω_sq
  have hhamp_y : ∀ t n, py' t n = -deriv (fun q ↦
      C.hamiltonianAsWritten (x t) (Function.update (y t) n q) (px t) (py t)) (y t n) :=
    fun t n ↦ by
      rw [show (fun q ↦ C.hamiltonianAsWritten (x t) (Function.update (y t) n q) (px t) (py t)) =
        fun q ↦ scaledMagneticHamiltonian 1 C (x t) (Function.update (y t) n q) (px t) (py t)
        from rfl, (hasDerivAt_scaled_y 1 C (x t) (y t) (px t) (py t) n).deriv,
        show (stiffnessMatrix C.bc C.N C.k *ᵥ y t) n = -Real.sin (ω * t) from hstiff _ n]
      simp only [C, MagneticChain.uniform_e, MagneticChain.uniform_B, MagneticChain.uniform_m,
        mul_one, one_mul, div_one, py', px, y]
      linear_combination Real.sin (ω * t) * hω_sq
  refine ⟨x, y, px, py, x', y', px', py', hx, hy, hpx, hpy, hhamx, hhamy, hhamp_x, hhamp_y, ?_⟩
  intro hbad
  have hgood := (C.hamiltonianAsWritten_eom (by simp [C]) hx hy hpx hpy
    hhamx hhamy hhamp_x hhamp_y 0 ⟨0, by decide⟩).1
  have heq := hgood.unique hbad
  have hy0 : y' 0 ⟨0, by decide⟩ = -ω := by simp [y']
  have hω_pos : 0 < ω := by positivity
  simp only [C, MagneticChain.uniform_e, MagneticChain.uniform_B, hy0, one_mul] at heq
  linarith

/-! ### 2. Conservative Drift, Dissipation Identity, Observability, and Hurwitz Stability -/

/-- Conservative drift matrix obtained from `MagneticChain.driftMatrix` by removing bath
damping (`γ = 0`). -/
noncomputable def MagneticChain.conservativeDrift (C : MagneticChain) :
    Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℝ :=
  Matrix.fromBlocks 0
    (match (motive := (bc : ChainBoundary) →
        Matrix (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) (Fin C.N ⊕ Fin C.N) ℝ) C.bc with
      | .fixed => 1 | .free => Matrix.fromBlocks (freeDiffMatrix C.N) 0 0 (freeDiffMatrix C.N))
    (match (motive := (bc : ChainBoundary) →
        Matrix (Fin C.N ⊕ Fin C.N) (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) ℝ) C.bc with
      | .fixed => -(C.m⁻¹) • Matrix.fromBlocks (stiffnessMatrix .fixed C.N C.k) 0 0
          (stiffnessMatrix .fixed C.N C.k)
      | .free => -(C.m⁻¹ * C.k) • Matrix.fromBlocks (freeDiffMatrix C.N)ᵀ 0 0
          (freeDiffMatrix C.N)ᵀ)
    (C.m⁻¹ • Matrix.fromBlocks 0 (magneticCouplingMatrix C) (-magneticCouplingMatrix C) 0)

/-- Definitional expansion of `MagneticChain.conservativeDrift`. -/
theorem MagneticChain.conservativeDrift_def (C : MagneticChain) : C.conservativeDrift =
    Matrix.fromBlocks 0
      (match (motive := (bc : ChainBoundary) →
          Matrix (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) (Fin C.N ⊕ Fin C.N) ℝ) C.bc with
        | .fixed => 1 | .free => Matrix.fromBlocks (freeDiffMatrix C.N) 0 0 (freeDiffMatrix C.N))
      (match (motive := (bc : ChainBoundary) →
          Matrix (Fin C.N ⊕ Fin C.N) (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) ℝ) C.bc with
        | .fixed => -(C.m⁻¹) • Matrix.fromBlocks (stiffnessMatrix .fixed C.N C.k) 0 0
            (stiffnessMatrix .fixed C.N C.k)
        | .free => -(C.m⁻¹ * C.k) • Matrix.fromBlocks (freeDiffMatrix C.N)ᵀ 0 0
            (freeDiffMatrix C.N)ᵀ)
      (C.m⁻¹ • Matrix.fromBlocks 0 (magneticCouplingMatrix C) (-magneticCouplingMatrix C) 0) := by
  rfl

/-- Top-left block of `MagneticChain.conservativeDrift`. -/
@[simp, grind =]
theorem MagneticChain.conservativeDrift_toBlocks₁₁ (C : MagneticChain) :
    C.conservativeDrift.toBlocks₁₁ = 0 := by rfl

/-- Top-right block of `MagneticChain.conservativeDrift`. -/
theorem MagneticChain.conservativeDrift_toBlocks₁₂ (C : MagneticChain) :
    C.conservativeDrift.toBlocks₁₂ =
      match (motive := (bc : ChainBoundary) →
          Matrix (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) (Fin C.N ⊕ Fin C.N) ℝ) C.bc with
        | .fixed => 1
        | .free => Matrix.fromBlocks (freeDiffMatrix C.N) 0 0 (freeDiffMatrix C.N) := by rfl

/-- Bottom-left block of `MagneticChain.conservativeDrift`. -/
theorem MagneticChain.conservativeDrift_toBlocks₂₁ (C : MagneticChain) :
    C.conservativeDrift.toBlocks₂₁ =
      match (motive := (bc : ChainBoundary) →
          Matrix (Fin C.N ⊕ Fin C.N) (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) ℝ) C.bc with
        | .fixed => -(C.m⁻¹) • Matrix.fromBlocks (stiffnessMatrix .fixed C.N C.k) 0 0
            (stiffnessMatrix .fixed C.N C.k)
        | .free => -(C.m⁻¹ * C.k) • Matrix.fromBlocks (freeDiffMatrix C.N)ᵀ 0 0
            (freeDiffMatrix C.N)ᵀ := by rfl

/-- Bottom-right block of `MagneticChain.conservativeDrift`. -/
@[simp, grind =]
theorem MagneticChain.conservativeDrift_toBlocks₂₂ (C : MagneticChain) :
    C.conservativeDrift.toBlocks₂₂ =
      C.m⁻¹ • Matrix.fromBlocks 0 (magneticCouplingMatrix C) (-magneticCouplingMatrix C) 0 := by
  rfl

/-- Skew-symmetry of `C.energyMatrix * C.conservativeDrift` when `C.m ≠ 0`. -/
theorem MagneticChain.energyMatrix_mul_conservativeDrift_skew (C : MagneticChain) (hm : C.m ≠ 0) :
    (C.energyMatrix * C.conservativeDrift)ᵀ = -(C.energyMatrix * C.conservativeDrift) := by
  rcases C with ⟨N, m, k, e, γ, B, bc⟩
  dsimp only at hm
  cases bc <;> rw [MagneticChain.energyMatrix_def, MagneticChain.conservativeDrift_def] <;>
    dsimp only
  · simp only [neg_smul, Matrix.fromBlocks_multiply, mul_zero, mul_neg, Algebra.mul_smul_comm,
      zero_mul, smul_zero, neg_zero, add_zero, mul_one, Algebra.smul_mul_assoc, one_mul,
      smul_smul, inv_mul_cancel₀ hm, one_smul, Matrix.fromBlocks_neg, zero_add,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg,
      stiffnessMatrix_transpose, neg_neg, Matrix.fromBlocks_inj, neg_inj, and_true, and_self,
      true_and]
    exact magneticCouplingMatrix_transpose _
  · simp only [neg_smul, Matrix.fromBlocks_multiply, mul_zero, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.zero_mul, smul_zero, neg_zero, add_zero, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_zero, smul_smul, show m⁻¹ * k * m = k by field_simp, zero_add,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul, inv_mul_cancel₀ hm, one_smul,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg,
      Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.fromBlocks_neg, neg_neg,
      Matrix.fromBlocks_inj, neg_inj, and_true, and_self, true_and]
    exact magneticCouplingMatrix_transpose _

/-- Zero quadratic energy rate under the conservative drift when `C.m ≠ 0`. -/
theorem MagneticChain.dotProduct_energyMatrix_mulVec_conservativeDrift (C : MagneticChain)
    (hm : C.m ≠ 0) (v : ChainStateIdx C.bc C.N → ℝ) :
    v ⬝ᵥ C.energyMatrix *ᵥ (C.conservativeDrift *ᵥ v) = 0 := by
  have hskew := C.energyMatrix_mul_conservativeDrift_skew hm
  have h1 : v ⬝ᵥ (C.energyMatrix * C.conservativeDrift) *ᵥ v =
      -(v ⬝ᵥ (C.energyMatrix * C.conservativeDrift) *ᵥ v) := by
    calc
      v ⬝ᵥ (C.energyMatrix * C.conservativeDrift) *ᵥ v =
          (v ᵥ* (C.energyMatrix * C.conservativeDrift)) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = ((C.energyMatrix * C.conservativeDrift)ᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = ((-(C.energyMatrix * C.conservativeDrift)) *ᵥ v) ⬝ᵥ v := by rw [hskew]
      _ = -((C.energyMatrix * C.conservativeDrift) *ᵥ v ⬝ᵥ v) := by
        rw [Matrix.neg_mulVec, neg_dotProduct]
      _ = -(v ⬝ᵥ (C.energyMatrix * C.conservativeDrift) *ᵥ v) := by rw [dotProduct_comm]
  rw [Matrix.mulVec_mulVec]; linarith

/-- Conservation of total quadratic energy along trajectories of `MagneticChain.conservativeDrift`.
-/
theorem MagneticChain.energy_const_of_conservative (C : MagneticChain) (hm : C.m ≠ 0)
    {z : ℝ → ChainStateIdx C.bc C.N → ℝ}
    (hz : ∀ t, HasDerivAt z (C.conservativeDrift *ᵥ z t) t) (t : ℝ) :
    (1 / 2 : ℝ) * (z t ⬝ᵥ C.energyMatrix *ᵥ z t) =
      (1 / 2 : ℝ) * (z 0 ⬝ᵥ C.energyMatrix *ᵥ z 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (z τ ⬝ᵥ C.energyMatrix *ᵥ z τ)) 0 s :=
    fun s ↦ (Matrix.hasDerivAt_half_dotProduct_mulVec C.isHermitian_energyMatrix
      (hz s)).congr_deriv (C.dotProduct_energyMatrix_mulVec_conservativeDrift hm (z s))
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Boundary velocity observation matrix `C_bath` sensing `(v_{x,0}, v_{y,0}, v_{x,N-1}, v_{y,N-1})`
(guarded to `0` when `C.N = 0`). -/
noncomputable def MagneticChain.bathObsMatrix (C : MagneticChain) :
    Matrix ChainBathIdx (ChainStateIdx C.bc C.N) ℝ :=
  Matrix.of fun r c ↦ if hN : 0 < C.N then
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    match r, c with
    | .inl 0, .inr (.inl i) => if i = ⟨0, hN⟩ then 1 else 0
    | .inl 1, .inr (.inr i) => if i = ⟨0, hN⟩ then 1 else 0
    | .inr 0, .inr (.inl i) => if i = iN then 1 else 0
    | .inr 1, .inr (.inr i) => if i = iN then 1 else 0
    | _, _ => 0
  else 0

/-- Definitional expansion of `MagneticChain.bathObsMatrix`. -/
theorem MagneticChain.bathObsMatrix_def (C : MagneticChain) : C.bathObsMatrix =
    Matrix.of fun r c ↦ if hN : 0 < C.N then
      let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
      match r, c with
      | .inl 0, .inr (.inl i) => if i = ⟨0, hN⟩ then 1 else 0
      | .inl 1, .inr (.inr i) => if i = ⟨0, hN⟩ then 1 else 0
      | .inr 0, .inr (.inl i) => if i = iN then 1 else 0
      | .inr 1, .inr (.inr i) => if i = iN then 1 else 0
      | _, _ => 0
    else 0 := by rfl

/-- Entrywise evaluation of `MagneticChain.bathObsMatrix`. -/
@[simp, grind =]
theorem MagneticChain.bathObsMatrix_apply (C : MagneticChain) (r : ChainBathIdx)
    (c : ChainStateIdx C.bc C.N) : C.bathObsMatrix r c = if hN : 0 < C.N then
      let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
      match r, c with
      | .inl 0, .inr (.inl i) => if i = ⟨0, hN⟩ then 1 else 0
      | .inl 1, .inr (.inr i) => if i = ⟨0, hN⟩ then 1 else 0
      | .inr 0, .inr (.inl i) => if i = iN then 1 else 0
      | .inr 1, .inr (.inr i) => if i = iN then 1 else 0
      | _, _ => 0
    else 0 := by rfl

/-- Luenberger-style boundary damping gain `L_bath = (γ / m) C_bathᵀ`. -/
noncomputable def MagneticChain.bathGainMatrix (C : MagneticChain) :
    Matrix (ChainStateIdx C.bc C.N) ChainBathIdx ℝ :=
  (C.γ / C.m) • C.bathObsMatrixᵀ

/-- Definitional expansion of `MagneticChain.bathGainMatrix`. -/
theorem MagneticChain.bathGainMatrix_def (C : MagneticChain) :
    C.bathGainMatrix = (C.γ / C.m) • C.bathObsMatrixᵀ := by rfl

/-- Entrywise evaluation of `MagneticChain.bathGainMatrix`. -/
@[simp, grind =]
theorem MagneticChain.bathGainMatrix_apply (C : MagneticChain)
    (r : ChainStateIdx C.bc C.N) (c : ChainBathIdx) :
    C.bathGainMatrix r c = (C.γ / C.m) * C.bathObsMatrix c r := by rfl

/-- Exact observer-feedback decomposition
`C.driftMatrix = C.conservativeDrift - C.bathGainMatrix * C.bathObsMatrix`. -/
theorem MagneticChain.driftMatrix_eq_conservativeDrift_sub (C : MagneticChain) :
    C.driftMatrix = C.conservativeDrift - C.bathGainMatrix * C.bathObsMatrix := by
  rcases C with ⟨N, m, k, e, γ, B, bc⟩
  ext r c
  rcases r with r | r <;> rcases c with c | c
  · simp [MagneticChain.driftMatrix_def, MagneticChain.conservativeDrift_def, Matrix.mul_apply]
  · cases bc <;>
      simp [MagneticChain.driftMatrix_def, MagneticChain.conservativeDrift_def, Matrix.mul_apply]
  · cases bc <;>
      simp [MagneticChain.driftMatrix_def, MagneticChain.conservativeDrift_def, Matrix.mul_apply]
  · by_cases hN : 0 < N
    · rcases r with i | i <;> rcases c with j | j
      · simp only [MagneticChain.driftMatrix_def, MagneticChain.conservativeDrift_def,
          Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          MagneticChain.bathGainMatrix_apply, MagneticChain.bathObsMatrix_apply, hN, dite_true]
        by_cases hi0 : i = ⟨0, hN⟩ <;> by_cases hj0 : j = ⟨0, hN⟩ <;>
          by_cases hiN : i = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ <;>
          by_cases hjN : j = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ <;>
          by_cases h1 : N = 1 <;>
          simp [hi0, hj0, hiN, hjN, show (0 = N - 1) ↔ N = 1 by omega,
            show (N - 1 = 0) ↔ N = 1 by omega, h1, hN] <;> ring
      · simp [MagneticChain.driftMatrix_def, MagneticChain.conservativeDrift_def,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hN]
      · simp [MagneticChain.driftMatrix_def, MagneticChain.conservativeDrift_def,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hN]
      · simp only [MagneticChain.driftMatrix_def, MagneticChain.conservativeDrift_def,
          Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          MagneticChain.bathGainMatrix_apply, MagneticChain.bathObsMatrix_apply, hN, dite_true]
        by_cases hi0 : i = ⟨0, hN⟩ <;> by_cases hj0 : j = ⟨0, hN⟩ <;>
          by_cases hiN : i = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ <;>
          by_cases hjN : j = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ <;>
          by_cases h1 : N = 1 <;>
          simp [hi0, hj0, hiN, hjN, show (0 = N - 1) ↔ N = 1 by omega,
            show (N - 1 = 0) ↔ N = 1 by omega, h1, hN] <;> ring
    · rcases r with i | i <;> exact absurd (show 0 < N from i.pos) hN

private lemma energyMatrix_mul_bathGainMatrix (C : MagneticChain) (hm : C.m ≠ 0) :
    C.energyMatrix * C.bathGainMatrix = C.γ • C.bathObsMatrixᵀ := by
  ext r c; rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases r with r | r
  · have h1 : (∑ i : ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N,
        C.energyMatrix (.inl r) (.inl i) * C.bathGainMatrix (.inl i) c) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases c with c | c <;> fin_cases c <;> simp [MagneticChain.bathGainMatrix_apply]
    have h2 : (∑ i : Fin C.N ⊕ Fin C.N,
        C.energyMatrix (.inl r) (.inr i) * C.bathGainMatrix (.inr i) c) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h12 : C.energyMatrix (.inl r) (.inr i) = C.energyMatrix.toBlocks₁₂ r i := rfl
        rw [h12, C.energyMatrix_toBlocks₁₂]; simp
    rw [h1, h2, zero_add]; rcases c with c | c <;> fin_cases c <;> simp
  · have h1 : (∑ i : ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N,
        C.energyMatrix (.inr r) (.inl i) * C.bathGainMatrix (.inl i) c) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h21 : C.energyMatrix (.inr r) (.inl i) = C.energyMatrix.toBlocks₂₁ r i := rfl
        rw [h21, C.energyMatrix_toBlocks₂₁]; simp
    have h2 : (∑ i : Fin C.N ⊕ Fin C.N,
        C.energyMatrix (.inr r) (.inr i) * C.bathGainMatrix (.inr i) c) =
        C.m * C.bathGainMatrix (.inr r) c := by
      refine (Finset.sum_eq_single r (fun i _ hi ↦ ?_)
        (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))).trans ?_
      · have h22 : C.energyMatrix (.inr r) (.inr i) = C.energyMatrix.toBlocks₂₂ r i := rfl
        rw [h22, C.energyMatrix_toBlocks₂₂]; simp [hi.symm]
      · have h22 : C.energyMatrix (.inr r) (.inr r) = C.energyMatrix.toBlocks₂₂ r r := rfl
        rw [h22, C.energyMatrix_toBlocks₂₂]; simp
    rw [h1, zero_add, h2, MagneticChain.bathGainMatrix_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]; field_simp

/-- Exact Lyapunov dissipation identity for `C.driftMatrix` with respect to `C.energyMatrix` and
`C.bathObsMatrix` when `C.m ≠ 0`. -/
theorem MagneticChain.dotProduct_energyMatrix_mulVec_driftMatrix (C : MagneticChain) (hm : C.m ≠ 0)
    (v : ChainStateIdx C.bc C.N → ℝ) :
    v ⬝ᵥ C.energyMatrix *ᵥ (C.driftMatrix *ᵥ v) =
      -∑ s : ChainBathIdx, C.γ * ((C.bathObsMatrix *ᵥ v) s) ^ 2 := by
  rw [C.driftMatrix_eq_conservativeDrift_sub, Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub,
    C.dotProduct_energyMatrix_mulVec_conservativeDrift hm v, zero_sub,
    ← Matrix.mulVec_mulVec v C.bathGainMatrix C.bathObsMatrix,
    Matrix.mulVec_mulVec (C.bathObsMatrix *ᵥ v) C.energyMatrix C.bathGainMatrix,
    energyMatrix_mul_bathGainMatrix C hm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_; ring

private lemma bathObsMatrix_mulVec_eq_zero_left (C : MagneticChain) (hN : 0 < C.N)
    {w : ChainStateIdx C.bc C.N → ℝ} (hw : C.bathObsMatrix *ᵥ w = 0) :
    w (.inr (.inl ⟨0, hN⟩)) = 0 ∧ w (.inr (.inr ⟨0, hN⟩)) = 0 := by
  have hL0 := congrFun hw (.inl 0)
  have hL1 := congrFun hw (.inl 1)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    MagneticChain.bathObsMatrix_apply, hN, dite_true, Pi.zero_apply] at hL0 hL1
  exact ⟨by simpa [Finset.sum_eq_single (⟨0, hN⟩ : Fin C.N)] using hL0,
    by simpa [Finset.sum_eq_single (⟨0, hN⟩ : Fin C.N)] using hL1⟩

private lemma freeDiffMatrix_mulVec_apply {N : ℕ} (v : Fin N → ℝ) (p : Fin (N - 1)) :
    (freeDiffMatrix N *ᵥ v) p = v ⟨p.1 + 1, by omega⟩ - v ⟨p.1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let i0 : Fin N := ⟨p.1, by omega⟩; let i1 : Fin N := ⟨p.1 + 1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩),
    Finset.sum_eq_zero, add_zero]
  · simp only [i0, i1, freeDiffMatrix_apply]; split_ifs <;> first | (exfalso; omega) | ring
  · intro x hx
    have hx0 : x.1 ≠ p.1 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
    have hx1 : x.1 ≠ p.1 + 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
    simp [freeDiffMatrix_apply, show p.1 + 1 ≠ x.1 by omega, show p.1 ≠ x.1 by omega]

private lemma freeDiffMatrix_transpose_mulVec_zero {N : ℕ} (hN : 1 < N) (q : Fin (N - 1) → ℝ) :
    ((freeDiffMatrix N)ᵀ *ᵥ q) ⟨0, by omega⟩ = -q ⟨0, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single ⟨0, by omega⟩ (fun p _ hp ↦ ?_)
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans ?_
  · simp [Matrix.transpose_apply, freeDiffMatrix_apply, show p.1 ≠ 0 from fun h ↦ hp (Fin.ext h)]
  · simp [Matrix.transpose_apply, freeDiffMatrix_apply]

private lemma freeDiffMatrix_transpose_mulVec_succ {N j : ℕ} (hj : j + 2 < N)
    (q : Fin (N - 1) → ℝ) :
    ((freeDiffMatrix N)ᵀ *ᵥ q) ⟨j + 1, by omega⟩ = q ⟨j, by omega⟩ - q ⟨j + 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let p0 : Fin (N - 1) := ⟨j, by omega⟩; let p1 : Fin (N - 1) := ⟨j + 1, by omega⟩
  have hne : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p1⟩),
    Finset.sum_eq_zero, add_zero]
  · simp only [p0, p1, Matrix.transpose_apply, freeDiffMatrix_apply]
    split_ifs <;> first | (exfalso; omega) | ring
  · intro p hp
    have hp0 : p.1 ≠ j := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Fin.ext h)
    have hp1 : p.1 ≠ j + 1 := fun h ↦ (Finset.mem_erase.mp hp).1 (Fin.ext h)
    simp [Matrix.transpose_apply, freeDiffMatrix_apply, hp0, hp1]

private lemma stiffnessMatrix_fixed_mulVec_of_prefix_zero {N j : ℕ} (k : ℝ) (hj : j + 1 < N)
    {q : Fin N → ℝ} (hq : ∀ l : Fin N, l.1 ≤ j → q l = 0) :
    (stiffnessMatrix .fixed N k *ᵥ q) ⟨j, by omega⟩ = -k * q ⟨j + 1, hj⟩ := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single ⟨j + 1, hj⟩ (fun l _ hl ↦ ?_)
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans ?_
  · by_cases hle : l.1 ≤ j
    · rw [hq l hle, mul_zero]
    · have hl1 : l.1 ≠ j + 1 := fun h ↦ hl (Fin.ext h)
      have hne0 : (⟨j, by omega⟩ : Fin N) ≠ l := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [stiffnessMatrix_apply, hne0, show j + 1 ≠ l.1 by omega, show l.1 + 1 ≠ j by omega]
  · have hne : (⟨j, by omega⟩ : Fin N) ≠ ⟨j + 1, hj⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [stiffnessMatrix_apply, hne]

private lemma isObservable_conservativeDrift_free {N : ℕ} {m k e γ : ℝ} {B : Fin N → ℝ}
    (hN : 0 < N) (hm : 0 < m) (hk : 0 < k) :
    let C : MagneticChain := { N, m, k, e, γ, B, bc := .free }
    Matrix.IsObservable C.conservativeDrift C.bathObsMatrix := by
  intro C
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  let u : ℕ → ChainStateIdx .free N → ℝ := fun r ↦ C.conservativeDrift ^ r *ᵥ v
  have hu0 : u 0 = v := by simp [u]
  have husucc : ∀ r, u (r + 1) = C.conservativeDrift *ᵥ u r := fun r ↦ by
    simp [u, pow_succ', Matrix.mulVec_mulVec]
  have hobs : ∀ r, u r (.inr (.inl ⟨0, hN⟩)) = 0 ∧ u r (.inr (.inr ⟨0, hN⟩)) = 0 := fun r ↦
    bathObsMatrix_mulVec_eq_zero_left C hN (by simpa [u, Matrix.mulVec_mulVec] using hv r)
  have hpos_x : ∀ r (p : Fin (N - 1)), u (r + 1) (.inl (.inl p)) =
      u r (.inr (.inl ⟨p.1 + 1, by omega⟩)) - u r (.inr (.inl ⟨p.1, by omega⟩)) := fun r p ↦ by
    rw [husucc r, ← freeDiffMatrix_mulVec_apply (fun i ↦ u r (.inr (.inl i))) p]
    simp [C, MagneticChain.conservativeDrift_def, Matrix.fromBlocks_mulVec, Function.comp_def]
  have hpos_y : ∀ r (p : Fin (N - 1)), u (r + 1) (.inl (.inr p)) =
      u r (.inr (.inr ⟨p.1 + 1, by omega⟩)) - u r (.inr (.inr ⟨p.1, by omega⟩)) := fun r p ↦ by
    rw [husucc r, ← freeDiffMatrix_mulVec_apply (fun i ↦ u r (.inr (.inr i))) p]
    simp [C, MagneticChain.conservativeDrift_def, Matrix.fromBlocks_mulVec, Function.comp_def]
  have hvel_x : ∀ r (i : Fin N), u (r + 1) (.inr (.inl i)) =
      -(m⁻¹ * k) * ((freeDiffMatrix N)ᵀ *ᵥ (fun p ↦ u r (.inl (.inl p)))) i +
        m⁻¹ * (e * B i * u r (.inr (.inr i))) := fun r i ↦ by
    rw [husucc r]; simp [C, MagneticChain.conservativeDrift_def, Matrix.fromBlocks_mulVec,
      Matrix.neg_mulVec, Matrix.smul_mulVec, magneticCouplingMatrix_def, Matrix.mulVec_diagonal,
      Function.comp_def]
  have hvel_y : ∀ r (i : Fin N), u (r + 1) (.inr (.inr i)) =
      -(m⁻¹ * k) * ((freeDiffMatrix N)ᵀ *ᵥ (fun p ↦ u r (.inl (.inr p)))) i -
        m⁻¹ * (e * B i * u r (.inr (.inl i))) := fun r i ↦ by
    rw [husucc r]; simp [C, MagneticChain.conservativeDrift_def, Matrix.fromBlocks_mulVec,
      Matrix.neg_mulVec, Matrix.smul_mulVec, magneticCouplingMatrix_def, Matrix.mulVec_diagonal,
      Function.comp_def, sub_eq_add_neg]
  have hmk : m⁻¹ * k ≠ 0 := mul_ne_zero (inv_ne_zero hm.ne') hk.ne'
  have hind : ∀ j : ℕ, ∀ hj : j < N,
      (∀ r : ℕ, u r (.inr (.inl ⟨j, hj⟩)) = 0 ∧ u r (.inr (.inr ⟨j, hj⟩)) = 0) ∧
        (∀ hjp : j + 1 < N, ∀ r : ℕ,
          u r (.inl (.inl ⟨j, by omega⟩)) = 0 ∧ u r (.inl (.inr ⟨j, by omega⟩)) = 0) := by
    intro j; induction j with
    | zero =>
      intro hj; refine ⟨hobs, fun h0p r ↦ ?_⟩
      have hx := hvel_x r ⟨0, hj⟩; have hy := hvel_y r ⟨0, hj⟩
      rw [(hobs (r + 1)).1, freeDiffMatrix_transpose_mulVec_zero h0p, (hobs r).2] at hx
      rw [(hobs (r + 1)).2, freeDiffMatrix_transpose_mulVec_zero h0p, (hobs r).1] at hy
      have hx' : (m⁻¹ * k) * u r (.inl (.inl ⟨0, by omega⟩)) = 0 := by linear_combination -hx
      have hy' : (m⁻¹ * k) * u r (.inl (.inr ⟨0, by omega⟩)) = 0 := by linear_combination -hy
      exact ⟨(mul_eq_zero.1 hx').resolve_left hmk, (mul_eq_zero.1 hy').resolve_left hmk⟩
    | succ j ih =>
      intro hj'; have ihj := ih (by omega)
      have hvel : ∀ r : ℕ,
          u r (.inr (.inl ⟨j + 1, hj'⟩)) = 0 ∧ u r (.inr (.inr ⟨j + 1, hj'⟩)) = 0 := fun r ↦ by
        have hx := hpos_x r ⟨j, by omega⟩; have hy := hpos_y r ⟨j, by omega⟩
        rw [(ihj.2 hj' (r + 1)).1, (ihj.1 r).1, sub_zero] at hx
        rw [(ihj.2 hj' (r + 1)).2, (ihj.1 r).2, sub_zero] at hy
        exact ⟨hx.symm, hy.symm⟩
      refine ⟨hvel, fun hjp r ↦ ?_⟩
      have hx := hvel_x r ⟨j + 1, hj'⟩; have hy := hvel_y r ⟨j + 1, hj'⟩
      rw [(hvel (r + 1)).1, freeDiffMatrix_transpose_mulVec_succ hjp, (ihj.2 hj' r).1,
        zero_sub, (hvel r).2] at hx
      rw [(hvel (r + 1)).2, freeDiffMatrix_transpose_mulVec_succ hjp, (ihj.2 hj' r).2,
        zero_sub, (hvel r).1] at hy
      have hx' : (m⁻¹ * k) * u r (.inl (.inl ⟨j + 1, by omega⟩)) = 0 := by linear_combination -hx
      have hy' : (m⁻¹ * k) * u r (.inl (.inr ⟨j + 1, by omega⟩)) = 0 := by linear_combination -hy
      exact ⟨(mul_eq_zero.1 hx').resolve_left hmk, (mul_eq_zero.1 hy').resolve_left hmk⟩
  ext c; rw [← hu0]; rcases c with (p | p) | (i | i)
  · have hp : p.1 + 1 < N := by have hp' := p.2; dsimp only [C] at hp'; omega
    exact ((hind p.1 (by omega)).2 hp 0).1
  · have hp : p.1 + 1 < N := by have hp' := p.2; dsimp only [C] at hp'; omega
    exact ((hind p.1 (by omega)).2 hp 0).2
  · exact ((hind i.1 i.2).1 0).1
  · exact ((hind i.1 i.2).1 0).2

private lemma isObservable_conservativeDrift_fixed {N : ℕ} {m k e γ : ℝ} {B : Fin N → ℝ}
    (hN : 0 < N) (hm : 0 < m) (hk : 0 < k) :
    let C : MagneticChain := { N, m, k, e, γ, B, bc := .fixed }
    Matrix.IsObservable C.conservativeDrift C.bathObsMatrix := by
  intro C
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  let u : ℕ → ChainStateIdx .fixed N → ℝ := fun r ↦ C.conservativeDrift ^ r *ᵥ v
  have hu0 : u 0 = v := by simp [u]
  have husucc : ∀ r, u (r + 1) = C.conservativeDrift *ᵥ u r := fun r ↦ by
    simp [u, pow_succ', Matrix.mulVec_mulVec]
  have hobs : ∀ r, u r (.inr (.inl ⟨0, hN⟩)) = 0 ∧ u r (.inr (.inr ⟨0, hN⟩)) = 0 := fun r ↦
    bathObsMatrix_mulVec_eq_zero_left C hN (by simpa [u, Matrix.mulVec_mulVec] using hv r)
  have hpos_x : ∀ r (i : Fin N), u (r + 1) (.inl (.inl i)) = u r (.inr (.inl i)) := fun r i ↦ by
    rw [husucc r]; simp [C, MagneticChain.conservativeDrift_def, Matrix.fromBlocks_mulVec,
      Function.comp_def]
  have hpos_y : ∀ r (i : Fin N), u (r + 1) (.inl (.inr i)) = u r (.inr (.inr i)) := fun r i ↦ by
    rw [husucc r]; simp [C, MagneticChain.conservativeDrift_def, Matrix.fromBlocks_mulVec,
      Function.comp_def]
  have hvel_x : ∀ r (i : Fin N), u (r + 1) (.inr (.inl i)) =
      -(m⁻¹) * (stiffnessMatrix .fixed N k *ᵥ (fun j ↦ u r (.inl (.inl j)))) i +
        m⁻¹ * (e * B i * u r (.inr (.inr i))) := fun r i ↦ by
    rw [husucc r]; simp [C, MagneticChain.conservativeDrift_def, Matrix.fromBlocks_mulVec,
      Matrix.neg_mulVec, Matrix.smul_mulVec, magneticCouplingMatrix_def, Matrix.mulVec_diagonal,
      Function.comp_def]
  have hvel_y : ∀ r (i : Fin N), u (r + 1) (.inr (.inr i)) =
      -(m⁻¹) * (stiffnessMatrix .fixed N k *ᵥ (fun j ↦ u r (.inl (.inr j)))) i -
        m⁻¹ * (e * B i * u r (.inr (.inl i))) := fun r i ↦ by
    rw [husucc r]; simp [C, MagneticChain.conservativeDrift_def, Matrix.fromBlocks_mulVec,
      Matrix.neg_mulVec, Matrix.smul_mulVec, magneticCouplingMatrix_def, Matrix.mulVec_diagonal,
      Function.comp_def, sub_eq_add_neg]
  have hmk : m⁻¹ * k ≠ 0 := mul_ne_zero (inv_ne_zero hm.ne') hk.ne'
  have hind : ∀ j : ℕ, j < N → ∀ l : Fin N, l.1 ≤ j →
      (∀ r : ℕ, 1 ≤ r → u r (.inl (.inl l)) = 0 ∧ u r (.inl (.inr l)) = 0) ∧
        (∀ r : ℕ, u r (.inr (.inl l)) = 0 ∧ u r (.inr (.inr l)) = 0) := by
    intro j; induction j with
    | zero =>
      intro _ l hl; have hl0 : l = ⟨0, hN⟩ := Fin.ext (Nat.le_zero.1 hl); subst hl0
      refine ⟨fun r hr ↦ ?_, hobs⟩
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [hpos_x, hpos_y]; exact hobs s
    | succ j ih =>
      intro hj' l hl; have ihj := ih (by omega)
      by_cases hlj : l.1 ≤ j
      · exact ihj l hlj
      · have hl_eq : l = ⟨j + 1, hj'⟩ := Fin.ext (show l.1 = j + 1 by omega); subst hl_eq
        have hpos_succ : ∀ r : ℕ, 1 ≤ r →
            u r (.inl (.inl ⟨j + 1, hj'⟩)) = 0 ∧ u r (.inl (.inr ⟨j + 1, hj'⟩)) = 0 := by
          intro r hr; have hx := hvel_x r ⟨j, by omega⟩; have hy := hvel_y r ⟨j, by omega⟩
          rw [((ihj ⟨j, by omega⟩ (le_refl _)).2 (r + 1)).1,
            ((ihj ⟨j, by omega⟩ (le_refl _)).2 r).2,
            stiffnessMatrix_fixed_mulVec_of_prefix_zero k hj'
              (fun m hm' ↦ (ihj m hm').1 r hr |>.1)] at hx
          rw [((ihj ⟨j, by omega⟩ (le_refl _)).2 (r + 1)).2,
            ((ihj ⟨j, by omega⟩ (le_refl _)).2 r).1,
            stiffnessMatrix_fixed_mulVec_of_prefix_zero k hj'
              (fun m hm' ↦ (ihj m hm').1 r hr |>.2)] at hy
          have hx' : (m⁻¹ * k) * u r (.inl (.inl ⟨j + 1, hj'⟩)) = 0 := by linear_combination -hx
          have hy' : (m⁻¹ * k) * u r (.inl (.inr ⟨j + 1, hj'⟩)) = 0 := by linear_combination -hy
          exact ⟨(mul_eq_zero.1 hx').resolve_left hmk, (mul_eq_zero.1 hy').resolve_left hmk⟩
        exact ⟨hpos_succ, fun s ↦ by
          rw [← hpos_x s _, ← hpos_y s _]; exact hpos_succ (s + 1) (by omega)⟩
  have hvel0 : ∀ i : Fin N, ∀ r : ℕ, u r (.inr (.inl i)) = 0 ∧ u r (.inr (.inr i)) = 0 :=
    fun i r ↦ (hind (N - 1) (by omega) i (by omega)).2 r
  have hKinj := (posDef_stiffnessMatrix_fixed N hk).mulVec_injective
  have hqx0 : (fun j : Fin N ↦ v (.inl (.inl j))) = 0 := by
    refine hKinj.eq_iff' (Matrix.mulVec_zero _) |>.1 ?_; ext i
    have hx := hvel_x 0 i; rw [(hvel0 i 1).1, (hvel0 i 0).2, hu0] at hx
    have hx' : m⁻¹ * (stiffnessMatrix .fixed N k *ᵥ (fun j ↦ v (.inl (.inl j)))) i = 0 := by
      linear_combination hx
    exact (mul_eq_zero.1 hx').resolve_left (inv_ne_zero hm.ne')
  have hqy0 : (fun j : Fin N ↦ v (.inl (.inr j))) = 0 := by
    refine hKinj.eq_iff' (Matrix.mulVec_zero _) |>.1 ?_; ext i
    have hy := hvel_y 0 i; rw [(hvel0 i 1).2, (hvel0 i 0).1, hu0] at hy
    have hy' : m⁻¹ * (stiffnessMatrix .fixed N k *ᵥ (fun j ↦ v (.inl (.inr j)))) i = 0 := by
      linear_combination hy
    exact (mul_eq_zero.1 hy').resolve_left (inv_ne_zero hm.ne')
  ext c; rw [← hu0]; rcases c with (i | i) | (i | i)
  · rw [hu0]; exact congrFun hqx0 i
  · rw [hu0]; exact congrFun hqy0 i
  · exact (hvel0 i 0).1
  · exact (hvel0 i 0).2

/-- For `0 < C.N`, `0 < C.m`, and `0 < C.k`, the conservative drift and boundary velocity
observation pair `(C.conservativeDrift, C.bathObsMatrix)` is Kalman observable. -/
theorem MagneticChain.isObservable_conservativeDrift (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) :
    Matrix.IsObservable C.conservativeDrift C.bathObsMatrix := by
  rcases C with ⟨N, m, k, e, γ, B, bc⟩
  cases bc
  · exact isObservable_conservativeDrift_fixed hN hm hk
  · exact isObservable_conservativeDrift_free hN hm hk

/-- For `0 < C.N`, `0 < C.m`, `0 < C.k`, and `0 < C.γ`, the Ornstein–Uhlenbeck drift matrix
`C.driftMatrix` is Hurwitz stable. -/
theorem MagneticChain.isHurwitzStable_driftMatrix (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) :
    C.driftMatrix.IsHurwitzStable := by
  classical
  rw [C.driftMatrix_eq_conservativeDrift_sub]
  refine Matrix.isHurwitzStable_sub_mul_of_dissipation_of_isObservable
    (C.posDef_energyMatrix hm hk) (fun _ ↦ hγ) (C.isObservable_conservativeDrift hN hm hk) ?_
  intro v
  rw [← C.driftMatrix_eq_conservativeDrift_sub,
    C.dotProduct_energyMatrix_mulVec_driftMatrix hm.ne' v]

/-! ### 3. Nonequilibrium Steady-State Covariance and Weak Gaussian Convergence -/

/-- Infinite-horizon NESS covariance matrix of the charged harmonic chain at bath temperatures
`T_L` and `T_R`. -/
noncomputable def MagneticChain.steadyCovariance (C : MagneticChain) (T_L T_R : ℝ) :
    Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℝ :=
  Matrix.infiniteControllabilityGramian C.driftMatrix (C.noiseMatrix T_L T_R)

/-- Definitional expansion of `MagneticChain.steadyCovariance`. -/
theorem MagneticChain.steadyCovariance_def (C : MagneticChain) (T_L T_R : ℝ) :
    C.steadyCovariance T_L T_R =
      Matrix.infiniteControllabilityGramian C.driftMatrix (C.noiseMatrix T_L T_R) := by rfl

/-- Entrywise evaluation of `MagneticChain.steadyCovariance`. -/
@[simp, grind =]
theorem MagneticChain.steadyCovariance_apply (C : MagneticChain) (T_L T_R : ℝ)
    (i j : ChainStateIdx C.bc C.N) :
    C.steadyCovariance T_L T_R i j =
      Matrix.infiniteControllabilityGramian C.driftMatrix (C.noiseMatrix T_L T_R) i j := by rfl

/-- Continuous Lyapunov equation satisfied by `MagneticChain.steadyCovariance` under positive chain
parameters. -/
theorem MagneticChain.steadyCovariance_lyapunov (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) (T_L T_R : ℝ) :
    C.driftMatrix * C.steadyCovariance T_L T_R +
        C.steadyCovariance T_L T_R * C.driftMatrixᵀ =
      -(C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ) :=
  (C.isHurwitzStable_driftMatrix hN hm hk hγ).mul_infiniteControllabilityGramian_add_mul_transpose
    (C.noiseMatrix T_L T_R)

/-- Uniqueness of the solution to the continuous Lyapunov equation for `C.driftMatrix`. -/
theorem MagneticChain.steadyCovariance_eq_of_lyapunov (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ}
    {X : Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℝ}
    (hX : C.driftMatrix * X + X * C.driftMatrixᵀ =
      -(C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ)) :
    X = C.steadyCovariance T_L T_R :=
  (C.isHurwitzStable_driftMatrix hN hm hk
    hγ).eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hX

/-- Symmetry of `MagneticChain.steadyCovariance`. -/
theorem MagneticChain.isSymm_steadyCovariance (C : MagneticChain) (T_L T_R : ℝ) :
    (C.steadyCovariance T_L T_R).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian C.driftMatrix (C.noiseMatrix T_L T_R)

/-- Positive semidefiniteness of `MagneticChain.steadyCovariance`. -/
theorem MagneticChain.posSemidef_steadyCovariance (C : MagneticChain) (T_L T_R : ℝ) :
    (C.steadyCovariance T_L T_R).PosSemidef :=
  Matrix.posSemidef_infiniteControllabilityGramian C.driftMatrix (C.noiseMatrix T_L T_R)

/-- Convergence of the transient Ornstein–Uhlenbeck covariance matrix to
`MagneticChain.steadyCovariance`. -/
theorem MagneticChain.tendsto_ouCovariance_steadyCovariance (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) (T_L T_R : ℝ)
    (S₀ : Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℝ) :
    Tendsto (Matrix.ouCovariance C.driftMatrix (C.noiseMatrix T_L T_R) S₀) atTop
      (𝓝 (C.steadyCovariance T_L T_R)) :=
  (C.isHurwitzStable_driftMatrix hN hm hk hγ).tendsto_ouCovariance (C.noiseMatrix T_L T_R) S₀

/-- Weak convergence of the transient Ornstein–Uhlenbeck multivariate Gaussian law to the unique
centered Gaussian NESS measure `N(0, C.steadyCovariance T_L T_R)`. -/
theorem MagneticChain.tendsto_multivariateGaussian_steadyCovariance (C : MagneticChain)
    (hN : 0 < C.N) (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) (T_L T_R : ℝ)
    {S₀ : Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℝ} (hS₀ : S₀.PosSemidef)
    (m₀ : EuclideanSpace ℝ (ChainStateIdx C.bc C.N)) :
    Tendsto
      (fun t : ℝ ↦
        (ProbabilityTheory.multivariateGaussian
          ((NormedSpace.exp (t • C.driftMatrix)).toEuclideanLin m₀)
          (Matrix.ouCovariance C.driftMatrix (C.noiseMatrix T_L T_R) S₀ t)).toProbabilityMeasure)
      atTop
      (𝓝 (ProbabilityTheory.multivariateGaussian 0
        (C.steadyCovariance T_L T_R)).toProbabilityMeasure) :=
  (C.isHurwitzStable_driftMatrix hN hm hk hγ).tendsto_multivariateGaussian_ouCovariance
    (C.noiseMatrix T_L T_R) hS₀ m₀

/-! ### 4. Deterministic Langevin Equations-of-Motion Bridge -/

/-- Explicit nearest-neighbor spring force expansion for `stiffnessMatrix bc N k`. -/
theorem neg_stiffnessMatrix_mulVec_apply (bc : ChainBoundary) (N : ℕ) (k : ℝ) (u : Fin N → ℝ)
    (n : Fin N) :
    -(stiffnessMatrix bc N k *ᵥ u) n =
      k * ((if h1 : n.1 + 1 < N then u ⟨n.1 + 1, h1⟩ else 0) +
        (if h0 : 0 < n.1 then u ⟨n.1 - 1, by omega⟩ else 0) -
        boundaryCoeff bc N n * u n) := by
  have hsum : (stiffnessMatrix bc N k *ᵥ u) n =
      (∑ j : Fin N, if j = n then boundaryCoeff bc N n * k * u n else 0) +
        (∑ j : Fin N, if j.1 = n.1 + 1 then -k * u j else 0) +
        (∑ j : Fin N, if j.1 + 1 = n.1 then -k * u j else 0) := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [stiffnessMatrix_apply]
    by_cases hnj : n = j
    · subst hnj; simp
    · have hjn : j ≠ n := fun h ↦ hnj h.symm
      by_cases h1 : n.1 + 1 = j.1
      · simp [hnj, hjn, h1, show j.1 + 1 ≠ n.1 by omega]
      · by_cases h2 : j.1 + 1 = n.1
        · simp [hnj, hjn, h1, h2, show j.1 ≠ n.1 + 1 by omega]
        · simp [hnj, hjn, h1, h2, show j.1 ≠ n.1 + 1 from fun h ↦ h1 h.symm]
  have hs0 : (∑ j : Fin N, if j = n then boundaryCoeff bc N n * k * u n else 0) =
      boundaryCoeff bc N n * k * u n := by simp
  have hs1 : (∑ j : Fin N, if j.1 = n.1 + 1 then -k * u j else 0) =
      if h1 : n.1 + 1 < N then -k * u ⟨n.1 + 1, h1⟩ else 0 := by
    by_cases h1 : n.1 + 1 < N
    · simp only [h1, dite_true]
      exact (Finset.sum_eq_single ⟨n.1 + 1, h1⟩ (fun j _ hj ↦ by
        simp [show j.1 ≠ n.1 + 1 from fun h ↦ hj (Fin.ext h)])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp)
    · simp only [h1, dite_false]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ n.1 + 1 from fun h ↦ h1 (h ▸ j.2)]
  have hs2 : (∑ j : Fin N, if j.1 + 1 = n.1 then -k * u j else 0) =
      if h0 : 0 < n.1 then -k * u ⟨n.1 - 1, by omega⟩ else 0 := by
    by_cases h0 : 0 < n.1
    · simp only [h0, dite_true]
      exact (Finset.sum_eq_single (⟨n.1 - 1, by omega⟩ : Fin N) (fun j _ hj ↦ by
        simp [show j.1 + 1 ≠ n.1 from fun h ↦ hj (Fin.ext (show j.1 = n.1 - 1 by omega))])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [Nat.sub_add_cancel h0])
    · simp only [h0, dite_false]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ n.1 from fun h ↦ h0 (by omega)]
  rw [hsum, hs0, hs1, hs2]; split_ifs <;> ring

/-- Boundary thermal-force injection matrix `m⁻¹ C_bathᵀ` mapping boundary reservoir forces
`(η_L^x, η_L^y, η_R^x, η_R^y)` directly into velocity accelerations. -/
noncomputable def MagneticChain.boundaryForceMatrix (C : MagneticChain) :
    Matrix (ChainStateIdx C.bc C.N) ChainBathIdx ℝ :=
  C.m⁻¹ • C.bathObsMatrixᵀ

/-- Definitional expansion of `MagneticChain.boundaryForceMatrix`. -/
theorem MagneticChain.boundaryForceMatrix_def (C : MagneticChain) :
    C.boundaryForceMatrix = C.m⁻¹ • C.bathObsMatrixᵀ := by rfl

/-- Entrywise evaluation of `MagneticChain.boundaryForceMatrix`. -/
@[simp, grind =]
theorem MagneticChain.boundaryForceMatrix_apply (C : MagneticChain)
    (r : ChainStateIdx C.bc C.N) (c : ChainBathIdx) :
    C.boundaryForceMatrix r c = C.m⁻¹ * C.bathObsMatrix c r := by rfl

/-- Phase-space state vector associated with positions `(x, y)` and velocities `(vx, vy)`:
`(x, y, vx, vy)` for fixed boundaries and `(D_free x, D_free y, vx, vy)` for free boundaries. -/
noncomputable def MagneticChain.stateOfCoords (C : MagneticChain)
    (x y vx vy : Fin C.N → ℝ) : ChainStateIdx C.bc C.N → ℝ :=
  match (motive := (bc : ChainBoundary) → ChainStateIdx bc C.N → ℝ) C.bc with
  | .fixed => Sum.elim (Sum.elim x y) (Sum.elim vx vy)
  | .free => Sum.elim (Sum.elim (freeDiffMatrix C.N *ᵥ x) (freeDiffMatrix C.N *ᵥ y))
      (Sum.elim vx vy)

/-- Definitional expansion of `MagneticChain.stateOfCoords`. -/
theorem MagneticChain.stateOfCoords_def (C : MagneticChain) (x y vx vy : Fin C.N → ℝ) :
    C.stateOfCoords x y vx vy =
      match (motive := (bc : ChainBoundary) → ChainStateIdx bc C.N → ℝ) C.bc with
      | .fixed => Sum.elim (Sum.elim x y) (Sum.elim vx vy)
      | .free => Sum.elim (Sum.elim (freeDiffMatrix C.N *ᵥ x) (freeDiffMatrix C.N *ᵥ y))
          (Sum.elim vx vy) := by rfl

/-- Velocity-block evaluation of `MagneticChain.stateOfCoords`. -/
@[simp, grind =]
theorem MagneticChain.stateOfCoords_inr (C : MagneticChain) (x y vx vy : Fin C.N → ℝ)
    (j : Fin C.N ⊕ Fin C.N) :
    C.stateOfCoords x y vx vy (.inr j) = Sum.elim vx vy j := by
  rcases C with ⟨N, m, k, e, γ, B, bc⟩
  cases bc <;> simp [MagneticChain.stateOfCoords_def]

private lemma sum_elim_comp_inl {α β γ : Type*} (f : α → γ) (g : β → γ) :
    Sum.elim f g ∘ Sum.inl = f := rfl

private lemma sum_elim_comp_inr {α β γ : Type*} (f : α → γ) (g : β → γ) :
    Sum.elim f g ∘ Sum.inr = g := rfl

private lemma stiffnessMatrix_free_mulVec_apply {N : ℕ} (k : ℝ) (u : Fin N → ℝ) (n : Fin N) :
    k * ((freeDiffMatrix N)ᵀ *ᵥ (freeDiffMatrix N *ᵥ u)) n =
      (stiffnessMatrix .free N k *ᵥ u) n := by
  have h : k • ((freeDiffMatrix N)ᵀ *ᵥ (freeDiffMatrix N *ᵥ u)) =
      stiffnessMatrix .free N k *ᵥ u := by
    rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, stiffnessMatrix_free_eq_mul_transpose]
  exact congrFun h n

private lemma bathDampingMatrix_mulVec_apply {N : ℕ} (γ : ℝ) (v : Fin N → ℝ) (n : Fin N) :
    let hN : 0 < N := n.pos
    let i0 : Fin N := ⟨0, hN⟩
    let iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    (bathDampingMatrix N γ *ᵥ v) n =
      ((if n = i0 then γ else 0) + (if n = iN then γ else 0)) * v n := by
  intro hN i0 iN
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single n (fun j _ hjn ↦ ?_)
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans ?_
  · have hnj : n ≠ j := hjn.symm
    have h0 : ¬(n = i0 ∧ j = i0) := fun ⟨h1, h2⟩ ↦ hnj (h1.trans h2.symm)
    have h1 : ¬(n = iN ∧ j = iN) := fun ⟨h1, h2⟩ ↦ hnj (h1.trans h2.symm)
    simp [bathDampingMatrix_apply, hN, i0, iN, h0, h1]
  · simp [bathDampingMatrix_apply, hN, i0, iN]

private lemma driftMatrix_mulVec_stateOfCoords_inr_inl (C : MagneticChain)
    (x y vx vy : Fin C.N → ℝ) (n : Fin C.N) :
    let hN : 0 < C.N := n.pos
    let i0 : Fin C.N := ⟨0, hN⟩
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    (C.driftMatrix *ᵥ C.stateOfCoords x y vx vy) (.inr (.inl n)) =
      C.m⁻¹ * (-(stiffnessMatrix C.bc C.N C.k *ᵥ x) n + C.e * C.B n * vy n -
        ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) * vx n) := by
  intro hN i0 iN; dsimp only [i0, iN]
  have hdamp := bathDampingMatrix_mulVec_apply C.γ vx n
  have hmag : (magneticCouplingMatrix C *ᵥ vy) n = C.e * C.B n * vy n := by
    simp [magneticCouplingMatrix_def, Matrix.mulVec_diagonal]
  rcases C with ⟨N, m, k, e, γ, B, bc⟩
  dsimp only at hN hdamp hmag ⊢
  rw [MagneticChain.driftMatrix_def, MagneticChain.stateOfCoords_def]
  cases bc <;> dsimp only <;>
    simp only [Matrix.fromBlocks_mulVec, sum_elim_comp_inl, sum_elim_comp_inr, Sum.elim_inl,
      Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Matrix.smul_mulVec, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.zero_mulVec, add_zero, zero_add, hdamp, hmag]
  · ring
  · rw [show -(m⁻¹ * k) * ((freeDiffMatrix N)ᵀ *ᵥ (freeDiffMatrix N *ᵥ x)) n =
      -(m⁻¹ * (k * ((freeDiffMatrix N)ᵀ *ᵥ (freeDiffMatrix N *ᵥ x)) n)) by ring,
      stiffnessMatrix_free_mulVec_apply]; ring

private lemma driftMatrix_mulVec_stateOfCoords_inr_inr (C : MagneticChain)
    (x y vx vy : Fin C.N → ℝ) (n : Fin C.N) :
    let hN : 0 < C.N := n.pos
    let i0 : Fin C.N := ⟨0, hN⟩
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    (C.driftMatrix *ᵥ C.stateOfCoords x y vx vy) (.inr (.inr n)) =
      C.m⁻¹ * (-(stiffnessMatrix C.bc C.N C.k *ᵥ y) n - C.e * C.B n * vx n -
        ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) * vy n) := by
  intro hN i0 iN; dsimp only [i0, iN]
  have hdamp := bathDampingMatrix_mulVec_apply C.γ vy n
  have hmag : (magneticCouplingMatrix C *ᵥ vx) n = C.e * C.B n * vx n := by
    simp [magneticCouplingMatrix_def, Matrix.mulVec_diagonal]
  rcases C with ⟨N, m, k, e, γ, B, bc⟩
  dsimp only at hN hdamp hmag ⊢
  rw [MagneticChain.driftMatrix_def, MagneticChain.stateOfCoords_def]
  cases bc <;> dsimp only <;>
    simp only [Matrix.fromBlocks_mulVec, sum_elim_comp_inl, sum_elim_comp_inr, Sum.elim_inr,
      Pi.add_apply, Matrix.neg_mulVec, Matrix.smul_mulVec, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.zero_mulVec, add_zero, zero_add, hdamp, hmag]
  · ring
  · rw [show -(m⁻¹ * k) * ((freeDiffMatrix N)ᵀ *ᵥ (freeDiffMatrix N *ᵥ y)) n =
      -(m⁻¹ * (k * ((freeDiffMatrix N)ᵀ *ᵥ (freeDiffMatrix N *ᵥ y)) n)) by ring,
      stiffnessMatrix_free_mulVec_apply]; ring

private lemma boundaryForceMatrix_mulVec_inr (C : MagneticChain) (η : ChainBathIdx → ℝ)
    (n : Fin C.N) :
    let hN : 0 < C.N := n.pos
    let i0 : Fin C.N := ⟨0, hN⟩
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    (C.boundaryForceMatrix *ᵥ η) (.inr (.inl n)) =
        C.m⁻¹ * ((if n = i0 then η (.inl 0) else 0) + (if n = iN then η (.inr 0) else 0)) ∧
      (C.boundaryForceMatrix *ᵥ η) (.inr (.inr n)) =
        C.m⁻¹ * ((if n = i0 then η (.inl 1) else 0) + (if n = iN then η (.inr 1) else 0)) := by
  intro hN i0 iN
  refine ⟨?_, ?_⟩ <;>
  · dsimp only [i0, iN]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hN, dite_true,
      MagneticChain.boundaryForceMatrix_apply, MagneticChain.bathObsMatrix_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, add_zero, zero_add]
    split_ifs <;> ring

/-- Deterministic second-order Langevin equations of motion deduced from the first-order
Ornstein–Uhlenbeck state-space ODE `z' = A z + m⁻¹ C_bathᵀ η` for both fixed and free boundary
conditions. -/
theorem MagneticChain.langevin_eom_of_driftMatrix (C : MagneticChain) (hm : C.m ≠ 0)
    {x y vx vy : ℝ → Fin C.N → ℝ} {η : ℝ → ChainBathIdx → ℝ}
    (hz : ∀ t, HasDerivAt (fun s ↦ C.stateOfCoords (x s) (y s) (vx s) (vy s))
      (C.driftMatrix *ᵥ C.stateOfCoords (x t) (y t) (vx t) (vy t) +
        C.boundaryForceMatrix *ᵥ η t) t)
    (t : ℝ) (n : Fin C.N) :
    let hN : 0 < C.N := n.pos
    let i0 : Fin C.N := ⟨0, hN⟩
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    HasDerivAt (fun s ↦ C.m * vx s n)
      (C.k * ((if h1 : n.1 + 1 < C.N then x t ⟨n.1 + 1, h1⟩ else 0) +
        (if h0 : 0 < n.1 then x t ⟨n.1 - 1, by omega⟩ else 0) -
        boundaryCoeff C.bc C.N n * x t n) +
        C.e * C.B n * vy t n +
        (if n = i0 then η t (.inl 0) else 0) + (if n = iN then η t (.inr 0) else 0) -
        ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) * vx t n) t ∧
    HasDerivAt (fun s ↦ C.m * vy s n)
      (C.k * ((if h1 : n.1 + 1 < C.N then y t ⟨n.1 + 1, h1⟩ else 0) +
        (if h0 : 0 < n.1 then y t ⟨n.1 - 1, by omega⟩ else 0) -
        boundaryCoeff C.bc C.N n * y t n) -
        C.e * C.B n * vx t n +
        (if n = i0 then η t (.inl 1) else 0) + (if n = iN then η t (.inr 1) else 0) -
        ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) * vy t n) t := by
  intro hN i0 iN
  have hpi := hasDerivAt_pi.mp (hz t)
  have hvx := (hpi (.inr (.inl n))).const_mul C.m
  have hvy := (hpi (.inr (.inr n))).const_mul C.m
  have hx_eq : (fun s ↦ C.m * C.stateOfCoords (x s) (y s) (vx s) (vy s) (.inr (.inl n))) =
      fun s ↦ C.m * vx s n := by ext s; simp
  have hy_eq : (fun s ↦ C.m * C.stateOfCoords (x s) (y s) (vx s) (vy s) (.inr (.inr n))) =
      fun s ↦ C.m * vy s n := by ext s; simp
  rw [hx_eq] at hvx; rw [hy_eq] at hvy
  have hf := boundaryForceMatrix_mulVec_inr C (η t) n
  refine ⟨hvx.congr_deriv ?_, hvy.congr_deriv ?_⟩
  · simp only [Pi.add_apply, driftMatrix_mulVec_stateOfCoords_inr_inl, hf.1]
    rw [← neg_stiffnessMatrix_mulVec_apply C.bc C.N C.k (x t) n]; field_simp; ring
  · simp only [Pi.add_apply, driftMatrix_mulVec_stateOfCoords_inr_inr, hf.2]
    rw [← neg_stiffnessMatrix_mulVec_apply C.bc C.N C.k (y t) n]; field_simp; ring

/-- Converse first-order state-space ODE bridge: if `(x, y, vx, vy)` satisfy `x' = vx`, `y' = vy`,
and the deterministic second-order Langevin equations, then `C.stateOfCoords x y vx vy` satisfies
the Ornstein–Uhlenbeck ODE `z' = A z + m⁻¹ C_bathᵀ η`. -/
theorem MagneticChain.driftMatrix_of_langevin_eom (C : MagneticChain) (hm : C.m ≠ 0)
    {x y vx vy : ℝ → Fin C.N → ℝ} {η : ℝ → ChainBathIdx → ℝ}
    (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) (vx t i) t)
    (hy : ∀ t i, HasDerivAt (fun s ↦ y s i) (vy t i) t)
    (hvx : ∀ t (n : Fin C.N),
      let hN : 0 < C.N := n.pos
      let i0 : Fin C.N := ⟨0, hN⟩
      let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
      HasDerivAt (fun s ↦ C.m * vx s n)
        (C.k * ((if h1 : n.1 + 1 < C.N then x t ⟨n.1 + 1, h1⟩ else 0) +
          (if h0 : 0 < n.1 then x t ⟨n.1 - 1, by omega⟩ else 0) -
          boundaryCoeff C.bc C.N n * x t n) +
          C.e * C.B n * vy t n +
          (if n = i0 then η t (.inl 0) else 0) + (if n = iN then η t (.inr 0) else 0) -
          ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) * vx t n) t)
    (hvy : ∀ t (n : Fin C.N),
      let hN : 0 < C.N := n.pos
      let i0 : Fin C.N := ⟨0, hN⟩
      let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
      HasDerivAt (fun s ↦ C.m * vy s n)
        (C.k * ((if h1 : n.1 + 1 < C.N then y t ⟨n.1 + 1, h1⟩ else 0) +
          (if h0 : 0 < n.1 then y t ⟨n.1 - 1, by omega⟩ else 0) -
          boundaryCoeff C.bc C.N n * y t n) -
          C.e * C.B n * vx t n +
          (if n = i0 then η t (.inl 1) else 0) + (if n = iN then η t (.inr 1) else 0) -
          ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) * vy t n) t)
    (t : ℝ) :
    HasDerivAt (fun s ↦ C.stateOfCoords (x s) (y s) (vx s) (vy s))
      (C.driftMatrix *ᵥ C.stateOfCoords (x t) (y t) (vx t) (vy t) +
        C.boundaryForceMatrix *ᵥ η t) t := by
  have hbf : ∀ q, (C.boundaryForceMatrix *ᵥ η t) (.inl q) = 0 := fun q ↦ by
    simp [Matrix.mulVec, dotProduct, MagneticChain.boundaryForceMatrix_apply,
      MagneticChain.bathObsMatrix_apply]
  rw [hasDerivAt_pi]
  intro r
  rcases r with (p | p) | (n | n)
  · rcases C with ⟨N, m, k, e, γ, B, bc⟩
    cases bc
    · simpa [MagneticChain.stateOfCoords_def, MagneticChain.driftMatrix_def,
        Matrix.fromBlocks_mulVec, hbf (.inl p)] using hx t p
    · let Cf : MagneticChain := ⟨N, m, k, e, γ, B, .free⟩
      have hfree : (fun s ↦ Cf.stateOfCoords (x s) (y s) (vx s) (vy s) (.inl (.inl p))) =
          (fun s ↦ x s ⟨p.1 + 1, by omega⟩) - fun s ↦ x s ⟨p.1, by omega⟩ := by
        ext s; simp [Cf, MagneticChain.stateOfCoords_def, freeDiffMatrix_mulVec_apply, Pi.sub_apply]
      change HasDerivAt (fun s ↦ Cf.stateOfCoords (x s) (y s) (vx s) (vy s) (.inl (.inl p)))
        ((Cf.driftMatrix *ᵥ Cf.stateOfCoords (x t) (y t) (vx t) (vy t) +
          Cf.boundaryForceMatrix *ᵥ η t) (.inl (.inl p))) t
      rw [hfree]
      refine ((hx t ⟨p.1 + 1, by omega⟩).sub (hx t ⟨p.1, by omega⟩)).congr_deriv ?_
      simp [Cf, MagneticChain.driftMatrix_def, MagneticChain.stateOfCoords_def,
        Matrix.fromBlocks_mulVec, freeDiffMatrix_mulVec_apply, hbf (.inl p)]
  · rcases C with ⟨N, m, k, e, γ, B, bc⟩
    cases bc
    · simpa [MagneticChain.stateOfCoords_def, MagneticChain.driftMatrix_def,
        Matrix.fromBlocks_mulVec, hbf (.inr p)] using hy t p
    · let Cf : MagneticChain := ⟨N, m, k, e, γ, B, .free⟩
      have hfree : (fun s ↦ Cf.stateOfCoords (x s) (y s) (vx s) (vy s) (.inl (.inr p))) =
          (fun s ↦ y s ⟨p.1 + 1, by omega⟩) - fun s ↦ y s ⟨p.1, by omega⟩ := by
        ext s; simp [Cf, MagneticChain.stateOfCoords_def, freeDiffMatrix_mulVec_apply, Pi.sub_apply]
      change HasDerivAt (fun s ↦ Cf.stateOfCoords (x s) (y s) (vx s) (vy s) (.inl (.inr p)))
        ((Cf.driftMatrix *ᵥ Cf.stateOfCoords (x t) (y t) (vx t) (vy t) +
          Cf.boundaryForceMatrix *ᵥ η t) (.inl (.inr p))) t
      rw [hfree]
      refine ((hy t ⟨p.1 + 1, by omega⟩).sub (hy t ⟨p.1, by omega⟩)).congr_deriv ?_
      simp [Cf, MagneticChain.driftMatrix_def, MagneticChain.stateOfCoords_def,
        Matrix.fromBlocks_mulVec, freeDiffMatrix_mulVec_apply, hbf (.inr p)]
  · have hx_fun : (fun s ↦ C.stateOfCoords (x s) (y s) (vx s) (vy s) (.inr (.inl n))) =
        fun s ↦ C.m⁻¹ * (C.m * vx s n) := by ext s; simp [inv_mul_cancel_left₀ hm]
    rw [hx_fun]
    refine ((hvx t n).const_mul C.m⁻¹).congr_deriv ?_
    have hf := (boundaryForceMatrix_mulVec_inr C (η t) n).1
    simp only [Pi.add_apply, driftMatrix_mulVec_stateOfCoords_inr_inl, hf]
    rw [← neg_stiffnessMatrix_mulVec_apply C.bc C.N C.k (x t) n]; ring
  · have hy_fun : (fun s ↦ C.stateOfCoords (x s) (y s) (vx s) (vy s) (.inr (.inr n))) =
        fun s ↦ C.m⁻¹ * (C.m * vy s n) := by ext s; simp [inv_mul_cancel_left₀ hm]
    rw [hy_fun]
    refine ((hvy t n).const_mul C.m⁻¹).congr_deriv ?_
    have hf := (boundaryForceMatrix_mulVec_inr C (η t) n).2
    simp only [Pi.add_apply, driftMatrix_mulVec_stateOfCoords_inr_inr, hf]
    rw [← neg_stiffnessMatrix_mulVec_apply C.bc C.N C.k (y t) n]; ring

end Papers.arxiv_2106_12069
