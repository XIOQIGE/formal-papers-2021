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

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum

import Mathlib.Algebra.Order.Star.Real

/-!
# Charged Harmonic Chain in a Magnetic Field: Model Carriers and Green's Matrices

Canonical carriers, lattice difference operators, stiffness and bath damping matrices,
Ornstein–Uhlenbeck drift and noise matrices, nonequilibrium Green's function (NEGF) blocks,
transmission coefficient, and dispersion bands for a chain of `N` charged harmonic oscillators
with two transverse degrees of freedom in a perpendicular magnetic field.

## Main declarations

- `ChainBoundary`, `boundaryCoeff` (`_def`, `_fixed`, `_free`, `_free_zero`, `_free_last`,
  `_free_interior`, `_nonneg`), `MagneticChain`, `MagneticChain.uniform`.
- `fixedDiffMatrix`, `freeDiffMatrix`, `stiffnessMatrix`, symmetry, transpose-product
  factorizations, positive semidefiniteness, and fixed-boundary positive definiteness.
- `ChainPosIdx`, `ChainStateIdx`, `ChainBathIdx`, `bathDampingMatrix`, `magneticCouplingMatrix`,
  `MagneticChain.driftMatrix`, `MagneticChain.noiseMatrix`, `noiseMatrix_mul_transpose_toBlocks`.
- `MagneticChain.greenPi`, `greenK`, `greenGamma`, `tildeGInv`, `tildeG`, `greenOnePlus`,
  `greenTwoPlus`, `greenOneMinus`, `greenTwoMinus`, `transmissionCoeff`, and `bandFreq`.

## Source correspondence

`ordered_JStatPV7.tex` (`arXiv:2106.12069`):
- `\label{sec:model}` (`\eqref{xiddot}`–`\eqref{yiddot}`, `\eqref{bleq}`, `\eqref{Gfeqns}`,
  `\eqref{diffG}`, `\eqref{eq:TNfinal}`): model carriers, drift/noise matrices, and NEGF blocks.
- `\label{sec:size_current}`: `bandFreq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2106_12069

/-! ### 1. Boundary Conditions and Chain Parameters -/

/-- Boundary condition at the two ends of the harmonic chain (`fixed` or `free`). -/
inductive ChainBoundary | fixed | free deriving DecidableEq, Repr

/-- Diagonal stiffness weight `c_n` at site `n : Fin N` (`2` for fixed, `2 - δ_{n,0} - δ_{n,N-1}`
for free). -/
noncomputable def boundaryCoeff (bc : ChainBoundary) (N : ℕ) (n : Fin N) : ℝ :=
  match bc with
  | .fixed => 2
  | .free => 2 - (if n.1 = 0 then 1 else 0) - (if n.1 + 1 = N then 1 else 0)

theorem boundaryCoeff_def (bc : ChainBoundary) (N : ℕ) (n : Fin N) :
    boundaryCoeff bc N n = match bc with
      | .fixed => 2
      | .free => 2 - (if n.1 = 0 then 1 else 0) - (if n.1 + 1 = N then 1 else 0) := rfl
@[simp, grind =] theorem boundaryCoeff_fixed (N : ℕ) (n : Fin N) :
    boundaryCoeff .fixed N n = 2 := rfl
theorem boundaryCoeff_free (N : ℕ) (n : Fin N) : boundaryCoeff .free N n =
    2 - (if n.1 = 0 then 1 else 0) - (if n.1 + 1 = N then 1 else 0) := rfl

@[simp, grind =] theorem boundaryCoeff_free_zero {N : ℕ} (hN : 2 ≤ N) :
    boundaryCoeff .free N ⟨0, by omega⟩ = 1 := by
  rw [boundaryCoeff_free]; have h1 : (0 : ℕ) + 1 ≠ N := by omega
  simp [h1]; norm_num
@[simp, grind =] theorem boundaryCoeff_free_last {N : ℕ} (hN : 2 ≤ N) :
    boundaryCoeff .free N ⟨N - 1, by omega⟩ = 1 := by
  rw [boundaryCoeff_free]; have h0 : N - 1 ≠ 0 := by omega
  have h1 : N - 1 + 1 = N := by omega
  simp [h0, h1]; norm_num
@[simp, grind =] theorem boundaryCoeff_free_interior {N : ℕ} {n : Fin N} (h0 : n.1 ≠ 0)
    (h1 : n.1 + 1 ≠ N) : boundaryCoeff .free N n = 2 := by
  rw [boundaryCoeff_free]; simp [h0, h1]
/-- Every boundary coefficient `boundaryCoeff bc N n` is nonnegative. -/
theorem boundaryCoeff_nonneg (bc : ChainBoundary) (N : ℕ) (n : Fin N) :
    0 ≤ boundaryCoeff bc N n := by
  cases bc with | fixed => simp | free => rw [boundaryCoeff_free]; split_ifs <;> norm_num

/-- Parameters of a chain of `N` charged harmonic oscillators in a perpendicular magnetic
field. -/
@[ext]
structure MagneticChain where
  /-- Number of oscillators in the chain. -/
  N : ℕ
  /-- Mass of each oscillator. -/
  m : ℝ
  /-- Nearest-neighbor harmonic spring constant. -/
  k : ℝ
  /-- Charge of each oscillator. -/
  e : ℝ
  /-- Langevin damping strength at the two boundary reservoirs. -/
  γ : ℝ
  /-- Site-dependent perpendicular magnetic field at each lattice site. -/
  B : Fin N → ℝ
  /-- Boundary condition at the two ends of the chain. -/
  bc : ChainBoundary

section Uniform
variable (N : ℕ) (m k e γ B : ℝ) (bc : ChainBoundary)
/-- Uniform magnetic-field specialization of `MagneticChain`. -/
def MagneticChain.uniform : MagneticChain := ⟨N, m, k, e, γ, fun _ ↦ B, bc⟩
theorem MagneticChain.uniform_def :
    MagneticChain.uniform N m k e γ B bc = ⟨N, m, k, e, γ, fun _ ↦ B, bc⟩ := rfl
@[simp] theorem MagneticChain.uniform_N : (MagneticChain.uniform N m k e γ B bc).N = N := rfl
@[simp] theorem MagneticChain.uniform_m : (MagneticChain.uniform N m k e γ B bc).m = m := rfl
@[simp] theorem MagneticChain.uniform_k : (MagneticChain.uniform N m k e γ B bc).k = k := rfl
@[simp] theorem MagneticChain.uniform_e : (MagneticChain.uniform N m k e γ B bc).e = e := rfl
@[simp] theorem MagneticChain.uniform_γ : (MagneticChain.uniform N m k e γ B bc).γ = γ := rfl
@[simp] theorem MagneticChain.uniform_B :
    (MagneticChain.uniform N m k e γ B bc).B = fun _ ↦ B := rfl
@[simp] theorem MagneticChain.uniform_bc : (MagneticChain.uniform N m k e γ B bc).bc = bc := rfl
end Uniform

/-! ### 2. Lattice Difference Operators and Stiffness Matrix -/

/-- Discrete gradient `D_fixed : ℝ^N → ℝ^{N+1}` with fixed boundary `x₀ = x_{N+1} = 0`. -/
noncomputable def fixedDiffMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if i.1 = j.1 then 1 else 0) - (if i.1 = j.1 + 1 then 1 else 0)
theorem fixedDiffMatrix_def (N : ℕ) : fixedDiffMatrix N =
    Matrix.of fun i j ↦ (if i.1 = j.1 then 1 else 0) - (if i.1 = j.1 + 1 then 1 else 0) := rfl
@[simp, grind =] theorem fixedDiffMatrix_apply (N : ℕ) (i : Fin (N + 1)) (j : Fin N) :
    fixedDiffMatrix N i j = (if i.1 = j.1 then 1 else 0) - (if i.1 = j.1 + 1 then 1 else 0) := rfl

/-- Discrete gradient `D_free : ℝ^N → ℝ^{N-1}` mapping displacements to `x_{i+1} - x_i`. -/
noncomputable def freeDiffMatrix (N : ℕ) : Matrix (Fin (N - 1)) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if i.1 + 1 = j.1 then 1 else 0) - (if i.1 = j.1 then 1 else 0)
theorem freeDiffMatrix_def (N : ℕ) : freeDiffMatrix N =
    Matrix.of fun i j ↦ (if i.1 + 1 = j.1 then 1 else 0) - (if i.1 = j.1 then 1 else 0) := rfl
@[simp, grind =] theorem freeDiffMatrix_apply (N : ℕ) (i : Fin (N - 1)) (j : Fin N) :
    freeDiffMatrix N i j = (if i.1 + 1 = j.1 then 1 else 0) - (if i.1 = j.1 then 1 else 0) := rfl

/-- Nearest-neighbor harmonic stiffness matrix on `N` sites via `Matrix.symTridiag`. -/
noncomputable def stiffnessMatrix (bc : ChainBoundary) (N : ℕ) (k : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.symTridiag N (fun i ↦ boundaryCoeff bc N i * k) (fun _ ↦ -k)
theorem stiffnessMatrix_def (bc : ChainBoundary) (N : ℕ) (k : ℝ) : stiffnessMatrix bc N k =
    Matrix.symTridiag N (fun i ↦ boundaryCoeff bc N i * k) (fun _ ↦ -k) := rfl

@[simp, grind =] theorem stiffnessMatrix_apply (bc : ChainBoundary) (N : ℕ) (k : ℝ) (i j : Fin N) :
    stiffnessMatrix bc N k i j =
      if i = j then boundaryCoeff bc N i * k
      else if i.1 + 1 = j.1 then -k
      else if j.1 + 1 = i.1 then -k
      else 0 := by
  rw [stiffnessMatrix_def]; by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : i.1 + 1 = j.1
    · have hs := Matrix.symTridiag_succ (fun n ↦ boundaryCoeff bc N n * k) (fun _ ↦ -k)
        ⟨i.1, by omega⟩
      rw [show (⟨i.1, i.2⟩ : Fin N) = i from Fin.ext rfl,
        show (⟨i.1 + 1, by omega⟩ : Fin N) = j from Fin.ext h1] at hs; simp [hij, h1, hs]
    · by_cases h2 : j.1 + 1 = i.1
      · have hs := Matrix.symTridiag_pred (fun n ↦ boundaryCoeff bc N n * k) (fun _ ↦ -k)
          ⟨j.1, by omega⟩
        rw [show (⟨j.1, j.2⟩ : Fin N) = j from Fin.ext rfl,
          show (⟨j.1 + 1, by omega⟩ : Fin N) = i from Fin.ext h2] at hs; simp [hij, h1, h2, hs]
      · simp [hij, h1, h2, Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2]

@[simp, grind =] theorem stiffnessMatrix_transpose (bc : ChainBoundary) (N : ℕ) (k : ℝ) :
    (stiffnessMatrix bc N k)ᵀ = stiffnessMatrix bc N k := by
  rw [stiffnessMatrix_def, Matrix.symTridiag_transpose]

/-- Every stiffness matrix `stiffnessMatrix bc N k` is symmetric. -/
theorem isSymm_stiffnessMatrix (bc : ChainBoundary) (N : ℕ) (k : ℝ) :
    (stiffnessMatrix bc N k).IsSymm := stiffnessMatrix_transpose bc N k

private lemma sum_eq_add_of_ne {n : ℕ} (f : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b)
    (hzero : ∀ r, r ≠ a → r ≠ b → f r = 0) : ∑ r : Fin n, f r = f a + f b := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ a),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero (fun r hr ↦ hzero r
      (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1), add_zero]

private lemma sum_ite_val_eq {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    (∑ r : Fin n, if r.1 = k then f r else 0) = f ⟨k, hk⟩ :=
  (Finset.sum_eq_single ⟨k, hk⟩ (fun r _ hr ↦ by simp [show r.1 ≠ k from fun h ↦ hr (Fin.ext h)])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans (by simp)

/-- Fixed-boundary stiffness factorization:
`stiffnessMatrix .fixed N k = k • ((fixedDiffMatrix N)ᵀ * fixedDiffMatrix N)`. -/
theorem stiffnessMatrix_fixed_eq_mul_transpose (N : ℕ) (k : ℝ) :
    stiffnessMatrix .fixed N k = k • ((fixedDiffMatrix N)ᵀ * fixedDiffMatrix N) := by
  ext i j; rw [stiffnessMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  let r₀ : Fin (N + 1) := ⟨i.1, by omega⟩; let r₁ : Fin (N + 1) := ⟨i.1 + 1, by omega⟩
  have hne : r₀ ≠ r₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
  have hsum := sum_eq_add_of_ne (fun r ↦ (fixedDiffMatrix N)ᵀ i r * fixedDiffMatrix N r j) hne
    fun r hr0 hr1 ↦ by simp [Matrix.transpose_apply, fixedDiffMatrix_apply,
      show r.1 ≠ i.1 from fun h ↦ hr0 (Fin.ext h), show r.1 ≠ i.1 + 1 from fun h ↦ hr1 (Fin.ext h)]
  have h0 : (fixedDiffMatrix N)ᵀ i r₀ = 1 := by simp [r₀, Matrix.transpose_apply]
  have h1 : (fixedDiffMatrix N)ᵀ i r₁ = -1 := by simp [r₁, Matrix.transpose_apply]
  rw [hsum, h0, h1, one_mul, neg_one_mul]; simp only [fixedDiffMatrix_apply, r₀, r₁]
  by_cases hij : i = j
  · subst hij; simp; ring
  · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp only [hij, ↓reduceIte]; split_ifs <;> (first | (exfalso; omega) | ring)

/-- Free-boundary stiffness factorization:
`stiffnessMatrix .free N k = k • ((freeDiffMatrix N)ᵀ * freeDiffMatrix N)`. -/
theorem stiffnessMatrix_free_eq_mul_transpose (N : ℕ) (k : ℝ) :
    stiffnessMatrix .free N k = k • ((freeDiffMatrix N)ᵀ * freeDiffMatrix N) := by
  ext i j; rw [stiffnessMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hsplit : (∑ r : Fin (N - 1), (freeDiffMatrix N)ᵀ i r * freeDiffMatrix N r j) =
      (∑ r : Fin (N - 1), if r.1 + 1 = i.1 then freeDiffMatrix N r j else 0) -
        (∑ r : Fin (N - 1), if r.1 = i.1 then freeDiffMatrix N r j else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, freeDiffMatrix_apply]; split_ifs <;> ring
  have hi2 := i.2; have hj2 := j.2
  have hs1 : (∑ r : Fin (N - 1), if r.1 + 1 = i.1 then freeDiffMatrix N r j else 0) =
      if i.1 = 0 then 0
      else (if i.1 = j.1 then 1 else 0) - (if i.1 - 1 = j.1 then 1 else 0) := by
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · have heq : (∑ r : Fin (N - 1), if r.1 + 1 = i.1 then freeDiffMatrix N r j else 0) =
          ∑ r : Fin (N - 1), if r.1 = i.1 - 1 then freeDiffMatrix N r j else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          by_cases h : r.1 + 1 = i.1 <;> simp [h, show r.1 = i.1 - 1 ↔ r.1 + 1 = i.1 by omega]
      rw [heq, sum_ite_val_eq _ (i.1 - 1) (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
        freeDiffMatrix_apply]; dsimp; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
  have hs2 : (∑ r : Fin (N - 1), if r.1 = i.1 then freeDiffMatrix N r j else 0) =
      if i.1 + 1 = N then 0
      else (if i.1 + 1 = j.1 then 1 else 0) - (if i.1 = j.1 then 1 else 0) := by
    by_cases hiN : i.1 + 1 = N
    · simp [hiN, show ∀ r : Fin (N - 1), r.1 ≠ i.1 from fun r ↦ by have := r.2; omega]
    · rw [sum_ite_val_eq _ i.1 (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hiN),
        freeDiffMatrix_apply]
  rw [hsplit, hs1, hs2]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, boundaryCoeff_free]
    split_ifs <;> (first | (exfalso; omega) | ring)
  · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp only [hij, ↓reduceIte]; split_ifs <;> (first | (exfalso; omega) | ring)

/-- For any boundary condition and `0 ≤ k`, `stiffnessMatrix bc N k` is positive semidefinite. -/
theorem posSemidef_stiffnessMatrix (bc : ChainBoundary) (N : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    (stiffnessMatrix bc N k).PosSemidef := by
  cases bc with
  | fixed =>
    rw [stiffnessMatrix_fixed_eq_mul_transpose]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (fixedDiffMatrix N)).smul hk
  | free =>
    rw [stiffnessMatrix_free_eq_mul_transpose]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (freeDiffMatrix N)).smul hk

/-- The fixed-boundary finite-difference operator `fixedDiffMatrix N` has injective `mulVec`. -/
theorem fixedDiffMatrix_mulVec_injective (N : ℕ) :
    Function.Injective (fixedDiffMatrix N).mulVec := by
  intro x y hxy; rw [← sub_eq_zero]
  have hv : fixedDiffMatrix N *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  set v : Fin N → ℝ := x - y
  have hcoord : ∀ j : ℕ, (hj : j < N) → v ⟨j, hj⟩ = 0 := by
    intro j; induction j with
    | zero =>
      intro hj; have h0 := congrFun hv ⟨0, Nat.zero_lt_succ N⟩
      have hsum : (fixedDiffMatrix N *ᵥ v) ⟨0, Nat.zero_lt_succ N⟩ = v ⟨0, hj⟩ := by
        rw [Matrix.mulVec, dotProduct]
        refine (Finset.sum_eq_single ⟨0, hj⟩ (fun r _ hr ↦ ?_)
          (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans (by simp)
        simp [fixedDiffMatrix_apply, show (0 : ℕ) ≠ r.1 from fun h ↦ hr (Fin.ext h.symm)]
      rwa [hsum] at h0
    | succ j ih =>
      intro hj; have hih := ih (by omega); have hstep := congrFun hv ⟨j + 1, by omega⟩
      have hsum : (fixedDiffMatrix N *ᵥ v) ⟨j + 1, by omega⟩ = v ⟨j + 1, hj⟩ - v ⟨j, by omega⟩ := by
        rw [Matrix.mulVec, dotProduct]
        have hne : (⟨j, by omega⟩ : Fin N) ≠ ⟨j + 1, hj⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [sum_eq_add_of_ne _ hne]
        · simp [fixedDiffMatrix_apply]; ring
        · intro r hr0 hr1
          simp [fixedDiffMatrix_apply, show j ≠ r.1 from fun h ↦ hr0 (Fin.ext h.symm),
            show j + 1 ≠ r.1 from fun h ↦ hr1 (Fin.ext h.symm)]
      rw [hsum, hih, sub_zero] at hstep; exact hstep
  ext ⟨j, hj⟩; exact hcoord j hj

/-- For `0 < k`, the fixed-boundary stiffness matrix `stiffnessMatrix .fixed N k` is positive
definite. -/
theorem posDef_stiffnessMatrix_fixed (N : ℕ) {k : ℝ} (hk : 0 < k) :
    (stiffnessMatrix .fixed N k).PosDef := by
  rw [stiffnessMatrix_fixed_eq_mul_transpose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.conjTranspose_mul_self (fixedDiffMatrix N)
      (fixedDiffMatrix_mulVec_injective N)).smul hk

/-! ### 3. State Space, Bath Damping, Magnetic Coupling, Drift, and Noise Matrices -/

/-- Position coordinate index type (`Fin N` for fixed, `Fin (N - 1)` for free). -/
abbrev ChainPosIdx (bc : ChainBoundary) (N : ℕ) : Type :=
  match bc with | .fixed => Fin N | .free => Fin (N - 1)

/-- Full Ornstein–Uhlenbeck phase-space index type `(q_x ⊕ q_y) ⊕ (v_x ⊕ v_y)`. -/
abbrev ChainStateIdx (bc : ChainBoundary) (N : ℕ) : Type :=
  (ChainPosIdx bc N ⊕ ChainPosIdx bc N) ⊕ (Fin N ⊕ Fin N)

/-- Independent white-noise channel index type `(L_x, L_y) ⊕ (R_x, R_y)`. -/
abbrev ChainBathIdx : Type := Fin 2 ⊕ Fin 2

section BathDamping
variable (N : ℕ) (γ : ℝ)

/-- Boundary Langevin damping matrix `Γ_0 = γ (e_0 e_0ᵀ + e_{N-1} e_{N-1}ᵀ)` on `Fin N`. -/
noncomputable def bathDampingMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if hN : 0 < N then
    (if i = ⟨0, hN⟩ ∧ j = ⟨0, hN⟩ then γ else 0) +
      (if i = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ∧ j = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        then γ else 0)
  else 0

theorem bathDampingMatrix_def : bathDampingMatrix N γ = Matrix.of fun i j ↦ if hN : 0 < N then
    (if i = ⟨0, hN⟩ ∧ j = ⟨0, hN⟩ then γ else 0) +
      (if i = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ∧ j = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        then γ else 0) else 0 := rfl
@[simp, grind =] theorem bathDampingMatrix_apply (i j : Fin N) :
    bathDampingMatrix N γ i j = if hN : 0 < N then
      (if i = ⟨0, hN⟩ ∧ j = ⟨0, hN⟩ then γ else 0) +
        (if i = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ∧ j = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          then γ else 0) else 0 := rfl
@[simp, grind =] theorem bathDampingMatrix_transpose :
    (bathDampingMatrix N γ)ᵀ = bathDampingMatrix N γ := by
  ext i j; by_cases hN : 0 < N <;> simp [Matrix.transpose_apply, hN, and_comm]
/-- Every boundary damping matrix `bathDampingMatrix N γ` is symmetric. -/
theorem isSymm_bathDampingMatrix : (bathDampingMatrix N γ).IsSymm := bathDampingMatrix_transpose N γ
end BathDamping

/-- For `0 ≤ γ`, `bathDampingMatrix N γ` is positive semidefinite. -/
theorem posSemidef_bathDampingMatrix (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (bathDampingMatrix N γ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_bathDampingMatrix N γ) fun x ↦ ?_
  by_cases hN : 0 < N
  · have hterm (a : Fin N) :
        (∑ i : Fin N, ∑ j : Fin N, x i * ((if i = a ∧ j = a then γ else 0) * x j)) =
          γ * x a ^ 2 := by
      rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
        Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj])
        (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]; simp; ring
    have hq : x ⬝ᵥ bathDampingMatrix N γ *ᵥ x =
        γ * x ⟨0, hN⟩ ^ 2 + γ * x ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, bathDampingMatrix_apply, hN, dite_true, mul_add,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hterm ⟨0, hN⟩, hterm ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩]
    rw [star_trivial, hq]; positivity
  · have h0 : N = 0 := by omega
    subst h0; simp

section ChainMatrices
variable (C : MagneticChain)

/-- Diagonal Lorentz magnetic coupling matrix `diag (n ↦ e * B_n)` on `Fin C.N`. -/
noncomputable def magneticCouplingMatrix : Matrix (Fin C.N) (Fin C.N) ℝ :=
  Matrix.diagonal fun n ↦ C.e * C.B n
theorem magneticCouplingMatrix_def :
    magneticCouplingMatrix C = Matrix.diagonal fun n ↦ C.e * C.B n := rfl
@[simp, grind =] theorem magneticCouplingMatrix_apply (i j : Fin C.N) :
    magneticCouplingMatrix C i j = if i = j then C.e * C.B i else 0 := by
  simp [magneticCouplingMatrix_def, Matrix.diagonal_apply]
@[simp, grind =] theorem magneticCouplingMatrix_transpose :
    (magneticCouplingMatrix C)ᵀ = magneticCouplingMatrix C := by
  rw [magneticCouplingMatrix_def, Matrix.diagonal_transpose]
/-- Every magnetic coupling matrix `magneticCouplingMatrix C` is symmetric. -/
theorem isSymm_magneticCouplingMatrix : (magneticCouplingMatrix C).IsSymm :=
  magneticCouplingMatrix_transpose C

/-- Ornstein–Uhlenbeck drift matrix `A` for the linear Langevin dynamics of `C`. -/
noncomputable def MagneticChain.driftMatrix :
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
    (C.m⁻¹ • Matrix.fromBlocks (-bathDampingMatrix C.N C.γ) (magneticCouplingMatrix C)
      (-magneticCouplingMatrix C) (-bathDampingMatrix C.N C.γ))

theorem MagneticChain.driftMatrix_def : C.driftMatrix = Matrix.fromBlocks 0
    (match (motive := (bc : ChainBoundary) →
        Matrix (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) (Fin C.N ⊕ Fin C.N) ℝ) C.bc with
      | .fixed => 1 | .free => Matrix.fromBlocks (freeDiffMatrix C.N) 0 0 (freeDiffMatrix C.N))
    (match (motive := (bc : ChainBoundary) →
        Matrix (Fin C.N ⊕ Fin C.N) (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) ℝ) C.bc with
      | .fixed => -(C.m⁻¹) • Matrix.fromBlocks (stiffnessMatrix .fixed C.N C.k) 0 0
          (stiffnessMatrix .fixed C.N C.k)
      | .free => -(C.m⁻¹ * C.k) • Matrix.fromBlocks (freeDiffMatrix C.N)ᵀ 0 0
          (freeDiffMatrix C.N)ᵀ)
    (C.m⁻¹ • Matrix.fromBlocks (-bathDampingMatrix C.N C.γ) (magneticCouplingMatrix C)
      (-magneticCouplingMatrix C) (-bathDampingMatrix C.N C.γ)) := rfl
@[simp, grind =] theorem MagneticChain.driftMatrix_toBlocks₁₁ : C.driftMatrix.toBlocks₁₁ = 0 := rfl
@[simp, grind =] theorem MagneticChain.driftMatrix_toBlocks₁₂ :
    C.driftMatrix.toBlocks₁₂ = match (motive := (bc : ChainBoundary) →
        Matrix (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) (Fin C.N ⊕ Fin C.N) ℝ) C.bc with
      | .fixed => 1 | .free => Matrix.fromBlocks (freeDiffMatrix C.N) 0 0 (freeDiffMatrix C.N) :=
  rfl
@[simp, grind =] theorem MagneticChain.driftMatrix_toBlocks₂₁ :
    C.driftMatrix.toBlocks₂₁ = match (motive := (bc : ChainBoundary) →
        Matrix (Fin C.N ⊕ Fin C.N) (ChainPosIdx bc C.N ⊕ ChainPosIdx bc C.N) ℝ) C.bc with
      | .fixed => -(C.m⁻¹) • Matrix.fromBlocks (stiffnessMatrix .fixed C.N C.k) 0 0
          (stiffnessMatrix .fixed C.N C.k)
      | .free => -(C.m⁻¹ * C.k) • Matrix.fromBlocks (freeDiffMatrix C.N)ᵀ 0 0
          (freeDiffMatrix C.N)ᵀ := rfl
@[simp, grind =] theorem MagneticChain.driftMatrix_toBlocks₂₂ :
    C.driftMatrix.toBlocks₂₂ = C.m⁻¹ • Matrix.fromBlocks (-bathDampingMatrix C.N C.γ)
      (magneticCouplingMatrix C) (-magneticCouplingMatrix C) (-bathDampingMatrix C.N C.γ) := rfl

/-- Ornstein–Uhlenbeck white-noise coupling matrix `Σ` for bath temperatures `T_L, T_R`. -/
noncomputable def MagneticChain.noiseMatrix (T_L T_R : ℝ) :
    Matrix (ChainStateIdx C.bc C.N) ChainBathIdx ℝ :=
  Matrix.of fun r c ↦ if hN : 0 < C.N then
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    match r, c with
    | .inr (.inl i), .inl 0 => if i = ⟨0, hN⟩ then Real.sqrt (2 * C.γ * T_L) / C.m else 0
    | .inr (.inr i), .inl 1 => if i = ⟨0, hN⟩ then Real.sqrt (2 * C.γ * T_L) / C.m else 0
    | .inr (.inl i), .inr 0 => if i = iN then Real.sqrt (2 * C.γ * T_R) / C.m else 0
    | .inr (.inr i), .inr 1 => if i = iN then Real.sqrt (2 * C.γ * T_R) / C.m else 0
    | _, _ => 0
  else 0
theorem MagneticChain.noiseMatrix_def (T_L T_R : ℝ) :
    C.noiseMatrix T_L T_R = Matrix.of fun r c ↦ if hN : 0 < C.N then
      let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
      match r, c with
      | .inr (.inl i), .inl 0 => if i = ⟨0, hN⟩ then Real.sqrt (2 * C.γ * T_L) / C.m else 0
      | .inr (.inr i), .inl 1 => if i = ⟨0, hN⟩ then Real.sqrt (2 * C.γ * T_L) / C.m else 0
      | .inr (.inl i), .inr 0 => if i = iN then Real.sqrt (2 * C.γ * T_R) / C.m else 0
      | .inr (.inr i), .inr 1 => if i = iN then Real.sqrt (2 * C.γ * T_R) / C.m else 0
      | _, _ => 0
    else 0 := rfl
@[simp, grind =] theorem MagneticChain.noiseMatrix_apply (T_L T_R : ℝ)
    (r : ChainStateIdx C.bc C.N) (c : ChainBathIdx) :
    C.noiseMatrix T_L T_R r c = if hN : 0 < C.N then
      let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
      match r, c with
      | .inr (.inl i), .inl 0 => if i = ⟨0, hN⟩ then Real.sqrt (2 * C.γ * T_L) / C.m else 0
      | .inr (.inr i), .inl 1 => if i = ⟨0, hN⟩ then Real.sqrt (2 * C.γ * T_L) / C.m else 0
      | .inr (.inl i), .inr 0 => if i = iN then Real.sqrt (2 * C.γ * T_R) / C.m else 0
      | .inr (.inr i), .inr 1 => if i = iN then Real.sqrt (2 * C.γ * T_R) / C.m else 0
      | _, _ => 0
    else 0 := rfl
end ChainMatrices

private lemma ite_nested_sq_div {α : Type*} [DecidableEq α] {i j a : α} (s m : ℝ) :
    (if j = a then if i = a then (s / m) * (s / m) else 0 else 0) =
      if i = a ∧ j = a then (s * s) / m ^ 2 else 0 := by
  by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj, div_mul_div_comm, sq]

/-- Block decomposition of the diffusion matrix `Σ * Σᵀ` for `0 ≤ C.γ`, `0 ≤ T_L`, and
`0 ≤ T_R`. -/
theorem MagneticChain.noiseMatrix_mul_transpose_toBlocks (C : MagneticChain)
    {T_L T_R : ℝ} (hγ : 0 ≤ C.γ) (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ).toBlocks₁₁ = 0 ∧
      (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ).toBlocks₁₂ = 0 ∧
      (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ).toBlocks₂₁ = 0 ∧
      (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ).toBlocks₂₂ =
        Matrix.fromBlocks
          (Matrix.of fun i j ↦ if hN : 0 < C.N then
            (if i = ⟨0, hN⟩ ∧ j = ⟨0, hN⟩ then 2 * C.γ * T_L / C.m ^ 2 else 0) +
              (if i = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ ∧
                  j = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ then 2 * C.γ * T_R / C.m ^ 2 else 0)
          else 0) 0 0
          (Matrix.of fun i j ↦ if hN : 0 < C.N then
            (if i = ⟨0, hN⟩ ∧ j = ⟨0, hN⟩ then 2 * C.γ * T_L / C.m ^ 2 else 0) +
              (if i = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ ∧
                  j = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ then 2 * C.γ * T_R / C.m ^ 2 else 0)
          else 0) := by
  have hsqL : Real.sqrt (2 * C.γ * T_L) * Real.sqrt (2 * C.γ * T_L) = 2 * C.γ * T_L :=
    Real.mul_self_sqrt (by positivity)
  have hsqR : Real.sqrt (2 * C.γ * T_R) * Real.sqrt (2 * C.γ * T_R) = 2 * C.γ * T_R :=
    Real.mul_self_sqrt (by positivity)
  refine ⟨by ext; simp [Matrix.toBlocks₁₁, Matrix.mul_apply],
    by ext; simp [Matrix.toBlocks₁₂, Matrix.mul_apply],
    by ext; simp [Matrix.toBlocks₂₁, Matrix.mul_apply], ?_⟩
  ext i j; by_cases hN : 0 < C.N
  · rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, hN, ite_nested_sq_div, hsqL, hsqR]
  · rcases i with i | i <;> exact absurd i.2 (by omega)

/-! ### 4. Frequency-Domain Green's Matrices, Transmission Coefficient, and Bands -/

private lemma conjTranspose_map_ofReal_of_isSymm {n : Type*} {M : Matrix n n ℝ} (hM : Mᵀ = M) :
    (M.map Complex.ofReal)ᴴ = M.map Complex.ofReal := by
  ext i j; rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun hM i) j)

section GreensMatrices
variable (C : MagneticChain) (ω : ℝ)

/-- Frequency-domain diagonal block `Π(ω) = -mω² I + K_stiff + iω Γ₀`. -/
noncomputable def MagneticChain.greenPi : Matrix (Fin C.N) (Fin C.N) ℂ :=
  (-C.m * ω ^ 2 : ℂ) • (1 : Matrix (Fin C.N) (Fin C.N) ℂ) +
    (stiffnessMatrix C.bc C.N C.k).map Complex.ofReal +
    (Complex.I * ω) • (bathDampingMatrix C.N C.γ).map Complex.ofReal
theorem MagneticChain.greenPi_def : C.greenPi ω =
    (-C.m * ω ^ 2 : ℂ) • (1 : Matrix (Fin C.N) (Fin C.N) ℂ) +
      (stiffnessMatrix C.bc C.N C.k).map Complex.ofReal +
      (Complex.I * ω) • (bathDampingMatrix C.N C.γ).map Complex.ofReal := rfl
@[simp, grind =] theorem MagneticChain.greenPi_apply (i j : Fin C.N) :
    C.greenPi ω i j = ((-C.m * ω ^ 2 : ℂ) • (1 : Matrix (Fin C.N) (Fin C.N) ℂ) +
      (stiffnessMatrix C.bc C.N C.k).map Complex.ofReal +
      (Complex.I * ω) • (bathDampingMatrix C.N C.γ).map Complex.ofReal) i j := rfl
/-- `MagneticChain.greenPi` is complex symmetric: `(C.greenPi ω)ᵀ = C.greenPi ω`. -/
theorem MagneticChain.greenPi_transpose : (C.greenPi ω)ᵀ = C.greenPi ω := by
  rw [MagneticChain.greenPi_def, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, ← Matrix.transpose_map, ← Matrix.transpose_map,
    stiffnessMatrix_transpose, bathDampingMatrix_transpose]

/-- Frequency-domain transverse magnetic coupling block `K(ω) = -iω diag(e B_n)`. -/
noncomputable def MagneticChain.greenK : Matrix (Fin C.N) (Fin C.N) ℂ :=
  (-Complex.I * ω) • (magneticCouplingMatrix C).map Complex.ofReal
theorem MagneticChain.greenK_def :
    C.greenK ω = (-Complex.I * ω) • (magneticCouplingMatrix C).map Complex.ofReal := rfl
@[simp, grind =] theorem MagneticChain.greenK_apply (i j : Fin C.N) :
    C.greenK ω i j = ((-Complex.I * ω) • (magneticCouplingMatrix C).map Complex.ofReal) i j := rfl
/-- `MagneticChain.greenK` is symmetric: `(C.greenK ω)ᵀ = C.greenK ω`. -/
theorem MagneticChain.greenK_transpose : (C.greenK ω)ᵀ = C.greenK ω := by
  rw [MagneticChain.greenK_def, Matrix.transpose_smul, ← Matrix.transpose_map,
    magneticCouplingMatrix_transpose]
/-- `MagneticChain.greenK` is skew-Hermitian: `(C.greenK ω)ᴴ = -C.greenK ω`. -/
theorem MagneticChain.greenK_conjTranspose : (C.greenK ω)ᴴ = -C.greenK ω := by
  ext i j; simp only [Matrix.conjTranspose_apply, greenK_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.map_apply, magneticCouplingMatrix_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [hij, Ne.symm hij]

/-- Bath anti-Hermitian part `Γ(ω) = Π(ω)ᴴ - Π(ω)`. -/
noncomputable def MagneticChain.greenGamma : Matrix (Fin C.N) (Fin C.N) ℂ :=
  (C.greenPi ω)ᴴ - C.greenPi ω
theorem MagneticChain.greenGamma_def : C.greenGamma ω = (C.greenPi ω)ᴴ - C.greenPi ω := rfl
@[simp, grind =] theorem MagneticChain.greenGamma_apply (i j : Fin C.N) :
    C.greenGamma ω i j = ((C.greenPi ω)ᴴ - C.greenPi ω) i j := rfl
/-- Explicit bath-damping formula `Γ(ω) = -2 i ω Γ₀`. -/
theorem MagneticChain.greenGamma_eq :
    C.greenGamma ω = (-2 * Complex.I * ω) • (bathDampingMatrix C.N C.γ).map Complex.ofReal := by
  have h1 : ((-(C.m : ℂ) * (ω : ℂ) ^ 2) • (1 : Matrix (Fin C.N) (Fin C.N) ℂ))ᴴ =
      (-(C.m : ℂ) * (ω : ℂ) ^ 2) • 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; congr 1; simp
  rw [greenGamma_def, greenPi_def, Matrix.conjTranspose_add, Matrix.conjTranspose_add, h1,
    conjTranspose_map_ofReal_of_isSymm (stiffnessMatrix_transpose C.bc C.N C.k),
    Matrix.conjTranspose_smul,
    conjTranspose_map_ofReal_of_isSymm (bathDampingMatrix_transpose C.N C.γ)]
  have hstar : star (Complex.I * (ω : ℂ)) = -Complex.I * (ω : ℂ) := by simp [mul_comm]
  rw [hstar]; ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Full `2N × 2N` frequency-domain dynamical matrix `\tilde{\mathcal{G}}^{-1}(ω)`. -/
noncomputable def MagneticChain.tildeGInv : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℂ :=
  Matrix.fromBlocks (C.greenPi ω) (C.greenK ω) (-C.greenK ω) (C.greenPi ω)
theorem MagneticChain.tildeGInv_def :
    C.tildeGInv ω = Matrix.fromBlocks (C.greenPi ω) (C.greenK ω) (-C.greenK ω) (C.greenPi ω) := rfl
@[simp, grind =] theorem MagneticChain.tildeGInv_toBlocks₁₁ :
    (C.tildeGInv ω).toBlocks₁₁ = C.greenPi ω := rfl
@[simp, grind =] theorem MagneticChain.tildeGInv_toBlocks₁₂ :
    (C.tildeGInv ω).toBlocks₁₂ = C.greenK ω := rfl
@[simp, grind =] theorem MagneticChain.tildeGInv_toBlocks₂₁ :
    (C.tildeGInv ω).toBlocks₂₁ = -C.greenK ω := rfl
@[simp, grind =] theorem MagneticChain.tildeGInv_toBlocks₂₂ :
    (C.tildeGInv ω).toBlocks₂₂ = C.greenPi ω := rfl

/-- Full `2N × 2N` nonequilibrium Green's matrix `\tilde{\mathcal{G}}(ω)`. -/
noncomputable def MagneticChain.tildeG : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℂ :=
  (C.tildeGInv ω)⁻¹
theorem MagneticChain.tildeG_def : C.tildeG ω = (C.tildeGInv ω)⁻¹ := rfl
@[simp, grind =] theorem MagneticChain.tildeG_apply (i j : Fin C.N ⊕ Fin C.N) :
    C.tildeG ω i j = (C.tildeGInv ω)⁻¹ i j := rfl

/-- Retarded diagonal-polarization Green's function `G_1^+(ω)`. -/
noncomputable def MagneticChain.greenOnePlus : Matrix (Fin C.N) (Fin C.N) ℂ :=
  (C.tildeG ω).toBlocks₁₁
theorem MagneticChain.greenOnePlus_def : C.greenOnePlus ω = (C.tildeG ω).toBlocks₁₁ := rfl
@[simp, grind =] theorem MagneticChain.greenOnePlus_apply (i j : Fin C.N) :
    C.greenOnePlus ω i j = C.tildeG ω (Sum.inl i) (Sum.inl j) := rfl

/-- Retarded cross-polarization Green's function `G_2^+(ω)`. -/
noncomputable def MagneticChain.greenTwoPlus : Matrix (Fin C.N) (Fin C.N) ℂ :=
  (C.tildeG ω).toBlocks₁₂
theorem MagneticChain.greenTwoPlus_def : C.greenTwoPlus ω = (C.tildeG ω).toBlocks₁₂ := rfl
@[simp, grind =] theorem MagneticChain.greenTwoPlus_apply (i j : Fin C.N) :
    C.greenTwoPlus ω i j = C.tildeG ω (Sum.inl i) (Sum.inr j) := rfl

/-- Advanced diagonal-polarization Green's function `G_1^-(ω) = (G_1^+(ω))ᴴ`. -/
noncomputable def MagneticChain.greenOneMinus : Matrix (Fin C.N) (Fin C.N) ℂ :=
  (C.greenOnePlus ω)ᴴ
theorem MagneticChain.greenOneMinus_def : C.greenOneMinus ω = (C.greenOnePlus ω)ᴴ := rfl
@[simp, grind =] theorem MagneticChain.greenOneMinus_apply (i j : Fin C.N) :
    C.greenOneMinus ω i j = star (C.greenOnePlus ω j i) := rfl

/-- Advanced cross-polarization Green's function `G_2^-(ω) = (G_2^+(ω))ᴴ`. -/
noncomputable def MagneticChain.greenTwoMinus : Matrix (Fin C.N) (Fin C.N) ℂ :=
  (C.greenTwoPlus ω)ᴴ
theorem MagneticChain.greenTwoMinus_def : C.greenTwoMinus ω = (C.greenTwoPlus ω)ᴴ := rfl
@[simp, grind =] theorem MagneticChain.greenTwoMinus_apply (i j : Fin C.N) :
    C.greenTwoMinus ω i j = star (C.greenTwoPlus ω j i) := rfl

/-- Finite-chain phonon transmission coefficient `\mathcal{T}_N(ω)` (guarded at `C.N = 0`). -/
noncomputable def MagneticChain.transmissionCoeff : ℝ := if hN : 0 < C.N then
    (2 * C.γ ^ 2 / Real.pi) * ω ^ 2 *
      (‖C.greenOnePlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2 +
        ‖C.greenTwoPlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2) else 0
theorem MagneticChain.transmissionCoeff_def : C.transmissionCoeff ω = if hN : 0 < C.N then
    (2 * C.γ ^ 2 / Real.pi) * ω ^ 2 *
      (‖C.greenOnePlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2 +
        ‖C.greenTwoPlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2) else 0 := rfl
/-- The transmission coefficient `MagneticChain.transmissionCoeff` is nonnegative. -/
theorem MagneticChain.transmissionCoeff_nonneg : 0 ≤ C.transmissionCoeff ω := by
  rw [transmissionCoeff_def]; split_ifs <;> positivity
end GreensMatrices

/-- Evaluation of `MagneticChain.transmissionCoeff` when `0 < C.N`. -/
theorem MagneticChain.transmissionCoeff_of_pos (C : MagneticChain) (hN : 0 < C.N) (ω : ℝ) :
    C.transmissionCoeff ω = (2 * C.γ ^ 2 / Real.pi) * ω ^ 2 *
      (‖C.greenOnePlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2 +
        ‖C.greenTwoPlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2) := by
  simp [transmissionCoeff_def, hN]

section BandFreq
variable (m k e B : ℝ)

/-- Infinite-chain dispersion branch `ω^s(q)` (`s = true` for `ω^+`, `s = false` for `ω^-`). -/
noncomputable def bandFreq (s : Bool) (q : ℝ) : ℝ :=
  let sgn : ℝ := if s then 1 else -1
  (sgn * e * B + Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) / (2 * m)
theorem bandFreq_def (s : Bool) (q : ℝ) : bandFreq m k e B s q = let sgn : ℝ := if s then 1 else -1
    (sgn * e * B + Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) / (2 * m) := rfl
@[simp, grind =] theorem bandFreq_true (q : ℝ) : bandFreq m k e B true q =
    (e * B + Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) / (2 * m) := by
  simp [bandFreq_def]
@[simp, grind =] theorem bandFreq_false (q : ℝ) : bandFreq m k e B false q =
    (-e * B + Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) / (2 * m) := by
  simp [bandFreq_def]
end BandFreq

end Papers.arxiv_2106_12069
