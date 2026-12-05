/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2110_13024.Defs
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.Exhaustion
public import TauCeti.RepresentationTheory.SU2.StandardBasis
import PaperLib.Geometry.Manifold.MappingDegree
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spin-`S` `su(2)` representations, `SU(2)` bridges, and unitary spin rotations

This module formalizes the spin-`S` (`2S = N`) `su(2)` representation theory, the bridges to
`TauCeti.pauli` and `TauCeti.SU2.symPowerModel`, and the Euler-angle spin rotation `U(θ, φ)`
from Sections 2.3 and 3.1 of Pierre Delplace, *Berry-Chern monopoles and spectral flows*
(`arXiv:2110.13024v1`, CC BY 4.0) under standard Lean axioms.

## Main results

* Spin-`S` `su(2)` algebra (`spinZ_isHermitian`, `spinPlus_conjTranspose`,
  `spinX_mul_spinY_sub`, `spinDot_mul_sub`, `spin_casimir`, `spinZ_mulVec_single`,
  `spinPlus_mulVec_single`, `spinMinus_mulVec_single`).
* Bridges to `TauCeti.pauli`, `TauCeti.pauliRotation`, and `TauCeti.SU2.symPowerModel`
  (`two_smul_spinDot_one`, `pauliRotation_spinRotU_one`, `symPowerModel_expPauliSU2`,
  `symPowerModel_spinRotU_one`).
* Unitary spin rotation `spinRotU N θ φ` conjugating `spinZ N` to `spinDot N (unitSphereVec θ φ)`
  (`spinRotU_conj_spinZ`), rotated eigenbasis `spinRotatedState` (`spinDot_mulVec_eigenbasis`),
  and explicit spin-`1/2` evaluations (`coe_spinRotU_one`, `spinRotatedState_one_zero`,
  `spinRotatedState_one_one`).

## Source correspondence

* Section 2.3.2–2.3.3 (`eq:2x2simple`, `eq:state2x2_2`, `eq:gauge_N`) and Section 3.1.1–3.1.2
  (`eq:h.S`, `eq:spin_ladder`, `eq:rel_jpm`, `eq:jz_Berry`, `eq:rotation_ham`,
  `eq:rotation_spin`) of `Berry-Chern_monopoles.tex` (`arXiv:2110.13024v1`).
-/

public section

noncomputable section

open Complex Matrix Filter Topology
open scoped ComplexConjugate Matrix.Norms.Operator Real

namespace Papers.arxiv_2110_13024

/-! ### Spin-`S` `su(2)` Lie algebra, Hermiticity, and ladder basis action -/

private theorem spinLadderWeight_sq_mul {N : ℕ} (i : Fin (N + 1)) :
    (spinLadderWeight N (i : ℕ) : ℂ) ^ 2 = ((i : ℕ) + 1 : ℂ) * ((N : ℂ) - (i : ℕ)) := by
  rw [spinLadderWeight_def]
  have hi : ((i : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
  have hnn : 0 ≤ (((i : ℕ) : ℝ) + 1) * ((N : ℝ) - ((i : ℕ) : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  exact_mod_cast Real.sq_sqrt hnn

/-- `S_+ᴴ = S_-`. -/
@[simp]
theorem spinPlus_conjTranspose (N : ℕ) : (spinPlus N)ᴴ = spinMinus N := by
  ext i j; simp only [conjTranspose_apply, spinPlus_apply, spinMinus_apply]; split_ifs <;> simp

/-- `S_-ᴴ = S_+`. -/
@[simp]
theorem spinMinus_conjTranspose (N : ℕ) : (spinMinus N)ᴴ = spinPlus N := by
  rw [← spinPlus_conjTranspose, conjTranspose_conjTranspose]

/-- `S_z` is Hermitian. -/
theorem spinZ_isHermitian (N : ℕ) : (spinZ N).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j; simp only [conjTranspose_apply, spinZ_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

/-- `S_x` is Hermitian. -/
theorem spinX_isHermitian (N : ℕ) : (spinX N).IsHermitian := by
  rw [Matrix.IsHermitian, spinX_def, conjTranspose_smul, conjTranspose_add,
    spinPlus_conjTranspose, spinMinus_conjTranspose]; simp [add_comm]

/-- `S_y` is Hermitian. -/
theorem spinY_isHermitian (N : ℕ) : (spinY N).IsHermitian := by
  rw [Matrix.IsHermitian, spinY_def, conjTranspose_smul, conjTranspose_sub,
    spinPlus_conjTranspose, spinMinus_conjTranspose]
  rw [show star ((2 * Complex.I)⁻¹) = -((2 * Complex.I)⁻¹) by simp, neg_smul, ← smul_neg, neg_sub]

/-- `h · Ŝ` is Hermitian for every real vector `h : Fin 3 → ℝ`. -/
theorem spinDot_isHermitian (N : ℕ) (h : Fin 3 → ℝ) : (spinDot N h).IsHermitian := by
  have hs (c : ℝ) {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hM : M.IsHermitian) :
      ((c : ℂ) • M).IsHermitian := by rw [Matrix.IsHermitian, conjTranspose_smul, hM.eq]; simp
  rw [spinDot_def]
  exact ((hs _ (spinX_isHermitian N)).add (hs _ (spinY_isHermitian N))).add
    (hs _ (spinZ_isHermitian N))

/-- `S_z |m_S⟩ = m_S |m_S⟩`. -/
theorem spinZ_mulVec_single (N : ℕ) (j : Fin (N + 1)) :
    spinZ N *ᵥ Pi.single j 1 = (spinProj N j : ℂ) • Pi.single j 1 := by
  ext i; rw [spinZ_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij, Pi.single_eq_of_ne]

/-- Action of the raising operator `S_+` on the spin basis `|m_S⟩`. -/
theorem spinPlus_mulVec_single (N : ℕ) (j : Fin (N + 1)) :
    spinPlus N *ᵥ Pi.single j 1 =
      if hj : 0 < (j : ℕ) then
        (spinLadderWeight N ((j : ℕ) - 1) : ℂ) • Pi.single ⟨(j : ℕ) - 1, by omega⟩ 1
      else 0 := by
  ext i; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, spinPlus_apply]
  by_cases hj : 0 < (j : ℕ)
  · simp only [hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hij : i = ⟨(j : ℕ) - 1, by omega⟩
    · subst hij; simp [Nat.sub_add_cancel hj]
    · simp [hij, show ¬((i : ℕ) + 1 = (j : ℕ)) from fun h ↦ hij (Fin.ext (by dsimp; omega))]
  · simp [hj, show ¬((i : ℕ) + 1 = (j : ℕ)) by omega]

/-- Action of the lowering operator `S_-` on the spin basis `|m_S⟩`. -/
theorem spinMinus_mulVec_single (N : ℕ) (j : Fin (N + 1)) :
    spinMinus N *ᵥ Pi.single j 1 =
      if hj : (j : ℕ) + 1 < N + 1 then
        (spinLadderWeight N (j : ℕ) : ℂ) • Pi.single ⟨(j : ℕ) + 1, hj⟩ 1
      else 0 := by
  ext i; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, spinMinus_apply]
  by_cases hj : (j : ℕ) + 1 < N + 1
  · simp only [hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hij : i = ⟨(j : ℕ) + 1, hj⟩
    · subst hij; simp
    · simp [hij, show ¬((j : ℕ) + 1 = (i : ℕ)) from fun h ↦ hij (Fin.ext h.symm)]
  · simp [hj, show ¬((j : ℕ) + 1 = (i : ℕ)) from fun h ↦ hj (h ▸ i.isLt)]

private theorem spinPlus_mul_spinMinus_apply (N : ℕ) (i k : Fin (N + 1)) :
    (spinPlus N * spinMinus N) i k =
      if i = k then (((i : ℕ) + 1 : ℂ) * ((N : ℂ) - (i : ℕ))) else 0 := by
  rw [Matrix.mul_apply]; simp only [spinPlus_apply, spinMinus_apply]
  by_cases hi : (i : ℕ) + 1 < N + 1
  · let j₀ : Fin (N + 1) := ⟨(i : ℕ) + 1, hi⟩
    have hj₀ : (j₀ : ℕ) = (i : ℕ) + 1 := rfl
    rw [Finset.sum_eq_single j₀]
    · by_cases hik : i = k
      · subst hik; simp only [hj₀.symm, ↓reduceIte, ← sq, spinLadderWeight_sq_mul i]
      · simp [hj₀.symm, hik, show ¬((k : ℕ) + 1 = (j₀ : ℕ)) from fun h ↦ hik (Fin.ext (by omega))]
    · exact fun b _ hb ↦ by simp [show ¬((i : ℕ) + 1 = (b : ℕ)) from fun h ↦
        hb (Fin.ext (by dsimp [j₀]; omega))]
    · exact fun hm ↦ absurd (Finset.mem_univ j₀) hm
  · have hzero : ∀ b : Fin (N + 1), ¬((i : ℕ) + 1 = (b : ℕ)) := fun b h ↦ hi (h ▸ b.isLt)
    simp only [hzero, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    split_ifs with hik <;> [simp [show (i : ℕ) = N by omega]; rfl]

private theorem spinMinus_mul_spinPlus_apply (N : ℕ) (i k : Fin (N + 1)) :
    (spinMinus N * spinPlus N) i k =
      if i = k then ((i : ℂ) * ((N : ℂ) - (i : ℕ) + 1)) else 0 := by
  rw [Matrix.mul_apply]; simp only [spinMinus_apply, spinPlus_apply]
  by_cases hi : 0 < (i : ℕ)
  · let j₀ : Fin (N + 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hj₀ : (j₀ : ℕ) + 1 = (i : ℕ) := Nat.sub_add_cancel hi
    rw [Finset.sum_eq_single j₀]
    · by_cases hik : i = k
      · subst hik; simp only [hj₀, ↓reduceIte, ← sq, spinLadderWeight_sq_mul j₀]
        have hjc : ((j₀ : ℕ) : ℂ) = (i : ℂ) - 1 := by
          have h := congrArg (Nat.cast (R := ℂ)) hj₀; push_cast at h; linear_combination h
        rw [hjc]; ring
      · simp [hj₀, hik, show (i : ℕ) ≠ (k : ℕ) from fun h ↦ hik (Fin.ext h)]
    · exact fun b _ hb ↦ by simp [show ¬((b : ℕ) + 1 = (i : ℕ)) from fun h ↦
        hb (Fin.ext (by dsimp [j₀]; omega))]
    · exact fun hm ↦ absurd (Finset.mem_univ j₀) hm
  · simp [show (i : ℕ) = 0 by omega]

/-- `[S_z, S_+] = S_+`. -/
theorem spinZ_mul_spinPlus_sub (N : ℕ) :
    spinZ N * spinPlus N - spinPlus N * spinZ N = spinPlus N := by
  ext i k; rw [Matrix.sub_apply, spinZ_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [spinPlus_apply]; split_ifs with h
  · simp only [spinProj_def]; push_cast
    rw [show (k : ℂ) = (i : ℂ) + 1 from by exact_mod_cast h.symm]; ring
  · ring

/-- `[S_z, S_-] = -S_-`. -/
theorem spinZ_mul_spinMinus_sub (N : ℕ) :
    spinZ N * spinMinus N - spinMinus N * spinZ N = -spinMinus N := by
  ext i k
  rw [Matrix.sub_apply, Matrix.neg_apply, spinZ_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [spinMinus_apply]; split_ifs with h
  · simp only [spinProj_def]; push_cast
    rw [show (i : ℂ) = (k : ℂ) + 1 from by exact_mod_cast h.symm]; ring
  · ring

/-- `[S_+, S_-] = 2 S_z`. -/
theorem spinPlus_mul_spinMinus_sub (N : ℕ) :
    spinPlus N * spinMinus N - spinMinus N * spinPlus N = (2 : ℂ) • spinZ N := by
  ext i k
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, spinPlus_mul_spinMinus_apply,
    spinMinus_mul_spinPlus_apply, spinZ_apply]
  split_ifs with h <;> [simp [spinProj_def]; skip] <;> ring

private theorem inv_two_mul_I : (2 * Complex.I)⁻¹ = -(Complex.I / 2) := by
  field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- `[S_x, S_y] = i S_z`. -/
theorem spinX_mul_spinY_sub (N : ℕ) :
    spinX N * spinY N - spinY N * spinX N = Complex.I • spinZ N := by
  have hc : spinX N * spinY N - spinY N * spinX N =
      ((2 : ℂ)⁻¹ * (2 * Complex.I)⁻¹ * (-2 : ℂ)) •
        (spinPlus N * spinMinus N - spinMinus N * spinPlus N) := by
    rw [spinX_def, spinY_def]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub,
      smul_add, smul_sub, smul_smul]; module
  rw [hc, spinPlus_mul_spinMinus_sub, smul_smul]; congr 1; rw [inv_two_mul_I]; ring

/-- `[S_y, S_z] = i S_x`. -/
theorem spinY_mul_spinZ_sub (N : ℕ) :
    spinY N * spinZ N - spinZ N * spinY N = Complex.I • spinX N := by
  have hc : spinY N * spinZ N - spinZ N * spinY N =
      ((2 * Complex.I)⁻¹) • (-(spinZ N * spinPlus N - spinPlus N * spinZ N) +
        (spinZ N * spinMinus N - spinMinus N * spinZ N)) := by
    rw [spinY_def]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_add, smul_sub, smul_neg]
    module
  rw [hc, spinZ_mul_spinPlus_sub, spinZ_mul_spinMinus_sub, spinX_def, smul_smul,
    show -spinPlus N + -spinMinus N = -(spinPlus N + spinMinus N) from by abel,
    smul_neg, ← neg_smul]
  congr 1; rw [inv_two_mul_I]; ring

/-- `[S_z, S_x] = i S_y`. -/
theorem spinZ_mul_spinX_sub (N : ℕ) :
    spinZ N * spinX N - spinX N * spinZ N = Complex.I • spinY N := by
  have hc : spinZ N * spinX N - spinX N * spinZ N =
      (2 : ℂ)⁻¹ • ((spinZ N * spinPlus N - spinPlus N * spinZ N) +
        (spinZ N * spinMinus N - spinMinus N * spinZ N)) := by
    rw [spinX_def]; simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add, smul_sub]
    module
  rw [hc, spinZ_mul_spinPlus_sub, spinZ_mul_spinMinus_sub, spinY_def, smul_smul]
  congr 1; rw [inv_two_mul_I, mul_neg, mul_div_assoc', ← sq, Complex.I_sq]; ring

/-- General `su(2)` commutator `[a · Ŝ, b · Ŝ] = i (a × b) · Ŝ`. -/
theorem spinDot_mul_sub (N : ℕ) (a b : Fin 3 → ℝ) :
    spinDot N a * spinDot N b - spinDot N b * spinDot N a = Complex.I • spinDot N (a ⨯₃ b) := by
  have h1 : spinDot N a * spinDot N b - spinDot N b * spinDot N a =
      ((a 0 : ℂ) * (b 1 : ℂ) - (a 1 : ℂ) * (b 0 : ℂ)) •
        (spinX N * spinY N - spinY N * spinX N) +
      ((a 1 : ℂ) * (b 2 : ℂ) - (a 2 : ℂ) * (b 1 : ℂ)) •
        (spinY N * spinZ N - spinZ N * spinY N) +
      ((a 2 : ℂ) * (b 0 : ℂ) - (a 0 : ℂ) * (b 2 : ℂ)) •
        (spinZ N * spinX N - spinX N * spinZ N) := by
    rw [spinDot_def, spinDot_def]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    module
  rw [h1, spinX_mul_spinY_sub, spinY_mul_spinZ_sub, spinZ_mul_spinX_sub, spinDot_def]
  simp only [cross_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_sub, Complex.ofReal_mul, smul_add, smul_smul]; module

/-- Casimir identity `S_x² + S_y² + S_z² = S(S + 1) I`. -/
theorem spin_casimir (N : ℕ) :
    spinX N * spinX N + spinY N * spinY N + spinZ N * spinZ N =
      ((spinVal N * (spinVal N + 1) : ℝ) : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
  have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I)⁻¹ = -(4 : ℂ)⁻¹ := by
    rw [inv_two_mul_I]; linear_combination Complex.I_sq / 4
  have hxy : spinX N * spinX N + spinY N * spinY N =
      (2 : ℂ)⁻¹ • (spinPlus N * spinMinus N + spinMinus N * spinPlus N) := by
    rw [spinX_def, spinY_def]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hI, add_mul, mul_add, sub_mul, mul_sub,
      smul_add, smul_sub, show ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) = (4 : ℂ)⁻¹ by norm_num]; module
  rw [hxy]; ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, spinPlus_mul_spinMinus_apply,
    spinMinus_mul_spinPlus_apply, spinZ_def, Matrix.mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  by_cases hik : i = k
  · subst hik; simp [spinProj_def, spinVal_def]; ring
  · simp [hik]

/-! ### Bridges to `TauCeti.pauli`, `TauCeti.SU2.symPowerModel`, and unitary spin rotations -/

/-- `2 S_x = σ_x` for spin `S = 1 / 2` (`N = 1`). -/
theorem two_smul_spinX_one : (2 : ℂ) • spinX 1 = TauCeti.pauli ![1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, spinX_apply, spinPlus_apply, spinMinus_apply, spinLadderWeight_def]

/-- `2 S_y = σ_y` for spin `S = 1 / 2` (`N = 1`). -/
theorem two_smul_spinY_one : (2 : ℂ) • spinY 1 = TauCeti.pauli ![0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, spinY_apply, spinPlus_apply, spinMinus_apply,
      spinLadderWeight_def] <;> ring

/-- `2 S_z = σ_z` for spin `S = 1 / 2` (`N = 1`). -/
theorem two_smul_spinZ_one : (2 : ℂ) • spinZ 1 = TauCeti.pauli ![0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, spinZ_apply, spinProj_def]; norm_num

/-- `2 (h · Ŝ) = h · σ` for spin `S = 1 / 2` (`N = 1`). -/
theorem two_smul_spinDot_one (h : Fin 3 → ℝ) : (2 : ℂ) • spinDot 1 h = TauCeti.pauli h := by
  have hh : h = h 0 • ![1, 0, 0] + h 1 • ![0, 1, 0] + h 2 • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  conv_rhs => rw [hh]
  rw [map_add, map_add, map_smul, map_smul, map_smul,
    ← two_smul_spinX_one, ← two_smul_spinY_one, ← two_smul_spinZ_one, spinDot_def]
  simp only [smul_add, ← Complex.coe_smul, smul_smul, mul_comm (2 : ℂ)]

private theorem star_exp_I_smul {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) =
      NormedSpace.exp ((Complex.I * (-t : ℂ)) • H) := by
  change (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))ᴴ = _
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; congr 1; simp

private theorem exp_I_smul_mem_unitaryGroup {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_exp_I_smul hH t,
    show (Complex.I * (-t : ℂ)) • H = -((Complex.I * (t : ℂ)) • H) by simp [neg_smul],
    Matrix.exp_mul_exp_neg]

/-- The spin-`S` rotation unitary `U(θ, φ) = exp(-i φ S_z) exp(-i θ S_y) exp(i φ S_z)`. -/
def spinRotU (N : ℕ) (θ φ : ℝ) : Matrix.unitaryGroup (Fin (N + 1)) ℂ :=
  ⟨NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) *
      NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N) *
      NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N),
    Submonoid.mul_mem _ (Submonoid.mul_mem _
      (by simpa using exp_I_smul_mem_unitaryGroup (spinZ_isHermitian N) (-φ))
      (by simpa using exp_I_smul_mem_unitaryGroup (spinY_isHermitian N) (-θ)))
      (exp_I_smul_mem_unitaryGroup (spinZ_isHermitian N) φ)⟩

@[simp]
theorem coe_spinRotU (N : ℕ) (θ φ : ℝ) :
    (spinRotU N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) =
      NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) *
        NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N) *
        NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N) := (rfl)

/-- The Euler-angle unitary `V(θ, φ) = exp(-i φ S_z) exp(-i θ S_y) ∈ U(N + 1)`. -/
def spinRotUEuler (N : ℕ) (θ φ : ℝ) : Matrix.unitaryGroup (Fin (N + 1)) ℂ :=
  ⟨NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) *
      NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N),
    Submonoid.mul_mem _
      (by simpa using exp_I_smul_mem_unitaryGroup (spinZ_isHermitian N) (-φ))
      (by simpa using exp_I_smul_mem_unitaryGroup (spinY_isHermitian N) (-θ))⟩

@[simp]
theorem coe_spinRotUEuler (N : ℕ) (θ φ : ℝ) :
    (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) =
      NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) *
        NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N) := (rfl)

private theorem norm_matrix_apply_le {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖D i j‖ ≤ ‖D‖ := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast (Finset.single_le_sum (f := fun k : Fin n ↦ ‖D i k‖₊) (fun _ _ ↦ bot_le)
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun r ↦ ∑ k : Fin n, ‖D r k‖₊)
    (Finset.mem_univ i))

private def matrixEntryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ D i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun D ↦ by dsimp; rw [one_mul]; exact norm_matrix_apply_le D i j

private theorem hasDerivAt_exp_smul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (i j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t :=
  ((matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)).congr_deriv
    rfl

private theorem hasDerivAt_exp_neg_smul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (i j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-(s • A)) i j)
      (((-A) * NormedSpace.exp (-(t • A))) i j) t := by
  refine ((hasDerivAt_exp_smul_apply (-A) t i j).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [smul_neg])).congr_deriv ?_
  rw [((Commute.refl (-A)).smul_left t).exp_left.eq, smul_neg]

private theorem hasDerivAt_matrix_mul_apply {n : ℕ} (P Q P' Q' : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (i j : Fin n)
    (hP : ∀ k, HasDerivAt (fun s ↦ P s i k) (P' t i k) t)
    (hQ : ∀ k, HasDerivAt (fun s ↦ Q s k j) (Q' t k j) t) :
    HasDerivAt (fun s ↦ (P s * Q s) i j) ((P' t * Q t + P t * Q' t) i j) t := by
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun k _ ↦ (hP k).mul (hQ k)

private theorem exp_conj_eq_of_deriv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (M M' : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ t i j, HasDerivAt (fun s ↦ M s i j) (M' t i j) t)
    (hcomm : ∀ t, A * M t - M t * A + M' t = 0) (t : ℝ) :
    NormedSpace.exp (-(t • A)) * M 0 * NormedSpace.exp (t • A) = M t := by
  let P : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ NormedSpace.exp (s • A)
  let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ NormedSpace.exp (-(s • A))
  have hF (i j : Fin n) (s : ℝ) : HasDerivAt (fun u ↦ (P u * M u * Q u) i j) 0 s := by
    have hPM (a b : Fin n) := hasDerivAt_matrix_mul_apply P M (fun u ↦ P u * A) M' s a b
      (hasDerivAt_exp_smul_apply A s a) (fun k ↦ hM s k b)
    refine (hasDerivAt_matrix_mul_apply (fun u ↦ P u * M u) Q
      (fun u ↦ P u * A * M u + P u * M' u) (fun u ↦ (-A) * Q u) s i j
      (fun k ↦ by simpa [mul_assoc] using hPM i k)
      (fun k ↦ hasDerivAt_exp_neg_smul_apply A s k j)).congr_deriv ?_
    have hsp : (P s * A * M s + P s * M' s) * Q s + P s * M s * (-A * Q s) =
        P s * (A * M s - M s * A + M' s) * Q s := by noncomm_ring
    rw [hsp, hcomm s, mul_zero, zero_mul]; rfl
  have hc : P t * M t * Q t = M 0 := by
    rw [show M 0 = P 0 * M 0 * Q 0 by simp [P, Q]]; ext i j
    exact is_const_of_deriv_eq_zero (fun s ↦ (hF i j s).differentiableAt)
      (fun s ↦ (hF i j s).deriv) t 0
  calc Q t * M 0 * P t = (Q t * P t) * M t * (Q t * P t) := by rw [← hc]; simp only [mul_assoc]
    _ = M t := by simp only [P, Q, Matrix.exp_neg_mul_exp, one_mul, mul_one]

private theorem exp_I_conj_eq_const_of_commute {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hAB : A * B - B * A = 0) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (-t : ℂ)) • A) * B *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • A) = B := by
  simpa [smul_smul, ← Complex.coe_smul, neg_mul, mul_comm (t : ℂ)] using
    exp_conj_eq_of_deriv (Complex.I • A) (fun _ ↦ B) (fun _ ↦ 0) (fun s _ _ ↦ hasDerivAt_const s _)
      (fun _ ↦ by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hAB, smul_zero, add_zero]) t

private theorem exp_I_conj_eq_cos_sin {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hAB : A * B - B * A = Complex.I • C) (hAC : A * C - C * A = -Complex.I • B) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (-t : ℂ)) • A) * B *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • A) =
      (Real.cos t : ℂ) • B + (Real.sin t : ℂ) • C := by
  let M : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ (Real.cos s : ℂ) • B + (Real.sin s : ℂ) • C
  let M' : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ (-Real.sin s : ℂ) • B + (Real.cos s : ℂ) • C
  have hM (s : ℝ) (i j : Fin n) : HasDerivAt (fun u ↦ M u i j) (M' s i j) s := by
    have hc : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) (-Real.sin s : ℂ) s := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_cos s)
    have hs : HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ)) (Real.cos s : ℂ) s := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)
    exact ((hc.mul_const (B i j)).add (hs.mul_const (C i j))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hcomm (s : ℝ) : (Complex.I • A) * M s - M s * (Complex.I • A) + M' s = 0 := by
    have h1 : (Complex.I • A) * M s - M s * (Complex.I • A) =
        (Complex.I * (Real.cos s : ℂ)) • (A * B - B * A) +
        (Complex.I * (Real.sin s : ℂ)) • (A * C - C * A) := by
      simp only [M, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; module
    rw [h1, hAB, hAC]; ext i j
    simp only [M', Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; simp
  simpa [M, smul_smul, ← Complex.coe_smul, neg_mul, mul_comm (t : ℂ)] using
    exp_conj_eq_of_deriv (Complex.I • A) M M' hM hcomm t

/-- Rotation of `S_z` around the `y`-axis:
`exp(-i θ S_y) S_z exp(i θ S_y) = cos θ S_z + sin θ S_x`. -/
theorem exp_neg_I_smul_spinY_conj_spinZ (N : ℕ) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N) * spinZ N *
        NormedSpace.exp ((Complex.I * (θ : ℂ)) • spinY N) =
      (Real.cos θ : ℂ) • spinZ N + (Real.sin θ : ℂ) • spinX N :=
  exp_I_conj_eq_cos_sin (spinY_mul_spinZ_sub N)
    (by rw [← neg_sub (spinX N * spinY N), spinX_mul_spinY_sub, neg_smul]) θ

private theorem exp_neg_I_smul_spinY_conj_spinX (N : ℕ) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N) * spinX N *
        NormedSpace.exp ((Complex.I * (θ : ℂ)) • spinY N) =
      (Real.cos θ : ℂ) • spinX N - (Real.sin θ : ℂ) • spinZ N := by
  rw [exp_I_conj_eq_cos_sin
    (by rw [← neg_sub (spinX N * spinY N), spinX_mul_spinY_sub, ← smul_neg])
    (by rw [mul_neg, neg_mul, show -(spinY N * spinZ N) - -(spinZ N * spinY N) =
      -(spinY N * spinZ N - spinZ N * spinY N) from by abel, spinY_mul_spinZ_sub, neg_smul]) θ]
  simp [sub_eq_add_neg, smul_neg]

private theorem exp_neg_I_smul_spinZ_conj_spinX (N : ℕ) (φ : ℝ) :
    NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) * spinX N *
        NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N) =
      (Real.cos φ : ℂ) • spinX N + (Real.sin φ : ℂ) • spinY N :=
  exp_I_conj_eq_cos_sin (spinZ_mul_spinX_sub N)
    (by rw [← neg_sub (spinY N * spinZ N), spinY_mul_spinZ_sub, neg_smul]) φ

private theorem exp_neg_I_smul_spinZ_conj_spinY (N : ℕ) (φ : ℝ) :
    NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) * spinY N *
        NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N) =
      (Real.cos φ : ℂ) • spinY N - (Real.sin φ : ℂ) • spinX N := by
  rw [exp_I_conj_eq_cos_sin
    (by rw [← neg_sub (spinY N * spinZ N), spinY_mul_spinZ_sub, ← smul_neg])
    (by rw [mul_neg, neg_mul, show -(spinZ N * spinX N) - -(spinX N * spinZ N) =
      -(spinZ N * spinX N - spinX N * spinZ N) from by abel, spinZ_mul_spinX_sub, neg_smul]) φ]
  simp [sub_eq_add_neg, smul_neg]

/-- Rotation around the `z`-axis maps `cos θ S_z + sin θ S_x` to `n(θ, φ) · Ŝ`. -/
theorem exp_neg_I_smul_spinZ_conj (N : ℕ) (θ φ : ℝ) :
    NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) *
        ((Real.cos θ : ℂ) • spinZ N + (Real.sin θ : ℂ) • spinX N) *
        NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N) =
      spinDot N (unitSphereVec θ φ) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [exp_I_conj_eq_const_of_commute (sub_self _), exp_neg_I_smul_spinZ_conj_spinX]
  simp only [spinDot_def, unitSphereVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, smul_add, smul_smul, Complex.ofReal_mul]; module

private theorem conj_mul_assoc {α : Type*} [Monoid α] [StarMul α] (a b x : α) :
    (a * b) * x * star (a * b) = a * (b * x * star b) * star a := by
  rw [star_mul]; simp only [mul_assoc]

private theorem star_exp_neg_I_smul {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    star (NormedSpace.exp ((Complex.I * (-t : ℂ)) • H)) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  simpa using star_exp_I_smul hH (-t)

/-- `V(θ, φ) S_z V(θ, φ)† = n(θ, φ) · Ŝ`. -/
theorem spinRotUEuler_conj_spinZ (N : ℕ) (θ φ : ℝ) :
    (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * spinZ N *
        star (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) =
      spinDot N (unitSphereVec θ φ) := by
  rw [coe_spinRotUEuler, conj_mul_assoc,
    star_exp_neg_I_smul (spinZ_isHermitian N), star_exp_neg_I_smul (spinY_isHermitian N),
    exp_neg_I_smul_spinY_conj_spinZ, exp_neg_I_smul_spinZ_conj]

/-- `U(θ, φ) S_z U(θ, φ)† = n(θ, φ) · Ŝ`. -/
theorem spinRotU_conj_spinZ (N : ℕ) (θ φ : ℝ) :
    (spinRotU N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * spinZ N *
        star (spinRotU N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) =
      spinDot N (unitSphereVec θ φ) := by
  have hU : (spinRotU N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) =
      (spinRotUEuler N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) *
        NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N) := rfl
  have hz : NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N) * spinZ N *
      NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) = spinZ N := by
    simpa using exp_I_conj_eq_const_of_commute (sub_self (spinZ N * spinZ N)) (-φ)
  rw [hU, conj_mul_assoc, star_exp_I_smul (spinZ_isHermitian N), hz, spinRotUEuler_conj_spinZ]

/-- `U(θ, φ)` at `N = 1` lies in `SU(2)`. -/
theorem spinRotU_one_mem_specialUnitaryGroup (θ φ : ℝ) :
    (spinRotU 1 θ φ : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨(spinRotU 1 θ φ).2, ?_⟩
  rw [coe_spinRotU, Matrix.det_mul, Matrix.det_mul, Matrix.det_exp, Matrix.det_exp, Matrix.det_exp]
  have htrZ : (spinZ 1).trace = 0 := by simp [Matrix.trace, Matrix.diag, spinZ_apply, spinProj_def]
  have htrY : (spinY 1).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, spinY_apply, spinPlus_apply, spinMinus_apply]
  simp [Matrix.trace_smul, htrZ, htrY]

/-- Under the double cover `U(2) → SO(3)`, `spinRotU 1 θ φ` maps `e_z` to `n(θ, φ)`. -/
theorem pauliRotation_spinRotU_one (θ φ : ℝ) :
    TauCeti.pauliRotation (spinRotU 1 θ φ) *ᵥ ![0, 0, 1] = unitSphereVec θ φ := by
  apply TauCeti.pauli_injective
  rw [TauCeti.pauli_pauliRotation_mulVec, ← two_smul_spinZ_one, mul_smul_comm, smul_mul_assoc,
    spinRotU_conj_spinZ, two_smul_spinDot_one]

/-- Explicit `2 × 2` entries of `spinRotU 1 θ φ`. -/
theorem coe_spinRotU_one (θ φ : ℝ) :
    (spinRotU 1 θ φ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * φ);
        (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * φ), (Real.cos (θ / 2) : ℂ)] := by
  have hexpZ (t : ℝ) : NormedSpace.exp ((Complex.I * (t : ℂ)) • spinZ 1) =
      Matrix.diagonal ![Complex.exp (Complex.I * t / 2), Complex.exp (-(Complex.I * t / 2))] := by
    rw [show (Complex.I * (t : ℂ)) • spinZ 1 =
        Matrix.diagonal ![Complex.I * t / 2, -(Complex.I * t / 2)] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [spinZ_apply, spinProj_def] <;> ring,
      Matrix.exp_diagonal]
    congr 1; ext i; fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ]
  have hexpY : NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY 1) =
      !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
        (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] := by
    let c (t : ℝ) : ℂ := (Real.cos (t / 2) : ℂ)
    let s (t : ℝ) : ℂ := (Real.sin (t / 2) : ℂ)
    let M (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![c t, -s t; s t, c t]
    let M' (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![-s t / 2, -c t / 2; c t / 2, -s t / 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • spinY 1
    have hB : B = !![0, (1 / 2 : ℂ); -(1 / 2 : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, spinY_apply, spinPlus_apply,
        spinMinus_apply, spinLadderWeight_def] <;>
        [linear_combination -Complex.I_sq / 2; linear_combination Complex.I_sq / 2]
    have hM (t : ℝ) (i j : Fin 2) : HasDerivAt (fun u ↦ M u i j) (M' t i j) t := by
      have hl : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2⁻¹ : ℝ)
      have hc : HasDerivAt c (-s t / 2) t := by
        simpa [c, s, Function.comp_def, div_eq_mul_inv, mul_comm, neg_div] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_cos _).comp t hl)
      have hs : HasDerivAt s (c t / 2) t := by
        simpa [c, s, Function.comp_def, div_eq_mul_inv, mul_comm] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_sin _).comp t hl)
      fin_cases i <;> fin_cases j <;>
        first | exact hc | exact hs | exact hs.neg.congr_deriv (by simp [M']; ring)
    have hF (i j : Fin 2) (t : ℝ) :
        HasDerivAt (fun u ↦ (NormedSpace.exp (u • B) * M u) i j) 0 t := by
      refine (hasDerivAt_matrix_mul_apply (fun u ↦ NormedSpace.exp (u • B)) M
        (fun u ↦ NormedSpace.exp (u • B) * B) M' t i j
        (hasDerivAt_exp_smul_apply B t i) (fun k ↦ hM t k j)).congr_deriv ?_
      have hid : B * M t + M' t = 0 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [M, M', hB] <;> ring
      rw [show ((NormedSpace.exp (t • B) * B) * M t + NormedSpace.exp (t • B) * M' t) i j =
        (NormedSpace.exp (t • B) * (B * M t + M' t)) i j by simp only [mul_add, mul_assoc],
        hid, mul_zero, Matrix.zero_apply]
    have hconst : NormedSpace.exp (θ • B) * M θ = 1 := by
      rw [show NormedSpace.exp (θ • B) * M θ = NormedSpace.exp ((0 : ℝ) • B) * M 0 from by
        ext i j; exact is_const_of_deriv_eq_zero (fun u ↦ (hF i j u).differentiableAt)
          (fun u ↦ (hF i j u).deriv) θ 0]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, c, s]
    have hBθ : θ • B = -((Complex.I * (-θ : ℂ)) • spinY 1) := by
      simp only [B, smul_smul, ← Complex.coe_smul, ← neg_smul]; congr 1; ring
    calc NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY 1)
        = NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY 1) *
            NormedSpace.exp (θ • B) * M θ := by rw [mul_assoc, hconst, mul_one]
      _ = M θ := by rw [hBθ, Matrix.exp_mul_exp_neg, one_mul]
  have hexpZneg := hexpZ (-φ); simp only [Complex.ofReal_neg] at hexpZneg
  rw [coe_spinRotU, hexpZneg, hexpY, hexpZ φ]; ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> dsimp <;> rw [mul_right_comm, ← Complex.exp_add]
  · rw [show Complex.I * (-↑φ) / 2 + Complex.I * ↑φ / 2 = 0 by ring, Complex.exp_zero, one_mul]
  · rw [show Complex.I * (-↑φ) / 2 + -(Complex.I * ↑φ / 2) = -Complex.I * ↑φ by ring]; ring
  · rw [show -(Complex.I * (-↑φ) / 2) + Complex.I * ↑φ / 2 = Complex.I * ↑φ by ring]; ring
  · rw [show -(Complex.I * (-↑φ) / 2) + -(Complex.I * ↑φ / 2) = 0 by ring,
      Complex.exp_zero, one_mul]

/-- The rotated spin-`S` eigenstate `|m_S, n⟩ = U(θ, φ) |m_S, e_z⟩`. -/
def spinRotatedState (N : ℕ) (m : Fin (N + 1)) (θ φ : ℝ) : Fin (N + 1) → ℂ :=
  (spinRotU N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) *ᵥ Pi.single m 1

theorem spinRotatedState_def (N : ℕ) (m : Fin (N + 1)) (θ φ : ℝ) :
    spinRotatedState N m θ φ =
      (spinRotU N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) *ᵥ Pi.single m 1 := (rfl)

/-- The rotated spin-`S` eigenstates `{|m_S, n⟩}` form an orthonormal basis. -/
theorem spinRotatedState_orthonormal (N : ℕ) (θ φ : ℝ) (m p : Fin (N + 1)) :
    dotProduct (star (spinRotatedState N m θ φ)) (spinRotatedState N p θ φ) =
      if m = p then 1 else 0 := by
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := spinRotU N θ φ
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (spinRotU N θ φ).2
  rw [spinRotatedState_def, spinRotatedState_def]
  change dotProduct (star (U *ᵥ Pi.single m 1)) (U *ᵥ Pi.single p 1) = _
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  by_cases h : m = p <;> simp [h]

private theorem unitary_conj_mulVec {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (D : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * D * star (U : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
      ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) =
      (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ (D *ᵥ v) := by
  have hU : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [Matrix.mulVec_mulVec, mul_assoc ((U : Matrix (Fin n) (Fin n) ℂ) * D), hU, mul_one,
    ← Matrix.mulVec_mulVec]

/-- `n(θ, φ) · Ŝ |m_S, n⟩ = m_S |m_S, n⟩`. -/
theorem spinDot_unitSphereVec_mulVec_spinRotatedState (N : ℕ) (m : Fin (N + 1)) (θ φ : ℝ) :
    spinDot N (unitSphereVec θ φ) *ᵥ spinRotatedState N m θ φ =
      (spinProj N m : ℂ) • spinRotatedState N m θ φ := by
  rw [spinRotatedState_def, ← spinRotU_conj_spinZ N θ φ, unitary_conj_mulVec, spinZ_mulVec_single,
    Matrix.mulVec_smul]

/-- For `N = 1`, the `m = +1/2` rotated state equals `spinHalfNorthSpinor θ φ`. -/
theorem spinRotatedState_one_zero (θ φ : ℝ) :
    spinRotatedState 1 0 θ φ = spinHalfNorthSpinor θ φ := by
  rw [spinRotatedState_def, coe_spinRotU_one]; ext i
  fin_cases i <;> simp [spinHalfNorthSpinor_zero, spinHalfNorthSpinor_one, Matrix.mulVec_single]

/-- For `N = 1`, the `m = -1/2` rotated state equals `-spinHalfMinusSouthSpinor θ φ`. -/
theorem spinRotatedState_one_one (θ φ : ℝ) :
    spinRotatedState 1 1 θ φ = -spinHalfMinusSouthSpinor θ φ := by
  rw [spinRotatedState_def, coe_spinRotU_one]; ext i
  fin_cases i <;>
    simp [spinHalfMinusSouthSpinor_zero, spinHalfMinusSouthSpinor_one, Matrix.mulVec_single]

/-- Every `h · Ŝ` has orthonormal eigenbasis with eigenvalues `‖h‖₂ m_S`. -/
theorem spinDot_mulVec_eigenbasis (N : ℕ) (h : Fin 3 → ℝ) :
    ∃ ψ : Fin (N + 1) → (Fin (N + 1) → ℂ),
      (∀ m p, dotProduct (star (ψ m)) (ψ p) = if m = p then 1 else 0) ∧
      ∀ m, spinDot N h *ᵥ ψ m = (Real.sqrt (h ⬝ᵥ h) * spinProj N m : ℂ) • ψ m := by
  by_cases hzero : h = 0
  · subst hzero; refine ⟨fun m ↦ Pi.single m 1, fun m p ↦ ?_, fun m ↦ ?_⟩
    · by_cases hmp : m = p <;> simp [hmp]
    · rw [show spinDot N 0 = 0 by simp [spinDot_def], Matrix.zero_mulVec]; simp
  · let r := Real.sqrt (h ⬝ᵥ h)
    have hdot_pos : 0 < h ⬝ᵥ h := by
      have hne : h 0 ≠ 0 ∨ h 1 ≠ 0 ∨ h 2 ≠ 0 := by
        by_contra hc; push Not at hc; exact hzero (by ext i; fin_cases i <;> simp [hc])
      simp only [dotProduct, Fin.sum_univ_three, ← sq]
      rcases hne with h0 | h1 | h2 <;>
        nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2),
          sq_pos_of_ne_zero (by first | exact h0 | exact h1 | exact h2)]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hdot_pos
    have hr2 : r ^ 2 = h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 := by
      simpa [r, dotProduct, Fin.sum_univ_three, sq] using Real.sq_sqrt hdot_pos.le
    have hnorm_z : |h 2 / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      exact abs_le.mpr (abs_le_of_sq_le_sq'
        (by nlinarith [hr2, sq_nonneg (h 0), sq_nonneg (h 1)]) hr_pos.le)
    let θ := Real.arccos (h 2 / r)
    have hcosθ : Real.cos θ = h 2 / r := Real.cos_arccos (abs_le.mp hnorm_z).1 (abs_le.mp hnorm_z).2
    have hsinθ : Real.sin θ = Real.sqrt (h 0 ^ 2 + h 1 ^ 2) / r := by
      have h1 := Real.sin_sq_add_cos_sq θ; rw [hcosθ] at h1
      have hsq : Real.sin θ ^ 2 = (h 0 ^ 2 + h 1 ^ 2) / r ^ 2 := by
        field_simp [hr_pos.ne'] at h1 ⊢; linarith
      rw [← Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩),
        hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hr_pos.le]
    let z : ℂ := (h 0 : ℂ) + Complex.I * (h 1 : ℂ)
    let φ := Complex.arg z
    have hnz : ‖z‖ = Real.sqrt (h 0 ^ 2 + h 1 ^ 2) := by
      simp [Complex.norm_def, Complex.normSq_apply, z, sq]
    have hvec : h = r • unitSphereVec θ φ := by
      ext i; fin_cases i
      · change h 0 = r * unitSphereVec θ φ 0
        rw [unitSphereVec_zero, hsinθ]; field_simp [hr_pos.ne']; rw [← hnz]; simp [φ, z]
      · change h 1 = r * unitSphereVec θ φ 1
        rw [unitSphereVec_one, hsinθ]; field_simp [hr_pos.ne']; rw [← hnz]; simp [φ, z]
      · change h 2 = r * unitSphereVec θ φ 2
        rw [unitSphereVec_two, hcosθ]; exact (mul_div_cancel₀ _ hr_pos.ne').symm
    refine ⟨fun m ↦ spinRotatedState N m θ φ, spinRotatedState_orthonormal N θ φ, fun m ↦ ?_⟩
    have hs : spinDot N h = (r : ℂ) • spinDot N (unitSphereVec θ φ) := by
      conv_lhs => rw [hvec]
      simp [spinDot_def, smul_add, smul_smul]
    rw [hs, Matrix.smul_mulVec, spinDot_unitSphereVec_mulVec_spinRotatedState, smul_smul,
      ← Complex.ofReal_mul]

/-! ### Bridge to `TauCeti.SU2.symPowerModel` -/

private theorem choose_rev {N : ℕ} (j : Fin (N + 1)) :
    Nat.choose N (Fin.rev j : ℕ) = Nat.choose N (j : ℕ) := by
  rw [show (Fin.rev j : ℕ) = N - (j : ℕ) by rw [Fin.val_rev]; omega,
    Nat.choose_symm (Nat.lt_succ_iff.mp j.isLt)]

private theorem sqrt_choose_ne_zero {N : ℕ} (j : Fin (N + 1)) :
    (Real.sqrt (Nat.choose N (j : ℕ)) : ℂ) ≠ 0 :=
  mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)))).ne'

/-- Unitary-rescaled equivalence from descending `spinProj` coordinates `Fin (N + 1) → ℂ`
to ascending `TauCeti.SU2.weight` coordinates `EuclideanSpace ℂ (Fin (N + 1))`. -/
def spinToSymEquiv (N : ℕ) : (Fin (N + 1) → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (N + 1)) where
  toFun v := WithLp.toLp 2 fun i ↦ (Real.sqrt (Nat.choose N (i : ℕ)) : ℂ) * v (Fin.rev i)
  invFun w j := ((Real.sqrt (Nat.choose N (j : ℕ)) : ℂ)⁻¹) * w.ofLp (Fin.rev j)
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp; ring
  left_inv _ := by
    ext j; simp only [Fin.rev_rev, choose_rev j, ← mul_assoc,
      inv_mul_cancel₀ (sqrt_choose_ne_zero j), one_mul]
  right_inv _ := by
    ext i; simp only [Fin.rev_rev, choose_rev i, ← mul_assoc,
      mul_inv_cancel₀ (sqrt_choose_ne_zero i), one_mul]

theorem spinToSymEquiv_single (N : ℕ) (j : Fin (N + 1)) :
    spinToSymEquiv N (Pi.single j 1) =
      (Real.sqrt (Nat.choose N (j : ℕ)) : ℂ) • EuclideanSpace.single (Fin.rev j) 1 := by
  ext i; simp only [spinToSymEquiv, LinearEquiv.coe_mk, WithLp.ofLp_smul, PiLp.single_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = Fin.rev j
  · subst hi; simp [Nat.choose_symm (Nat.lt_succ_iff.mp j.isLt)]
  · simp [hi, show Fin.rev i ≠ j from fun h ↦ hi (by rw [← h, Fin.rev_rev])]

theorem spinToSymEquiv_symm_single (N : ℕ) (i : Fin (N + 1)) :
    (spinToSymEquiv N).symm (EuclideanSpace.single i 1) =
      ((Real.sqrt (Nat.choose N (i : ℕ)) : ℂ)⁻¹) • Pi.single (Fin.rev i) 1 := by
  ext j; simp only [spinToSymEquiv, LinearEquiv.coe_symm_mk, Pi.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  by_cases hj : j = Fin.rev i
  · subst hj; simp [Nat.choose_symm (Nat.lt_succ_iff.mp i.isLt)]
  · simp [hj, show Fin.rev j ≠ i from fun h ↦ hj (by rw [← h, Fin.rev_rev])]

private theorem exp_pauli_mem_su2 (h : Fin 3 → ℝ) (t : ℝ) :
    NormedSpace.exp (t • (-(Complex.I / 2) • TauCeti.pauli h)) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · have hh : ((-(2 : ℂ)⁻¹) • TauCeti.pauli h).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (TauCeti.isHermitian_pauli h).eq]; simp
    rw [show t • (-(Complex.I / 2) • TauCeti.pauli h) =
        (Complex.I * (t : ℂ)) • ((-(2 : ℂ)⁻¹) • TauCeti.pauli h) from by
      rw [← Complex.coe_smul, smul_smul, smul_smul]; congr 1; ring]
    exact exp_I_smul_mem_unitaryGroup hh t
  · simp [Matrix.det_exp, Matrix.trace_smul, TauCeti.trace_pauli]

/-- One-parameter subgroup `exp (-i t (h · σ) / 2) ∈ SU(2)`. -/
def expPauliSU2 (h : Fin 3 → ℝ) (t : ℝ) : TauCeti.SU2 :=
  ⟨NormedSpace.exp (t • (-(Complex.I / 2) • TauCeti.pauli h)), exp_pauli_mem_su2 h t⟩

@[simp]
theorem coe_expPauliSU2 (h : Fin 3 → ℝ) (t : ℝ) :
    (expPauliSU2 h t : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp (t • (-(Complex.I / 2) • TauCeti.pauli h)) := (rfl)

theorem expPauliSU2_zero (h : Fin 3 → ℝ) : expPauliSU2 h 0 = 1 := by apply Subtype.ext; simp

theorem expPauliSU2_add (h : Fin 3 → ℝ) (s t : ℝ) :
    expPauliSU2 h (s + t) = expPauliSU2 h s * expPauliSU2 h t := by
  apply Subtype.ext
  change NormedSpace.exp ((s + t) • _) = NormedSpace.exp (s • _) * NormedSpace.exp (t • _)
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl _).smul_left _).smul_right _

private theorem weightEquiv_ofLp (N : ℕ) (x : SymmetricPower ℂ (Fin N) (Fin 2 → ℂ))
    (j : Fin (N + 1)) :
    (TauCeti.SU2.weightEquiv N x).ofLp j = (TauCeti.SU2.weightBasis N).repr x j := by
  conv_lhs => rw [← (TauCeti.SU2.weightBasis N).sum_repr x]
  simp only [map_sum, map_smul, TauCeti.SU2.weightEquiv_weightBasis, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem weightEquiv_tprod_ofLp (N : ℕ) (v : Fin N → (Fin 2 → ℂ)) (j : Fin (N + 1)) :
    (TauCeti.SU2.weightEquiv N (⨂ₛ[ℂ] m, v m)).ofLp j =
      ∑ p ∈ Finset.univ.filter
        (fun p : Fin N → Fin 2 ↦ Sym.ofFn p = (TauCeti.symFinTwoEquiv N).symm j),
        ∏ k : Fin N, v k (p k) := by
  let S : Set (Fin N → Fin 2) := {p | Sym.ofFn p = (TauCeti.symFinTwoEquiv N).symm j}
  have hrepr : (TauCeti.SU2.weightBasis N).repr (⨂ₛ[ℂ] m, v m) j =
      ((Pi.basisFun ℂ (Fin 2)).symmetricPower N).repr (⨂ₛ[ℂ] m, v m)
        ((TauCeti.symFinTwoEquiv N).symm j) := by
    conv_lhs =>
      rw [← ((Pi.basisFun ℂ (Fin 2)).symmetricPower N).sum_repr (⨂ₛ[ℂ] m, v m),
        ← (TauCeti.symFinTwoEquiv N).symm.sum_comp]
    change (TauCeti.SU2.weightBasis N).coord j _ = _
    simp_rw [← TauCeti.SU2.weightBasis_apply]; rw [map_sum]
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [weightEquiv_ofLp, hrepr, Module.Basis.symmetricPower_repr_tprod_apply, finsum_mem_def,
    finsum_eq_sum_of_support_subset (s := Finset.univ.filter (· ∈ S))]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp, Pi.basisFun_repr]
  · intro p hp; simp only [Function.mem_support, ne_eq, Set.indicator_apply, Set.mem_ofPred_eq,
      ite_eq_right_iff, not_forall] at hp; simp [S, hp.1]

private theorem hasDerivAt_symPower_expPauliSU2_tprod (N : ℕ) (h : Fin 3 → ℝ)
    (i : Fin (N + 1)) (f : Fin N → Fin 2)
    (hf : TauCeti.SU2.weightBasis N i = ⨂ₛ[ℂ] m, Pi.basisFun ℂ (Fin 2) (f m)) :
    HasDerivAt
      (fun t : ℝ ↦ TauCeti.SU2.weightEquiv N
        (TauCeti.SU2.symPower N (expPauliSU2 h t) (TauCeti.SU2.weightBasis N i)))
      (TauCeti.SU2.weightEquiv N
        (∑ k : Fin N, ⨂ₛ[ℂ] m,
          if m = k then (-(Complex.I / 2) • TauCeti.pauli h) *ᵥ Pi.basisFun ℂ (Fin 2) (f m)
          else Pi.basisFun ℂ (Fin 2) (f m))) 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := -(Complex.I / 2) • TauCeti.pauli h
  let e := Pi.basisFun ℂ (Fin 2)
  have hcoord (j : Fin (N + 1)) : HasDerivAt
      (fun t : ℝ ↦ (TauCeti.SU2.weightEquiv N
        (TauCeti.SU2.symPower N (expPauliSU2 h t) (TauCeti.SU2.weightBasis N i))).ofLp j)
      ((TauCeti.SU2.weightEquiv N
        (∑ k : Fin N, ⨂ₛ[ℂ] m, if m = k then A *ᵥ e (f m) else e (f m))).ofLp j) 0 := by
    have hfun : (fun t : ℝ ↦ (TauCeti.SU2.weightEquiv N
        (TauCeti.SU2.symPower N (expPauliSU2 h t) (TauCeti.SU2.weightBasis N i))).ofLp j) =
        fun t : ℝ ↦ ∑ p ∈ Finset.univ.filter
          (fun p : Fin N → Fin 2 ↦ Sym.ofFn p = (TauCeti.symFinTwoEquiv N).symm j),
          ∏ k : Fin N, ((expPauliSU2 h t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e (f k)) (p k) := by
      ext t; rw [hf, TauCeti.SU2.symPower_apply_tprod, weightEquiv_tprod_ofLp]
    rw [hfun]
    have hprod (p : Fin N → Fin 2) : HasDerivAt
        (fun t : ℝ ↦ ∏ k : Fin N, ((expPauliSU2 h t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e (f k)) (p k))
        (∑ k : Fin N, (A *ᵥ e (f k)) (p k) * ∏ m ∈ Finset.univ.erase k, e (f m) (p m)) 0 := by
      have hk (k : Fin N) (_ : k ∈ Finset.univ) : HasDerivAt (fun t : ℝ ↦
          ((expPauliSU2 h t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e (f k)) (p k))
          ((A *ᵥ e (f k)) (p k)) 0 := by
        simpa [e, Matrix.mulVec_single, coe_expPauliSU2, A] using
          hasDerivAt_exp_smul_apply A 0 (p k) (f k)
      refine (HasDerivAt.fun_finsetProd hk).congr_deriv ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_mul, mul_comm]; congr 1
      exact Finset.prod_congr rfl fun m _ ↦ by simp [expPauliSU2_zero]
    refine (HasDerivAt.fun_sum fun p _ ↦ hprod p).congr_deriv ?_
    rw [Finset.sum_comm]
    simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, weightEquiv_tprod_ofLp]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; simp only [↓reduceIte]
    congr 1; exact Finset.prod_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
  have hpi : HasDerivAt (fun t : ℝ ↦ fun j ↦ (TauCeti.SU2.weightEquiv N
        (TauCeti.SU2.symPower N (expPauliSU2 h t) (TauCeti.SU2.weightBasis N i))).ofLp j)
      ((TauCeti.SU2.weightEquiv N
        (∑ k : Fin N, ⨂ₛ[ℂ] m, if m = k then A *ᵥ e (f m) else e (f m))).ofLp) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact (hasFDerivAt_pi.mpr fun j ↦ (hcoord j).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext_ring (by ext j; simp))
  exact (((EuclideanSpace.equiv (Fin (N + 1)) ℂ).symm.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt 0 hpi).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private theorem count_zero_of_weightBasis {N : ℕ} {i : Fin (N + 1)} {f : Fin N → Fin 2}
    (hf : TauCeti.SU2.weightBasis N i = ⨂ₛ[ℂ] m, Pi.basisFun ℂ (Fin 2) (f m)) :
    (Finset.univ.filter fun k : Fin N ↦ f k = 0).card = (i : ℕ) := by
  have hsym : Sym.ofFn f = (TauCeti.symFinTwoEquiv N).symm i := by
    apply ((Pi.basisFun ℂ (Fin 2)).symmetricPower N).injective
    rw [← TauCeti.SU2.weightBasis_apply N i, hf, Module.Basis.symmetricPower_apply,
      SymmetricPower.tprodOfSym_ofFn]
  have hcnt : Multiset.count (0 : Fin 2) ((Sym.ofFn f : Sym (Fin 2) N) : Multiset (Fin 2)) =
      (i : ℕ) := by
    rw [← TauCeti.coe_symFinTwoEquiv_apply N (Sym.ofFn f), hsym, Equiv.apply_symm_apply]
  simpa [Sym.coe_ofFn, Multiset.coe_count, List.count_ofFn] using hcnt

private theorem tprod_update_to_basis {N : ℕ} (f : Fin N → Fin 2) (k : Fin N) (c : Fin 2)
    (i' : Fin (N + 1))
    (hc : (Finset.univ.filter fun m : Fin N ↦ Function.update f k c m = 0).card = (i' : ℕ)) :
    (⨂ₛ[ℂ] m, Pi.basisFun ℂ (Fin 2) (Function.update f k c m)) =
      TauCeti.SU2.weightBasis N i' := by
  rw [← SymmetricPower.tprodOfSym_ofFn, ← Module.Basis.symmetricPower_apply,
    TauCeti.SU2.weightBasis_apply]
  congr 1; apply (TauCeti.symFinTwoEquiv N).injective; rw [Equiv.apply_symm_apply]; ext
  simpa [TauCeti.coe_symFinTwoEquiv_apply, Sym.coe_ofFn, Multiset.coe_count, List.count_ofFn]
    using hc

private theorem sqrt_choose_succ_mul (N k : ℕ) (hk : k < N) :
    Real.sqrt (Nat.choose N k) * ((N : ℝ) - k) * (Real.sqrt (Nat.choose N (k + 1)))⁻¹ =
      spinLadderWeight N k ∧
    Real.sqrt (Nat.choose N (k + 1)) * (k + 1 : ℝ) * (Real.sqrt (Nat.choose N k))⁻¹ =
      spinLadderWeight N k := by
  have hcast : (Nat.choose N (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (Nat.choose N k : ℝ) * ((N : ℝ) - k) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq N k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk.le] at h; push_cast at h; exact h
  have hp0 : (0 : ℝ) < Nat.choose N k := Nat.cast_pos.mpr (Nat.choose_pos hk.le)
  have hp1 : (0 : ℝ) < Nat.choose N (k + 1) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hnn1 : 0 ≤ (N : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk.le)
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Nat.choose N k) * ((N : ℝ) - k) *
        (Real.sqrt (Nat.choose N (k + 1)))⁻¹), spinLadderWeight_def]
    congr 1; rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt hp1.le]
    field_simp [hp1.ne']; nlinarith [hcast]
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Nat.choose N (k + 1)) * (k + 1 : ℝ) *
        (Real.sqrt (Nat.choose N k))⁻¹), spinLadderWeight_def]
    congr 1; rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hp1.le, Real.sq_sqrt hp0.le]
    field_simp [hp0.ne']; nlinarith [hcast]

private theorem tprod_update_mulVec {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (f : Fin N → Fin 2) (k : Fin N) :
    (⨂ₛ[ℂ] m, if m = k then A *ᵥ Pi.basisFun ℂ (Fin 2) (f m) else Pi.basisFun ℂ (Fin 2) (f m)) =
      A 0 (f k) • (⨂ₛ[ℂ] m, Pi.basisFun ℂ (Fin 2) (Function.update f k 0 m)) +
      A 1 (f k) • (⨂ₛ[ℂ] m, Pi.basisFun ℂ (Fin 2) (Function.update f k 1 m)) := by
  let e := Pi.basisFun ℂ (Fin 2)
  have hA : A *ᵥ e (f k) = A 0 (f k) • e 0 + A 1 (f k) • e 1 := by
    ext r; fin_cases r <;> simp [e, Matrix.mulVec_single]
  rw [show (fun m : Fin N ↦ if m = k then A *ᵥ e (f m) else e (f m)) =
      Function.update (fun m ↦ e (f m)) k (A 0 (f k) • e 0 + A 1 (f k) • e 1) from
      funext fun m ↦ by by_cases hm : m = k <;> simp [hm, hA],
    (SymmetricPower.tprod ℂ).map_update_add, (SymmetricPower.tprod ℂ).map_update_smul,
    (SymmetricPower.tprod ℂ).map_update_smul]
  congr 1 <;> congr 1 <;> exact congrArg (SymmetricPower.tprod ℂ)
    (funext fun m ↦ by by_cases hm : m = k <;> simp [hm, e])

private theorem sum_tprod_update_basis {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin (N + 1)) (f : Fin N → Fin 2)
    (hf : TauCeti.SU2.weightBasis N i = ⨂ₛ[ℂ] m, Pi.basisFun ℂ (Fin 2) (f m)) :
    (∑ k : Fin N, ⨂ₛ[ℂ] m,
        if m = k then A *ᵥ Pi.basisFun ℂ (Fin 2) (f m) else Pi.basisFun ℂ (Fin 2) (f m)) =
      (((i : ℕ) : ℂ) * A 0 0 + ((N - (i : ℕ) : ℕ) : ℂ) * A 1 1) • TauCeti.SU2.weightBasis N i +
      (if hi : 0 < (i : ℕ) then
        (((i : ℕ) : ℂ) * A 1 0) • TauCeti.SU2.weightBasis N ⟨(i : ℕ) - 1, by omega⟩ else 0) +
      (if hi : (i : ℕ) < N then
        (((N - (i : ℕ) : ℕ) : ℂ) * A 0 1) • TauCeti.SU2.weightBasis N ⟨(i : ℕ) + 1, by omega⟩
        else 0) := by
  have hcard0 := count_zero_of_weightBasis hf
  have hnot : (Finset.univ.filter fun k : Fin N ↦ ¬f k = 0) =
      Finset.univ.filter fun k : Fin N ↦ f k = 1 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (show f k = 0 ∨ f k = 1 by rw [Fin.ext_iff, Fin.ext_iff]; dsimp; omega) with h | h <;>
      simp [h]
  have hcard1 : (Finset.univ.filter fun k : Fin N ↦ f k = 1).card = N - (i : ℕ) := by
    have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun k ↦ f k = 0)
    rw [hnot, hcard0, Finset.card_univ, Fintype.card_fin] at hp; omega
  have hup0 (k : Fin N) (hk : f k = 0) :
      (⨂ₛ[ℂ] m, if m = k then A *ᵥ Pi.basisFun ℂ (Fin 2) (f m) else Pi.basisFun ℂ (Fin 2) (f m)) =
        A 0 0 • TauCeti.SU2.weightBasis N i + if hi : 0 < (i : ℕ) then
          A 1 0 • TauCeti.SU2.weightBasis N ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        else 0 := by
    have hi_pos : 0 < (i : ℕ) := by
      rw [← hcard0]; exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    rw [tprod_update_mulVec, hk]; simp only [hi_pos, ↓reduceDIte]; congr 1
    · rw [show Function.update f k 0 = f from Function.update_eq_self_iff.mpr hk.symm, hf]
    · congr 1; refine tprod_update_to_basis f k 1 ⟨(i : ℕ) - 1, _⟩ ?_
      have hsz := congrArg Finset.card (show (Finset.univ.filter fun m : Fin N ↦ f m = 0) =
          insert k (Finset.univ.filter fun m : Fin N ↦ Function.update f k 1 m = 0) from
        Finset.ext fun m ↦ by by_cases hm : m = k <;> simp [hm, hk])
      rw [Finset.card_insert_of_notMem (by simp), hcard0] at hsz; dsimp; omega
  have hup1 (k : Fin N) (hk : f k = 1) :
      (⨂ₛ[ℂ] m, if m = k then A *ᵥ Pi.basisFun ℂ (Fin 2) (f m) else Pi.basisFun ℂ (Fin 2) (f m)) =
        A 1 1 • TauCeti.SU2.weightBasis N i + if hi : (i : ℕ) < N then
          A 0 1 • TauCeti.SU2.weightBasis N ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ else 0 := by
    have hi_lt : (i : ℕ) < N := by
      have hp : 0 < (Finset.univ.filter fun m : Fin N ↦ f m = 1).card :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      omega
    rw [tprod_update_mulVec, hk]; simp only [hi_lt, ↓reduceDIte]; rw [add_comm]; congr 1
    · rw [show Function.update f k 1 = f from Function.update_eq_self_iff.mpr hk.symm, hf]
    · congr 1; refine tprod_update_to_basis f k 0 ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi_lt⟩ ?_
      have hsz := congrArg Finset.card
        (show (Finset.univ.filter fun m : Fin N ↦ Function.update f k 0 m = 0) =
          insert k (Finset.univ.filter fun m : Fin N ↦ f m = 0) from
        Finset.ext fun m ↦ by by_cases hm : m = k <;> simp [hm, hk])
      rw [Finset.card_insert_of_notMem (by simp [hk]), hcard0] at hsz; dsimp; omega
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin N ↦ f k = 0),
    hnot, Finset.sum_congr rfl (fun k hk ↦ hup0 k (Finset.mem_filter.mp hk).2),
    Finset.sum_congr rfl (fun k hk ↦ hup1 k (Finset.mem_filter.mp hk).2),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  by_cases hi1 : 0 < (i : ℕ) <;> by_cases hi2 : (i : ℕ) < N <;>
    simp only [hi1, hi2, ↓reduceDIte, Finset.sum_const, smul_zero, hcard0, hcard1,
      ← Nat.cast_smul_eq_nsmul ℂ, add_smul, smul_smul, add_zero] <;> abel

private theorem smul_spinX_add_smul_spinY (N : ℕ) (a b : ℝ) :
    (a : ℂ) • spinX N + (b : ℂ) • spinY N =
      (((a : ℂ) - Complex.I * (b : ℂ)) / 2) • spinPlus N +
      (((a : ℂ) + Complex.I * (b : ℂ)) / 2) • spinMinus N := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, spinX_apply, spinY_apply]
  rw [inv_two_mul_I]; ring_nf

private theorem symPowerModel_deriv_term_eq (N : ℕ) (h : Fin 3 → ℝ) (j : Fin (N + 1))
    (f : Fin N → Fin 2)
    (hf : TauCeti.SU2.weightBasis N (Fin.rev j) = ⨂ₛ[ℂ] m, Pi.basisFun ℂ (Fin 2) (f m)) :
    (Real.sqrt (Nat.choose N (j : ℕ)) : ℂ) • (spinToSymEquiv N).symm (TauCeti.SU2.weightEquiv N
      (∑ k : Fin N, ⨂ₛ[ℂ] m, if m = k then
        (-(Complex.I / 2) • TauCeti.pauli h) *ᵥ Pi.basisFun ℂ (Fin 2) (f m)
        else Pi.basisFun ℂ (Fin 2) (f m))) =
      (-Complex.I • spinDot N h) *ᵥ Pi.single j 1 := by
  let i : Fin (N + 1) := Fin.rev j
  let A : Matrix (Fin 2) (Fin 2) ℂ := -(Complex.I / 2) • TauCeti.pauli h
  have hRHS : (-Complex.I • spinDot N h) *ᵥ Pi.single j 1 =
      (-(Complex.I * (h 2 : ℂ) * (spinProj N j : ℂ))) • Pi.single j 1 +
      (if hj : (j : ℕ) + 1 < N + 1 then (-(Complex.I / 2) * ((h 0 : ℂ) + Complex.I * (h 1 : ℂ)) *
          (spinLadderWeight N (j : ℕ) : ℂ)) • Pi.single ⟨(j : ℕ) + 1, hj⟩ 1 else 0) +
      (if hj : 0 < (j : ℕ) then (-(Complex.I / 2) * ((h 0 : ℂ) - Complex.I * (h 1 : ℂ)) *
          (spinLadderWeight N ((j : ℕ) - 1) : ℂ)) • Pi.single ⟨(j : ℕ) - 1, by omega⟩ 1
      else 0) := by
    rw [Matrix.smul_mulVec, spinDot_def, smul_spinX_add_smul_spinY, Matrix.add_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      spinZ_mulVec_single, spinPlus_mulVec_single, spinMinus_mulVec_single]
    by_cases hj1 : (j : ℕ) + 1 < N + 1 <;> by_cases hj0 : 0 < (j : ℕ) <;>
      simp only [hj1, hj0, ↓reduceDIte, smul_zero, add_zero, zero_add, smul_add, smul_smul] <;>
      ext r <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hi_val : (i : ℕ) = N - (j : ℕ) := by dsimp [i]; omega
  have hjle : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.isLt
  have hA00 : A 0 0 = -(Complex.I / 2) * (h 2 : ℂ) := by simp [A, TauCeti.pauli_apply]
  have hA11 : A 1 1 = (Complex.I / 2) * (h 2 : ℂ) := by simp [A, TauCeti.pauli_apply]
  have hA10 : A 1 0 = -(Complex.I / 2) * ((h 0 : ℂ) + Complex.I * (h 1 : ℂ)) := by
    simp [A, TauCeti.pauli_apply]; ring
  have hA01 : A 0 1 = -(Complex.I / 2) * ((h 0 : ℂ) - Complex.I * (h 1 : ℂ)) := by
    simp [A, TauCeti.pauli_apply]; ring
  rw [sum_tprod_update_basis A i f hf, hRHS, map_add, map_add, map_add, map_add,
    map_smul, TauCeti.SU2.weightEquiv_weightBasis, smul_add, smul_add,
    map_smul, spinToSymEquiv_symm_single, show Fin.rev i = j from Fin.rev_rev j, choose_rev j,
    smul_smul, smul_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · congr 1; rw [mul_right_comm, mul_inv_cancel₀ (sqrt_choose_ne_zero j), one_mul, hA00, hA11,
      spinProj_def, hi_val, Nat.cast_sub hjle, Nat.sub_sub_self hjle]; push_cast; ring
  · by_cases hj : (j : ℕ) + 1 < N + 1
    · have hi_pos : 0 < (i : ℕ) := by omega
      simp only [hi_pos, hj, ↓reduceDIte, map_smul, TauCeti.SU2.weightEquiv_weightBasis,
        spinToSymEquiv_symm_single, smul_smul]
      rw [show Fin.rev ⟨(i : ℕ) - 1, by omega⟩ = ⟨(j : ℕ) + 1, hj⟩ from
        Fin.ext (by rw [Fin.val_rev]; dsimp; omega)]
      congr 1
      have hidx : Nat.choose N ((i : ℕ) - 1) = Nat.choose N ((j : ℕ) + 1) := by
        rw [show (i : ℕ) - 1 = N - ((j : ℕ) + 1) by omega, Nat.choose_symm (by omega)]
      have hsq : (Real.sqrt (Nat.choose N (j : ℕ)) : ℂ) * ((N : ℝ) - (j : ℝ) : ℝ) *
          ((Real.sqrt (Nat.choose N ((i : ℕ) - 1)) : ℂ)⁻¹) = (spinLadderWeight N (j : ℕ) : ℂ) := by
        rw [hidx]; exact_mod_cast (sqrt_choose_succ_mul N (j : ℕ) (by omega)).1
      rw [hA10, show ((i : ℕ) : ℂ) = ((N : ℝ) - (j : ℝ) : ℝ) by
        rw [hi_val, Nat.cast_sub hjle]; push_cast; rfl, ← hsq]; push_cast; ring
    · simp [show ¬0 < (i : ℕ) by omega, hj]
  · by_cases hj : 0 < (j : ℕ)
    · have hi_lt : (i : ℕ) < N := by omega
      simp only [hi_lt, hj, ↓reduceDIte, map_smul, TauCeti.SU2.weightEquiv_weightBasis,
        spinToSymEquiv_symm_single, smul_smul]
      rw [show Fin.rev ⟨(i : ℕ) + 1, by omega⟩ = ⟨(j : ℕ) - 1, by omega⟩ from
        Fin.ext (by rw [Fin.val_rev]; dsimp; omega)]
      congr 1
      have hidx : Nat.choose N ((i : ℕ) + 1) = Nat.choose N ((j : ℕ) - 1) := by
        rw [show (i : ℕ) + 1 = N - ((j : ℕ) - 1) by omega, Nat.choose_symm (by omega)]
      have hsq : (Real.sqrt (Nat.choose N (j : ℕ)) : ℂ) * (j : ℝ) *
          ((Real.sqrt (Nat.choose N ((i : ℕ) + 1)) : ℂ)⁻¹) =
          (spinLadderWeight N ((j : ℕ) - 1) : ℂ) := by
        rw [hidx]; exact_mod_cast by
          simpa [Nat.cast_sub hj, Nat.sub_add_cancel hj] using
            (sqrt_choose_succ_mul N ((j : ℕ) - 1) (by omega)).2
      rw [hA01, show ((N - (i : ℕ) : ℕ) : ℂ) = (j : ℂ) by rw [hi_val, Nat.sub_sub_self hjle],
        ← hsq]; push_cast; ring
    · simp [show ¬(i : ℕ) < N by omega, hj]

private theorem hasDerivAt_symPowerModel_expPauliSU2_zero_single (N : ℕ) (h : Fin 3 → ℝ)
    (j : Fin (N + 1)) :
    HasDerivAt
      (fun t : ℝ ↦ (spinToSymEquiv N).symm
        (TauCeti.SU2.symPowerModel N (expPauliSU2 h t) (spinToSymEquiv N (Pi.single j 1))))
      ((-Complex.I • spinDot N h) *ᵥ Pi.single j 1) 0 := by
  obtain ⟨f, hf⟩ := TauCeti.SU2.exists_weightBasis_eq_tprod N (Fin.rev j)
  let L : EuclideanSpace ℂ (Fin (N + 1)) →L[ℝ] (Fin (N + 1) → ℂ) :=
    ((spinToSymEquiv N).symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hL := (L.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_symPower_expPauliSU2_tprod N h (Fin.rev j) f hf)).const_smul
    (Real.sqrt (Nat.choose N (j : ℕ)) : ℂ)
  have hclean (t : ℝ) : (Real.sqrt (Nat.choose N (j : ℕ)) : ℂ) •
      L (TauCeti.SU2.weightEquiv N
        (TauCeti.SU2.symPower N (expPauliSU2 h t) (TauCeti.SU2.weightBasis N (Fin.rev j)))) =
      (spinToSymEquiv N).symm
        (TauCeti.SU2.symPowerModel N (expPauliSU2 h t) (spinToSymEquiv N (Pi.single j 1))) := by
    rw [spinToSymEquiv_single, map_smul, TauCeti.SU2.symPowerModel_apply,
      TauCeti.SU2.weightEquiv_symm_single, map_smul]; rfl
  exact (hL.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hclean t).symm)).congr_deriv
    (symPowerModel_deriv_term_eq N h j f hf)

/-- Infinitesimal `su(2)` action of `TauCeti.SU2.symPowerModel N` agrees with `-i (h · Ŝ)`. -/
theorem hasDerivAt_symPowerModel_expPauliSU2 (N : ℕ) (h : Fin 3 → ℝ) (t : ℝ)
    (v : Fin (N + 1) → ℂ) :
    HasDerivAt
      (fun s : ℝ ↦ (spinToSymEquiv N).symm
        (TauCeti.SU2.symPowerModel N (expPauliSU2 h s) (spinToSymEquiv N v)))
      ((-Complex.I • spinDot N h) *ᵥ
        ((spinToSymEquiv N).symm
          (TauCeti.SU2.symPowerModel N (expPauliSU2 h t) (spinToSymEquiv N v)))) t := by
  have hzero (w : Fin (N + 1) → ℂ) :
      HasDerivAt (fun s : ℝ ↦ (spinToSymEquiv N).symm
          (TauCeti.SU2.symPowerModel N (expPauliSU2 h s) (spinToSymEquiv N w)))
        ((-Complex.I • spinDot N h) *ᵥ w) 0 := by
    have hw : w = ∑ j : Fin (N + 1), w j • Pi.single j (1 : ℂ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (N + 1)))) ↦
      (hasDerivAt_symPowerModel_expPauliSU2_zero_single N h j).const_smul (w j)
    refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      have hev : spinToSymEquiv N w =
          ∑ j : Fin (N + 1), w j • spinToSymEquiv N (Pi.single j 1) := by
        conv_lhs => rw [hw]
        simp [map_sum, map_smul]
      rw [hev]; simp [map_sum, map_smul]
    · conv_rhs => rw [hw, Matrix.mulVec_sum]; simp only [Matrix.mulVec_smul]
  let w := (spinToSymEquiv N).symm
    (TauCeti.SU2.symPowerModel N (expPauliSU2 h t) (spinToSymEquiv N v))
  refine ((hzero w).scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm).congr_deriv
    (one_smul _ _) |>.congr_of_eventuallyEq ?_
  filter_upwards with s; dsimp only [Function.comp_def, id_eq, w]; rw [LinearEquiv.apply_symm_apply]
  congr 1; rw [show expPauliSU2 h s = expPauliSU2 h (s - t) * expPauliSU2 h t by
    rw [← expPauliSU2_add, sub_add_cancel], map_mul]; rfl

/-- Group-level bridge: `TauCeti.SU2.symPowerModel N (expPauliSU2 h t)` is conjugated by
`spinToSymEquiv N` to `exp (-i t (h · Ŝ))`. -/
theorem symPowerModel_expPauliSU2 (N : ℕ) (h : Fin 3 → ℝ) (t : ℝ) (v : Fin (N + 1) → ℂ) :
    TauCeti.SU2.symPowerModel N (expPauliSU2 h t) (spinToSymEquiv N v) =
      spinToSymEquiv N (NormedSpace.exp ((-Complex.I * (t : ℂ)) • spinDot N h) *ᵥ v) := by
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Complex.I • spinDot N h
  let y : ℝ → (Fin (N + 1) → ℂ) := fun s ↦
    (spinToSymEquiv N).symm (TauCeti.SU2.symPowerModel N (expPauliSU2 h s) (spinToSymEquiv N v))
  have hF (i : Fin (N + 1)) (s : ℝ) :
      HasDerivAt (fun u ↦ (NormedSpace.exp (u • B) *ᵥ y u) i) 0 s := by
    have hy (j : Fin (N + 1)) : HasDerivAt (fun u ↦ y u j) (((-B) *ᵥ y s) j) s := by
      have hy0 := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_symPowerModel_expPauliSU2 N h s v)
      exact hy0.congr_deriv (by
        change ((-Complex.I • spinDot N h) *ᵥ y s) j = ((-B) *ᵥ y s) j
        simp only [B, neg_smul])
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_exp_smul_apply B s i j).mul (hy j)
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp [Matrix.mulVec, dotProduct])).congr_deriv ?_
    have h0 : ((NormedSpace.exp (s • B) * B) *ᵥ y s +
        NormedSpace.exp (s • B) *ᵥ ((-B) *ᵥ y s)) i = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_neg, Matrix.neg_mulVec, add_neg_cancel, Pi.zero_apply]
    rw [← h0, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      ← Finset.sum_add_distrib]
  have hconst : NormedSpace.exp (t • B) *ᵥ y t = v := by
    rw [show v = NormedSpace.exp ((0 : ℝ) • B) *ᵥ y 0 by simp [y]]
    ext i; exact is_const_of_deriv_eq_zero (fun s ↦ (hF i s).differentiableAt)
      (fun s ↦ (hF i s).deriv) t 0
  have hy_eq : y t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • spinDot N h) *ᵥ v := by
    calc y t = NormedSpace.exp (-(t • B)) *ᵥ (NormedSpace.exp (t • B) *ᵥ y t) := by
          rw [Matrix.mulVec_mulVec, Matrix.exp_neg_mul_exp, Matrix.one_mulVec]
      _ = NormedSpace.exp ((-Complex.I * (t : ℂ)) • spinDot N h) *ᵥ v := by
          rw [hconst, show (-Complex.I * (t : ℂ)) • spinDot N h = -(t • B) by
            simp only [B, smul_smul, ← Complex.coe_smul, ← neg_smul]; congr 1; ring]
  rw [← hy_eq]; exact ((spinToSymEquiv N).apply_symm_apply _).symm

/-- Spin-`S` rotation `spinRotU N θ φ` agrees with `TauCeti.SU2.symPowerModel N (spinRotU 1 θ φ)`
under `spinToSymEquiv N`. -/
theorem symPowerModel_spinRotU_one (N : ℕ) (θ φ : ℝ) (v : Fin (N + 1) → ℂ) :
    TauCeti.SU2.symPowerModel N
        ⟨(spinRotU 1 θ φ : Matrix (Fin 2) (Fin 2) ℂ),
          spinRotU_one_mem_specialUnitaryGroup θ φ⟩
        (spinToSymEquiv N v) =
      spinToSymEquiv N ((spinRotU N θ φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) *ᵥ v) := by
  have hSU2 : (⟨(spinRotU 1 θ φ : Matrix (Fin 2) (Fin 2) ℂ),
      spinRotU_one_mem_specialUnitaryGroup θ φ⟩ : TauCeti.SU2) =
      expPauliSU2 ![0, 0, 1] φ * expPauliSU2 ![0, 1, 0] θ * expPauliSU2 ![0, 0, 1] (-φ) := by
    apply Subtype.ext
    change (spinRotU 1 θ φ : Matrix (Fin 2) (Fin 2) ℂ) =
      (expPauliSU2 ![0, 0, 1] φ : _) * (expPauliSU2 ![0, 1, 0] θ : _) *
      (expPauliSU2 ![0, 0, 1] (-φ) : _)
    rw [coe_spinRotU, coe_expPauliSU2, coe_expPauliSU2, coe_expPauliSU2,
      ← two_smul_spinZ_one, ← two_smul_spinY_one]
    simp only [← Complex.coe_smul, smul_smul, Complex.ofReal_neg]
    rw [show (-φ : ℂ) * (-(Complex.I / 2) * 2) = Complex.I * (φ : ℂ) by ring,
      show (θ : ℂ) * (-(Complex.I / 2) * 2) = Complex.I * (-θ : ℂ) by ring,
      show (φ : ℂ) * (-(Complex.I / 2) * 2) = Complex.I * (-φ : ℂ) by ring]
  have hdotZ : spinDot N ![0, 0, 1] = spinZ N := by simp [spinDot_def]
  have hdotY : spinDot N ![0, 1, 0] = spinY N := by simp [spinDot_def]
  rw [hSU2, map_mul, map_mul]
  change TauCeti.SU2.symPowerModel N (expPauliSU2 ![0, 0, 1] φ)
      (TauCeti.SU2.symPowerModel N (expPauliSU2 ![0, 1, 0] θ)
        (TauCeti.SU2.symPowerModel N (expPauliSU2 ![0, 0, 1] (-φ)) (spinToSymEquiv N v))) = _
  rw [symPowerModel_expPauliSU2, symPowerModel_expPauliSU2, symPowerModel_expPauliSU2,
    hdotZ, hdotY, coe_spinRotU, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [show (-Complex.I * ((-φ : ℝ) : ℂ)) • spinZ N = (Complex.I * (φ : ℂ)) • spinZ N by
      simp only [Complex.ofReal_neg]; congr 1; ring,
    show (-Complex.I * (θ : ℂ)) • spinY N = (Complex.I * (-θ : ℂ)) • spinY N by congr 1; ring,
    show (-Complex.I * (φ : ℂ)) • spinZ N = (Complex.I * (-φ : ℂ)) • spinZ N by congr 1; ring]

end Papers.arxiv_2110_13024

end
