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

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2106_12069.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Transfer-Matrix Factorization of the NEGF Transmission and Green's Blocks

Site-pair block restructuring of `\tilde{\mathcal{G}}^{-1}(ω)` into a `2 × 2`-block tridiagonal
matrix, unconditional invertibility of `greenPi` and `tildeGInv` at nonzero frequencies (and all
frequencies under fixed boundary conditions), Pauli diagonalization of the `4 × 4` transfer
matrices, second-order recurrences `f_n^±` and `g_n^±`, characteristic denominator `F_n^±(ω)`,
factorization of `\mathcal{T}_N(ω)`, `-ω` band-swap and evenness symmetries, temperature-profile
transfer relations, and counterexamples to two sign/index errata under standard Lean axioms.

## Main declarations

- `chainSitePairEquiv`, `rotMat`, `MagneticChain.blockDynMatrix`,
  `MagneticChain.blockGreenMatrix`, `MagneticChain.greenBlock`, `MagneticChain.siteBlockA`,
  `greenBlock_eq`, `blockDynMatrix_entry`.
- `pauliY`, `pauliZ`, `diagUnitary`, `MagneticChain.aCoeff`, `MagneticChain.bCoeff`,
  `MagneticChain.omegaMat`, `MagneticChain.omegaLeft`, `MagneticChain.omegaRight`,
  `MagneticChain.transferProd`, `MagneticChain.recurF`, `MagneticChain.recurG`,
  `MagneticChain.blockP`, `MagneticChain.blockQ`, `MagneticChain.charDenom`.
- `MagneticChain.isUnit_greenPi_of_ne_zero`, `MagneticChain.isUnit_tildeGInv_of_ne_zero`,
  `MagneticChain.isUnit_greenPi_fixed`, `MagneticChain.isUnit_tildeGInv_fixed`.
- `greenBlock_prefix_fromCols`, `greenBlock_transferProd_eq`, `transferProd_eq_fromBlocks`,
  `greenBlock_last_mul_rotMat_charDenom`, `greenBlock_zero_zero_eq`, `charDenom_ne_zero`,
  `charDenom_ne_zero_of_ne_zero`, `greenOnePlus_zero_last_eq`,
  `greenOnePlus_zero_last_eq_of_ne_zero`, `greenTwoPlus_zero_last_eq`,
  `greenTwoPlus_zero_last_eq_of_ne_zero`, `transmissionCoeff_eq_charDenom`,
  `transmissionCoeff_eq_charDenom_of_ne_zero`.
- `MagneticChain.aCoeff_neg`, `MagneticChain.bCoeff_neg`, `MagneticChain.recurF_neg`,
  `MagneticChain.recurG_neg`, `MagneticChain.charDenom_neg`, `MagneticChain.norm_charDenom_neg`,
  `MagneticChain.transmissionCoeff_neg`.
- `greenBlock_temp_profile_fromCols`, `greenBlock_temp_profile_eqs`,
  `greenTwoPlus_asWritten_counterexample`, `tempProfileMatrix_asWritten_counterexample`.

## Source correspondence

`ordered_JStatPV7.tex` (`arXiv:2106.12069`, Section 3):
- `\eqref{Rjomega}`–`\eqref{mcG-G1G2}`: `blockDynMatrix`, `greenBlock_eq`, `siteBlockA`,
  `blockDynMatrix_entry`.
- `\eqref{Gstart}`–`\eqref{Gend}`, `\eqref{Gstart1}`–`\eqref{Gend1}`, `\eqref{gfprm}`,
  `\eqref{Omega}`, `\eqref{eq:aellb}`: `omegaMat`, `omegaLeft`, `omegaRight`, `transferProd`,
  `greenBlock_transferProd_eq`.
- `\eqref{f_N}`, `\eqref{Omega1}`: `diagUnitary`, `recurF`, `recurG`, `blockP`, `blockQ`,
  `transferProd_eq_fromBlocks`.
- `\eqref{G1Neq}`, `\eqref{G11eq}`, `\eqref{eq:FN}`, `\eqref{eq:exprCurrent}`: `charDenom`,
  `greenBlock_last_mul_rotMat_charDenom`, `greenBlock_zero_zero_eq`,
  `greenOnePlus_zero_last_eq_of_ne_zero`, `greenTwoPlus_zero_last_eq_of_ne_zero`,
  `transmissionCoeff_eq_charDenom_of_ne_zero`.
- Subsection "Temperature Profile" (lines 451–475): `greenBlock_prefix_fromCols`,
  `greenBlock_temp_profile_fromCols`, `greenBlock_temp_profile_eqs`.

## Formalization Notes

Two typographical discrepancies in `ordered_JStatPV7.tex` (`arXiv:2106.12069`, Section 3) are
documented and refuted on genuine positive-parameter chains:
1. Line 438 writes `[G_2^+]_{1,N} = -(1/(2i))((F_N^+)⁻¹ - (F_N^-)⁻¹)`; the true sign from
   `\eqref{mcG-G1G2}` and `\eqref{G1Neq}` is `+` (`greenTwoPlus_zero_last_eq_of_ne_zero`),
   refuted on `MagneticChain.uniform 2 1 1 1 1 1 .fixed` at `ω = 1`
   (`greenTwoPlus_asWritten_counterexample`).
2. Line 467 writes `-k P_{ℓ-1} - i γ ω Q_{ℓ+1}` in the `(2,1)` block of `\Pi_ℓ \Omega_R`; the
   true block is `-k P_{ℓ-1} - i γ ω Q_{ℓ-1}` (`greenBlock_temp_profile_fromCols`), refuted on
   `MagneticChain.uniform 3 1 1 1 1 1 .fixed` at `ω = 1, l = 1`
   (`tempProfileMatrix_asWritten_counterexample`).
-/

public section

namespace Papers.arxiv_2106_12069

open scoped Matrix

/-! ### 1. Site-Pair Block Restructuring and Rotation Matrices -/

/-- Reindexing equivalence grouping `(x_n, y_n)` components at each site `n : Fin N`. -/
def chainSitePairEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin N × Fin 2 where
  toFun
    | .inl i => (i, 0)
    | .inr i => (i, 1)
  invFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  left_inv x := by cases x <;> simp
  right_inv p := by rcases p with ⟨i, a⟩; fin_cases a <;> simp

@[simp, grind =] theorem chainSitePairEquiv_apply_inl (N : ℕ) (i : Fin N) :
    chainSitePairEquiv N (.inl i) = (i, 0) := by rfl
@[simp, grind =] theorem chainSitePairEquiv_apply_inr (N : ℕ) (i : Fin N) :
    chainSitePairEquiv N (.inr i) = (i, 1) := by rfl
@[simp, grind =] theorem chainSitePairEquiv_symm_zero (N : ℕ) (i : Fin N) :
    (chainSitePairEquiv N).symm (i, 0) = .inl i := by rfl
@[simp, grind =] theorem chainSitePairEquiv_symm_one (N : ℕ) (i : Fin N) :
    (chainSitePairEquiv N).symm (i, 1) = .inr i := by rfl

/-- `2 × 2` skew-rotation matrix `[[u, v], [-v, u]]`. -/
noncomputable def rotMat (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | 0, 0 => u | 0, 1 => v | 1, 0 => -v | 1, 1 => u

theorem rotMat_def (u v : ℂ) : rotMat u v = Matrix.of fun a b ↦ match a, b with
    | 0, 0 => u | 0, 1 => v | 1, 0 => -v | 1, 1 => u := by rfl
@[simp, grind =] theorem rotMat_zero_zero (u v : ℂ) : rotMat u v 0 0 = u := by rfl
@[simp, grind =] theorem rotMat_zero_one (u v : ℂ) : rotMat u v 0 1 = v := by rfl
@[simp, grind =] theorem rotMat_one_zero (u v : ℂ) : rotMat u v 1 0 = -v := by rfl
@[simp, grind =] theorem rotMat_one_one (u v : ℂ) : rotMat u v 1 1 = u := by rfl
@[simp, grind =] theorem rotMat_one : rotMat 1 0 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp
@[simp, grind =] theorem rotMat_zero : rotMat 0 0 = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp
@[simp, grind =] theorem rotMat_add (u₁ v₁ u₂ v₂ : ℂ) :
    rotMat u₁ v₁ + rotMat u₂ v₂ = rotMat (u₁ + u₂) (v₁ + v₂) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp; ring
@[simp, grind =] theorem rotMat_sub (u₁ v₁ u₂ v₂ : ℂ) :
    rotMat u₁ v₁ - rotMat u₂ v₂ = rotMat (u₁ - u₂) (v₁ - v₂) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp; ring
@[simp, grind =] theorem rotMat_smul (c u v : ℂ) :
    c • rotMat u v = rotMat (c * u) (c * v) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp
@[simp, grind =] theorem rotMat_neg (u v : ℂ) :
    -rotMat u v = rotMat (-u) (-v) := by ext a b; fin_cases a <;> fin_cases b <;> simp
@[simp, grind =] theorem rotMat_mul (u₁ v₁ u₂ v₂ : ℂ) :
    rotMat u₁ v₁ * rotMat u₂ v₂ = rotMat (u₁ * u₂ - v₁ * v₂) (u₁ * v₂ + v₁ * u₂) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma rotMat_mul_eq_one_entries {a b u v : ℂ} (h : rotMat a b * rotMat u v = 1) :
    u + Complex.I * v ≠ 0 ∧ u - Complex.I * v ≠ 0 ∧
      a = (1 / 2 : ℂ) * ((u + Complex.I * v)⁻¹ + (u - Complex.I * v)⁻¹) ∧
      b = (1 / (2 * Complex.I)) * ((u + Complex.I * v)⁻¹ - (u - Complex.I * v)⁻¹) := by
  have h00 : a * u - b * v = 1 := by simpa using congrFun (congrFun h 0) 0
  have h01 : a * v + b * u = 0 := by simpa using congrFun (congrFun h 0) 1
  have hp : (a + Complex.I * b) * (u + Complex.I * v) = 1 := by
    linear_combination h00 + Complex.I * h01 + (b * v) * Complex.I_sq
  have hm : (a - Complex.I * b) * (u - Complex.I * v) = 1 := by
    linear_combination h00 - Complex.I * h01 + (b * v) * Complex.I_sq
  have ha1 : a + Complex.I * b = (u + Complex.I * v)⁻¹ := eq_inv_of_mul_eq_one_left hp
  have ha2 : a - Complex.I * b = (u - Complex.I * v)⁻¹ := eq_inv_of_mul_eq_one_left hm
  refine ⟨right_ne_zero_of_mul_eq_one hp, right_ne_zero_of_mul_eq_one hm,
    by linear_combination (1 / 2 : ℂ) * ha1 + (1 / 2 : ℂ) * ha2, ?_⟩
  have hsub : 2 * Complex.I * b = (u + Complex.I * v)⁻¹ - (u - Complex.I * v)⁻¹ := by
    linear_combination ha1 - ha2
  rw [← hsub]; field_simp [Complex.I_ne_zero]

/-- Block-tridiagonal site-pair reindexing `\mathcal{G}^{-1}(ω)` of `C.tildeGInv ω`. -/
noncomputable def MagneticChain.blockDynMatrix (C : MagneticChain) (ω : ℝ) :
    Matrix (Fin C.N × Fin 2) (Fin C.N × Fin 2) ℂ :=
  Matrix.reindex (chainSitePairEquiv C.N) (chainSitePairEquiv C.N) (C.tildeGInv ω)

theorem MagneticChain.blockDynMatrix_def (C : MagneticChain) (ω : ℝ) : C.blockDynMatrix ω =
    Matrix.reindex (chainSitePairEquiv C.N) (chainSitePairEquiv C.N) (C.tildeGInv ω) := by rfl
@[simp, grind =] theorem MagneticChain.blockDynMatrix_apply (C : MagneticChain) (ω : ℝ)
    (p q : Fin C.N × Fin 2) : C.blockDynMatrix ω p q =
      C.tildeGInv ω ((chainSitePairEquiv C.N).symm p) ((chainSitePairEquiv C.N).symm q) := by rfl

/-- Invertibility equivalence `IsUnit (C.blockDynMatrix ω) ↔ IsUnit (C.tildeGInv ω)`. -/
theorem isUnit_blockDynMatrix_iff (C : MagneticChain) (ω : ℝ) :
    IsUnit (C.blockDynMatrix ω) ↔ IsUnit (C.tildeGInv ω) := by
  rw [MagneticChain.blockDynMatrix_def]
  let e := Matrix.reindexAlgEquiv ℂ ℂ (chainSitePairEquiv C.N)
  change IsUnit (e (C.tildeGInv ω)) ↔ IsUnit (C.tildeGInv ω)
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨e.symm u, e.symm ↑u⁻¹, by rw [← map_mul, u.mul_inv, map_one],
      by rw [← map_mul, u.inv_mul, map_one]⟩, by dsimp; rw [hu, e.symm_apply_apply]⟩,
    fun ⟨u, hu⟩ ↦ ⟨⟨e u, e ↑u⁻¹, by rw [← map_mul, u.mul_inv, map_one],
      by rw [← map_mul, u.inv_mul, map_one]⟩, by dsimp; rw [hu]⟩⟩

/-- Inverse site-pair Green's matrix `\mathcal{G}(ω) = (\mathcal{G}^{-1}(ω))⁻¹`. -/
noncomputable def MagneticChain.blockGreenMatrix (C : MagneticChain) (ω : ℝ) :
    Matrix (Fin C.N × Fin 2) (Fin C.N × Fin 2) ℂ := (C.blockDynMatrix ω)⁻¹

theorem MagneticChain.blockGreenMatrix_def (C : MagneticChain) (ω : ℝ) :
    C.blockGreenMatrix ω = (C.blockDynMatrix ω)⁻¹ := by rfl
@[simp, grind =] theorem MagneticChain.blockGreenMatrix_apply (C : MagneticChain) (ω : ℝ)
    (p q : Fin C.N × Fin 2) : C.blockGreenMatrix ω p q = (C.blockDynMatrix ω)⁻¹ p q := by rfl

/-- Site-pair reindexing commutes with matrix inversion. -/
theorem MagneticChain.blockGreenMatrix_eq_reindex (C : MagneticChain) (ω : ℝ) :
    C.blockGreenMatrix ω =
      Matrix.reindex (chainSitePairEquiv C.N) (chainSitePairEquiv C.N) (C.tildeG ω) := by
  rw [blockGreenMatrix_def, blockDynMatrix_def, tildeG_def, Matrix.inv_reindex]

/-- The `2 × 2` Green's function block `[\mathcal{G}(ω)]_{n, l}` between
sites `n, l : Fin C.N`. -/
noncomputable def MagneticChain.greenBlock (C : MagneticChain) (ω : ℝ) (n l : Fin C.N) :
    Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ C.blockGreenMatrix ω (n, a) (l, b)

theorem MagneticChain.greenBlock_def (C : MagneticChain) (ω : ℝ) (n l : Fin C.N) :
    C.greenBlock ω n l = Matrix.of fun a b ↦ C.blockGreenMatrix ω (n, a) (l, b) := by rfl
@[simp, grind =] theorem MagneticChain.greenBlock_apply (C : MagneticChain) (ω : ℝ)
    (n l : Fin C.N) (a b : Fin 2) :
    C.greenBlock ω n l a b = C.blockGreenMatrix ω (n, a) (l, b) := by rfl

private lemma tildeG_comm_symplectic (C : MagneticChain) (ω : ℝ) :
    let J : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℂ := Matrix.fromBlocks 0 1 (-1) 0
    J * C.tildeG ω = C.tildeG ω * J := by
  intro J
  by_cases hInv : IsUnit (C.tildeGInv ω)
  · have hDet : IsUnit (C.tildeGInv ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
    have hL : C.tildeG ω * C.tildeGInv ω = 1 :=
      MagneticChain.tildeG_def C ω ▸ Matrix.nonsing_inv_mul _ hDet
    have hR : C.tildeGInv ω * C.tildeG ω = 1 :=
      MagneticChain.tildeG_def C ω ▸ Matrix.mul_nonsing_inv _ hDet
    have hComm : C.tildeGInv ω * J = J * C.tildeGInv ω := by
      rw [MagneticChain.tildeGInv_def]; simp [J, Matrix.fromBlocks_multiply]
    calc J * C.tildeG ω = (C.tildeG ω * C.tildeGInv ω) * J * C.tildeG ω := by rw [hL, one_mul]
      _ = C.tildeG ω * (J * C.tildeGInv ω) * C.tildeG ω := by
        simp only [Matrix.mul_assoc, hComm]
      _ = C.tildeG ω * J := by simp only [Matrix.mul_assoc, hR, mul_one]
  · have hDet : ¬IsUnit (C.tildeGInv ω).det := by rwa [← Matrix.isUnit_iff_isUnit_det]
    have hZ : C.tildeG ω = 0 := by
      rw [MagneticChain.tildeG_def, Matrix.inv_def, Ring.inverse_non_unit _ hDet, zero_smul]
    simp [hZ]

/-- Block structure of `[\mathcal{G}(ω)]_{n, l}` from symplectic commutation of
`\tilde{\mathcal{G}}`. -/
theorem greenBlock_eq (C : MagneticChain) (ω : ℝ) (n l : Fin C.N) :
    C.greenBlock ω n l = rotMat (C.greenOnePlus ω n l) (C.greenTwoPlus ω n l) := by
  have hComm := tildeG_comm_symplectic C ω
  have hEq : Matrix.fromBlocks (C.tildeG ω).toBlocks₂₁ (C.tildeG ω).toBlocks₂₂
      (-(C.tildeG ω).toBlocks₁₁) (-(C.tildeG ω).toBlocks₁₂) =
      Matrix.fromBlocks (-(C.tildeG ω).toBlocks₁₂) (C.tildeG ω).toBlocks₁₁
      (-(C.tildeG ω).toBlocks₂₂) (C.tildeG ω).toBlocks₂₁ := by
    have h1 := hComm; rw [← Matrix.fromBlocks_toBlocks (C.tildeG ω)] at h1
    simpa [Matrix.fromBlocks_multiply] using h1
  have h21 : (C.tildeG ω).toBlocks₂₁ = -(C.tildeG ω).toBlocks₁₂ := by
    simpa using congrArg Matrix.toBlocks₁₁ hEq
  have h22 : (C.tildeG ω).toBlocks₂₂ = (C.tildeG ω).toBlocks₁₁ := by
    simpa using congrArg Matrix.toBlocks₁₂ hEq
  ext a b
  rw [MagneticChain.greenBlock_apply, MagneticChain.blockGreenMatrix_eq_reindex,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  fin_cases a <;> fin_cases b
  · simp [MagneticChain.greenOnePlus_apply]
  · simp [MagneticChain.greenTwoPlus_apply]
  · simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, MagneticChain.greenTwoPlus_apply] using
      congrFun (congrFun h21 n) l
  · simpa [Matrix.toBlocks₂₂, Matrix.toBlocks₁₁, MagneticChain.greenOnePlus_apply] using
      congrFun (congrFun h22 n) l

/-- On-site `2 × 2` dynamical matrix `A_l(ω)` without boundary reservoir damping. -/
noncomputable def MagneticChain.siteBlockA (C : MagneticChain) (ω : ℝ) (l : Fin C.N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  rotMat (-C.m * ω ^ 2 + boundaryCoeff C.bc C.N l * C.k) (-Complex.I * ω * C.e * C.B l)

theorem MagneticChain.siteBlockA_def (C : MagneticChain) (ω : ℝ) (l : Fin C.N) :
    C.siteBlockA ω l =
      rotMat (-C.m * ω ^ 2 + boundaryCoeff C.bc C.N l * C.k) (-Complex.I * ω * C.e * C.B l) := by
  rfl
@[simp, grind =] theorem MagneticChain.siteBlockA_apply (C : MagneticChain) (ω : ℝ) (l : Fin C.N)
    (a b : Fin 2) : C.siteBlockA ω l a b =
      rotMat (-C.m * ω ^ 2 + boundaryCoeff C.bc C.N l * C.k)
        (-Complex.I * ω * C.e * C.B l) a b := by rfl

private def siteSubblock {N : ℕ} (M : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)
    (n l : Fin N) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ M (n, a) (l, b)

private lemma siteSubblock_mul {N : ℕ} (A B : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)
    (n l : Fin N) :
    siteSubblock (A * B) n l = ∑ m : Fin N, siteSubblock A n m * siteSubblock B m l := by
  ext a b
  simp [siteSubblock, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sum_apply]

private lemma greenPi_apply_of_ne (C : MagneticChain) (ω : ℝ) {i j : Fin C.N} (hij : i ≠ j) :
    C.greenPi ω i j =
      if i.1 + 1 = j.1 then (-C.k : ℂ) else if j.1 + 1 = i.1 then (-C.k : ℂ) else 0 := by
  have hN : 0 < C.N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  simp [MagneticChain.greenPi_apply, hij, stiffnessMatrix_apply, bathDampingMatrix_apply, hN,
    show ¬(i = ⟨0, hN⟩ ∧ j = ⟨0, hN⟩) from fun h ↦ hij (h.1.trans h.2.symm),
    show ¬(i = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ ∧
      j = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩) from fun h ↦ hij (h.1.trans h.2.symm)]
  split_ifs <;> simp

private lemma siteSubblock_blockDynMatrix (C : MagneticChain) (ω : ℝ) (n l : Fin C.N) :
    siteSubblock (C.blockDynMatrix ω) n l =
      (if n = l then C.siteBlockA ω n +
          ((if n.1 = 0 then Complex.I * C.γ * ω else 0) +
            if n.1 + 1 = C.N then Complex.I * C.γ * ω else 0) • 1 else 0) +
        (if n.1 + 1 = l.1 then (-C.k : ℂ) • 1 else 0) +
        (if l.1 + 1 = n.1 then (-C.k : ℂ) • 1 else 0) := by
  have hN : 0 < C.N := Nat.lt_of_le_of_lt (Nat.zero_le _) n.2
  have hSub :
      siteSubblock (C.blockDynMatrix ω) n l = rotMat (C.greenPi ω n l) (C.greenK ω n l) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [siteSubblock, MagneticChain.blockDynMatrix_apply, MagneticChain.tildeGInv_def]
  rw [hSub]
  by_cases hnl : n = l
  · subst hnl
    have h0 : (n = ⟨0, hN⟩) ↔ n.1 = 0 := Fin.ext_iff
    have h1 : (n = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩) ↔ n.1 + 1 = C.N := by
      rw [Fin.ext_iff]; dsimp; omega
    simp only [↓reduceIte, show n.1 + 1 ≠ n.1 by omega, add_zero, MagneticChain.siteBlockA_def,
      ← rotMat_one, MagneticChain.greenPi_apply, MagneticChain.greenK_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, mul_one, smul_eq_mul, Matrix.map_apply,
      stiffnessMatrix_apply, bathDampingMatrix_apply, hN, dite_true, magneticCouplingMatrix_apply,
      and_self, h0, h1, mul_zero, rotMat_smul, rotMat_add]
    congr 1 <;> [split_ifs <;> (push_cast; ring); (push_cast; ring)]
  · rw [greenPi_apply_of_ne C ω hnl, show C.greenK ω n l = 0 by
      simp [MagneticChain.greenK_apply, magneticCouplingMatrix_apply, hnl]]
    by_cases h1 : n.1 + 1 = l.1
    · simp only [hnl, ↓reduceIte, h1, show l.1 + 1 ≠ n.1 by omega, zero_add, add_zero]
      ext a b; fin_cases a <;> fin_cases b <;> simp
    · by_cases h2 : l.1 + 1 = n.1
      · simp only [hnl, ↓reduceIte, h1, h2, zero_add]
        ext a b; fin_cases a <;> fin_cases b <;> simp
      · simp [hnl, h1, h2]

/-- Entrywise `2 × 2` block-tridiagonal formula for `C.blockDynMatrix ω`. -/
theorem blockDynMatrix_entry (C : MagneticChain) (ω : ℝ) (n l : Fin C.N) (a b : Fin 2) :
    C.blockDynMatrix ω (n, a) (l, b) =
      ((if n = l then C.siteBlockA ω n +
          ((if n.1 = 0 then Complex.I * C.γ * ω else 0) +
            if n.1 + 1 = C.N then Complex.I * C.γ * ω else 0) • 1 else 0) +
        (if n.1 + 1 = l.1 then (-C.k : ℂ) • 1 else 0) +
        (if l.1 + 1 = n.1 then (-C.k : ℂ) • 1 else 0)) a b := by
  simpa [siteSubblock] using congrFun (congrFun (siteSubblock_blockDynMatrix C ω n l) a) b

/-! ### 2. Pauli Diagonalization, Transfer Matrices, and Recurrences -/

/-- Second Pauli matrix `σ^y = [[0, -i], [i, 0]]`. -/
noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | 0, 0 => 0 | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0

theorem pauliY_def : pauliY = Matrix.of fun a b ↦ match a, b with
    | 0, 0 => 0 | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0 := by rfl
@[simp, grind =] theorem pauliY_apply (a b : Fin 2) : pauliY a b = match a, b with
    | 0, 0 => 0 | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0 := by rfl

/-- Third Pauli matrix `σ^z = [[1, 0], [0, -1]]`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1

theorem pauliZ_def : pauliZ = Matrix.of fun a b ↦ match a, b with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by rfl
@[simp, grind =] theorem pauliZ_apply (a b : Fin 2) : pauliZ a b = match a, b with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by rfl

/-- Unitary matrix `U = (1 / √2) [[i, 1], [-i, 1]]` satisfying `Uᴴ σ^z U = σ^y`. -/
noncomputable def diagUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • Matrix.of fun (a b : Fin 2) ↦ match a, b with
    | 0, 0 => Complex.I | 0, 1 => 1 | 1, 0 => -Complex.I | 1, 1 => 1

theorem diagUnitary_def : diagUnitary = (Real.sqrt 2 : ℂ)⁻¹ •
    Matrix.of fun (a b : Fin 2) ↦ match a, b with
      | 0, 0 => Complex.I | 0, 1 => 1 | 1, 0 => -Complex.I | 1, 1 => 1 := by rfl
@[simp, grind =] theorem diagUnitary_apply (a b : Fin 2) :
    diagUnitary a b = (Real.sqrt 2 : ℂ)⁻¹ * (match a, b with
      | 0, 0 => Complex.I | 0, 1 => 1 | 1, 0 => -Complex.I | 1, 1 => 1) := by rfl

private lemma sq_sqrt_two_complex : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

/-- `Uᴴ * U = 1`. -/
theorem diagUnitary_conjTranspose_mul_self : diagUnitaryᴴ * diagUnitary = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
    Complex.conj_ofReal] <;> ring_nf <;> simp [sq_sqrt_two_complex]

/-- `U * Uᴴ = 1`. -/
theorem diagUnitary_mul_conjTranspose_self : diagUnitary * diagUnitaryᴴ = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
    Complex.conj_ofReal] <;> ring_nf <;> simp [sq_sqrt_two_complex] <;> norm_num

/-- `Uᴴ * σ^z * U = σ^y`. -/
theorem diagUnitary_conjTranspose_mul_pauliZ_mul :
    diagUnitaryᴴ * pauliZ * diagUnitary = pauliY := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
    Complex.conj_ofReal] <;> ring_nf <;> simp [sq_sqrt_two_complex] <;> ring

private def diag2 (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ match a, b with | 0, 0 => u | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => v

private lemma diag2_one : diag2 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]
private lemma diag2_zero : diag2 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]
private lemma diag2_add (u₁ v₁ u₂ v₂ : ℂ) :
    diag2 u₁ v₁ + diag2 u₂ v₂ = diag2 (u₁ + u₂) (v₁ + v₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]
private lemma diag2_neg (u v : ℂ) : -diag2 u v = diag2 (-u) (-v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]
private lemma diag2_eq_smul (a b : ℂ) :
    a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • pauliZ = diag2 (a + b) (a - b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, sub_eq_add_neg]

private lemma diag2_mul (u₁ v₁ u₂ v₂ : ℂ) :
    diag2 u₁ v₁ * diag2 u₂ v₂ = diag2 (u₁ * u₂) (v₁ * v₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagUnitary_conjTranspose_mul_diag2_mul (u v : ℂ) :
    diagUnitaryᴴ * diag2 u v * diagUnitary =
      rotMat ((u + v) / 2) ((u - v) / (2 * Complex.I)) := by
  have h : diag2 u v = ((u + v) / 2) • 1 + ((u - v) / 2) • pauliZ := by
    rw [diag2_eq_smul]; congr 1 <;> ring
  rw [h, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, diagUnitary_conjTranspose_mul_self,
    diagUnitary_conjTranspose_mul_pauliZ_mul]
  ext a b; fin_cases a <;> fin_cases b <;> simp <;>
    field_simp [Complex.I_ne_zero] <;> ring_nf <;> simp [sub_eq_add_neg]

/-- Dimensionless diagonal coefficient `a_n(ω) = (-m ω² + c_n k) / k` at 0-indexed site `n`. -/
noncomputable def MagneticChain.aCoeff (C : MagneticChain) (ω : ℝ) (n : ℕ) : ℝ :=
  if hn : n < C.N then (-C.m * ω ^ 2 + boundaryCoeff C.bc C.N ⟨n, hn⟩ * C.k) / C.k else 0

theorem MagneticChain.aCoeff_def (C : MagneticChain) (ω : ℝ) (n : ℕ) : C.aCoeff ω n =
    if hn : n < C.N then (-C.m * ω ^ 2 + boundaryCoeff C.bc C.N ⟨n, hn⟩ * C.k) / C.k
    else 0 := by rfl
@[simp, grind =] theorem MagneticChain.aCoeff_lt (C : MagneticChain) (ω : ℝ) {n : ℕ}
    (hn : n < C.N) :
    C.aCoeff ω n = (-C.m * ω ^ 2 + boundaryCoeff C.bc C.N ⟨n, hn⟩ * C.k) / C.k := by
  simp [aCoeff_def, hn]
@[simp, grind =] theorem MagneticChain.aCoeff_ge (C : MagneticChain) (ω : ℝ) {n : ℕ}
    (hn : C.N ≤ n) : C.aCoeff ω n = 0 := by simp [aCoeff_def, show ¬n < C.N by omega]

/-- Dimensionless magnetic coefficient `b_n(ω) = ω e B_n / k` at 0-indexed site `n`. -/
noncomputable def MagneticChain.bCoeff (C : MagneticChain) (ω : ℝ) (n : ℕ) : ℝ :=
  if hn : n < C.N then ω * C.e * C.B ⟨n, hn⟩ / C.k else 0

theorem MagneticChain.bCoeff_def (C : MagneticChain) (ω : ℝ) (n : ℕ) :
    C.bCoeff ω n = if hn : n < C.N then ω * C.e * C.B ⟨n, hn⟩ / C.k else 0 := by rfl
@[simp, grind =] theorem MagneticChain.bCoeff_lt (C : MagneticChain) (ω : ℝ) {n : ℕ}
    (hn : n < C.N) : C.bCoeff ω n = ω * C.e * C.B ⟨n, hn⟩ / C.k := by
  simp [bCoeff_def, hn]
@[simp, grind =] theorem MagneticChain.bCoeff_ge (C : MagneticChain) (ω : ℝ) {n : ℕ}
    (hn : C.N ≤ n) : C.bCoeff ω n = 0 := by simp [bCoeff_def, show ¬n < C.N by omega]

private lemma inv_k_smul_siteBlockA_eq (C : MagneticChain) (ω : ℝ) (hk : C.k ≠ 0)
    (l : Fin C.N) :
    (C.k⁻¹ : ℂ) • C.siteBlockA ω l =
      (C.aCoeff ω l.1 : ℂ) • 1 + (C.bCoeff ω l.1 : ℂ) • pauliY := by
  rw [MagneticChain.aCoeff_lt C ω l.2, MagneticChain.bCoeff_lt C ω l.2]
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> field_simp [hk]

/-- Single-site `4 × 4` transfer matrix `Ω_l = [[k⁻¹ A_l, I_2], [-I_2, 0]]`. -/
noncomputable def MagneticChain.omegaMat (C : MagneticChain) (ω : ℝ) (l : Fin C.N) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks ((C.k⁻¹ : ℂ) • C.siteBlockA ω l) 1 (-1) 0

theorem MagneticChain.omegaMat_def (C : MagneticChain) (ω : ℝ) (l : Fin C.N) :
    C.omegaMat ω l = Matrix.fromBlocks ((C.k⁻¹ : ℂ) • C.siteBlockA ω l) 1 (-1) 0 := by rfl
@[simp, grind =] theorem MagneticChain.omegaMat_toBlocks₁₁ (C : MagneticChain) (ω : ℝ)
    (l : Fin C.N) : (C.omegaMat ω l).toBlocks₁₁ = (C.k⁻¹ : ℂ) • C.siteBlockA ω l := by rfl
@[simp, grind =] theorem MagneticChain.omegaMat_toBlocks₁₂ (C : MagneticChain) (ω : ℝ)
    (l : Fin C.N) : (C.omegaMat ω l).toBlocks₁₂ = 1 := by rfl
@[simp, grind =] theorem MagneticChain.omegaMat_toBlocks₂₁ (C : MagneticChain) (ω : ℝ)
    (l : Fin C.N) : (C.omegaMat ω l).toBlocks₂₁ = -1 := by rfl
@[simp, grind =] theorem MagneticChain.omegaMat_toBlocks₂₂ (C : MagneticChain) (ω : ℝ)
    (l : Fin C.N) : (C.omegaMat ω l).toBlocks₂₂ = 0 := by rfl

/-- Left boundary `4 × 4` matrix `Ω_L = [[I_2, -(i γ ω / k) I_2], [0, 0]]`. -/
noncomputable def MagneticChain.omegaLeft (C : MagneticChain) (ω : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 1 ((-Complex.I * C.γ * ω / C.k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0

theorem MagneticChain.omegaLeft_def (C : MagneticChain) (ω : ℝ) : C.omegaLeft ω =
    Matrix.fromBlocks 1 ((-Complex.I * C.γ * ω / C.k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 := by
  rfl
@[simp, grind =] theorem MagneticChain.omegaLeft_toBlocks₁₁ (C : MagneticChain) (ω : ℝ) :
    (C.omegaLeft ω).toBlocks₁₁ = 1 := by rfl
@[simp, grind =] theorem MagneticChain.omegaLeft_toBlocks₁₂ (C : MagneticChain) (ω : ℝ) :
    (C.omegaLeft ω).toBlocks₁₂ =
      (-Complex.I * C.γ * ω / C.k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl
@[simp, grind =] theorem MagneticChain.omegaLeft_toBlocks₂₁ (C : MagneticChain) (ω : ℝ) :
    (C.omegaLeft ω).toBlocks₂₁ = 0 := by rfl
@[simp, grind =] theorem MagneticChain.omegaLeft_toBlocks₂₂ (C : MagneticChain) (ω : ℝ) :
    (C.omegaLeft ω).toBlocks₂₂ = 0 := by rfl

/-- Right boundary `4 × 4` matrix `Ω_R = [[k I_2, 0], [i γ ω I_2, I_2]]`. -/
noncomputable def MagneticChain.omegaRight (C : MagneticChain) (ω : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks ((C.k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0
    ((Complex.I * C.γ * ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1

theorem MagneticChain.omegaRight_def (C : MagneticChain) (ω : ℝ) : C.omegaRight ω =
    Matrix.fromBlocks ((C.k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0
      ((Complex.I * C.γ * ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 := by rfl
@[simp, grind =] theorem MagneticChain.omegaRight_toBlocks₁₁ (C : MagneticChain) (ω : ℝ) :
    (C.omegaRight ω).toBlocks₁₁ = (C.k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl
@[simp, grind =] theorem MagneticChain.omegaRight_toBlocks₁₂ (C : MagneticChain) (ω : ℝ) :
    (C.omegaRight ω).toBlocks₁₂ = 0 := by rfl
@[simp, grind =] theorem MagneticChain.omegaRight_toBlocks₂₁ (C : MagneticChain) (ω : ℝ) :
    (C.omegaRight ω).toBlocks₂₁ =
      (Complex.I * C.γ * ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl
@[simp, grind =] theorem MagneticChain.omegaRight_toBlocks₂₂ (C : MagneticChain) (ω : ℝ) :
    (C.omegaRight ω).toBlocks₂₂ = 1 := by rfl

/-- Right-to-left transfer product `Π_n = Ω_n ⋯ Ω_1` (`transferProd C ω 0 = 1`). -/
noncomputable def MagneticChain.transferProd (C : MagneticChain) (ω : ℝ) :
    ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | 0 => 1
  | n + 1 => (if hn : n < C.N then C.omegaMat ω ⟨n, hn⟩ else 1) * C.transferProd ω n

@[simp, grind =] theorem MagneticChain.transferProd_zero (C : MagneticChain) (ω : ℝ) :
    C.transferProd ω 0 = 1 := by rfl
theorem MagneticChain.transferProd_succ (C : MagneticChain) (ω : ℝ) (n : ℕ) :
    C.transferProd ω (n + 1) =
      (if hn : n < C.N then C.omegaMat ω ⟨n, hn⟩ else 1) * C.transferProd ω n := by rfl
@[simp, grind =] theorem MagneticChain.transferProd_succ_of_lt (C : MagneticChain) (ω : ℝ)
    {n : ℕ} (hn : n < C.N) :
    C.transferProd ω (n + 1) = C.omegaMat ω ⟨n, hn⟩ * C.transferProd ω n := by
  simp [transferProd_succ, hn]
@[simp, grind =] theorem MagneticChain.transferProd_succ_of_ge (C : MagneticChain) (ω : ℝ)
    {n : ℕ} (hn : C.N ≤ n) :
    C.transferProd ω (n + 1) = C.transferProd ω n := by
  simp [transferProd_succ, show ¬n < C.N by omega]

/-- Real second-order recurrence `f_n^±` (`f_0^± = 1`, `f_1^± = a_0 ± b_0`). -/
noncomputable def MagneticChain.recurF (C : MagneticChain) (ω : ℝ) (s : Bool) : ℕ → ℝ
  | 0 => 1
  | 1 => C.aCoeff ω 0 + (if s then 1 else -1) * C.bCoeff ω 0
  | n + 2 => (C.aCoeff ω (n + 1) + (if s then 1 else -1) * C.bCoeff ω (n + 1)) *
      C.recurF ω s (n + 1) - C.recurF ω s n

@[simp, grind =] theorem MagneticChain.recurF_zero (C : MagneticChain) (ω : ℝ) (s : Bool) :
    C.recurF ω s 0 = 1 := by rfl
@[simp, grind =] theorem MagneticChain.recurF_one (C : MagneticChain) (ω : ℝ) (s : Bool) :
    C.recurF ω s 1 = C.aCoeff ω 0 + (if s then 1 else -1) * C.bCoeff ω 0 := by rfl
@[simp, grind =] theorem MagneticChain.recurF_succ_succ (C : MagneticChain) (ω : ℝ) (s : Bool)
    (n : ℕ) : C.recurF ω s (n + 2) =
      (C.aCoeff ω (n + 1) + (if s then 1 else -1) * C.bCoeff ω (n + 1)) *
        C.recurF ω s (n + 1) - C.recurF ω s n := by rfl

/-- Real second-order recurrence `g_n^±` (`g_0^± = 0`, `g_1^± = 1`). -/
noncomputable def MagneticChain.recurG (C : MagneticChain) (ω : ℝ) (s : Bool) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => (C.aCoeff ω (n + 1) + (if s then 1 else -1) * C.bCoeff ω (n + 1)) *
      C.recurG ω s (n + 1) - C.recurG ω s n

@[simp, grind =] theorem MagneticChain.recurG_zero (C : MagneticChain) (ω : ℝ) (s : Bool) :
    C.recurG ω s 0 = 0 := by rfl
@[simp, grind =] theorem MagneticChain.recurG_one (C : MagneticChain) (ω : ℝ) (s : Bool) :
    C.recurG ω s 1 = 1 := by rfl
@[simp, grind =] theorem MagneticChain.recurG_succ_succ (C : MagneticChain) (ω : ℝ) (s : Bool)
    (n : ℕ) : C.recurG ω s (n + 2) =
      (C.aCoeff ω (n + 1) + (if s then 1 else -1) * C.bCoeff ω (n + 1)) *
        C.recurG ω s (n + 1) - C.recurG ω s n := by rfl

/-- `2 × 2` rotation block `P_n` constructed from `f_n^±`. -/
noncomputable def MagneticChain.blockP (C : MagneticChain) (ω : ℝ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  rotMat (((C.recurF ω true n : ℂ) + C.recurF ω false n) / 2)
    (((C.recurF ω true n : ℂ) - C.recurF ω false n) / (2 * Complex.I))

theorem MagneticChain.blockP_def (C : MagneticChain) (ω : ℝ) (n : ℕ) : C.blockP ω n =
    rotMat (((C.recurF ω true n : ℂ) + C.recurF ω false n) / 2)
      (((C.recurF ω true n : ℂ) - C.recurF ω false n) / (2 * Complex.I)) := by rfl
@[simp, grind =] theorem MagneticChain.blockP_apply (C : MagneticChain) (ω : ℝ) (n : ℕ)
    (a b : Fin 2) : C.blockP ω n a b =
      rotMat (((C.recurF ω true n : ℂ) + C.recurF ω false n) / 2)
        (((C.recurF ω true n : ℂ) - C.recurF ω false n) / (2 * Complex.I)) a b := by rfl
@[simp, grind =] theorem MagneticChain.blockP_zero (C : MagneticChain) (ω : ℝ) :
    C.blockP ω 0 = 1 := by rw [blockP_def]; simp

/-- `2 × 2` rotation block `Q_n` constructed from `g_n^±`. -/
noncomputable def MagneticChain.blockQ (C : MagneticChain) (ω : ℝ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  rotMat (((C.recurG ω true n : ℂ) + C.recurG ω false n) / 2)
    (((C.recurG ω true n : ℂ) - C.recurG ω false n) / (2 * Complex.I))

theorem MagneticChain.blockQ_def (C : MagneticChain) (ω : ℝ) (n : ℕ) : C.blockQ ω n =
    rotMat (((C.recurG ω true n : ℂ) + C.recurG ω false n) / 2)
      (((C.recurG ω true n : ℂ) - C.recurG ω false n) / (2 * Complex.I)) := by rfl
@[simp, grind =] theorem MagneticChain.blockQ_apply (C : MagneticChain) (ω : ℝ) (n : ℕ)
    (a b : Fin 2) : C.blockQ ω n a b =
      rotMat (((C.recurG ω true n : ℂ) + C.recurG ω false n) / 2)
        (((C.recurG ω true n : ℂ) - C.recurG ω false n) / (2 * Complex.I)) a b := by rfl
@[simp, grind =] theorem MagneticChain.blockQ_zero (C : MagneticChain) (ω : ℝ) :
    C.blockQ ω 0 = 0 := by rw [blockQ_def]; simp

/-- Characteristic denominator `F_n^±(ω)` combining the transfer recurrence blocks. -/
noncomputable def MagneticChain.charDenom (C : MagneticChain) (ω : ℝ) (s : Bool) (n : ℕ) : ℂ :=
  (C.k : ℂ) * ((C.recurF ω s n : ℂ) +
    (Complex.I * C.γ / C.k * ω) * ((C.recurG ω s n : ℂ) + C.recurF ω s (n - 1)) -
    (C.γ ^ 2 / C.k ^ 2 * ω ^ 2) * C.recurG ω s (n - 1))

theorem MagneticChain.charDenom_def (C : MagneticChain) (ω : ℝ) (s : Bool) (n : ℕ) :
    C.charDenom ω s n = (C.k : ℂ) * ((C.recurF ω s n : ℂ) +
      (Complex.I * C.γ / C.k * ω) * ((C.recurG ω s n : ℂ) + C.recurF ω s (n - 1)) -
      (C.γ ^ 2 / C.k ^ 2 * ω ^ 2) * C.recurG ω s (n - 1)) := by rfl

/-! ### 3. Block-Row Transfer Equations and Unitary Diagonalization -/

private lemma sum_greenBlock_mul_blockDyn (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hInv : IsUnit (C.tildeGInv ω)) (l : Fin C.N) :
    C.greenBlock ω ⟨0, hN⟩ l * (C.siteBlockA ω l +
      ((if l.1 = 0 then Complex.I * C.γ * ω else 0) +
        if l.1 + 1 = C.N then Complex.I * C.γ * ω else 0) • 1) +
    (if hl0 : 0 < l.1 then (-C.k : ℂ) • C.greenBlock ω ⟨0, hN⟩ ⟨l.1 - 1, by omega⟩ else 0) +
    (if hlN : l.1 + 1 < C.N then (-C.k : ℂ) • C.greenBlock ω ⟨0, hN⟩ ⟨l.1 + 1, hlN⟩ else 0) =
      if ⟨0, hN⟩ = l then 1 else 0 := by
  have hDet : IsUnit (C.blockDynMatrix ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_blockDynMatrix_iff C ω).mpr hInv)
  have hMul : C.blockGreenMatrix ω * C.blockDynMatrix ω = 1 :=
    MagneticChain.blockGreenMatrix_def C ω ▸ Matrix.nonsing_inv_mul _ hDet
  have hSub := congrArg (fun M ↦ siteSubblock M ⟨0, hN⟩ l) hMul
  have hOne : siteSubblock (1 : Matrix (Fin C.N × Fin 2) (Fin C.N × Fin 2) ℂ) ⟨0, hN⟩ l =
      if ⟨0, hN⟩ = l then 1 else 0 := by
    ext a b; by_cases h : (⟨0, hN⟩ : Fin C.N) = l <;> simp [siteSubblock, h, Matrix.one_apply]
  have hG : ∀ m, siteSubblock (C.blockGreenMatrix ω) ⟨0, hN⟩ m = C.greenBlock ω ⟨0, hN⟩ m :=
    fun _ ↦ rfl
  rw [siteSubblock_mul, hOne] at hSub
  simp_rw [hG, siteSubblock_blockDynMatrix, mul_add, mul_ite, mul_zero, Matrix.mul_smul,
    Matrix.mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hSub
  simp only [Finset.mem_univ, ↓reduceIte] at hSub
  have hL : (∑ m : Fin C.N, if m.1 + 1 = l.1 then (-C.k : ℂ) • C.greenBlock ω ⟨0, hN⟩ m else 0) =
      if hl0 : 0 < l.1 then (-C.k : ℂ) • C.greenBlock ω ⟨0, hN⟩ ⟨l.1 - 1, by omega⟩ else 0 := by
    split_ifs with hl0
    · rw [Finset.sum_eq_single ⟨l.1 - 1, by omega⟩]
      · simp [show l.1 - 1 + 1 = l.1 by omega]
      · intro m _ hm; simp [show m.1 + 1 ≠ l.1 from fun hEq ↦ hm (Fin.ext (by dsimp; omega))]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun m _ ↦ by simp [show m.1 + 1 ≠ l.1 by omega]
  have hR : (∑ m : Fin C.N, if l.1 + 1 = m.1 then (-C.k : ℂ) • C.greenBlock ω ⟨0, hN⟩ m else 0) =
      if hlN : l.1 + 1 < C.N then
        (-C.k : ℂ) • C.greenBlock ω ⟨0, hN⟩ ⟨l.1 + 1, hlN⟩ else 0 := by
    split_ifs with hlN
    · rw [Finset.sum_eq_single ⟨l.1 + 1, hlN⟩]
      · simp
      · intro m _ hm; simp [show l.1 + 1 ≠ m.1 from fun hEq ↦ hm (Fin.ext hEq.symm)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun m _ ↦ by
        simp [show l.1 + 1 ≠ m.1 from fun hEq ↦ hlN (hEq ▸ m.2)]
  rwa [hL, hR] at hSub

private lemma greenBlock_single_eq (C : MagneticChain) (ω : ℝ) (hN : C.N = 1)
    (hInv : IsUnit (C.tildeGInv ω)) :
    let i0 : Fin C.N := ⟨0, by omega⟩
    C.greenBlock ω i0 i0 *
      (C.siteBlockA ω i0 + (2 * Complex.I * C.γ * ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  have h := sum_greenBlock_mul_blockDyn C ω (by omega) hInv ⟨0, by omega⟩
  simp only [hN, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, add_zero] at h
  simpa [show (2 * Complex.I * C.γ * ω : ℂ) = Complex.I * C.γ * ω + Complex.I * C.γ * ω by ring]
    using h

private lemma greenBlock_start_fromCols (C : MagneticChain) (ω : ℝ) (hN : 2 ≤ C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) :
    let i0 : Fin C.N := ⟨0, by omega⟩; let i1 : Fin C.N := ⟨1, by omega⟩
    Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℂ) (C.greenBlock ω i0 i0) =
      Matrix.fromCols (C.greenBlock ω i0 i0) (C.greenBlock ω i0 i1) *
        C.omegaMat ω i0 * C.omegaRight ω := by
  intro i0 i1
  have h := sum_greenBlock_mul_blockDyn C ω (by omega) hInv i0
  dsimp only [i0] at h
  simp only [Nat.lt_irrefl, ↓reduceDIte, show (0 : ℕ) + 1 < C.N by omega, ↓reduceIte,
    show (0 : ℕ) + 1 ≠ C.N by omega, add_zero, zero_add] at h
  rw [Matrix.mul_assoc, MagneticChain.omegaMat_def, MagneticChain.omegaRight_def,
    Matrix.fromBlocks_multiply, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_ext_iff]
  refine ⟨?_, by simp⟩
  simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.mul_neg, smul_zero, add_zero, smul_smul,
    mul_comm (C.k : ℂ), show (C.k⁻¹ : ℂ) * C.k = 1 by field_simp [hk], one_smul, Matrix.mul_add]
  dsimp only [i0, i1] at h ⊢
  rw [← h, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_neg, neg_smul]

private lemma greenBlock_mid_fromCols (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) {l : ℕ} (hl0 : 0 < l) (hlN : l + 1 < C.N) :
    let i0 : Fin C.N := ⟨0, hN⟩; let ip : Fin C.N := ⟨l - 1, by omega⟩
    let il : Fin C.N := ⟨l, by omega⟩; let inx : Fin C.N := ⟨l + 1, hlN⟩
    Matrix.fromCols (C.greenBlock ω i0 ip) (C.greenBlock ω i0 il) =
      Matrix.fromCols (C.greenBlock ω i0 il) (C.greenBlock ω i0 inx) * C.omegaMat ω il := by
  intro i0 ip il inx
  have h := sum_greenBlock_mul_blockDyn C ω hN hInv il
  have hi0 : (⟨0, hN⟩ : Fin C.N) ≠ il := fun heq ↦ by
    have := congrArg Fin.val heq; dsimp [il] at this; omega
  simp only [show 0 < il.1 by dsimp [il]; omega, ↓reduceDIte,
    show il.1 + 1 < C.N by dsimp [il]; omega, hi0, ↓reduceIte,
    show il.1 ≠ 0 by dsimp [il]; omega, show il.1 + 1 ≠ C.N by dsimp [il]; omega,
    add_zero, zero_smul] at h
  rw [MagneticChain.omegaMat_def, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_ext_iff]
  refine ⟨?_, by simp⟩
  have hStep : (C.k : ℂ) • C.greenBlock ω i0 ip =
      C.greenBlock ω i0 il * C.siteBlockA ω il + (-C.k : ℂ) • C.greenBlock ω i0 inx := by
    dsimp only [i0, ip, il, inx] at h ⊢; rw [neg_smul, neg_smul] at h
    rw [← sub_eq_zero, ← neg_eq_zero.mpr h, neg_smul]; abel
  have hDiv := congrArg (fun M ↦ (C.k⁻¹ : ℂ) • M) hStep
  simp only [smul_add, smul_smul, show (C.k⁻¹ : ℂ) * C.k = 1 by field_simp [hk],
    show (C.k⁻¹ : ℂ) * (-C.k : ℂ) = -1 by field_simp [hk], one_smul, neg_one_smul] at hDiv
  simpa [Matrix.mul_smul, Matrix.mul_neg] using hDiv

private lemma greenBlock_end_fromCols (C : MagneticChain) (ω : ℝ) (hN : 2 ≤ C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) :
    let i0 : Fin C.N := ⟨0, by omega⟩; let ip : Fin C.N := ⟨C.N - 2, by omega⟩
    let iL : Fin C.N := ⟨C.N - 1, by omega⟩
    Matrix.fromCols (C.greenBlock ω i0 ip) (C.greenBlock ω i0 iL) =
      Matrix.fromCols (C.greenBlock ω i0 iL) (0 : Matrix (Fin 2) (Fin 2) ℂ) *
        C.omegaLeft ω * C.omegaMat ω iL := by
  intro i0 ip iL
  have h := sum_greenBlock_mul_blockDyn C ω (by omega) hInv iL
  simp only [show 0 < iL.1 by dsimp [iL]; omega, ↓reduceDIte,
    show iL.1 + 1 = C.N by dsimp [iL]; omega, lt_irrefl,
    show (⟨0, by omega⟩ : Fin C.N) ≠ iL from Fin.ne_of_val_ne (by dsimp [iL]; omega),
    ↓reduceIte, show iL.1 ≠ 0 by dsimp [iL]; omega, add_zero, zero_add] at h
  rw [show (⟨iL.1 - 1, by omega⟩ : Fin C.N) = ip from Fin.ext (by dsimp [iL, ip]; omega),
    neg_smul] at h
  have hEq : (C.k : ℂ) • C.greenBlock ω i0 ip =
      C.greenBlock ω i0 iL * (C.siteBlockA ω iL + (Complex.I * C.γ * ω) • 1) :=
    (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)).symm
  have hDiv := congrArg (fun M ↦ (C.k⁻¹ : ℂ) • M) hEq
  simp only [smul_smul, show (C.k⁻¹ : ℂ) * C.k = 1 by field_simp [hk], one_smul, Matrix.mul_add,
    smul_add, Matrix.mul_smul, Matrix.mul_one] at hDiv
  rw [Matrix.mul_assoc, MagneticChain.omegaLeft_def, MagneticChain.omegaMat_def,
    Matrix.fromBlocks_multiply, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_ext_iff]
  refine ⟨?_, by simp⟩
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_neg, smul_zero, neg_zero]
  rw [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hDiv,
    show (C.k⁻¹ : ℂ) * (Complex.I * C.γ * ω) = -((-Complex.I * C.γ * ω / C.k)) by field_simp [hk],
    neg_smul]

/-- Row-block prefix identity for the temperature profile: for `0 < l < C.N`,
`[I_2, G_{0,0}] = [G_{0, l-1}, G_{0, l}] * Π_l * Ω_R`. -/
theorem greenBlock_prefix_fromCols (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) :
    ∀ (l : ℕ) (hl0 : 0 < l) (hlN : l < C.N),
      Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℂ) (C.greenBlock ω ⟨0, hN⟩ ⟨0, hN⟩) =
        Matrix.fromCols (C.greenBlock ω ⟨0, hN⟩ ⟨l - 1, by omega⟩)
          (C.greenBlock ω ⟨0, hN⟩ ⟨l, by omega⟩) * C.transferProd ω l * C.omegaRight ω := by
  intro l hl0 hlN
  induction l with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rw [MagneticChain.transferProd_succ_of_lt C ω (by omega), MagneticChain.transferProd_zero,
        mul_one]; exact greenBlock_start_fromCols C ω (by omega) hk hInv
    · have hIH := ih (by omega) (by omega)
      have hMid := greenBlock_mid_fromCols C ω hN hk hInv (l := m + 1) (by omega) hlN
      simp only [Nat.add_sub_cancel] at hIH hMid ⊢
      rw [MagneticChain.transferProd_succ_of_lt C ω (by omega), hIH, hMid]
      simp only [Matrix.mul_assoc]

/-- Fundamental transfer-matrix factorization of `[I_2, G_{0,0}]` for all `0 < C.N`. -/
theorem greenBlock_transferProd_eq (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let iL : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℂ) (C.greenBlock ω i0 i0) =
      Matrix.fromCols (C.greenBlock ω i0 iL) (0 : Matrix (Fin 2) (Fin 2) ℂ) *
        C.omegaLeft ω * C.transferProd ω C.N * C.omegaRight ω := by
  intro i0 iL
  by_cases hOne : C.N = 1
  · have hS := greenBlock_single_eq C ω hOne hInv
    have hiL0 : iL = i0 := Fin.ext (by dsimp [iL, i0]; omega)
    have hPi : C.transferProd ω C.N = C.omegaMat ω i0 := by
      conv_lhs => rw [hOne]
      rw [MagneticChain.transferProd_succ_of_lt C ω hN, MagneticChain.transferProd_zero, mul_one]
    rw [hiL0, hPi, Matrix.mul_assoc (Matrix.fromCols _ _), Matrix.mul_assoc (Matrix.fromCols _ _),
      MagneticChain.omegaLeft_def, MagneticChain.omegaMat_def, MagneticChain.omegaRight_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_ext_iff]
    refine ⟨?_, by simp⟩
    have hBlk :
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) * ((C.k⁻¹ : ℂ) • C.siteBlockA ω i0) +
          ((-Complex.I * C.γ * ω / C.k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-1)) *
            ((C.k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          (1 * 1 + ((-Complex.I * C.γ * ω / C.k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * 0) *
            ((Complex.I * C.γ * ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          C.siteBlockA ω i0 + (2 * Complex.I * C.γ * ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg,
        Matrix.mul_smul, smul_add, smul_neg, smul_smul,
        show (C.k : ℂ) * (C.k⁻¹ : ℂ) = 1 by field_simp [hk], one_smul,
        show (C.k : ℂ) * (-Complex.I * C.γ * ω / C.k) = -(Complex.I * C.γ * ω) by
          field_simp [hk], neg_smul, neg_neg, add_assoc, ← add_smul,
        show Complex.I * C.γ * ω + Complex.I * C.γ * ω = 2 * Complex.I * C.γ * ω by ring]
    rw [hBlk, hS]; simp
  · have hPre := greenBlock_prefix_fromCols C ω hN hk hInv (C.N - 1) (by omega) (by omega)
    have hEnd := greenBlock_end_fromCols C ω (by omega : 2 ≤ C.N) hk hInv
    have hPi : C.transferProd ω C.N = C.omegaMat ω iL * C.transferProd ω (C.N - 1) := by
      conv_lhs => rw [show C.N = (C.N - 1) + 1 by omega]
      exact MagneticChain.transferProd_succ_of_lt C ω (by omega)
    dsimp only [i0, iL] at hEnd hPi ⊢
    have hPre' : Matrix.fromCols 1 (C.greenBlock ω ⟨0, hN⟩ ⟨0, hN⟩) =
        Matrix.fromCols (C.greenBlock ω ⟨0, hN⟩ ⟨C.N - 2, by omega⟩)
          (C.greenBlock ω ⟨0, hN⟩ ⟨C.N - 1, by omega⟩) *
          C.transferProd ω (C.N - 1) * C.omegaRight ω := by
      simpa [show C.N - 1 - 1 = C.N - 2 by omega] using hPre
    rw [hPre', hEnd, hPi]; simp only [Matrix.mul_assoc]

private noncomputable def omegaDiag (C : MagneticChain) (ω : ℝ) (n : ℕ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks ((C.aCoeff ω n : ℂ) • 1 + (C.bCoeff ω n : ℂ) • pauliZ) 1 (-1) 0

private noncomputable def diagTransferProd (C : MagneticChain) (ω : ℝ) :
    ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | 0 => 1
  | n + 1 => (if n < C.N then omegaDiag C ω n else 1) * diagTransferProd C ω n

private lemma omegaMat_eq_conj_omegaDiag (C : MagneticChain) (ω : ℝ) (hk : C.k ≠ 0)
    (l : Fin C.N) :
    C.omegaMat ω l = Matrix.fromBlocks diagUnitaryᴴ 0 0 diagUnitaryᴴ * omegaDiag C ω l.1 *
      Matrix.fromBlocks diagUnitary 0 0 diagUnitary := by
  rw [MagneticChain.omegaMat_def, omegaDiag, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero,
    Matrix.neg_mul, Matrix.mul_neg, diagUnitary_conjTranspose_mul_self]
  congr 1
  rw [inv_k_smul_siteBlockA_eq C ω hk l]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    diagUnitary_conjTranspose_mul_self, diagUnitary_conjTranspose_mul_pauliZ_mul]

private lemma transferProd_eq_conj_diagTransferProd (C : MagneticChain) (ω : ℝ)
    (hk : C.k ≠ 0) (n : ℕ) :
    C.transferProd ω n = Matrix.fromBlocks diagUnitaryᴴ 0 0 diagUnitaryᴴ *
      diagTransferProd C ω n * Matrix.fromBlocks diagUnitary 0 0 diagUnitary := by
  have hU : Matrix.fromBlocks diagUnitary 0 0 diagUnitary *
      Matrix.fromBlocks diagUnitaryᴴ 0 0 diagUnitaryᴴ = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [diagUnitary_mul_conjTranspose_self, Matrix.fromBlocks_one]
  have hU' : Matrix.fromBlocks diagUnitaryᴴ 0 0 diagUnitaryᴴ *
      Matrix.fromBlocks diagUnitary 0 0 diagUnitary = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [diagUnitary_conjTranspose_mul_self, Matrix.fromBlocks_one]
  induction n with
  | zero => rw [MagneticChain.transferProd_zero, diagTransferProd, Matrix.mul_one, hU']
  | succ m ih =>
    rw [MagneticChain.transferProd_succ, diagTransferProd, ih]
    by_cases hm : m < C.N
    · simp only [hm, dite_true, ↓reduceIte, omegaMat_eq_conj_omegaDiag C ω hk ⟨m, hm⟩]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.fromBlocks diagUnitary 0 0 diagUnitary), hU, Matrix.one_mul]
    · simp only [hm, dite_false, ↓reduceIte, one_mul]

private lemma diagTransferProd_eq_fromBlocks (C : MagneticChain) (ω : ℝ) :
    ∀ n : ℕ, 0 < n → n ≤ C.N →
      diagTransferProd C ω n = Matrix.fromBlocks
        (diag2 (C.recurF ω true n) (C.recurF ω false n))
        (diag2 (C.recurG ω true n) (C.recurG ω false n))
        (-diag2 (C.recurF ω true (n - 1)) (C.recurF ω false (n - 1)))
        (-diag2 (C.recurG ω true (n - 1)) (C.recurG ω false (n - 1))) := by
  intro n hn0 hnN
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rw [diagTransferProd, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        diagTransferProd, Matrix.mul_one, omegaDiag]
      simp only [zero_add, Nat.sub_self, MagneticChain.recurF_one, MagneticChain.recurG_one,
        MagneticChain.recurF_zero, MagneticChain.recurG_zero, ite_true, one_mul,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_zero]
      rw [diag2_eq_smul]; congr 1
      · congr 1; simp [sub_eq_add_neg]
      · exact diag2_one.symm
      · rw [diag2_one]
      · rw [diag2_zero, neg_zero]
    · have hIH := ih (by omega) (by omega)
      rw [diagTransferProd, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), hIH, omegaDiag,
        Matrix.fromBlocks_multiply, diag2_eq_smul]
      simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.zero_mul, add_zero,
        diag2_mul, Nat.add_sub_cancel, diag2_neg, diag2_add]
      congr 1
      · congr 1 <;> (simp only [MagneticChain.recurF_succ_succ, ↓reduceIte, Bool.false_eq_true,
          one_mul, neg_mul]; push_cast; ring)
      · congr 1 <;> (simp only [MagneticChain.recurG_succ_succ, ↓reduceIte, Bool.false_eq_true,
          one_mul, neg_mul]; push_cast; ring)

/-- Block decomposition of `Π_n = Ω_n ⋯ Ω_1` in terms of `P_n` and `Q_n` for `0 < n ≤ C.N`. -/
theorem transferProd_eq_fromBlocks (C : MagneticChain) (ω : ℝ) (hk : C.k ≠ 0)
    {n : ℕ} (hn0 : 0 < n) (hnN : n ≤ C.N) :
    C.transferProd ω n = Matrix.fromBlocks (C.blockP ω n) (C.blockQ ω n)
      (-C.blockP ω (n - 1)) (-C.blockQ ω (n - 1)) := by
  rw [transferProd_eq_conj_diagTransferProd C ω hk n,
    diagTransferProd_eq_fromBlocks C ω n hn0 hnN, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
    neg_zero]
  congr 1 <;> simp [diagUnitary_conjTranspose_mul_diag2_mul, MagneticChain.blockP_def,
    MagneticChain.blockQ_def]

/-! ### 4. Characteristic Denominator, Green's Block Inversion, and Transmission -/

private lemma charDenom_combination_eq (C : MagneticChain) (ω : ℝ) (hk : C.k ≠ 0) (n : ℕ) :
    (C.k : ℂ) • C.blockP ω n +
      (Complex.I * C.γ * ω) • (C.blockQ ω n + C.blockP ω (n - 1)) -
      (C.γ ^ 2 * ω ^ 2 / C.k : ℂ) • C.blockQ ω (n - 1) =
      rotMat ((C.charDenom ω true n + C.charDenom ω false n) / 2)
        ((C.charDenom ω true n - C.charDenom ω false n) / (2 * Complex.I)) := by
  simp only [MagneticChain.blockP_def, MagneticChain.blockQ_def, MagneticChain.charDenom_def,
    rotMat_add, rotMat_smul, rotMat_sub]
  congr 1 <;> (field_simp [hk, Complex.I_ne_zero]; ring)

private lemma omegaLeft_mul_transferProd_mul_omegaRight (C : MagneticChain) (ω : ℝ)
    (hN : 0 < C.N) (hk : C.k ≠ 0) :
    C.omegaLeft ω * C.transferProd ω C.N * C.omegaRight ω = Matrix.fromBlocks
      (rotMat ((C.charDenom ω true C.N + C.charDenom ω false C.N) / 2)
        ((C.charDenom ω true C.N - C.charDenom ω false C.N) / (2 * Complex.I)))
      (C.blockQ ω C.N + (Complex.I * C.γ * ω / C.k) • C.blockQ ω (C.N - 1)) 0 0 := by
  rw [transferProd_eq_fromBlocks C ω hk hN le_rfl,
    MagneticChain.omegaLeft_def, MagneticChain.omegaRight_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, smul_zero, neg_zero, add_zero]
  congr 1
  · rw [← charDenom_combination_eq C ω hk C.N]
    have hc1 : (C.k : ℂ) * (-Complex.I * C.γ * ω / C.k) = -(Complex.I * C.γ * ω) := by
      field_simp [hk]
    have hc2 : (Complex.I * C.γ * ω) * (-Complex.I * C.γ * ω / C.k) =
        (C.γ ^ 2 * ω ^ 2 / C.k : ℂ) := by field_simp [hk]; rw [Complex.I_sq]; ring
    simp only [smul_add, smul_neg, smul_smul, hc1, hc2, neg_smul, neg_neg, sub_eq_add_neg]; abel
  · rw [← neg_smul, show -(-Complex.I * C.γ * ω / C.k) = Complex.I * C.γ * ω / C.k by ring]

private lemma greenBlock_last_fromCols_eq (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) :
    let i0 : Fin C.N := ⟨0, hN⟩; let iL : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    1 = C.greenBlock ω i0 iL * rotMat ((C.charDenom ω true C.N + C.charDenom ω false C.N) / 2)
        ((C.charDenom ω true C.N - C.charDenom ω false C.N) / (2 * Complex.I)) ∧
      C.greenBlock ω i0 i0 = C.greenBlock ω i0 iL *
        (C.blockQ ω C.N + (Complex.I * C.γ * ω / C.k) • C.blockQ ω (C.N - 1)) := by
  have h' : Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℂ) (C.greenBlock ω ⟨0, hN⟩ ⟨0, hN⟩) =
      Matrix.fromCols (C.greenBlock ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) *
        (C.omegaLeft ω * C.transferProd ω C.N * C.omegaRight ω) := by
    simpa only [Matrix.mul_assoc] using greenBlock_transferProd_eq C ω hN hk hInv
  rw [omegaLeft_mul_transferProd_mul_omegaRight C ω hN hk, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_ext_iff] at h'
  simpa using h'

/-- Closed-form matrix factorization relating `[\mathcal{G}(ω)]_{1, N}` to `F_N^±(ω)`. -/
theorem greenBlock_last_mul_rotMat_charDenom (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let iL : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    1 = C.greenBlock ω i0 iL *
      rotMat ((C.charDenom ω true C.N + C.charDenom ω false C.N) / 2)
        ((C.charDenom ω true C.N - C.charDenom ω false C.N) / (2 * Complex.I)) :=
  (greenBlock_last_fromCols_eq C ω hN hk hInv).1

/-- Closed-form relation for the diagonal site block `[\mathcal{G}(ω)]_{1,1}`. -/
theorem greenBlock_zero_zero_eq (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let iL : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    C.greenBlock ω i0 i0 = C.greenBlock ω i0 iL *
      (C.blockQ ω C.N + (Complex.I * C.γ * ω / C.k) • C.blockQ ω (C.N - 1)) :=
  (greenBlock_last_fromCols_eq C ω hN hk hInv).2

private lemma greenBlock_last_mul_eq_one_data (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let iL : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    C.charDenom ω true C.N ≠ 0 ∧ C.charDenom ω false C.N ≠ 0 ∧
      C.greenOnePlus ω i0 iL =
        (1 / 2 : ℂ) * ((C.charDenom ω true C.N)⁻¹ + (C.charDenom ω false C.N)⁻¹) ∧
      C.greenTwoPlus ω i0 iL =
        (1 / (2 * Complex.I)) *
          ((C.charDenom ω true C.N)⁻¹ - (C.charDenom ω false C.N)⁻¹) := by
  intro i0 iL
  have h1 := (greenBlock_last_mul_rotMat_charDenom C ω hN hk hInv).symm
  rw [greenBlock_eq] at h1
  have hData := rotMat_mul_eq_one_entries h1
  rw [show ((C.charDenom ω true C.N + C.charDenom ω false C.N) / 2) +
        Complex.I * ((C.charDenom ω true C.N - C.charDenom ω false C.N) / (2 * Complex.I)) =
      C.charDenom ω true C.N by field_simp [Complex.I_ne_zero]; ring,
    show ((C.charDenom ω true C.N + C.charDenom ω false C.N) / 2) -
        Complex.I * ((C.charDenom ω true C.N - C.charDenom ω false C.N) / (2 * Complex.I)) =
      C.charDenom ω false C.N by field_simp [Complex.I_ne_zero]; ring] at hData
  exact hData

/-- Nonvanishing of `F_N^±(ω)` whenever `C.tildeGInv ω` is invertible and `C.k ≠ 0`. -/
theorem charDenom_ne_zero (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N) (hk : C.k ≠ 0)
    (hInv : IsUnit (C.tildeGInv ω)) (s : Bool) : C.charDenom ω s C.N ≠ 0 :=
  s.rec (greenBlock_last_mul_eq_one_data C ω hN hk hInv).2.1
    (greenBlock_last_mul_eq_one_data C ω hN hk hInv).1

/-- Inversion formula for `[G_1^+(ω)]_{1, N}` in terms of `F_N^±(ω)`. -/
theorem greenOnePlus_zero_last_eq (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N) (hk : C.k ≠ 0)
    (hInv : IsUnit (C.tildeGInv ω)) :
    C.greenOnePlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      (1 / 2 : ℂ) * ((C.charDenom ω true C.N)⁻¹ + (C.charDenom ω false C.N)⁻¹) :=
  (greenBlock_last_mul_eq_one_data C ω hN hk hInv).2.2.1

/-- Sign-corrected inversion formula `[G_2^+(ω)]_{1, N} = (1 / (2i)) ((F_N^+)⁻¹ - (F_N^-)⁻¹)`. -/
theorem greenTwoPlus_zero_last_eq (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N) (hk : C.k ≠ 0)
    (hInv : IsUnit (C.tildeGInv ω)) :
    C.greenTwoPlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      (1 / (2 * Complex.I)) * ((C.charDenom ω true C.N)⁻¹ - (C.charDenom ω false C.N)⁻¹) :=
  (greenBlock_last_mul_eq_one_data C ω hN hk hInv).2.2.2

/-- Band-separated transmission factorization in terms of `F_N^±(ω)`. -/
theorem transmissionCoeff_eq_charDenom (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) :
    C.transmissionCoeff ω = (C.γ ^ 2 / Real.pi) * ω ^ 2 *
      (‖C.charDenom ω true C.N‖⁻¹ ^ 2 + ‖C.charDenom ω false C.N‖⁻¹ ^ 2) := by
  rw [MagneticChain.transmissionCoeff_of_pos C hN ω,
    greenOnePlus_zero_last_eq C ω hN hk hInv, greenTwoPlus_zero_last_eq C ω hN hk hInv]
  set z₁ : ℂ := (C.charDenom ω true C.N)⁻¹; set z₂ : ℂ := (C.charDenom ω false C.N)⁻¹
  have hI : (1 / (2 * Complex.I) : ℂ) = -(1 / 2 : ℂ) * Complex.I := by
    field_simp [Complex.I_ne_zero]; ring_nf; simp
  have hNorm : ‖(1 / 2 : ℂ) * (z₁ + z₂)‖ ^ 2 + ‖(1 / (2 * Complex.I)) * (z₁ - z₂)‖ ^ 2 =
      (1 / 2 : ℝ) * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
    rw [hI, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    norm_num; ring
  rw [hNorm, norm_inv, norm_inv]; ring

/-! ### 5. Unconditional Invertibility and Frequency-Reversal Symmetries -/

private lemma isUnit_of_mulVec_injective {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hInj : ∀ v : n → ℂ, M *ᵥ v = 0 → v = 0) : IsUnit M := by
  have hLinInj : Function.Injective (Matrix.toLinAlgEquiv' M) := fun x y hxy ↦ sub_eq_zero.mp <|
    hInj (x - y) (by rw [Matrix.mulVec_sub, ← Matrix.toLinAlgEquiv'_apply,
      ← Matrix.toLinAlgEquiv'_apply, hxy, sub_self])
  obtain ⟨u, hu⟩ := (Module.End.isUnit_iff _).mpr
    ⟨hLinInj, LinearMap.injective_iff_surjective.mp hLinInj⟩
  let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := n)
  refine ⟨⟨e.symm u, e.symm ↑u⁻¹, by rw [← map_mul, u.mul_inv, map_one],
    by rw [← map_mul, u.inv_mul, map_one]⟩, by dsimp; rw [hu, e.symm_apply_apply]⟩

private lemma im_star_dotProduct_mulVec_of_isHermitian {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (v : n → ℂ) : (star v ⬝ᵥ H *ᵥ v).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def, ← Matrix.star_dotProduct,
    Matrix.star_mulVec, hH.eq, ← Matrix.dotProduct_mulVec]

private lemma star_dotProduct_bathDamping_mulVec {N : ℕ} (hN : 0 < N) (γ : ℝ)
    (v : Fin N → ℂ) :
    star v ⬝ᵥ ((bathDampingMatrix N γ).map Complex.ofReal) *ᵥ v =
      ((γ * (‖v ⟨0, hN⟩‖ ^ 2 + ‖v ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2) : ℝ) : ℂ) := by
  have hterm (a : Fin N) :
      (∑ i : Fin N, star (v i) *
        ∑ j : Fin N, (if i = a ∧ j = a then (γ : ℂ) else 0) * v j) =
        (γ : ℂ) * ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [hi])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
      Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
    simp only [and_self, ↓reduceIte, Complex.star_def]
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, bathDampingMatrix_apply, hN, dite_true,
    Pi.star_apply, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero, add_mul,
    Finset.sum_add_distrib, mul_add]
  rw [hterm ⟨0, hN⟩, hterm ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩]; push_cast; ring

private noncomputable def greenPiHermPart (C : MagneticChain) (ω : ℝ) :
    Matrix (Fin C.N) (Fin C.N) ℂ :=
  ((-C.m * ω ^ 2) • (1 : Matrix (Fin C.N) (Fin C.N) ℝ) +
    stiffnessMatrix C.bc C.N C.k).map Complex.ofReal

private lemma isHermitian_greenPiHermPart (C : MagneticChain) (ω : ℝ) :
    (greenPiHermPart C ω).IsHermitian := by
  have hSymm : ((-C.m * ω ^ 2) • (1 : Matrix (Fin C.N) (Fin C.N) ℝ) +
      stiffnessMatrix C.bc C.N C.k)ᵀ =
      (-C.m * ω ^ 2) • (1 : Matrix (Fin C.N) (Fin C.N) ℝ) + stiffnessMatrix C.bc C.N C.k := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      stiffnessMatrix_transpose]
  ext i j
  simp only [greenPiHermPart, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun hSymm i) j)

private lemma greenPi_eq_hermitian_add_damping (C : MagneticChain) (ω : ℝ) :
    C.greenPi ω = greenPiHermPart C ω +
      (Complex.I * ω) • (bathDampingMatrix C.N C.γ).map Complex.ofReal := by
  rw [MagneticChain.greenPi_def]; congr 1; ext i j
  by_cases hij : i = j <;> simp [greenPiHermPart, hij]

private lemma greenPi_mulVec_next_eq_zero (C : MagneticChain) (ω : ℝ) (hk : C.k ≠ 0)
    {v : Fin C.N → ℂ} {n : ℕ} (hn : n + 1 < C.N)
    (hPrev : ∀ l : Fin C.N, l.1 ≤ n → v l = 0)
    (hRow : ∑ l : Fin C.N, C.greenPi ω ⟨n, by omega⟩ l * v l = 0) :
    v ⟨n + 1, hn⟩ = 0 := by
  have hSum : ∑ l : Fin C.N, C.greenPi ω ⟨n, by omega⟩ l * v l = (-C.k : ℂ) * v ⟨n + 1, hn⟩ := by
    rw [Finset.sum_eq_single ⟨n + 1, hn⟩]
    · rw [greenPi_apply_of_ne C ω (Fin.ne_of_val_ne (by dsimp; omega))]; simp
    · intro l _ hl
      by_cases hle : l.1 ≤ n
      · simp [hPrev l hle]
      · have hl' : n + 1 < l.1 := by have := Fin.val_ne_of_ne hl; dsimp at this; omega
        rw [greenPi_apply_of_ne C ω (Fin.ne_of_val_ne (by dsimp; omega))]
        simp [show n + 1 ≠ l.1 by omega, show l.1 + 1 ≠ n by omega]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hSum] at hRow; exact (mul_eq_zero.mp hRow).resolve_left (by simp [hk])

private lemma greenK_mulVec_zero_at (C : MagneticChain) (ω : ℝ) {x : Fin C.N → ℂ}
    {n : ℕ} (hn : n < C.N) (hx : x ⟨n, hn⟩ = 0) : (C.greenK ω *ᵥ x) ⟨n, hn⟩ = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l = ⟨n, hn⟩
  · subst hl; simp [hx]
  · simp [magneticCouplingMatrix_apply, Ne.symm hl]

/-- Unconditional invertibility of `C.greenPi ω` at any nonzero frequency `ω ≠ 0` when
`0 < C.N`, `C.k ≠ 0`, and `C.γ ≠ 0`. -/
theorem MagneticChain.isUnit_greenPi_of_ne_zero (C : MagneticChain) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hγ : C.γ ≠ 0) {ω : ℝ} (hω : ω ≠ 0) : IsUnit (C.greenPi ω) := by
  refine isUnit_of_mulVec_injective fun v hv ↦ ?_
  have hIm : (star v ⬝ᵥ C.greenPi ω *ᵥ v).im =
      ω * C.γ * (‖v ⟨0, hN⟩‖ ^ 2 + ‖v ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2) := by
    rw [greenPi_eq_hermitian_add_damping C ω, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, Complex.add_im,
      im_star_dotProduct_mulVec_of_isHermitian (isHermitian_greenPiHermPart C ω), zero_add,
      star_dotProduct_bathDamping_mulVec hN C.γ v]
    simp only [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  rw [show star v ⬝ᵥ C.greenPi ω *ᵥ v = 0 by rw [hv, dotProduct_zero], Complex.zero_im] at hIm
  have hNormSq := (mul_eq_zero.mp hIm.symm).resolve_left (mul_ne_zero hω hγ)
  have hv0 : v ⟨0, hN⟩ = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    linarith [hNormSq, sq_nonneg ‖v ⟨0, hN⟩‖, sq_nonneg ‖v ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖]
  have hCoord : ∀ n : ℕ, ∀ hn : n < C.N, v ⟨n, hn⟩ = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; rcases m with _ | n
      · exact hv0
      · have hRow := congrFun hv ⟨n, by omega⟩
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hRow
        exact greenPi_mulVec_next_eq_zero C ω hk hm (fun l hl ↦ ih l.1 (by omega) l.2) hRow
  ext ⟨n, hn⟩; exact hCoord n hn

/-- Unconditional invertibility of `C.tildeGInv ω` at any nonzero frequency `ω ≠ 0` when
`0 < C.N`, `C.k ≠ 0`, and `C.γ ≠ 0`. -/
theorem MagneticChain.isUnit_tildeGInv_of_ne_zero (C : MagneticChain) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hγ : C.γ ≠ 0) {ω : ℝ} (hω : ω ≠ 0) : IsUnit (C.tildeGInv ω) := by
  refine isUnit_of_mulVec_injective fun w hw ↦ ?_
  let u : Fin C.N → ℂ := w ∘ Sum.inl; let v : Fin C.N → ℂ := w ∘ Sum.inr
  have hw_eq : w = Sum.elim u v := by ext x; cases x <;> rfl
  let B : Matrix (Fin C.N) (Fin C.N) ℂ := (bathDampingMatrix C.N C.γ).map Complex.ofReal
  let H : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℂ :=
    Matrix.fromBlocks (greenPiHermPart C ω) (C.greenK ω) (-C.greenK ω) (greenPiHermPart C ω)
  have hH : H.IsHermitian := by
    rw [Matrix.isHermitian_fromBlocks_iff]
    exact ⟨isHermitian_greenPiHermPart C ω, C.greenK_conjTranspose ω,
      by rw [Matrix.conjTranspose_neg, C.greenK_conjTranspose ω, neg_neg],
      isHermitian_greenPiHermPart C ω⟩
  have hDecomp : C.tildeGInv ω = H + (Complex.I * ω) • Matrix.fromBlocks B 0 0 B := by
    rw [C.tildeGInv_def, greenPi_eq_hermitian_add_damping C ω]
    ext (i | i) (j | j) <;> simp [H, B]
  have hBlkMul : star w ⬝ᵥ (Matrix.fromBlocks B 0 0 B) *ᵥ w =
      star u ⬝ᵥ B *ᵥ u + star v ⬝ᵥ B *ᵥ v := by
    rw [hw_eq, Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
      zero_add, dotProduct, Fintype.sum_sum_type]; rfl
  have hIm : (star w ⬝ᵥ C.tildeGInv ω *ᵥ w).im =
      ω * C.γ * ((‖u ⟨0, hN⟩‖ ^ 2 + ‖u ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2) +
        (‖v ⟨0, hN⟩‖ ^ 2 + ‖v ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2)) := by
    rw [hDecomp, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      Complex.add_im, im_star_dotProduct_mulVec_of_isHermitian hH, zero_add, hBlkMul,
      star_dotProduct_bathDamping_mulVec hN C.γ u, star_dotProduct_bathDamping_mulVec hN C.γ v]
    simp only [smul_eq_mul, ← Complex.ofReal_add, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [show star w ⬝ᵥ C.tildeGInv ω *ᵥ w = 0 by rw [hw, dotProduct_zero], Complex.zero_im] at hIm
  have hNormSq := (mul_eq_zero.mp hIm.symm).resolve_left (mul_ne_zero hω hγ)
  have hSum0 : ‖u ⟨0, hN⟩‖ ^ 2 + ‖v ⟨0, hN⟩‖ ^ 2 = 0 := le_antisymm (by
    linarith [hNormSq, sq_nonneg ‖u ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖,
      sq_nonneg ‖v ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖]) (by positivity)
  have huv0 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hSum0
  have hu0 : u ⟨0, hN⟩ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp huv0.1)
  have hv0 : v ⟨0, hN⟩ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp huv0.2)
  have hCoord : ∀ n : ℕ, ∀ hn : n < C.N, u ⟨n, hn⟩ = 0 ∧ v ⟨n, hn⟩ = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; rcases m with _ | n
      · exact ⟨hu0, hv0⟩
      · have hRowL := congrFun hw (Sum.inl ⟨n, by omega⟩)
        have hRowR := congrFun hw (Sum.inr ⟨n, by omega⟩)
        rw [hw_eq, C.tildeGInv_def, Matrix.fromBlocks_mulVec] at hRowL hRowR
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply,
          Pi.zero_apply, show (u ⊕ᵥ v) ∘ Sum.inl = u from rfl,
          show (u ⊕ᵥ v) ∘ Sum.inr = v from rfl] at hRowL hRowR
        rw [greenK_mulVec_zero_at C ω (by omega) (ih n (by omega) (by omega)).2,
          add_zero, Matrix.mulVec, dotProduct] at hRowL
        rw [greenK_mulVec_zero_at C ω (by omega) (ih n (by omega) (by omega)).1, neg_zero,
          zero_add, Matrix.mulVec, dotProduct] at hRowR
        exact ⟨greenPi_mulVec_next_eq_zero C ω hk hm (fun l hl ↦ (ih l.1 (by omega) l.2).1) hRowL,
          greenPi_mulVec_next_eq_zero C ω hk hm (fun l hl ↦ (ih l.1 (by omega) l.2).2) hRowR⟩
  ext x; cases x with | inl i => exact (hCoord i.1 i.2).1 | inr i => exact (hCoord i.1 i.2).2

/-- Unconditional invertibility of `C.greenPi ω` for all `ω : ℝ` under fixed boundary
conditions when `0 < C.N`, `0 < C.k`, and `C.γ ≠ 0`. -/
theorem MagneticChain.isUnit_greenPi_fixed (C : MagneticChain) (hbc : C.bc = .fixed)
    (hN : 0 < C.N) (hk : 0 < C.k) (hγ : C.γ ≠ 0) (ω : ℝ) : IsUnit (C.greenPi ω) := by
  by_cases hω : ω = 0
  · subst hω
    have hPi0 : C.greenPi 0 = (stiffnessMatrix .fixed C.N C.k).map Complex.ofReal := by
      rw [C.greenPi_def, hbc]; simp
    have hDet : ((stiffnessMatrix .fixed C.N C.k).map Complex.ofReal).det =
        Complex.ofReal (stiffnessMatrix .fixed C.N C.k).det :=
      (RingHom.map_det Complex.ofRealHom (stiffnessMatrix .fixed C.N C.k)).symm
    rw [hPi0, Matrix.isUnit_iff_isUnit_det, hDet]
    exact Ne.isUnit (Complex.ofReal_ne_zero.mpr (posDef_stiffnessMatrix_fixed C.N hk).det_pos.ne')
  · exact C.isUnit_greenPi_of_ne_zero hN hk.ne' hγ hω

/-- Unconditional invertibility of `C.tildeGInv ω` for all `ω : ℝ` under fixed boundary
conditions when `0 < C.N`, `0 < C.k`, and `C.γ ≠ 0`. -/
theorem MagneticChain.isUnit_tildeGInv_fixed (C : MagneticChain) (hbc : C.bc = .fixed)
    (hN : 0 < C.N) (hk : 0 < C.k) (hγ : C.γ ≠ 0) (ω : ℝ) : IsUnit (C.tildeGInv ω) := by
  by_cases hω : ω = 0
  · subst hω
    have hG0 : C.tildeGInv 0 = Matrix.fromBlocks (C.greenPi 0) 0 0 (C.greenPi 0) := by
      rw [C.tildeGInv_def, show C.greenK 0 = 0 by rw [C.greenK_def]; simp, neg_zero]
    rw [hG0, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₁₂]
    have hU := (Matrix.isUnit_iff_isUnit_det _).mp (C.isUnit_greenPi_fixed hbc hN hk hγ 0)
    exact hU.mul hU
  · exact C.isUnit_tildeGInv_of_ne_zero hN hk.ne' hγ hω

/-- Unconditional nonvanishing of `F_N^±(ω)` for `ω ≠ 0`, `0 < C.N`, `C.k ≠ 0`, `C.γ ≠ 0`. -/
theorem charDenom_ne_zero_of_ne_zero (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N) (hk : C.k ≠ 0)
    (hγ : C.γ ≠ 0) (hω : ω ≠ 0) (s : Bool) : C.charDenom ω s C.N ≠ 0 :=
  charDenom_ne_zero C ω hN hk (C.isUnit_tildeGInv_of_ne_zero hN hk hγ hω) s

/-- Unconditional inversion formula for `[G_1^+(ω)]_{1, N}` when `ω ≠ 0`. -/
theorem greenOnePlus_zero_last_eq_of_ne_zero (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hγ : C.γ ≠ 0) (hω : ω ≠ 0) :
    C.greenOnePlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      (1 / 2 : ℂ) * ((C.charDenom ω true C.N)⁻¹ + (C.charDenom ω false C.N)⁻¹) :=
  greenOnePlus_zero_last_eq C ω hN hk (C.isUnit_tildeGInv_of_ne_zero hN hk hγ hω)

/-- Unconditional sign-corrected inversion formula for `[G_2^+(ω)]_{1, N}` when `ω ≠ 0`. -/
theorem greenTwoPlus_zero_last_eq_of_ne_zero (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hγ : C.γ ≠ 0) (hω : ω ≠ 0) :
    C.greenTwoPlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      (1 / (2 * Complex.I)) * ((C.charDenom ω true C.N)⁻¹ - (C.charDenom ω false C.N)⁻¹) :=
  greenTwoPlus_zero_last_eq C ω hN hk (C.isUnit_tildeGInv_of_ne_zero hN hk hγ hω)

/-- Unconditional band-separated transmission factorization for `ω ≠ 0`, `0 < C.N`, `C.k ≠ 0`,
and `C.γ ≠ 0`. -/
theorem transmissionCoeff_eq_charDenom_of_ne_zero (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hγ : C.γ ≠ 0) (hω : ω ≠ 0) :
    C.transmissionCoeff ω = (C.γ ^ 2 / Real.pi) * ω ^ 2 *
      (‖C.charDenom ω true C.N‖⁻¹ ^ 2 + ‖C.charDenom ω false C.N‖⁻¹ ^ 2) :=
  transmissionCoeff_eq_charDenom C ω hN hk (C.isUnit_tildeGInv_of_ne_zero hN hk hγ hω)

/-- Evenness of `a_n(ω)` under frequency reversal `ω ↦ -ω`. -/
@[simp] theorem MagneticChain.aCoeff_neg (C : MagneticChain) (ω : ℝ) (n : ℕ) :
    C.aCoeff (-ω) n = C.aCoeff ω n := by simp [MagneticChain.aCoeff_def]

/-- Oddness of `b_n(ω)` under frequency reversal `ω ↦ -ω`. -/
@[simp] theorem MagneticChain.bCoeff_neg (C : MagneticChain) (ω : ℝ) (n : ℕ) :
    C.bCoeff (-ω) n = -C.bCoeff ω n := by
  rw [MagneticChain.bCoeff_def, MagneticChain.bCoeff_def]; split_ifs with hn <;> [ring; simp]

private lemma coeff_neg_band_swap (C : MagneticChain) (ω : ℝ) (s : Bool) (n : ℕ) :
    C.aCoeff (-ω) n + (if s then (1 : ℝ) else -1) * C.bCoeff (-ω) n =
      C.aCoeff ω n + (if !s then (1 : ℝ) else -1) * C.bCoeff ω n := by
  rw [C.aCoeff_neg, C.bCoeff_neg]; cases s <;> simp

/-- Band-swap symmetry `f_n^±(-ω) = f_n^∓(ω)`. -/
theorem MagneticChain.recurF_neg (C : MagneticChain) (ω : ℝ) (s : Bool) (n : ℕ) :
    C.recurF (-ω) s n = C.recurF ω (!s) n := by
  suffices h : ∀ m : ℕ, C.recurF (-ω) s m = C.recurF ω (!s) m ∧
      C.recurF (-ω) s (m + 1) = C.recurF ω (!s) (m + 1) from (h n).1
  intro m; induction m with
  | zero => exact ⟨by simp, by simpa [MagneticChain.recurF_one] using coeff_neg_band_swap C ω s 0⟩
  | succ m ih => exact ⟨ih.2, by
      rw [MagneticChain.recurF_succ_succ, MagneticChain.recurF_succ_succ, ih.1, ih.2,
        coeff_neg_band_swap]⟩

/-- Band-swap symmetry `g_n^±(-ω) = g_n^∓(ω)`. -/
theorem MagneticChain.recurG_neg (C : MagneticChain) (ω : ℝ) (s : Bool) (n : ℕ) :
    C.recurG (-ω) s n = C.recurG ω (!s) n := by
  suffices h : ∀ m : ℕ, C.recurG (-ω) s m = C.recurG ω (!s) m ∧
      C.recurG (-ω) s (m + 1) = C.recurG ω (!s) (m + 1) from (h n).1
  intro m; induction m with
  | zero => exact ⟨by simp, by simp⟩
  | succ m ih => exact ⟨ih.2, by
      rw [MagneticChain.recurG_succ_succ, MagneticChain.recurG_succ_succ, ih.1, ih.2,
        coeff_neg_band_swap]⟩

/-- Conjugate band-swap symmetry `F_n^±(-ω) = conj (F_n^∓(ω))`. -/
theorem MagneticChain.charDenom_neg (C : MagneticChain) (ω : ℝ) (s : Bool) (n : ℕ) :
    C.charDenom (-ω) s n = starRingEnd ℂ (C.charDenom ω (!s) n) := by
  rw [MagneticChain.charDenom_def, MagneticChain.charDenom_def, C.recurF_neg, C.recurG_neg,
    C.recurF_neg, C.recurG_neg]
  simp only [map_mul, map_add, map_sub, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]; ring

/-- Norm band-swap symmetry `‖F_n^±(-ω)‖ = ‖F_n^∓(ω)‖`. -/
theorem MagneticChain.norm_charDenom_neg (C : MagneticChain) (ω : ℝ) (s : Bool) (n : ℕ) :
    ‖C.charDenom (-ω) s n‖ = ‖C.charDenom ω (!s) n‖ := by
  rw [C.charDenom_neg, Complex.norm_conj]

/-- Frequency-reversal evenness `T_N(-ω) = T_N(ω)` for `C.k ≠ 0` and `C.γ ≠ 0`. -/
theorem MagneticChain.transmissionCoeff_neg (C : MagneticChain) (hk : C.k ≠ 0) (hγ : C.γ ≠ 0)
    (ω : ℝ) : C.transmissionCoeff (-ω) = C.transmissionCoeff ω := by
  by_cases hN : 0 < C.N
  · by_cases hω : ω = 0
    · simp [hω]
    · rw [transmissionCoeff_eq_charDenom_of_ne_zero C (-ω) hN hk hγ (neg_ne_zero.mpr hω),
        transmissionCoeff_eq_charDenom_of_ne_zero C ω hN hk hγ hω,
        C.norm_charDenom_neg ω true C.N, C.norm_charDenom_neg ω false C.N]
      simp only [Bool.not_true, Bool.not_false, neg_sq]; ring
  · simp [MagneticChain.transmissionCoeff_def, hN]

/-! ### 6. Temperature-Profile Transfer Identity -/

private lemma transferProd_mul_omegaRight (C : MagneticChain) (ω : ℝ) (hk : C.k ≠ 0)
    {l : ℕ} (hl0 : 0 < l) (hlN : l ≤ C.N) :
    C.transferProd ω l * C.omegaRight ω = Matrix.fromBlocks
      ((C.k : ℂ) • C.blockP ω l + (Complex.I * C.γ * ω) • C.blockQ ω l) (C.blockQ ω l)
      (-((C.k : ℂ) • C.blockP ω (l - 1) + (Complex.I * C.γ * ω) • C.blockQ ω (l - 1)))
      (-C.blockQ ω (l - 1)) := by
  rw [transferProd_eq_fromBlocks C ω hk hl0 hlN, MagneticChain.omegaRight_def,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_smul, zero_add]
  congr 1; rw [smul_neg, smul_neg, neg_add]

/-- Temperature-profile block transfer identity with the corrected `Q_{l-1}` entry for
`0 < l < C.N`. -/
theorem greenBlock_temp_profile_fromCols (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) {l : ℕ} (hl0 : 0 < l) (hlN : l < C.N) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let il : Fin C.N := ⟨l - 1, by omega⟩
    let il1 : Fin C.N := ⟨l, hlN⟩
    Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℂ) (C.greenBlock ω i0 i0) =
      Matrix.fromCols (C.greenBlock ω i0 il) (C.greenBlock ω i0 il1) * Matrix.fromBlocks
        ((C.k : ℂ) • C.blockP ω l + (Complex.I * C.γ * ω) • C.blockQ ω l) (C.blockQ ω l)
        (-((C.k : ℂ) • C.blockP ω (l - 1) + (Complex.I * C.γ * ω) • C.blockQ ω (l - 1)))
        (-C.blockQ ω (l - 1)) := by
  intro i0 il il1
  rw [← transferProd_mul_omegaRight C ω hk hl0 (Nat.le_of_lt hlN), ← Matrix.mul_assoc]
  exact greenBlock_prefix_fromCols C ω hN hk hInv l hl0 hlN

/-- Linear block equations determining `[\mathcal{G}(ω)]_{1, l}` and
`[\mathcal{G}(ω)]_{1, l+1}` for `0 < l < C.N`. -/
theorem greenBlock_temp_profile_eqs (C : MagneticChain) (ω : ℝ) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hInv : IsUnit (C.tildeGInv ω)) {l : ℕ} (hl0 : 0 < l) (hlN : l < C.N) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let il : Fin C.N := ⟨l - 1, by omega⟩
    let il1 : Fin C.N := ⟨l, hlN⟩
    (1 - (Complex.I * C.γ * ω) • C.greenBlock ω i0 i0 =
      C.greenBlock ω i0 il * ((C.k : ℂ) • C.blockP ω l) -
        C.greenBlock ω i0 il1 * ((C.k : ℂ) • C.blockP ω (l - 1))) ∧
    (C.greenBlock ω i0 i0 =
      C.greenBlock ω i0 il * C.blockQ ω l - C.greenBlock ω i0 il1 * C.blockQ ω (l - 1)) := by
  intro i0 il il1; dsimp only [i0, il, il1] at *
  have h := greenBlock_temp_profile_fromCols C ω hN hk hInv hl0 hlN
  dsimp only at h; rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_ext_iff] at h
  exact ⟨by rw [h.1, h.2]; simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul,
        smul_add, smul_neg, sub_eq_add_neg]; abel,
    by simpa [Matrix.mul_neg, sub_eq_add_neg] using h.2⟩

/-! ### 7. Section-3 Erratum Counterexamples -/

/-- Counterexample refuting the extra minus sign on `[G_2^+]_{1,N}` in the source text on the
positive-parameter chain `MagneticChain.uniform 2 1 1 1 1 1 .fixed` at `ω = 1`. -/
theorem greenTwoPlus_asWritten_counterexample :
    let C := MagneticChain.uniform 2 1 1 1 1 1 .fixed
    C.greenTwoPlus 1 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠
      -(1 / (2 * Complex.I)) * ((C.charDenom 1 true 2)⁻¹ - (C.charDenom 1 false 2)⁻¹) := by
  intro C hBad
  have hGood : C.greenTwoPlus 1 ⟨0, by decide⟩ ⟨1, by decide⟩ =
      (1 / (2 * Complex.I)) * ((C.charDenom 1 true 2)⁻¹ - (C.charDenom 1 false 2)⁻¹) := by
    simpa [show C.N = 2 from rfl] using
      greenTwoPlus_zero_last_eq_of_ne_zero C 1 (by decide) one_ne_zero one_ne_zero one_ne_zero
  have hZero : (1 / (2 * Complex.I)) *
      ((C.charDenom 1 true 2)⁻¹ - (C.charDenom 1 false 2)⁻¹) = 0 := by
    have h2 : (2 : ℂ) * ((1 / (2 * Complex.I)) *
        ((C.charDenom 1 true 2)⁻¹ - (C.charDenom 1 false 2)⁻¹)) = 0 := by
      rw [two_mul]; nth_rw 2 [hGood.symm.trans hBad]; rw [neg_mul]; exact add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hEq : C.charDenom 1 true 2 = C.charDenom 1 false 2 := inv_inj.mp <| sub_eq_zero.mp <|
    (mul_eq_zero.mp hZero).resolve_left (by simp [Complex.I_ne_zero])
  have ha (n : ℕ) (hn : n < 2) : C.aCoeff 1 n = 1 := by
    rw [MagneticChain.aCoeff_lt C 1 hn]; simp [C, boundaryCoeff_fixed]; norm_num
  have hb (n : ℕ) (hn : n < 2) : C.bCoeff 1 n = 1 := by
    rw [MagneticChain.bCoeff_lt C 1 hn]; simp [C]
  have ht : C.charDenom 1 true 2 = 2 + 4 * Complex.I := by
    simp only [MagneticChain.charDenom_def, Nat.reduceSub, zero_add,
      MagneticChain.recurF_succ_succ, MagneticChain.recurF_one, MagneticChain.recurF_zero,
      MagneticChain.recurG_succ_succ, MagneticChain.recurG_one, MagneticChain.recurG_zero,
      show C.k = 1 from rfl, show C.γ = 1 from rfl]
    rw [ha 0 (by decide), ha 1 (by decide), hb 0 (by decide), hb 1 (by decide)]; norm_num; ring
  have hf : C.charDenom 1 false 2 = -2 := by
    simp only [MagneticChain.charDenom_def, Nat.reduceSub, zero_add,
      MagneticChain.recurF_succ_succ, MagneticChain.recurF_one, MagneticChain.recurF_zero,
      MagneticChain.recurG_succ_succ, MagneticChain.recurG_one, MagneticChain.recurG_zero,
      show C.k = 1 from rfl, show C.γ = 1 from rfl]
    rw [ha 0 (by decide), ha 1 (by decide), hb 0 (by decide), hb 1 (by decide)]; norm_num
  rw [ht, hf] at hEq; exact absurd (congrArg Complex.im hEq) (by norm_num)

/-- Counterexample refuting the `Q_{l+1}` index typo in the `(2,1)` block of the
temperature-profile matrix equation on `MagneticChain.uniform 3 1 1 1 1 1 .fixed` at `ω = 1`,
`l = 1`. -/
theorem tempProfileMatrix_asWritten_counterexample :
    let C := MagneticChain.uniform 3 1 1 1 1 1 .fixed
    Matrix.fromCols 1 (C.greenBlock 1 ⟨0, by decide⟩ ⟨0, by decide⟩) ≠
      Matrix.fromCols (C.greenBlock 1 ⟨0, by decide⟩ ⟨0, by decide⟩)
          (C.greenBlock 1 ⟨0, by decide⟩ ⟨1, by decide⟩) *
        Matrix.fromBlocks ((C.k : ℂ) • C.blockP 1 1 + (Complex.I * C.γ * 1) • C.blockQ 1 1)
          (C.blockQ 1 1)
          (-((C.k : ℂ) • C.blockP 1 0 + (Complex.I * C.γ * 1) • C.blockQ 1 2))
          (-C.blockQ 1 0) := by
  intro C hBad
  have hInv : IsUnit (C.tildeGInv 1) :=
    C.isUnit_tildeGInv_of_ne_zero (by decide) one_ne_zero one_ne_zero one_ne_zero
  have hTrue := greenBlock_temp_profile_fromCols C 1 (by decide) one_ne_zero hInv
    (l := 1) (by decide) (by decide)
  dsimp only at hTrue; rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_ext_iff] at hTrue hBad
  have hDiff : C.greenBlock 1 ⟨0, by decide⟩ ⟨1, by decide⟩ *
      ((Complex.I : ℂ) • C.blockQ 1 2) = 0 := by
    have h1 := hTrue.1; have h2 := hBad.1
    simp only [Nat.sub_self, MagneticChain.blockQ_zero, smul_zero, add_zero,
      Complex.ofReal_one, mul_one, show C.γ = 1 by rfl] at h1 h2
    have hSub := h1.symm.trans h2
    simp only [Matrix.mul_add, Matrix.mul_neg, add_right_inj, neg_add] at hSub
    exact neg_eq_zero.mp (add_left_cancel (hSub.symm.trans (add_zero _).symm))
  have hLastRow := sum_greenBlock_mul_blockDyn C 1 (by decide) hInv ⟨2, by decide⟩
  simp only [Nat.reduceLT, ↓reduceDIte, Nat.lt_irrefl, add_zero, zero_add,
    show (⟨0, by decide⟩ : Fin C.N) ≠ ⟨2, by decide⟩ by decide, ↓reduceIte,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) + 1 = C.N by decide, Nat.reduceSub,
    Complex.ofReal_one, show C.k = 1 by rfl, show C.γ = 1 by rfl, mul_one] at hLastRow
  have hG01 : C.greenBlock 1 ⟨0, by decide⟩ ⟨1, by decide⟩ =
      C.greenBlock 1 ⟨0, by decide⟩ ⟨2, by decide⟩ *
        (C.siteBlockA 1 ⟨2, by decide⟩ + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [neg_smul, one_smul, add_neg_eq_zero] at hLastRow; exact hLastRow.symm
  have hLastInv := greenBlock_last_mul_rotMat_charDenom C 1 (by decide) one_ne_zero hInv
  dsimp only at hLastInv
  have hLeftInv := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 2))).mp hLastInv.symm
  rw [show (⟨C.N - 1, Nat.sub_lt (by decide) zero_lt_one⟩ : Fin C.N) = ⟨2, by decide⟩ from
    Fin.ext rfl] at hLeftInv
  rw [hG01, Matrix.mul_assoc] at hDiff
  have hCancel := congrArg
    (fun M ↦ rotMat ((C.charDenom 1 true C.N + C.charDenom 1 false C.N) / 2)
      ((C.charDenom 1 true C.N - C.charDenom 1 false C.N) / (2 * Complex.I)) * M) hDiff
  rw [← Matrix.mul_assoc, hLeftInv, Matrix.one_mul, Matrix.mul_zero] at hCancel
  have ha1 : C.aCoeff 1 1 = 1 := by
    rw [MagneticChain.aCoeff_lt C 1 (n := 1) (by decide)]; simp [C, boundaryCoeff_fixed]; norm_num
  have hb1 : C.bCoeff 1 1 = 1 := by
    rw [MagneticChain.bCoeff_lt C 1 (n := 1) (by decide)]; simp [C]
  have hQ2 : C.blockQ 1 2 = rotMat 1 (-Complex.I) := by
    rw [MagneticChain.blockQ_def]; simp only [MagneticChain.recurG_succ_succ,
      MagneticChain.recurG_zero, ha1, hb1]
    congr 1 <;> [norm_num; (field_simp [Complex.I_ne_zero]; norm_num)]
  have hA2 : C.siteBlockA 1 ⟨2, by decide⟩ = rotMat 1 (-Complex.I) := by
    rw [MagneticChain.siteBlockA_def]; simp [C, boundaryCoeff_fixed]; norm_num
  rw [hQ2, hA2, ← rotMat_one, rotMat_smul, rotMat_smul, rotMat_add, rotMat_mul] at hCancel
  have h00 := congrFun (congrFun hCancel 0) 0
  simp only [rotMat_zero_zero, Matrix.zero_apply, mul_one, mul_zero, add_zero, neg_mul,
    Complex.I_mul_I, neg_neg] at h00
  exact absurd (congrArg Complex.re h00) (by simp)

end Papers.arxiv_2106_12069
