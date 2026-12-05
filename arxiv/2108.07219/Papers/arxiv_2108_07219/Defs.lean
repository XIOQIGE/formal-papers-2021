/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Bossion, Pengfei Huo, "General
   Formulas of the Structure Constants in the $\mathfrak{su}(N)$ Lie Algebra", arXiv:2108.07219
   (v1), https://arxiv.org/abs/2108.07219. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SpecialUnitary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical $\mathfrak{su}(N)$ Generators, Concrete Low-Rank Checks, and Structure Constants

This module formalizes Sections 1–2 of Duncan Bossion and Pengfei Huo, *General Formulas of the
Structure Constants in the $\mathfrak{su}(N)$ Lie Algebra* (`arXiv:2108.07219v1`):

* Physical generators $\hat{\mathcal{S}}_\alpha = \hbar T_\alpha$ (Eqs. (3)–(5)) built on
  `LieAlgebra.Unitary.gellMannGenerator`.
* Explicit comparisons against the Pauli matrices ($N = 2$, Eq. (1)) and Gell-Mann matrices
  ($N = 3$, Eq. (2)), including **Erratum 1** on the printed $(3,1)$ entry of $\lambda_5$.
* The totally antisymmetric and totally symmetric structure constants `structF` and `structD`,
  trace formulas (Eq. (8)), defining commutator/anticommutator identities (Eqs. (6)–(7)),
  total (anti)symmetry, and uniqueness.
-/

public section

namespace Papers.arxiv_2108_07219

open Matrix Complex LieAlgebra.Unitary
open scoped ComplexConjugate Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Physical Generators $\hat{\mathcal{S}}_\alpha$ (Eqs. (3)–(5)) -/

/-- Physical $\mathfrak{su}(N)$ generator $\hat{\mathcal{S}}_\alpha = \hbar T_\alpha$
corresponding to Eqs. (3)–(5) of Bossion–Huo (`main.tex:136-146`). -/
noncomputable def genS (ℏ : ℝ) {N : ℕ} (α : GellMannLabel N) : Matrix (Fin N) (Fin N) ℂ :=
  (ℏ : ℂ) • gellMannGenerator α

/-- Definitional expansion of `genS`. -/
theorem genS_def (ℏ : ℝ) {N : ℕ} (α : GellMannLabel N) :
    genS ℏ α = (ℏ : ℂ) • gellMannGenerator α :=
  (rfl)

/-- For `ℏ = 1`, `genS 1 α` reduces to `gellMannGenerator α`. -/
@[simp]
theorem genS_one {N : ℕ} (α : GellMannLabel N) : genS 1 α = gellMannGenerator α := by
  simp [genS_def]

/-- Symmetric generator formula Eq. (3). -/
theorem genS_symm (ℏ : ℝ) {N : ℕ} {m n : Fin N} (h : m < n) :
    genS ℏ (.symm m n h) = ((ℏ : ℂ) / 2) • (Matrix.single m n 1 + Matrix.single n m 1) := by
  rw [genS_def, gellMannGenerator_def, smul_smul]
  congr 1
  ring

/-- Antisymmetric generator formula Eq. (4). -/
theorem genS_asymm (ℏ : ℝ) {N : ℕ} {m n : Fin N} (h : m < n) :
    genS ℏ (.asymm m n h) =
      (-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m n 1 - Matrix.single n m 1) := by
  rw [genS_def, gellMannGenerator_def, smul_smul]
  congr 1
  ring

/-- Diagonal (Cartan) generator formula Eq. (5), written in 0-based `Fin N`
corresponding to 1-based `n₁ = n.val + 1`. -/
theorem genS_diag (ℏ : ℝ) {N : ℕ} {n : Fin N} (hn : 0 < n.val) :
    genS ℏ (.diag n hn) =
      ((ℏ / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ) •
        Matrix.diagonal (fun k : Fin N ↦
          if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0) := by
  rw [genS_def, gellMannGenerator_def, smul_smul]
  congr 1
  push_cast
  ring

/-- Entrywise evaluation of `genS` for a symmetric label. -/
@[simp]
theorem genS_symm_apply (ℏ : ℝ) {N : ℕ} {m n : Fin N} (h : m < n) (i j : Fin N) :
    genS ℏ (.symm m n h) i j =
      if (i = m ∧ j = n) ∨ (i = n ∧ j = m) then (ℏ : ℂ) / 2 else 0 := by
  rw [genS_def, Matrix.smul_apply, gellMannGenerator_symm_apply h, smul_eq_mul]
  split_ifs <;> ring

/-- Entrywise evaluation of `genS` for an antisymmetric label. -/
@[simp]
theorem genS_asymm_apply (ℏ : ℝ) {N : ℕ} {m n : Fin N} (h : m < n) (i j : Fin N) :
    genS ℏ (.asymm m n h) i j =
      if i = m ∧ j = n then -Complex.I * (ℏ : ℂ) / 2
      else if i = n ∧ j = m then Complex.I * (ℏ : ℂ) / 2
      else 0 := by
  rw [genS_def, Matrix.smul_apply, gellMannGenerator_asymm_apply h, smul_eq_mul]
  split_ifs <;> ring

/-- Entrywise evaluation of `genS` for a diagonal label. -/
@[simp]
theorem genS_diag_apply (ℏ : ℝ) {N : ℕ} {n : Fin N} (hn : 0 < n.val) (i j : Fin N) :
    genS ℏ (.diag n hn) i j =
      if i = j then
        if i.val < n.val then
          ((ℏ / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ)
        else if i = n then
          ((-(n.val : ℝ) * ℏ / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ)
        else 0
      else 0 := by
  rw [genS_def, Matrix.smul_apply, gellMannGenerator_diag_apply hn, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- Every physical generator `genS ℏ α` is Hermitian. -/
theorem isHermitian_genS (ℏ : ℝ) {N : ℕ} (α : GellMannLabel N) : (genS ℏ α).IsHermitian := by
  rw [genS_def]
  have hreal : (ℏ : ℂ) • gellMannGenerator α = ℏ • gellMannGenerator α := by
    ext i j; simp [Complex.real_smul]
  rw [hreal]
  exact (isHermitian_gellMannGenerator α).smul (IsSelfAdjoint.all ℏ)

/-- Every physical generator `genS ℏ α` is traceless (`Tr[S_α] = 0`). -/
@[simp]
theorem trace_genS (ℏ : ℝ) {N : ℕ} (α : GellMannLabel N) : (genS ℏ α).trace = 0 := by
  rw [genS_def, Matrix.trace_smul, trace_gellMannGenerator, smul_zero]

/-- Trace orthogonality of physical generators: `Tr[S_α S_β] = (ℏ^2 / 2) δ_{αβ}`. -/
theorem trace_genS_mul (ℏ : ℝ) {N : ℕ} (α β : GellMannLabel N) :
    (genS ℏ α * genS ℏ β).trace = if α = β then (ℏ : ℂ) ^ 2 / 2 else 0 := by
  rw [genS_def, genS_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_gellMannGenerator_mul]
  split_ifs
  · simp; ring
  · simp

/-- Squared trace norm `Tr[S_α^2] = ℏ^2 / 2`. -/
@[simp]
theorem trace_genS_mul_self (ℏ : ℝ) {N : ℕ} (α : GellMannLabel N) :
    (genS ℏ α * genS ℏ α).trace = (ℏ : ℂ) ^ 2 / 2 := by
  simp [trace_genS_mul]

/-- Scaling `genS ℏ α` by `-i` gives an element of `LieAlgebra.Unitary.su (Fin N)`. -/
theorem neg_I_smul_genS_mem_su (ℏ : ℝ) {N : ℕ} (α : GellMannLabel N) :
    (-Complex.I) • genS ℏ α ∈ su (Fin N) := by
  rw [genS_def, smul_comm (-Complex.I) (ℏ : ℂ), ← coe_gellMannSu]
  have hreal : (ℏ : ℂ) • (gellMannSu α : Matrix (Fin N) (Fin N) ℂ) =
      ℏ • (gellMannSu α : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [hreal]
  exact (su (Fin N)).smul_mem ℏ (gellMannSu α).2

/-- Complete expansion of an arbitrary `N × N` complex matrix in `{I, S_α}` for `ℏ ≠ 0`. -/
theorem matrix_eq_tracelessProj_add_sum_genS {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) :
    A = (Matrix.trace A / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ α : GellMannLabel N,
        ((2 / (ℏ : ℂ) ^ 2) * (A * genS ℏ α).trace) • genS ℏ α := by
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  conv_lhs => rw [matrix_eq_tracelessProj_add_sum_gellMannGenerator A]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [genS_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]
  congr 1
  field_simp [hℏc]

/-! ### Concrete $N = 2$ Pauli and $N = 3$ Gell-Mann Checks & Erratum 1 -/

/-- `N = 2` spin operators Eq. (1) in terms of `TauCeti.pauli`. -/
theorem genS_finTwo_eq_pauli (ℏ : ℝ) (x : Fin 3 → ℝ) :
    ((ℏ : ℂ) / 2) • TauCeti.pauli x =
      x 0 • genS ℏ (.symm 0 1 (by decide)) +
        x 1 • genS ℏ (.asymm 0 1 (by decide)) +
        x 2 • genS ℏ (.diag 1 (by decide)) := by
  rw [gellMannGenerator_finTwo_eq_pauli x]
  simp only [genS_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- The 8 canonical `N = 3` Gell-Mann matrices $\lambda_1, \dots, \lambda_8$ (with the corrected
`+i` in the `(3,1)` entry of $\lambda_5$; cf. Eq. (2) of `main.tex:96-132`). -/
noncomputable def gellMann3 : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  | 1 => !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
  | 2 => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | 3 => !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  | 4 => !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0]
  | 5 => !![0, 0, 0; 0, 0, 1; 0, 1, 0]
  | 6 => !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
  | 7 => (1 / (Real.sqrt 3 : ℂ)) • !![1, 0, 0; 0, 1, 0; 0, 0, -2]

/-- Definitional evaluation of `gellMann3`. -/
theorem gellMann3_def (k : Fin 8) :
    gellMann3 k = match k with
      | 0 => !![0, 1, 0; 1, 0, 0; 0, 0, 0]
      | 1 => !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
      | 2 => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
      | 3 => !![0, 0, 1; 0, 0, 0; 1, 0, 0]
      | 4 => !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0]
      | 5 => !![0, 0, 0; 0, 0, 1; 0, 1, 0]
      | 6 => !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
      | 7 => (1 / (Real.sqrt 3 : ℂ)) • !![1, 0, 0; 0, 1, 0; 0, 0, -2] := by
  fin_cases k <;> rfl

/-- The literal matrix $\lambda_5$ printed in `main.tex:114-118`, whose `(3,1)` (`(2,0)`) entry is
`-i` instead of `+i`. -/
def printedLambda5 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, -Complex.I; 0, 0, 0; -Complex.I, 0, 0]

/-- Definitional expansion of `printedLambda5`. -/
theorem printedLambda5_def :
    printedLambda5 = !![0, 0, -Complex.I; 0, 0, 0; -Complex.I, 0, 0] :=
  (rfl)

/-- **Erratum 1 (`main.tex:117`)**: the printed $\lambda_5$ matrix is not Hermitian. -/
theorem erratum1_printedLambda5_not_hermitian : ¬printedLambda5.IsHermitian := by
  intro h
  have h02 := congrFun (congrFun h.eq 0) 2
  simp only [printedLambda5_def, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Complex.star_def, map_neg, Complex.conj_I, neg_neg] at h02
  have him := congrArg Complex.im h02
  norm_num at him

/-- **Erratum 1 (`main.tex:117`)**: the printed $\lambda_5$ differs from `2 • T_{A_{13}}`. -/
theorem erratum1_printedLambda5_ne_corrected :
    printedLambda5 ≠ (2 : ℂ) • gellMannGenerator (N := 3) (.asymm 0 2 (by decide)) := by
  intro h
  have h20 := congrFun (congrFun h 2) 0
  simp only [printedLambda5_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, smul_eq_mul,
    gellMannGenerator_asymm_apply] at h20
  norm_num at h20
  have him := congrArg Complex.im h20
  norm_num at him

/-- Every corrected `gellMann3 k` equals `2 • T_α` for its corresponding `GellMannLabel 3`. -/
theorem gellMann3_eq_two_smul_gellMannGenerator :
    gellMann3 0 = (2 : ℂ) • gellMannGenerator (N := 3) (.symm 0 1 (by decide)) ∧
    gellMann3 1 = (2 : ℂ) • gellMannGenerator (N := 3) (.asymm 0 1 (by decide)) ∧
    gellMann3 2 = (2 : ℂ) • gellMannGenerator (N := 3) (.diag 1 (by decide)) ∧
    gellMann3 3 = (2 : ℂ) • gellMannGenerator (N := 3) (.symm 0 2 (by decide)) ∧
    gellMann3 4 = (2 : ℂ) • gellMannGenerator (N := 3) (.asymm 0 2 (by decide)) ∧
    gellMann3 5 = (2 : ℂ) • gellMannGenerator (N := 3) (.symm 1 2 (by decide)) ∧
    gellMann3 6 = (2 : ℂ) • gellMannGenerator (N := 3) (.asymm 1 2 (by decide)) ∧
    gellMann3 7 = (2 : ℂ) • gellMannGenerator (N := 3) (.diag 2 (by decide)) := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsqrt3ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann3_def]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann3_def] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gellMann3_def]
    · norm_num; field_simp; exact hsqrt2
    · norm_num; field_simp; rw [hsqrt2]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann3_def]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann3_def] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann3_def]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann3_def] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [gellMann3_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        gellMannGenerator_diag_apply] <;>
      norm_num [hsqrt12] <;>
      field_simp [hsqrt3ne]

/-! ### Structure Constants $f_{ijk}$ and $d_{ijk}$ (Eqs. (6)–(8)) -/

/-- Totally antisymmetric structure constant $f_{\alpha\beta\gamma}$ of $\mathfrak{su}(N)$
defined via Eq. (8): `-2i Tr([T_α, T_β] T_γ)`. -/
noncomputable def structF {N : ℕ} (α β γ : GellMannLabel N) : ℝ :=
  (-2 * Complex.I *
    ((gellMannGenerator α * gellMannGenerator β -
      gellMannGenerator β * gellMannGenerator α) * gellMannGenerator γ).trace).re

/-- Definitional formula for `structF`. -/
theorem structF_def {N : ℕ} (α β γ : GellMannLabel N) :
    structF α β γ =
      (-2 * Complex.I *
        ((gellMannGenerator α * gellMannGenerator β -
          gellMannGenerator β * gellMannGenerator α) * gellMannGenerator γ).trace).re :=
  (rfl)

/-- Totally symmetric structure constant $d_{\alpha\beta\gamma}$ of $\mathfrak{su}(N)$
defined via Eq. (8): `2 Tr({T_α, T_β} T_γ)`. -/
noncomputable def structD {N : ℕ} (α β γ : GellMannLabel N) : ℝ :=
  (2 *
    ((gellMannGenerator α * gellMannGenerator β +
      gellMannGenerator β * gellMannGenerator α) * gellMannGenerator γ).trace).re

/-- Definitional formula for `structD`. -/
theorem structD_def {N : ℕ} (α β γ : GellMannLabel N) :
    structD α β γ =
      (2 *
        ((gellMannGenerator α * gellMannGenerator β +
          gellMannGenerator β * gellMannGenerator α) * gellMannGenerator γ).trace).re :=
  (rfl)

private lemma trace_comm_gellMann_re_zero {N : ℕ} (α β γ : GellMannLabel N) :
    ((gellMannGenerator α * gellMannGenerator β -
      gellMannGenerator β * gellMannGenerator α) * gellMannGenerator γ).trace.re = 0 := by
  let X := gellMannGenerator α
  let Y := gellMannGenerator β
  let Z := gellMannGenerator γ
  have hconj : star (((X * Y - Y * X) * Z).trace) = -((X * Y - Y * X) * Z).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      (isHermitian_gellMannGenerator γ).eq, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_gellMannGenerator α).eq, (isHermitian_gellMannGenerator β).eq,
      Matrix.trace_mul_comm Z (Y * X - X * Y)]
    simp [Matrix.sub_mul]
  have hre := congrArg Complex.re hconj
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

private lemma trace_anticomm_gellMann_im_zero {N : ℕ} (α β γ : GellMannLabel N) :
    ((gellMannGenerator α * gellMannGenerator β +
      gellMannGenerator β * gellMannGenerator α) * gellMannGenerator γ).trace.im = 0 := by
  let X := gellMannGenerator α
  let Y := gellMannGenerator β
  let Z := gellMannGenerator γ
  have hconj : star (((X * Y + Y * X) * Z).trace) = ((X * Y + Y * X) * Z).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      (isHermitian_gellMannGenerator γ).eq, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_gellMannGenerator α).eq, (isHermitian_gellMannGenerator β).eq,
      Matrix.trace_mul_comm Z (Y * X + X * Y)]
    simp [Matrix.add_mul, add_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Complex embedding of `structF` equals `-2i Tr([T_α, T_β] T_γ)` without real-part loss. -/
theorem structF_ofReal {N : ℕ} (α β γ : GellMannLabel N) :
    (structF α β γ : ℂ) =
      -2 * Complex.I *
        ((gellMannGenerator α * gellMannGenerator β -
          gellMannGenerator β * gellMannGenerator α) * gellMannGenerator γ).trace := by
  have him : (-2 * Complex.I *
      ((gellMannGenerator α * gellMannGenerator β -
        gellMannGenerator β * gellMannGenerator α) * gellMannGenerator γ).trace).im = 0 := by
    have hre := trace_comm_gellMann_re_zero α β γ
    simp [Complex.mul_im, hre]
  rw [structF_def]
  exact Complex.ext (by simp) (by rw [him]; simp)

/-- Complex embedding of `structD` equals `2 Tr({T_α, T_β} T_γ)` without real-part loss. -/
theorem structD_ofReal {N : ℕ} (α β γ : GellMannLabel N) :
    (structD α β γ : ℂ) =
      2 *
        ((gellMannGenerator α * gellMannGenerator β +
          gellMannGenerator β * gellMannGenerator α) * gellMannGenerator γ).trace := by
  have him : (2 *
      ((gellMannGenerator α * gellMannGenerator β +
        gellMannGenerator β * gellMannGenerator α) * gellMannGenerator γ).trace).im = 0 := by
    have h0 := trace_anticomm_gellMann_im_zero α β γ
    simp [h0]
  rw [structD_def]
  exact Complex.ext (by simp) (by simp [him])

/-- Trace formula Eq. (8) for $f_{ijk}$ in terms of $\hat{\mathcal{S}}_i$. -/
theorem structF_eq_trace_genS {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ} (α β γ : GellMannLabel N) :
    (structF α β γ : ℂ) =
      (-Complex.I * (2 / (ℏ : ℂ) ^ 3)) *
        ((genS ℏ α * genS ℏ β - genS ℏ β * genS ℏ α) * genS ℏ γ).trace := by
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  rw [structF_ofReal, genS_def, genS_def, genS_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.trace_smul, smul_eq_mul]
  field_simp [hℏc]

/-- Trace formula Eq. (8) for $d_{ijk}$ in terms of $\hat{\mathcal{S}}_i$. -/
theorem structD_eq_trace_genS {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ} (α β γ : GellMannLabel N) :
    (structD α β γ : ℂ) =
      (2 / (ℏ : ℂ) ^ 3) *
        ((genS ℏ α * genS ℏ β + genS ℏ β * genS ℏ α) * genS ℏ γ).trace := by
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  rw [structD_ofReal, genS_def, genS_def, genS_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.trace_smul, smul_eq_mul]
  field_simp [hℏc]

/-- Defining commutation relation Eq. (6):
`[S_α, S_β] = i ℏ ∑_γ f_{αβγ} S_γ`. -/
theorem comm_genS (ℏ : ℝ) {N : ℕ} (α β : GellMannLabel N) :
    genS ℏ α * genS ℏ β - genS ℏ β * genS ℏ α =
      (Complex.I * (ℏ : ℂ)) • ∑ γ : GellMannLabel N, (structF α β γ : ℂ) • genS ℏ γ := by
  let C := gellMannGenerator α * gellMannGenerator β - gellMannGenerator β * gellMannGenerator α
  have hC : C = Complex.I • ∑ γ : GellMannLabel N, (structF α β γ : ℂ) • gellMannGenerator γ := by
    have hexp := matrix_eq_tracelessProj_add_sum_gellMannGenerator C
    have htr : C.trace = 0 := by
      dsimp only [C]
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    rw [htr, zero_div, zero_smul, zero_add] at hexp
    rw [hexp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [smul_smul, structF_ofReal]
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [genS_def, genS_def]
  have hlhs : (ℏ : ℂ) • gellMannGenerator α * (ℏ : ℂ) • gellMannGenerator β -
      (ℏ : ℂ) • gellMannGenerator β * (ℏ : ℂ) • gellMannGenerator α = ((ℏ : ℂ) ^ 2) • C := by
    simp only [C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub]
    ring_nf
  rw [hlhs, hC]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [genS_def, smul_smul]
  congr 1
  ring

/-- Defining Lie bracket relation in `LieAlgebra.Unitary.su (Fin N)`:
`[gellMannSu α, gellMannSu β] = ∑_γ f_{αβγ} • gellMannSu γ`. -/
theorem bracket_gellMannSu {N : ℕ} (α β : GellMannLabel N) :
    ⁅gellMannSu α, gellMannSu β⁆ =
      ∑ γ : GellMannLabel N, structF α β γ • gellMannSu γ := by
  apply Subtype.ext
  have hcomm := comm_genS 1 α β
  simp only [genS_one, Complex.ofReal_one, mul_one] at hcomm
  rw [LieSubalgebra.coe_bracket]
  change (gellMannSu α : Matrix (Fin N) (Fin N) ℂ) * (gellMannSu β : Matrix (Fin N) (Fin N) ℂ) -
      (gellMannSu β : Matrix (Fin N) (Fin N) ℂ) * (gellMannSu α : Matrix (Fin N) (Fin N) ℂ) = _
  rw [coe_gellMannSu, coe_gellMannSu]
  have hmap : ((∑ γ : GellMannLabel N, structF α β γ • gellMannSu γ : su (Fin N)) :
      Matrix (Fin N) (Fin N) ℂ) =
      ∑ γ : GellMannLabel N, (structF α β γ : ℂ) • ((-Complex.I) • gellMannGenerator γ) := by
    simp [coe_gellMannSu]
  rw [hmap]
  have hl : (-Complex.I • gellMannGenerator α) * (-Complex.I • gellMannGenerator β) -
      (-Complex.I • gellMannGenerator β) * (-Complex.I • gellMannGenerator α) =
      -(gellMannGenerator α * gellMannGenerator β - gellMannGenerator β * gellMannGenerator α) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I,
      neg_one_smul]
    abel
  rw [hl, hcomm]
  simp only [Finset.smul_sum, ← Finset.sum_neg_distrib, smul_smul]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← neg_smul]
  congr 1
  ring

/-- Defining anticommutation relation Eq. (7):
`{S_α, S_β} = (ℏ^2 / N) δ_{αβ} I + ℏ ∑_γ d_{αβγ} S_γ`. -/
theorem anticomm_genS (ℏ : ℝ) {N : ℕ} (α β : GellMannLabel N) :
    genS ℏ α * genS ℏ β + genS ℏ β * genS ℏ α =
      (if α = β then ((ℏ : ℂ) ^ 2 / (N : ℂ)) else 0) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (ℏ : ℂ) • ∑ γ : GellMannLabel N, (structD α β γ : ℂ) • genS ℏ γ := by
  let A := gellMannGenerator α * gellMannGenerator β + gellMannGenerator β * gellMannGenerator α
  have hA : A = (if α = β then (1 : ℂ) / (N : ℂ) else 0) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ γ : GellMannLabel N, (structD α β γ : ℂ) • gellMannGenerator γ := by
    have hexp := matrix_eq_tracelessProj_add_sum_gellMannGenerator A
    have htr : A.trace = if α = β then (1 : ℂ) else 0 := by
      dsimp only [A]
      rw [Matrix.trace_add, Matrix.trace_mul_comm (gellMannGenerator β),
        trace_gellMannGenerator_mul]
      split_ifs <;> ring
    rw [htr] at hexp
    conv_lhs => rw [hexp]
    congr 1
    · congr 1
      split_ifs <;> simp
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [structD_ofReal]
  rw [genS_def, genS_def]
  have hlhs : (ℏ : ℂ) • gellMannGenerator α * (ℏ : ℂ) • gellMannGenerator β +
      (ℏ : ℂ) • gellMannGenerator β * (ℏ : ℂ) • gellMannGenerator α = ((ℏ : ℂ) ^ 2) • A := by
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add]
    ring_nf
  rw [hlhs, hA, smul_add, smul_smul]
  congr 1
  · congr 1
    split_ifs <;> simp [div_eq_mul_inv]
  · simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [genS_def, smul_smul]
    congr 1
    ring

/-! ### Total Antisymmetry of `structF` and Total Symmetry of `structD` -/

/-- Antisymmetry in the first two indices: `f_{βαγ} = -f_{αβγ}`. -/
theorem structF_swap_left {N : ℕ} (α β γ : GellMannLabel N) :
    structF β α γ = -structF α β γ := by
  simp only [structF_def]
  have hneg : (gellMannGenerator β * gellMannGenerator α -
      gellMannGenerator α * gellMannGenerator β) =
      -(gellMannGenerator α * gellMannGenerator β -
        gellMannGenerator β * gellMannGenerator α) := by abel
  rw [hneg, Matrix.neg_mul, Matrix.trace_neg, mul_neg, Complex.neg_re]

/-- Cyclic invariance of `structF`: `f_{αβγ} = f_{βγα}`. -/
theorem structF_cyclic {N : ℕ} (α β γ : GellMannLabel N) :
    structF α β γ = structF β γ α := by
  simp only [structF_def]
  congr 2
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.sub_mul, Matrix.trace_sub]
  have h1 : (gellMannGenerator α * gellMannGenerator β * gellMannGenerator γ).trace =
      (gellMannGenerator β * gellMannGenerator γ * gellMannGenerator α).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h2 : (gellMannGenerator β * gellMannGenerator α * gellMannGenerator γ).trace =
      (gellMannGenerator γ * gellMannGenerator β * gellMannGenerator α).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [h1, h2]

/-- Antisymmetry in the last two indices: `f_{αγβ} = -f_{αβγ}`. -/
theorem structF_swap_right {N : ℕ} (α β γ : GellMannLabel N) :
    structF α γ β = -structF α β γ := by
  rw [structF_cyclic, structF_swap_left, ← structF_cyclic]

/-- Antisymmetry in the first and third indices: `f_{γβα} = -f_{αβγ}`. -/
theorem structF_swap_outer {N : ℕ} (α β γ : GellMannLabel N) :
    structF γ β α = -structF α β γ := by
  rw [structF_swap_left, structF_swap_right, structF_swap_left, neg_neg]

/-- `f_{ααβ} = 0`. -/
@[simp]
theorem structF_self_left {N : ℕ} (α β : GellMannLabel N) : structF α α β = 0 := by
  have h := structF_swap_left α α β
  linarith

/-- `f_{αββ} = 0`. -/
@[simp]
theorem structF_self_right {N : ℕ} (α β : GellMannLabel N) : structF α β β = 0 := by
  have h := structF_swap_right α β β
  linarith

/-- `f_{αβα} = 0`. -/
@[simp]
theorem structF_self_outer {N : ℕ} (α β : GellMannLabel N) : structF α β α = 0 := by
  have h := structF_swap_outer α β α
  linarith

/-- Symmetry in the first two indices: `d_{βαγ} = d_{αβγ}`. -/
theorem structD_swap_left {N : ℕ} (α β γ : GellMannLabel N) :
    structD β α γ = structD α β γ := by
  simp only [structD_def, add_comm]

/-- Cyclic invariance of `structD`: `d_{αβγ} = d_{βγα}`. -/
theorem structD_cyclic {N : ℕ} (α β γ : GellMannLabel N) :
    structD α β γ = structD β γ α := by
  simp only [structD_def]
  congr 2
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.add_mul, Matrix.trace_add]
  have h1 : (gellMannGenerator α * gellMannGenerator β * gellMannGenerator γ).trace =
      (gellMannGenerator β * gellMannGenerator γ * gellMannGenerator α).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h2 : (gellMannGenerator β * gellMannGenerator α * gellMannGenerator γ).trace =
      (gellMannGenerator γ * gellMannGenerator β * gellMannGenerator α).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [h1, h2]

/-- Symmetry in the last two indices: `d_{αγβ} = d_{αβγ}`. -/
theorem structD_swap_right {N : ℕ} (α β γ : GellMannLabel N) :
    structD α γ β = structD α β γ := by
  rw [structD_cyclic, structD_swap_left, ← structD_cyclic]

/-- Symmetry in the first and third indices: `d_{γβα} = d_{αβγ}`. -/
theorem structD_swap_outer {N : ℕ} (α β γ : GellMannLabel N) :
    structD γ β α = structD α β γ := by
  rw [structD_swap_left, structD_swap_right, structD_swap_left]

/-- Uniqueness of structure constants `structF` from Eq. (6) when `ℏ ≠ 0`. -/
theorem structF_unique {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ} {α β : GellMannLabel N}
    {c : GellMannLabel N → ℝ}
    (hc : genS ℏ α * genS ℏ β - genS ℏ β * genS ℏ α =
      (Complex.I * (ℏ : ℂ)) • ∑ γ : GellMannLabel N, (c γ : ℂ) • genS ℏ γ) :
    ∀ γ : GellMannLabel N, c γ = structF α β γ := by
  intro γ
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have htr := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦
    (-Complex.I * (2 / (ℏ : ℂ) ^ 3)) * (M * genS ℏ γ).trace) hc
  rw [← structF_eq_trace_genS hℏ α β γ] at htr
  simp only [Finset.smul_sum, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, trace_genS_mul] at htr
  have hterm : ∀ x : GellMannLabel N,
      Complex.I * (ℏ : ℂ) * ((c x : ℂ) * (if x = γ then (ℏ : ℂ) ^ 2 / 2 else 0)) =
        if x = γ then Complex.I * (ℏ : ℂ) ^ 3 / 2 * (c γ : ℂ) else 0 := by
    intro x
    split_ifs with h
    · subst h; ring
    · simp
  simp_rw [hterm] at htr
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
  have hsimp : (-Complex.I * (2 / (ℏ : ℂ) ^ 3)) * (Complex.I * (ℏ : ℂ) ^ 3 / 2 * (c γ : ℂ)) =
      (c γ : ℂ) := by
    calc (-Complex.I * (2 / (ℏ : ℂ) ^ 3)) * (Complex.I * (ℏ : ℂ) ^ 3 / 2 * (c γ : ℂ))
      _ = (-(Complex.I * Complex.I)) * ((2 / (ℏ : ℂ) ^ 3) * ((ℏ : ℂ) ^ 3 / 2)) * (c γ : ℂ) := by
          ring
      _ = (c γ : ℂ) := by
          rw [Complex.I_mul_I, neg_neg, one_mul]
          field_simp [hℏc]
  rw [hsimp] at htr
  exact Complex.ofReal_injective htr.symm

/-- Uniqueness of symmetric structure constants `structD` from Eq. (7) when `ℏ ≠ 0`. -/
theorem structD_unique {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ} {α β : GellMannLabel N}
    {c : GellMannLabel N → ℝ}
    (hc : genS ℏ α * genS ℏ β + genS ℏ β * genS ℏ α =
      (if α = β then ((ℏ : ℂ) ^ 2 / (N : ℂ)) else 0) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (ℏ : ℂ) • ∑ γ : GellMannLabel N, (c γ : ℂ) • genS ℏ γ) :
    ∀ γ : GellMannLabel N, c γ = structD α β γ := by
  intro γ
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have htr := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦
    (2 / (ℏ : ℂ) ^ 3) * (M * genS ℏ γ).trace) hc
  rw [← structD_eq_trace_genS hℏ α β γ] at htr
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
    trace_genS, smul_eq_mul, mul_zero, zero_add, Finset.smul_sum, Matrix.sum_mul,
    Matrix.trace_sum, trace_genS_mul] at htr
  have hterm : ∀ x : GellMannLabel N,
      (ℏ : ℂ) * ((c x : ℂ) * (if x = γ then (ℏ : ℂ) ^ 2 / 2 else 0)) =
        if x = γ then (ℏ : ℂ) ^ 3 / 2 * (c γ : ℂ) else 0 := by
    intro x
    split_ifs with h
    · subst h; ring
    · simp
  simp_rw [hterm] at htr
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
  have hsimp : (2 / (ℏ : ℂ) ^ 3) * ((ℏ : ℂ) ^ 3 / 2 * (c γ : ℂ)) = (c γ : ℂ) := by
    field_simp [hℏc]
  rw [hsimp] at htr
  exact Complex.ofReal_injective htr.symm

end Papers.arxiv_2108_07219
