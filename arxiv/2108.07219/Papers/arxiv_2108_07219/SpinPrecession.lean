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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2108_07219.AntisymmetricConstants

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-$N$ Spin Precession, Pure-State Coherences, and Erratum 3 (`main.tex:300-315`)

This module formalizes the general-$N$ mapping Hamiltonian, density-matrix expansion, spin
precession equations, and pure-state transformation (`main.tex:300-315`) of Duncan Bossion and
Pengfei Huo (`arXiv:2108.07219v1`):

* **Erratum 3 (`main.tex:302-304`)**: counterexamples at `N = 2`, `ℏ = 1` for the printed
  general-`N` Hamiltonian coefficient `(1/ℏ) Tr[Ĥ Ŝ_k]` and density-matrix factor `(1/2) ∑ 𝒮_k Ŝ_k`,
  together with the sharp repaired expansions `repairedHamiltonianExpansion` (`2/ℏ`) and
  `repairedDensityExpansion` (`2/ℏ^2`) for all `N : ℕ` and `ℏ ≠ 0`.
* **General-$N$ spin precession (`\label{dSdt}`, `main.tex:305-308`)**: exact equivalence
  `quantumLiouville_iff_spinPrecession` between the quantum Liouville equation
  `i ℏ ρ' = [H, ρ]` and `(d/dt) 𝒮_α = (1/ℏ) ∑_{β,γ} f_{αβγ} H_β 𝒮_γ` along entrywise
  differentiable curves of Hermitian trace-1 density matrices.
* **Pure-state coherence transformation (`main.tex:310-314`)**: explicit state-to-spin mapping
  `pureStateS` (Eqs. (25)–(26)), trace pairing with `pureDensity`, norm-squared identity
  `sum_sq_pureStateS`, forward derivation from TDSE `i ℏ c' = H *ᵥ c`, and converse equivalence
  up to a real $U(1)$ phase frequency on normalized curves.
-/

public section

namespace Papers.arxiv_2108_07219

open Matrix Complex LieAlgebra.Unitary
open scoped ComplexConjugate

/-! ### General-$N$ Operator Expansions and Erratum 3 (`main.tex:300-304`) -/

/-- Spin expectation value `𝒮_α = Tr[ρ Ŝ_α]` (as a real expectation value). -/
noncomputable def spinExpectation (ℏ : ℝ) {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ)
    (α : GellMannLabel N) : ℝ :=
  (ρ * genS ℏ α).trace.re

/-- Definitional formula for `spinExpectation`. -/
theorem spinExpectation_def (ℏ : ℝ) {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ)
    (α : GellMannLabel N) :
    spinExpectation ℏ ρ α = (ρ * genS ℏ α).trace.re :=
  (rfl)

/-- Repaired Hamiltonian coefficient `ℋ_α = (2 / ℏ) Tr[H Ŝ_α]` (cf. `main.tex:304`, where
the factor `2` was omitted; see Erratum 3). -/
noncomputable def hamiltonianCoeff (ℏ : ℝ) {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (α : GellMannLabel N) : ℝ :=
  ((2 / (ℏ : ℂ)) * (H * genS ℏ α).trace).re

/-- Definitional formula for `hamiltonianCoeff`. -/
theorem hamiltonianCoeff_def (ℏ : ℝ) {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (α : GellMannLabel N) :
    hamiltonianCoeff ℏ H α = ((2 / (ℏ : ℂ)) * (H * genS ℏ α).trace).re :=
  (rfl)

/-- Literal printed Hamiltonian coefficient `(1 / ℏ) Tr[H Ŝ_α]` from `main.tex:304`. -/
noncomputable def printedHamiltonianCoeff (ℏ : ℝ) {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (α : GellMannLabel N) : ℝ :=
  ((1 / (ℏ : ℂ)) * (H * genS ℏ α).trace).re

/-- Definitional formula for `printedHamiltonianCoeff`. -/
theorem printedHamiltonianCoeff_def (ℏ : ℝ) {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (α : GellMannLabel N) :
    printedHamiltonianCoeff ℏ H α = ((1 / (ℏ : ℂ)) * (H * genS ℏ α).trace).re :=
  (rfl)

private lemma trace_mul_genS_im_eq_zero (ℏ : ℝ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (α : GellMannLabel N) :
    (A * genS ℏ α).trace.im = 0 := by
  rw [genS_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im,
    trace_mul_gellMannGenerator_im_eq_zero hA α, Complex.ofReal_im]
  ring

/-- For Hermitian `ρ`, the complex embedding of `spinExpectation ℏ ρ α` equals
`Tr[ρ Ŝ_α]`. -/
theorem spinExpectation_ofReal (ℏ : ℝ) {N : ℕ} {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsHermitian) (α : GellMannLabel N) :
    (spinExpectation ℏ ρ α : ℂ) = (ρ * genS ℏ α).trace := by
  rw [spinExpectation_def]
  exact Complex.ext (by simp) (by simp [trace_mul_genS_im_eq_zero ℏ hρ α])

/-- For Hermitian `H`, the complex embedding of `hamiltonianCoeff ℏ H α` equals
`(2 / ℏ) * Tr[H Ŝ_α]`. -/
theorem hamiltonianCoeff_ofReal (ℏ : ℝ) {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (α : GellMannLabel N) :
    (hamiltonianCoeff ℏ H α : ℂ) = (2 / (ℏ : ℂ)) * (H * genS ℏ α).trace := by
  have him : ((2 / (ℏ : ℂ)) * (H * genS ℏ α).trace).im = 0 := by
    have htr : (H * genS ℏ α).trace.im = 0 := trace_mul_genS_im_eq_zero ℏ hH α
    have hdiv : (2 / (ℏ : ℂ)).im = 0 := by
      have h2 : (2 / (ℏ : ℂ)) = ((2 / ℏ : ℝ) : ℂ) := by push_cast; rfl
      rw [h2, Complex.ofReal_im]
    simp [Complex.mul_im, htr, hdiv]
  rw [hamiltonianCoeff_def]
  exact Complex.ext (by simp) (by simp [him])

/-- For `ℏ ≠ 0`, `hamiltonianCoeff ℏ H α = 2 * (H * gellMannGenerator α).trace.re`. -/
theorem hamiltonianCoeff_eq_two_trace_gellMann {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (α : GellMannLabel N) :
    hamiltonianCoeff ℏ H α = 2 * (H * gellMannGenerator α).trace.re := by
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  rw [hamiltonianCoeff_def, genS_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hc : (2 / (ℏ : ℂ)) * ((ℏ : ℂ) * (H * gellMannGenerator α).trace) =
      2 * (H * gellMannGenerator α).trace := by
    field_simp [hℏc]
  rw [hc]
  norm_num

/-- Literal printed Hamiltonian expansion from `main.tex:302-304`. -/
noncomputable def printedHamiltonianExpansion (ℏ : ℝ) {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (H.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    (1 / (ℏ : ℂ)) • ∑ α : GellMannLabel N, (printedHamiltonianCoeff ℏ H α : ℂ) • genS ℏ α

/-- Repaired general-`N` Hamiltonian expansion with `hamiltonianCoeff` (`2 / ℏ` factor). -/
noncomputable def repairedHamiltonianExpansion (ℏ : ℝ) {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (H.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    (1 / (ℏ : ℂ)) • ∑ α : GellMannLabel N, (hamiltonianCoeff ℏ H α : ℂ) • genS ℏ α

/-- Literal printed density-matrix expansion from `main.tex:304` (with `1 / 2` in place of
`2 / ℏ^2`). -/
noncomputable def printedDensityExpansion (ℏ : ℝ) {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((1 : ℂ) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    (1 / 2 : ℂ) • ∑ α : GellMannLabel N, (spinExpectation ℏ ρ α : ℂ) • genS ℏ α

/-- Repaired general-`N` density-matrix expansion with `(2 / ℏ^2)` prefactor. -/
noncomputable def repairedDensityExpansion (ℏ : ℝ) {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((1 : ℂ) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    (2 / (ℏ : ℂ) ^ 2) • ∑ α : GellMannLabel N, (spinExpectation ℏ ρ α : ℂ) • genS ℏ α

/-- **Erratum 3a (`main.tex:304`)**: for `N = 2`, `ℏ = 1`, the printed Hamiltonian expansion
using `(1 / ℏ) Tr[H Ŝ_k]` fails to reconstruct `H = T_{S_{01}}` (giving `(1 / 2) H`). -/
theorem erratum3_printedHamiltonianExpansion_ne_self :
    let H := gellMannGenerator (N := 2) (.symm 0 1 (by decide))
    H.IsHermitian ∧ H.trace = 0 ∧ printedHamiltonianExpansion 1 H ≠ H := by
  intro H
  have hHtr : H.trace = 0 := trace_gellMannGenerator (.symm 0 1 (by decide))
  refine ⟨isHermitian_gellMannGenerator (.symm 0 1 (by decide)), hHtr, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have hcoeff : ∀ α : GellMannLabel 2,
      (printedHamiltonianCoeff 1 H α : ℂ) =
        if α = .symm 0 1 (by decide) then (1 / 2 : ℂ) else 0 := by
    intro α
    by_cases ha : α = .symm 0 1 (by decide)
    · subst ha
      simp only [printedHamiltonianCoeff_def, H, genS_one, Complex.ofReal_one, div_one, one_mul,
        trace_gellMannGenerator_mul_self, ↓reduceIte]
      norm_num
    · have htr : (H * genS 1 α).trace = 0 := by
        simpa [H, genS_one] using
          trace_gellMannGenerator_mul_of_ne (Ne.symm ha)
      simp only [printedHamiltonianCoeff_def, htr, mul_zero, Complex.zero_re, Complex.ofReal_zero,
        ha, ↓reduceIte]
  simp only [printedHamiltonianExpansion, Complex.ofReal_one, div_one, one_smul, genS_one,
    hHtr, zero_div, zero_smul, zero_add, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h01
  simp_rw [hcoeff] at h01
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h01
  simp [H] at h01

/-- **Erratum 3b (`main.tex:304`)**: for `N = 2`, `ℏ = 1`, the printed density-matrix expansion
with factor `1 / 2` fails on the pure Hermitian trace-1 matrix `[[1/2, 1/2], [1/2, 1/2]]`. -/
theorem erratum3_printedDensityExpansion_ne_self :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
    ρ.IsHermitian ∧ ρ.trace = 1 ∧ printedDensityExpansion 1 ρ ≠ ρ := by
  intro ρ
  have hρ : ρ.IsHermitian := by
    rw [Matrix.IsHermitian.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ρ]
  have htr : ρ.trace = 1 := by
    simp [ρ, Matrix.trace]
    norm_num
  refine ⟨hρ, htr, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [printedDensityExpansion, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.sum_apply, genS_one, smul_eq_mul, Nat.cast_ofNat] at h01
  have h01_lhs : ∀ α : GellMannLabel 2,
      ((spinExpectation 1 ρ α : ℂ) * gellMannGenerator α 0 1) =
        if α = .symm 0 1 (by decide) then (1 / 4 : ℂ) else 0 := by
    intro α
    rw [spinExpectation_ofReal 1 hρ α, genS_one]
    cases α with
    | symm m n hmn =>
      have hm : m = 0 := by fin_cases m <;> fin_cases n <;> simp_all
      have hn : n = 1 := by fin_cases m <;> fin_cases n <;> simp_all
      subst hm hn
      have htr1 : (ρ * gellMannGenerator (.symm 0 1 hmn)).trace = (1 / 2 : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, ρ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, gellMannGenerator_symm_apply]
        norm_num
      rw [htr1]
      simp only [↓reduceIte, gellMannGenerator_symm_apply]
      norm_num
    | asymm m n hmn =>
      have hm : m = 0 := by fin_cases m <;> fin_cases n <;> simp_all
      have hn : n = 1 := by fin_cases m <;> fin_cases n <;> simp_all
      subst hm hn
      have htr2 : (ρ * gellMannGenerator (.asymm 0 1 hmn)).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, ρ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, gellMannGenerator_asymm_apply]
        norm_num
        ring
      rw [htr2]
      simp
    | diag k hk =>
      have hne : (GellMannLabel.diag k hk : GellMannLabel 2) ≠ .symm 0 1 (by decide) := by simp
      simp [hne, gellMannGenerator_diag_apply]
  simp_rw [h01_lhs] at h01
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h01
  simp only [ρ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

/-- **Sharp repair of Hamiltonian expansion**: for any `N : ℕ`, `ℏ ≠ 0`, and Hermitian `H`,
`repairedHamiltonianExpansion ℏ H = H`. -/
theorem repairedHamiltonianExpansion_eq_self {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    repairedHamiltonianExpansion ℏ H = H := by
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  rw [repairedHamiltonianExpansion, Finset.smul_sum]
  conv_rhs => rw [matrix_eq_tracelessProj_add_sum_genS hℏ H]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hamiltonianCoeff_ofReal ℏ hH α, smul_smul]
  congr 1
  field_simp [hℏc]

/-- **Sharp repair of density-matrix expansion**: for any `N : ℕ`, `ℏ ≠ 0`, and Hermitian
trace-1 matrix `ρ`, `repairedDensityExpansion ℏ ρ = ρ`. -/
theorem repairedDensityExpansion_eq_self {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ}
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    repairedDensityExpansion ℏ ρ = ρ := by
  rw [repairedDensityExpansion, Finset.smul_sum]
  conv_rhs => rw [matrix_eq_tracelessProj_add_sum_genS hℏ ρ]
  rw [htr]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [spinExpectation_ofReal ℏ hρ α, smul_smul]

/-! ### General-$N$ Spin-Precession Equivalence Eq. (24) `\label{dSdt}` (`main.tex:305-308`) -/

/-- Exact commutator formula `[H, ρ] = i (2 / ℏ^2) ∑_α (∑_{β,γ} f_{αβγ} H_β 𝒮_γ) Ŝ_α` for
arbitrary Hermitian `H` and `ρ`. -/
theorem comm_hamiltonian_density {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ}
    {H ρ : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    H * ρ - ρ * H =
      (Complex.I * (2 / (ℏ : ℂ) ^ 2)) •
        ∑ α : GellMannLabel N,
          ((∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
            structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ ρ γ : ℝ) : ℂ) •
            genS ℏ α := by
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hexpH : H = (H.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      (1 / (ℏ : ℂ)) • ∑ β : GellMannLabel N, (hamiltonianCoeff ℏ H β : ℂ) • genS ℏ β :=
    (repairedHamiltonianExpansion_eq_self hℏ hH).symm
  have hexpρ : ρ = (ρ.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      (2 / (ℏ : ℂ) ^ 2) • ∑ γ : GellMannLabel N, (spinExpectation ℏ ρ γ : ℂ) • genS ℏ γ := by
    rw [Finset.smul_sum]
    conv_lhs => rw [matrix_eq_tracelessProj_add_sum_genS hℏ ρ]
    congr 1
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [spinExpectation_ofReal ℏ hρ γ, smul_smul]
  let H1 := (1 / (ℏ : ℂ)) • ∑ β : GellMannLabel N, (hamiltonianCoeff ℏ H β : ℂ) • genS ℏ β
  let ρ1 := (2 / (ℏ : ℂ) ^ 2) • ∑ γ : GellMannLabel N, (spinExpectation ℏ ρ γ : ℂ) • genS ℏ γ
  have hred : H * ρ - ρ * H = H1 * ρ1 - ρ1 * H1 := by
    let cH : ℂ := H.trace / (N : ℂ)
    let cρ : ℂ := ρ.trace / (N : ℂ)
    have hcomm_id_l : ∀ c : ℂ, ∀ M : Matrix (Fin N) (Fin N) ℂ,
        (c • (1 : Matrix (Fin N) (Fin N) ℂ)) * M = c • M := fun c M ↦ by simp
    have hcomm_id_r : ∀ c : ℂ, ∀ M : Matrix (Fin N) (Fin N) ℂ,
        M * (c • (1 : Matrix (Fin N) (Fin N) ℂ)) = c • M := fun c M ↦ by simp
    conv_lhs => rw [hexpH, hexpρ]
    change (cH • 1 + H1) * (cρ • 1 + ρ1) - (cρ • 1 + ρ1) * (cH • 1 + H1) = H1 * ρ1 - ρ1 * H1
    simp only [Matrix.add_mul, Matrix.mul_add]
    simp only [hcomm_id_l, hcomm_id_r, smul_smul]
    rw [mul_comm cH cρ]
    abel
  have hmul1 : H1 * ρ1 - ρ1 * H1 = ((1 / (ℏ : ℂ)) * (2 / (ℏ : ℂ) ^ 2)) •
      ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
        ((hamiltonianCoeff ℏ H β : ℂ) * (spinExpectation ℏ ρ γ : ℂ)) •
          (genS ℏ β * genS ℏ γ - genS ℏ γ * genS ℏ β) := by
    have hp1 : H1 * ρ1 = ((1 / (ℏ : ℂ)) * (2 / (ℏ : ℂ) ^ 2)) •
        ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          ((hamiltonianCoeff ℏ H β : ℂ) * (spinExpectation ℏ ρ γ : ℂ)) •
            (genS ℏ β * genS ℏ γ) := by
      dsimp only [H1, ρ1]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Matrix.mul_smul, smul_smul]
    have hp2 : ρ1 * H1 = ((1 / (ℏ : ℂ)) * (2 / (ℏ : ℂ) ^ 2)) •
        ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          ((hamiltonianCoeff ℏ H β : ℂ) * (spinExpectation ℏ ρ γ : ℂ)) •
            (genS ℏ γ * genS ℏ β) := by
      dsimp only [H1, ρ1]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (2 / (ℏ : ℂ) ^ 2)]
      congr 1
      rw [Matrix.sum_mul]
      conv_lhs =>
        arg 2; ext γ
        rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Matrix.mul_smul, smul_smul, mul_comm (spinExpectation ℏ ρ γ : ℂ)]
    rw [hp1, hp2, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← smul_sub]
  have hinner : ∀ β γ : GellMannLabel N,
      ((hamiltonianCoeff ℏ H β : ℂ) * (spinExpectation ℏ ρ γ : ℂ)) •
        (genS ℏ β * genS ℏ γ - genS ℏ γ * genS ℏ β) =
      (Complex.I * (ℏ : ℂ)) • ∑ α : GellMannLabel N,
        (((structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ ρ γ : ℝ) : ℂ) •
          genS ℏ α) := by
    intro β γ
    rw [comm_genS ℏ β γ, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_smul, (structF_cyclic α β γ).symm]
    push_cast
    congr 1
    ring
  rw [hred, hmul1]
  simp_rw [hinner, ← Finset.smul_sum, smul_smul]
  have hscalar : ((1 / (ℏ : ℂ)) * (2 / (ℏ : ℂ) ^ 2)) * (Complex.I * (ℏ : ℂ)) =
      Complex.I * (2 / (ℏ : ℂ) ^ 2) := by
    field_simp [hℏc]
  rw [hscalar]
  congr 1
  have hswap : (∑ β : GellMannLabel N, ∑ γ : GellMannLabel N, ∑ α : GellMannLabel N,
      ((structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ ρ γ : ℝ) : ℂ) • genS ℏ α) =
      ∑ α : GellMannLabel N, ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
        ((structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ ρ γ : ℝ) : ℂ) •
          genS ℏ α := by
    calc (∑ β, ∑ γ, ∑ α,
        ((structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ ρ γ : ℝ) : ℂ) • genS ℏ α)
      _ = ∑ β, ∑ α, ∑ γ,
            ((structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ ρ γ : ℝ) : ℂ) •
              genS ℏ α := Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ γ,
            ((structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ ρ γ : ℝ) : ℂ) •
              genS ℏ α := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Complex.ofReal_sum, Finset.sum_smul]

/-- Derivative of `spinExpectation ℏ (ρ s) α` along an entrywise differentiable curve `ρ`. -/
theorem hasDerivAt_spinExpectation (ℏ : ℝ) {N : ℕ} {ρ : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {ρ' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hρ : ∀ i j : Fin N, HasDerivAt (fun s ↦ ρ s i j) (ρ' i j) t) (α : GellMannLabel N) :
    HasDerivAt (fun s ↦ spinExpectation ℏ (ρ s) α) ((ρ' * genS ℏ α).trace.re) t := by
  have htr : HasDerivAt (fun s ↦ (ρ s * genS ℏ α).trace) (ρ' * genS ℏ α).trace t := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
    refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ ?_
    exact (hρ i j).mul_const (genS ℏ α j i)
  have hre : HasDerivAt (fun s ↦ Complex.reCLM (ρ s * genS ℏ α).trace)
      (Complex.reCLM (ρ' * genS ℏ α).trace) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t htr
  simpa only [spinExpectation_def, Complex.reCLM_apply] using hre

private lemma isHermitian_deriv_of_isHermitian {N : ℕ}
    {ρ : ℝ → Matrix (Fin N) (Fin N) ℂ} {ρ' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hρ : ∀ i j : Fin N, HasDerivAt (fun s ↦ ρ s i j) (ρ' i j) t)
    (hherm : ∀ s, (ρ s).IsHermitian) : ρ'.IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  have h1 : HasDerivAt (fun s ↦ ρ s i j) (ρ' i j) t := hρ i j
  have h2 : HasDerivAt (fun s ↦ star (ρ s j i)) (star (ρ' j i)) t := (hρ j i).star
  have heq : (fun s ↦ star (ρ s j i)) = fun s ↦ ρ s i j := by
    ext s
    exact congrFun (congrFun (hherm s).eq i) j
  rw [heq] at h2
  exact (h1.unique h2).symm

private lemma trace_deriv_eq_zero_of_trace_const {N : ℕ}
    {ρ : ℝ → Matrix (Fin N) (Fin N) ℂ} {ρ' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hρ : ∀ i j : Fin N, HasDerivAt (fun s ↦ ρ s i j) (ρ' i j) t) (c : ℂ)
    (htr : ∀ s, (ρ s).trace = c) : ρ'.trace = 0 := by
  have h1 : HasDerivAt (fun s ↦ (ρ s).trace) ρ'.trace t := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hρ i i
  have h2 : HasDerivAt (fun s ↦ (ρ s).trace) 0 t := by
    have hfun : (fun s ↦ (ρ s).trace) = fun _ ↦ c := funext htr
    rw [hfun]
    exact hasDerivAt_const t c
  exact h1.unique h2

/-- **General-$N$ Spin-Precession Equivalence (Eq. (24) `\label{dSdt}`, `main.tex:305-308`)**:
along any entrywise differentiable curve of Hermitian trace-1 density matrices, the quantum
Liouville equation `i ℏ ρ' = [H, ρ]` is equivalent to the $\mathfrak{su}(N)$ spin-precession
EOMs `(d/dt) 𝒮_α = (1 / ℏ) ∑_{β,γ} f_{αβγ} H_β 𝒮_γ`. -/
theorem quantumLiouville_iff_spinPrecession {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    {ρ : ℝ → Matrix (Fin N) (Fin N) ℂ} {ρ' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hρ_deriv : ∀ i j : Fin N, HasDerivAt (fun s ↦ ρ s i j) (ρ' i j) t)
    (hρ_herm : ∀ s, (ρ s).IsHermitian) (hρ_tr : ∀ s, (ρ s).trace = 1) :
    (Complex.I * (ℏ : ℂ)) • ρ' = H * ρ t - ρ t * H ↔
      ∀ α : GellMannLabel N,
        (ρ' * genS ℏ α).trace.re =
          (1 / ℏ) * ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
            structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ := by
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hρ'_herm : ρ'.IsHermitian := isHermitian_deriv_of_isHermitian hρ_deriv hρ_herm
  have hρ'_tr : ρ'.trace = 0 := trace_deriv_eq_zero_of_trace_const hρ_deriv 1 hρ_tr
  constructor
  · intro hL α
    have htr := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦
      ((-Complex.I / (ℏ : ℂ)) * (2 / (ℏ : ℂ) ^ 2) * (M * genS ℏ α).trace)) hL
    rw [comm_hamiltonian_density hℏ hH (hρ_herm t)] at htr
    simp only [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      trace_genS_mul] at htr
    have hterm : ∀ x : GellMannLabel N,
        ((∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          structF x β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ : ℝ) : ℂ) *
          (if x = α then (ℏ : ℂ) ^ 2 / 2 else 0) =
        if x = α then
          ((∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
            structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ : ℝ) : ℂ) *
            ((ℏ : ℂ) ^ 2 / 2)
        else 0 := by
      intro x; split_ifs with hx
      · subst hx; rfl
      · simp
    simp_rw [hterm] at htr
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
    have hlhs : (-Complex.I / (ℏ : ℂ)) * (2 / (ℏ : ℂ) ^ 2) *
        ((Complex.I * (ℏ : ℂ)) * (ρ' * genS ℏ α).trace) =
        (2 / (ℏ : ℂ) ^ 2) * (ρ' * genS ℏ α).trace := by
      calc (-Complex.I / (ℏ : ℂ)) * (2 / (ℏ : ℂ) ^ 2) *
            ((Complex.I * (ℏ : ℂ)) * (ρ' * genS ℏ α).trace)
        _ = -(Complex.I * Complex.I) * ((ℏ : ℂ) / (ℏ : ℂ)) *
              ((2 / (ℏ : ℂ) ^ 2) * (ρ' * genS ℏ α).trace) := by ring
        _ = (2 / (ℏ : ℂ) ^ 2) * (ρ' * genS ℏ α).trace := by
            rw [Complex.I_mul_I, div_self hℏc]; ring
    have hrhs : (-Complex.I / (ℏ : ℂ)) * (2 / (ℏ : ℂ) ^ 2) *
        (Complex.I * (2 / (ℏ : ℂ) ^ 2) *
          (((∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
            structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ : ℝ) : ℂ) *
            ((ℏ : ℂ) ^ 2 / 2))) =
        (2 / (ℏ : ℂ) ^ 2) * ((1 / (ℏ : ℂ)) *
          ((∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
            structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ : ℝ) : ℂ)) := by
      calc (-Complex.I / (ℏ : ℂ)) * (2 / (ℏ : ℂ) ^ 2) *
            (Complex.I * (2 / (ℏ : ℂ) ^ 2) *
              (((∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
                structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ : ℝ) : ℂ) *
                ((ℏ : ℂ) ^ 2 / 2)))
        _ = -(Complex.I * Complex.I) * ((ℏ : ℂ) ^ 2 / (ℏ : ℂ) ^ 2) *
              ((2 / (ℏ : ℂ) ^ 2) * ((1 / (ℏ : ℂ)) *
                ((∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
                  structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ : ℝ) : ℂ))) :=
            by ring
        _ = (2 / (ℏ : ℂ) ^ 2) * ((1 / (ℏ : ℂ)) *
              ((∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
                structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ : ℝ) : ℂ)) := by
            rw [Complex.I_mul_I, div_self (pow_ne_zero 2 hℏc)]; ring
    rw [hlhs, hrhs] at htr
    have h2ne : (2 / (ℏ : ℂ) ^ 2) ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hℏc)
    have htr2 := mul_left_cancel₀ h2ne htr
    have hre := congrArg Complex.re htr2
    have hc : ((1 / (ℏ : ℂ)) *
        ((∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ : ℝ) : ℂ)) =
        (((1 / ℏ) * ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.ofReal_re] at hre
    exact hre
  · intro hS
    rw [comm_hamiltonian_density hℏ hH (hρ_herm t)]
    conv_lhs => rw [matrix_eq_tracelessProj_add_sum_genS hℏ ρ']
    rw [hρ'_tr, zero_div, zero_smul, zero_add, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have htr_re : (ρ' * genS ℏ α).trace = ((ρ' * genS ℏ α).trace.re : ℂ) :=
      Complex.ext rfl (by simp [trace_mul_genS_im_eq_zero ℏ hρ'_herm α])
    rw [htr_re, hS α, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp [hℏc]

/-- Convenience form of `quantumLiouville_iff_spinPrecession` yielding `HasDerivAt` for each
`spinExpectation`. -/
theorem quantumLiouville_implies_spinPrecession {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    {ρ : ℝ → Matrix (Fin N) (Fin N) ℂ} {ρ' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hρ_deriv : ∀ i j : Fin N, HasDerivAt (fun s ↦ ρ s i j) (ρ' i j) t)
    (hρ_herm : ∀ s, (ρ s).IsHermitian) (hρ_tr : ∀ s, (ρ s).trace = 1)
    (hL : (Complex.I * (ℏ : ℂ)) • ρ' = H * ρ t - ρ t * H) (α : GellMannLabel N) :
    HasDerivAt (fun s ↦ spinExpectation ℏ (ρ s) α)
      ((1 / ℏ) * ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
        structF α β γ * hamiltonianCoeff ℏ H β * spinExpectation ℏ (ρ t) γ) t := by
  have hS := (quantumLiouville_iff_spinPrecession hℏ hH hρ_deriv hρ_herm hρ_tr).mp hL α
  exact (hasDerivAt_spinExpectation ℏ hρ_deriv α).congr_deriv hS

/-! ### Pure-State Coherence Transformation Eqs. (25)–(26) & TDSE (`main.tex:310-314`) -/

/-- Pure-state density matrix `|Ψ⟩⟨Ψ|` with entries `c i * star (c j)`. -/
def pureDensity {N : ℕ} (c : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ c i * star (c j)

/-- Entrywise evaluation of `pureDensity`. -/
@[simp]
theorem pureDensity_apply {N : ℕ} (c : Fin N → ℂ) (i j : Fin N) :
    pureDensity c i j = c i * star (c j) :=
  (rfl)

/-- Every `pureDensity c` is Hermitian. -/
theorem isHermitian_pureDensity {N : ℕ} (c : Fin N → ℂ) : (pureDensity c).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  simp [mul_comm]

/-- Trace of `pureDensity c` equals `∑ i, ‖c i‖ ^ 2`. -/
theorem trace_pureDensity {N : ℕ} (c : Fin N → ℂ) :
    (pureDensity c).trace = ∑ i : Fin N, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, pureDensity_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Pure-state spin transformation Eqs. (25)–(26) (`main.tex:312-313`):
`S_{S_{nm}} = Re(c_m^* c_n)`, `S_{A_{nm}} = Im(c_m^* c_n)`, and
`S_{D_n} = ∑_{k < n} |c_k|^2 / √(2(n+1)n) - √(n / (2(n+1))) |c_n|^2`. -/
noncomputable def pureStateS {N : ℕ} (c : Fin N → ℂ) : GellMannLabel N → ℝ
  | .symm m n _ => (star (c m) * c n).re
  | .asymm m n _ => (star (c m) * c n).im
  | .diag n _ =>
      (∑ k : Fin N, if k.val < n.val then
        (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ))) * ‖c k‖ ^ 2 else 0) -
        Real.sqrt ((n.val : ℝ) / (2 * ((n.val : ℝ) + 1))) * ‖c n‖ ^ 2

/-- Symmetric evaluation of `pureStateS`. -/
@[simp]
theorem pureStateS_symm {N : ℕ} (c : Fin N → ℂ) {m n : Fin N} (h : m < n) :
    pureStateS c (.symm m n h) = (star (c m) * c n).re :=
  (rfl)

/-- Antisymmetric evaluation of `pureStateS`. -/
@[simp]
theorem pureStateS_asymm {N : ℕ} (c : Fin N → ℂ) {m n : Fin N} (h : m < n) :
    pureStateS c (.asymm m n h) = (star (c m) * c n).im :=
  (rfl)

/-- Diagonal evaluation of `pureStateS`. -/
@[simp]
theorem pureStateS_diag {N : ℕ} (c : Fin N → ℂ) {n : Fin N} (hn : 0 < n.val) :
    pureStateS c (.diag n hn) =
      (∑ k : Fin N, if k.val < n.val then
        (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ))) * ‖c k‖ ^ 2 else 0) -
        Real.sqrt ((n.val : ℝ) / (2 * ((n.val : ℝ) + 1))) * ‖c n‖ ^ 2 :=
  (rfl)

/-- `pureStateS c α` equals the exact trace pairing `Re(Tr[|Ψ⟩⟨Ψ| T_α])` for every
`α : GellMannLabel N`. -/
theorem pureStateS_eq_trace_pureDensity {N : ℕ} (c : Fin N → ℂ) (α : GellMannLabel N) :
    pureStateS c α = (pureDensity c * gellMannGenerator α).trace.re := by
  have hc_sq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  cases α with
  | symm m n h =>
    have htr : (pureDensity c * gellMannGenerator (.symm m n h)).trace =
        (1 / 2 : ℂ) * (c n * star (c m) + c m * star (c n)) := by
      rw [Matrix.trace_mul_comm, gellMannGenerator_def, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul, Matrix.trace_single_mul]
      simp [smul_eq_mul]
    rw [htr]
    simp only [pureStateS_symm, Complex.star_def, Complex.mul_re, Complex.add_re, Complex.conj_re,
      Complex.conj_im]
    norm_num
    ring
  | asymm m n h =>
    have htr : (pureDensity c * gellMannGenerator (.asymm m n h)).trace =
        (-Complex.I / 2 : ℂ) * (c n * star (c m) - c m * star (c n)) := by
      rw [Matrix.trace_mul_comm, gellMannGenerator_def, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul]
      simp [smul_eq_mul]
    rw [htr]
    simp only [pureStateS_asymm, Complex.star_def, Complex.mul_re, Complex.sub_re, Complex.mul_im,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  | diag n hn =>
    have htr : (pureDensity c * gellMannGenerator (.diag n hn)).trace =
        ((1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ) *
          ∑ k : Fin N,
            ((‖c k‖ ^ 2 : ℝ) : ℂ) *
              (if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0) := by
      rw [Matrix.trace_mul_comm, gellMannGenerator_def, Matrix.smul_mul, Matrix.trace_smul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, pureDensity_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hc_sq (c k), mul_comm ((‖c k‖ ^ 2 : ℝ) : ℂ)]
    have hsplit : ∀ k : Fin N,
        ((‖c k‖ ^ 2 : ℝ) *
          (if k.val < n.val then (1 : ℝ) else if k = n then -(n.val : ℝ) else 0)) =
          (if k.val < n.val then ‖c k‖ ^ 2 else 0) -
            (if k = n then (n.val : ℝ) * ‖c n‖ ^ 2 else 0) := by
      intro k
      by_cases hk : k.val < n.val
      · have hne : k ≠ n := fun h ↦ by subst h; omega
        simp [hk, hne]
      · by_cases heq : k = n
        · subst heq; simp; ring
        · simp [hk, heq]
    have hcast : ((1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) : ℝ) : ℂ) *
        ∑ k : Fin N, ((‖c k‖ ^ 2 : ℝ) : ℂ) *
          (if k.val < n.val then (1 : ℂ) else if k = n then -(n.val : ℂ) else 0) =
        (((1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ))) *
          ∑ k : Fin N, (‖c k‖ ^ 2) *
            (if k.val < n.val then (1 : ℝ) else if k = n then -(n.val : ℝ) else 0) : ℝ) : ℂ) := by
      push_cast
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      split_ifs <;> simp
    rw [htr, hcast, Complex.ofReal_re]
    simp_rw [hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_sub, Finset.mul_sum, pureStateS_diag]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    · have hn0 : (0 : ℝ) < (n.val : ℝ) := Nat.cast_pos.mpr hn
      have hsn : Real.sqrt (n.val : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      have hs2 : Real.sqrt (2 * ((n.val : ℝ) + 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq : Real.sqrt ((n.val : ℝ) / (2 * ((n.val : ℝ) + 1))) =
          (n.val : ℝ) / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) := by
        calc Real.sqrt ((n.val : ℝ) / (2 * ((n.val : ℝ) + 1)))
          _ = Real.sqrt (n.val : ℝ) / Real.sqrt (2 * ((n.val : ℝ) + 1)) :=
              Real.sqrt_div hn0.le _
          _ = (Real.sqrt (n.val : ℝ) * Real.sqrt (n.val : ℝ)) /
                (Real.sqrt (2 * ((n.val : ℝ) + 1)) * Real.sqrt (n.val : ℝ)) := by
              field_simp [hsn, hs2]
          _ = (n.val : ℝ) / (Real.sqrt (2 * ((n.val : ℝ) + 1)) * Real.sqrt (n.val : ℝ)) := by
              rw [Real.mul_self_sqrt hn0.le]
          _ = (n.val : ℝ) / Real.sqrt (2 * ((n.val : ℝ) + 1) * (n.val : ℝ)) := by
              rw [← Real.sqrt_mul (by positivity)]
      rw [hsq]
      ring

/-- Physical spin expectation `𝒮_α` on `pureDensity c` equals `ℏ * pureStateS c α`. -/
theorem spinExpectation_pureDensity (ℏ : ℝ) {N : ℕ} (c : Fin N → ℂ) (α : GellMannLabel N) :
    spinExpectation ℏ (pureDensity c) α = ℏ * pureStateS c α := by
  rw [spinExpectation_def, genS_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    pureStateS_eq_trace_pureDensity]

/-- Norm-squared identity for the pure-state spin vector Eqs. (25)–(26):
`∑ α, (pureStateS c α)^2 = ((N - 1) / (2 * N)) * (∑ k, ‖c k‖^2)^2` for `0 < N`. -/
theorem sum_sq_pureStateS {N : ℕ} (hN : 0 < N) (c : Fin N → ℂ) :
    ∑ α : GellMannLabel N, pureStateS c α ^ 2 =
      (((N : ℝ) - 1) / (2 * (N : ℝ))) * (∑ k : Fin N, ‖c k‖ ^ 2) ^ 2 := by
  let ρ := pureDensity c
  have hρ : ρ.IsHermitian := isHermitian_pureDensity c
  have hsq : ρ * ρ = (∑ k : Fin N, ((‖c k‖ ^ 2 : ℝ) : ℂ)) • ρ := by
    ext i j
    simp only [ρ, Matrix.mul_apply, Matrix.smul_apply, pureDensity_apply, smul_eq_mul]
    calc ∑ k : Fin N, c i * star (c k) * (c k * star (c j))
      _ = ∑ k : Fin N, (c k * star (c k)) * (c i * star (c j)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k : Fin N, ((‖c k‖ ^ 2 : ℝ) : ℂ)) * (c i * star (c j)) := by
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have htr_lhs : (ρ * ρ).trace.re = (∑ k : Fin N, ‖c k‖ ^ 2) ^ 2 := by
    rw [hsq, Matrix.trace_smul, trace_pureDensity, smul_eq_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hexp := matrix_eq_tracelessProj_add_sum_gellMannGenerator ρ
  have htr_rhs : (ρ * ρ).trace =
      (ρ.trace * ρ.trace) / (N : ℂ) +
        (2 : ℂ) * ∑ α : GellMannLabel N, ((pureStateS c α : ℝ) : ℂ) ^ 2 := by
    conv_lhs => arg 1; arg 1; rw [hexp]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    have hcoeff : ∀ α : GellMannLabel N,
        (2 * (ρ * gellMannGenerator α).trace) = (2 * (pureStateS c α : ℂ)) := fun α ↦ by
      rw [pureStateS_eq_trace_pureDensity]
      have him := trace_mul_gellMannGenerator_im_eq_zero hρ α
      have hre : ((ρ * gellMannGenerator α).trace.re : ℂ) = (ρ * gellMannGenerator α).trace :=
        Complex.ext rfl him.symm
      rw [hre]
    simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hcoeff]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Matrix.trace_mul_comm (gellMannGenerator α) ρ]
      have hre : ((pureStateS c α : ℝ) : ℂ) = (ρ * gellMannGenerator α).trace := by
        rw [pureStateS_eq_trace_pureDensity]
        exact Complex.ext rfl (trace_mul_gellMannGenerator_im_eq_zero hρ α).symm
      rw [← hre]
      ring
  have htr_rhs_re := congrArg Complex.re htr_rhs
  rw [htr_lhs, trace_pureDensity, ← Complex.ofReal_sum] at htr_rhs_re
  have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : (((∑ k : Fin N, ‖c k‖ ^ 2 : ℝ) : ℂ) * ((∑ k : Fin N, ‖c k‖ ^ 2 : ℝ) : ℂ) /
      (N : ℂ)).re = (∑ k : Fin N, ‖c k‖ ^ 2) ^ 2 / (N : ℝ) := by
    have hc : ((∑ k : Fin N, ‖c k‖ ^ 2 : ℝ) : ℂ) * ((∑ k : Fin N, ‖c k‖ ^ 2 : ℝ) : ℂ) /
        (N : ℂ) = (((∑ k : Fin N, ‖c k‖ ^ 2) ^ 2 / (N : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  have h2 : ((2 : ℂ) * ∑ α : GellMannLabel N, ((pureStateS c α : ℝ) : ℂ) ^ 2).re =
      2 * ∑ α : GellMannLabel N, pureStateS c α ^ 2 := by
    have hc : (2 : ℂ) * ∑ α : GellMannLabel N, ((pureStateS c α : ℝ) : ℂ) ^ 2 =
        ((2 * ∑ α : GellMannLabel N, pureStateS c α ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.ofReal_re]
  rw [Complex.add_re, h1, h2] at htr_rhs_re
  have hlin : 2 * ∑ α : GellMannLabel N, pureStateS c α ^ 2 =
      (∑ k : Fin N, ‖c k‖ ^ 2) ^ 2 - (∑ k : Fin N, ‖c k‖ ^ 2) ^ 2 / (N : ℝ) := by
    linarith
  calc ∑ α : GellMannLabel N, pureStateS c α ^ 2
    _ = (2 * ∑ α : GellMannLabel N, pureStateS c α ^ 2) / 2 := by ring
    _ = ((∑ k : Fin N, ‖c k‖ ^ 2) ^ 2 - (∑ k : Fin N, ‖c k‖ ^ 2) ^ 2 / (N : ℝ)) / 2 := by
        rw [hlin]
    _ = (((N : ℝ) - 1) / (2 * (N : ℝ))) * (∑ k : Fin N, ‖c k‖ ^ 2) ^ 2 := by
        field_simp [hNc]

/-- Product-rule derivative matrix for `pureDensity (c s)`. -/
def pureDensityDeriv {N : ℕ} (c c' : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ c' i * star (c j) + c i * star (c' j)

/-- Entrywise derivative of `s ↦ pureDensity (c s)` along a differentiable state vector `c`. -/
theorem hasDerivAt_pureDensity {N : ℕ} {c : ℝ → Fin N → ℂ} {c' : Fin N → ℂ} {t : ℝ}
    (hc : HasDerivAt c c' t) (i j : Fin N) :
    HasDerivAt (fun s ↦ pureDensity (c s) i j) (pureDensityDeriv (c t) c' i j) t := by
  have hi := hasDerivAt_pi.mp hc i
  have hj := (hasDerivAt_pi.mp hc j).star
  exact hi.mul hj

/-- **TDSE implies Quantum Liouville on pure states**: `i ℏ c' = H *ᵥ c` implies
`i ℏ pureDensityDeriv c c' = [H, pureDensity c]` for Hermitian `H`. -/
theorem tdse_implies_quantumLiouville_pureDensity (ℏ : ℝ) {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {c c' : Fin N → ℂ}
    (htdse : (Complex.I * (ℏ : ℂ)) • c' = H *ᵥ c) :
    (Complex.I * (ℏ : ℂ)) • pureDensityDeriv c c' = H * pureDensity c - pureDensity c * H := by
  have hstar : ∀ j : Fin N,
      (Complex.I * (ℏ : ℂ)) * star (c' j) = -∑ k : Fin N, star (c k) * H k j := by
    intro j
    have hj := congrArg (starRingEnd ℂ) (congrFun htdse j)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Matrix.mulVec, dotProduct, map_sum] at hj
    have hrhs : ∑ k : Fin N, (starRingEnd ℂ) (H j k) * (starRingEnd ℂ) (c k) =
        ∑ k : Fin N, star (c k) * H k j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkj : (starRingEnd ℂ) (H j k) = H k j := congrFun (congrFun hH.eq k) j
      rw [hkj, mul_comm, Complex.star_def]
    rw [hrhs] at hj
    calc (Complex.I * (ℏ : ℂ)) * star (c' j)
      _ = -(-Complex.I * (ℏ : ℂ) * (starRingEnd ℂ) (c' j)) := by
          simp only [Complex.star_def]; ring
      _ = -∑ k : Fin N, star (c k) * H k j := by rw [hj]
  ext i j
  have hi := congrFun htdse i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hi
  simp only [Matrix.smul_apply, pureDensityDeriv, Matrix.sub_apply, Matrix.mul_apply,
    pureDensity_apply, smul_eq_mul]
  calc (Complex.I * (ℏ : ℂ)) * (c' i * star (c j) + c i * star (c' j))
    _ = ((Complex.I * (ℏ : ℂ)) * c' i) * star (c j) +
          c i * ((Complex.I * (ℏ : ℂ)) * star (c' j)) := by ring
    _ = (∑ k : Fin N, H i k * c k) * star (c j) -
          c i * (∑ k : Fin N, star (c k) * H k j) := by rw [hi, hstar j]; ring
    _ = ∑ k : Fin N, H i k * (c k * star (c j)) -
          ∑ k : Fin N, c i * star (c k) * H k j := by
        rw [Finset.sum_mul, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ by ring
        · refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **TDSE implies Eq. (24) `\label{dSdt}` on normalized pure states** (both for `spinExpectation`
and `pureStateS`). -/
theorem tdse_implies_spinPrecession_pureState {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {c : ℝ → Fin N → ℂ} {c' : Fin N → ℂ}
    {t : ℝ} (hc_deriv : HasDerivAt c c' t) (hc_norm : ∀ s, ∑ i : Fin N, ‖c s i‖ ^ 2 = 1)
    (htdse : (Complex.I * (ℏ : ℂ)) • c' = H *ᵥ c t) (α : GellMannLabel N) :
    HasDerivAt (fun s ↦ spinExpectation ℏ (pureDensity (c s)) α)
        ((1 / ℏ) * ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          structF α β γ * hamiltonianCoeff ℏ H β *
            spinExpectation ℏ (pureDensity (c t)) γ) t ∧
      HasDerivAt (fun s ↦ pureStateS (c s) α)
        ((1 / ℏ) * ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          structF α β γ * hamiltonianCoeff ℏ H β * pureStateS (c t) γ) t := by
  have hρ_deriv := hasDerivAt_pureDensity hc_deriv
  have hρ_herm : ∀ s, (pureDensity (c s)).IsHermitian := fun s ↦ isHermitian_pureDensity (c s)
  have hρ_tr : ∀ s, (pureDensity (c s)).trace = 1 := fun s ↦ by
    rw [trace_pureDensity, ← Complex.ofReal_sum, hc_norm s, Complex.ofReal_one]
  have hL := tdse_implies_quantumLiouville_pureDensity ℏ hH htdse
  have hS := quantumLiouville_implies_spinPrecession hℏ hH hρ_deriv hρ_herm hρ_tr hL α
  refine ⟨hS, ?_⟩
  have hfun : (fun s ↦ pureStateS (c s) α) =
      fun s ↦ (1 / ℏ) * spinExpectation ℏ (pureDensity (c s)) α := by
    ext s
    rw [spinExpectation_pureDensity]
    field_simp [hℏ]
  rw [hfun]
  refine (hS.const_mul (1 / ℏ)).congr_deriv ?_
  simp only [spinExpectation_pureDensity]
  have hpull : ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
      structF α β γ * hamiltonianCoeff ℏ H β * (ℏ * pureStateS (c t) γ) =
      ℏ * ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
        structF α β γ * hamiltonianCoeff ℏ H β * pureStateS (c t) γ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ by ring
  rw [hpull]
  field_simp [hℏ]

private lemma star_sum_deriv_zero_of_norm_const {N : ℕ} {c : ℝ → Fin N → ℂ} {c' : Fin N → ℂ}
    {t : ℝ} (hc_deriv : HasDerivAt c c' t) (hc_norm : ∀ s, ∑ i : Fin N, ‖c s i‖ ^ 2 = 1) :
    (∑ i : Fin N, star (c t i) * c' i) + (∑ i : Fin N, star (c' i) * c t i) = 0 := by
  have h1 : HasDerivAt (fun s ↦ ∑ i : Fin N, c s i * star (c s i))
      ((∑ i : Fin N, c' i * star (c t i)) + (∑ i : Fin N, c t i * star (c' i))) t := by
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
    have hi := hasDerivAt_pi.mp hc_deriv i
    exact hi.mul hi.star
  have hconst : (fun s ↦ ∑ i : Fin N, c s i * star (c s i)) = fun _ ↦ (1 : ℂ) := by
    ext s
    have hs : ∑ i : Fin N, c s i * star (c s i) = ∑ i : Fin N, ((‖c s i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hs, ← Complex.ofReal_sum, hc_norm s, Complex.ofReal_one]
  have h2 : HasDerivAt (fun s ↦ ∑ i : Fin N, c s i * star (c s i)) 0 t := by
    rw [hconst]
    exact hasDerivAt_const t 1
  have hu := h1.unique h2
  calc (∑ i : Fin N, star (c t i) * c' i) + (∑ i : Fin N, star (c' i) * c t i)
    _ = (∑ i : Fin N, c' i * star (c t i)) + (∑ i : Fin N, c t i * star (c' i)) := by
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := hu

/-- **Converse recovery of TDSE up to a real $U(1)$ phase gauge**: on any normalized curve,
quantum Liouville for `pureDensity (c s)` forces `i ℏ c' - H *ᵥ c t = (ω : ℂ) • c t` for a
real frequency shift `ω : ℝ`. -/
theorem quantumLiouville_pureDensity_implies_tdse_upToPhase (ℏ : ℝ) {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {c c' : Fin N → ℂ}
    (hc_norm : ∑ i : Fin N, ‖c i‖ ^ 2 = 1)
    (hc_orth : (∑ i : Fin N, star (c i) * c' i) + (∑ i : Fin N, star (c' i) * c i) = 0)
    (hL : (Complex.I * (ℏ : ℂ)) • pureDensityDeriv c c' = H * pureDensity c - pureDensity c * H) :
    ∃ ω : ℝ, (Complex.I * (ℏ : ℂ)) • c' - H *ᵥ c = (ω : ℂ) • c := by
  have hc_sum : ∑ j : Fin N, star (c j) * c j = 1 := by
    have hs : ∑ j : Fin N, star (c j) * c j = ∑ j : Fin N, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hs, ← Complex.ofReal_sum, hc_norm, Complex.ofReal_one]
  let z1 : ℂ := -((Complex.I * (ℏ : ℂ)) * ∑ j : Fin N, star (c' j) * c j)
  let z2 : ℂ := -(∑ j : Fin N, ∑ k : Fin N, star (c k) * H k j * c j)
  have hz1_im : z1.im = 0 := by
    have hconj : star z1 = z1 := by
      have horth : ∑ j : Fin N, star (c j) * c' j = -∑ j : Fin N, star (c' j) * c j := by
        linear_combination hc_orth
      simp only [z1, star_neg, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        map_sum]
      have hs : ∑ x : Fin N, (starRingEnd ℂ) ((starRingEnd ℂ) (c' x) * c x) =
          ∑ j : Fin N, star (c j) * c' j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [map_mul, starRingEnd_self_apply, Complex.star_def, mul_comm]
      rw [hs, horth]
      simp only [Complex.star_def]
      ring
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hz2_im : z2.im = 0 := by
    have hconj : star z2 = z2 := by
      have hsub : star (∑ j : Fin N, ∑ k : Fin N, star (c k) * H k j * c j) =
          ∑ j : Fin N, ∑ k : Fin N, star (c k) * H k j * c j := by
        simp only [Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hkj : (starRingEnd ℂ) (H k j) = H j k := congrFun (congrFun hH.eq j) k
        rw [hkj]
        ring
      simp only [z2, star_neg, hsub]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  refine ⟨(z1 + z2).re, ?_⟩
  have hz_real : (((z1 + z2).re : ℝ) : ℂ) = z1 + z2 :=
    Complex.ext rfl (by simp [Complex.add_im, hz1_im, hz2_im])
  rw [hz_real]
  ext i
  have hrow : ∑ j : Fin N, ((Complex.I * (ℏ : ℂ)) • pureDensityDeriv c c') i j * c j =
      ∑ j : Fin N, (H * pureDensity c - pureDensity c * H) i j * c j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [congrFun (congrFun hL i) j]
  simp only [Matrix.smul_apply, pureDensityDeriv, Matrix.sub_apply, Matrix.mul_apply,
    pureDensity_apply, smul_eq_mul] at hrow
  have hlhs : ∑ j : Fin N,
      (Complex.I * (ℏ : ℂ) * (c' i * star (c j) + c i * star (c' j))) * c j =
      (Complex.I * (ℏ : ℂ)) * c' i - z1 * c i := by
    have hsp : ∑ j : Fin N,
        (Complex.I * (ℏ : ℂ) * (c' i * star (c j) + c i * star (c' j))) * c j =
        (∑ j : Fin N, (Complex.I * (ℏ : ℂ)) * c' i * (star (c j) * c j)) +
          ∑ j : Fin N, ((Complex.I * (ℏ : ℂ)) * (star (c' j) * c j)) * c i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsp, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hc_sum]
    simp only [z1]
    ring
  have hrhs : ∑ j : Fin N,
      ((∑ k : Fin N, H i k * (c k * star (c j))) -
        (∑ k : Fin N, c i * star (c k) * H k j)) * c j =
      (H *ᵥ c) i + z2 * c i := by
    have hsp : ∑ j : Fin N,
        ((∑ k : Fin N, H i k * (c k * star (c j))) -
          (∑ k : Fin N, c i * star (c k) * H k j)) * c j =
        (∑ j : Fin N, (∑ k : Fin N, H i k * c k) * (star (c j) * c j)) -
          ∑ j : Fin N, (∑ k : Fin N, star (c k) * H k j * c j) * c i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsp, ← Finset.mul_sum, ← Finset.sum_mul, hc_sum]
    simp only [z2, Matrix.mulVec, dotProduct]
    ring
  rw [hlhs, hrhs] at hrow
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change (Complex.I * (ℏ : ℂ)) * c' i - (H *ᵥ c) i = (z1 + z2) * c i
  linear_combination hrow

/-- **Full normalized pure-state equivalence (Eq. (24) $\leftrightarrow$ TDSE up to $U(1)$
phase gauge)**: for any differentiable unit-norm curve `c : ℝ → Fin N → ℂ`, spin precession
Eq. for `pureStateS (c s)` is equivalent to `(i ℏ c' - H *ᵥ c) = ω • c` for
some real phase frequency `ω : ℝ`. -/
theorem spinPrecession_pureState_iff_tdse_upToPhase {ℏ : ℝ} (hℏ : ℏ ≠ 0) {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {c : ℝ → Fin N → ℂ} {c' : Fin N → ℂ}
    {t : ℝ} (hc_deriv : HasDerivAt c c' t) (hc_norm : ∀ s, ∑ i : Fin N, ‖c s i‖ ^ 2 = 1) :
    (∀ α : GellMannLabel N,
      HasDerivAt (fun s ↦ pureStateS (c s) α)
        ((1 / ℏ) * ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          structF α β γ * hamiltonianCoeff ℏ H β * pureStateS (c t) γ) t) ↔
      ∃ ω : ℝ, (Complex.I * (ℏ : ℂ)) • c' - H *ᵥ c t = (ω : ℂ) • c t := by
  have hρ_deriv := hasDerivAt_pureDensity hc_deriv
  have hρ_herm : ∀ s, (pureDensity (c s)).IsHermitian := fun s ↦ isHermitian_pureDensity (c s)
  have hρ_tr : ∀ s, (pureDensity (c s)).trace = 1 := fun s ↦ by
    rw [trace_pureDensity, ← Complex.ofReal_sum, hc_norm s, Complex.ofReal_one]
  have heq_sp : (∀ α : GellMannLabel N,
      HasDerivAt (fun s ↦ pureStateS (c s) α)
        ((1 / ℏ) * ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          structF α β γ * hamiltonianCoeff ℏ H β * pureStateS (c t) γ) t) ↔
      (Complex.I * (ℏ : ℂ)) • pureDensityDeriv (c t) c' =
        H * pureDensity (c t) - pureDensity (c t) * H := by
    rw [quantumLiouville_iff_spinPrecession hℏ hH hρ_deriv hρ_herm hρ_tr]
    constructor
    · intro h α
      have h0 := h α
      have hfun : (fun s ↦ pureStateS (c s) α) =
          fun s ↦ (1 / ℏ) * spinExpectation ℏ (pureDensity (c s)) α := by
        ext s
        rw [spinExpectation_pureDensity]
        field_simp [hℏ]
      have h1 : HasDerivAt (fun s ↦ pureStateS (c s) α)
          ((1 / ℏ) * (pureDensityDeriv (c t) c' * genS ℏ α).trace.re) t := by
        rw [hfun]
        exact (hasDerivAt_spinExpectation ℏ hρ_deriv α).const_mul (1 / ℏ)
      have hu := h1.unique h0
      simp_rw [spinExpectation_pureDensity]
      have hpull : ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          structF α β γ * hamiltonianCoeff ℏ H β * (ℏ * pureStateS (c t) γ) =
          ℏ * ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
            structF α β γ * hamiltonianCoeff ℏ H β * pureStateS (c t) γ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [hpull]
      have hu2 := mul_left_cancel₀ (one_div_ne_zero hℏ) hu
      rw [hu2]
      field_simp [hℏ]
    · intro h α
      have hS := quantumLiouville_implies_spinPrecession hℏ hH hρ_deriv hρ_herm hρ_tr
        ((quantumLiouville_iff_spinPrecession hℏ hH hρ_deriv hρ_herm hρ_tr).mpr h) α
      have hfun : (fun s ↦ pureStateS (c s) α) =
          fun s ↦ (1 / ℏ) * spinExpectation ℏ (pureDensity (c s)) α := by
        ext s
        rw [spinExpectation_pureDensity]
        field_simp [hℏ]
      rw [hfun]
      refine (hS.const_mul (1 / ℏ)).congr_deriv ?_
      simp_rw [spinExpectation_pureDensity]
      have hpull : ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
          structF α β γ * hamiltonianCoeff ℏ H β * (ℏ * pureStateS (c t) γ) =
          ℏ * ∑ β : GellMannLabel N, ∑ γ : GellMannLabel N,
            structF α β γ * hamiltonianCoeff ℏ H β * pureStateS (c t) γ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [hpull]
      field_simp [hℏ]
  rw [heq_sp]
  constructor
  · intro hL
    exact quantumLiouville_pureDensity_implies_tdse_upToPhase ℏ hH (hc_norm t)
      (star_sum_deriv_zero_of_norm_const hc_deriv hc_norm) hL
  · rintro ⟨ω, hω⟩
    have htdse_shift : (Complex.I * (ℏ : ℂ)) • c' =
        (H + (ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ c t := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      have hi := congrFun hω i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hi
    have hH_shift : (H + (ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian := by
      refine hH.add ?_
      rw [Matrix.IsHermitian.ext_iff]
      intro i j
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Complex.star_def, apply_ite (starRingEnd ℂ), Complex.conj_ofReal, map_zero, eq_comm]
    have hL_shift := tdse_implies_quantumLiouville_pureDensity ℏ hH_shift htdse_shift
    have hcomm_shift : (H + (ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * pureDensity (c t) -
        pureDensity (c t) * (H + (ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
        H * pureDensity (c t) - pureDensity (c t) * H := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
      abel
    rw [hcomm_shift] at hL_shift
    exact hL_shift

end Papers.arxiv_2108_07219
