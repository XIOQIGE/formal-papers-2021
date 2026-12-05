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

public import Papers.arxiv_2108_07219.SpinPrecession

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Level Mapping, Bloch Equation Eq. (22), Erratum 2, and Non-Vacuity (`main.tex:293-299`)

This module formalizes the two-level $\mathfrak{su}(2)$ mapping and Bloch dynamics
(`main.tex:293-299`) of Duncan Bossion and Pengfei Huo (`arXiv:2108.07219v1`), together with
joint non-vacuity checks for both $N = 2$ and $N = 3$:

* **Levi-Civita correspondence**: `finTwoLabel`, `finThreeEquivGellMannLabelTwo`, and
  `structF_finTwoLabel_eq_leviCivita` showing $f_{ijk} = \varepsilon_{ijk}$ on $\mathfrak{su}(2)$.
* **Erratum 2 (`main.tex:293`)**: `erratum2_printedTwoLevelHam_eq_transpose` and
  `erratum2_printedTwoLevelHam_ne_self` showing that `+ 2 Im(V₁₂) Ŝ_y` reconstructs `Vᵀ ≠ V`,
  alongside the sharp repair `repairedTwoLevelHam_eq_self` (`- 2 Im(V₁₂) Ŝ_y`) and
  `twoLevelField_eq_hamiltonianCoeff`.
* **Two-level Bloch equation (`\label{bloch}`, `main.tex:295-299`)**: `twoLevelBloch_iff_liouville`,
  `tdse_implies_twoLevelBloch`, and `mainTex298_hbarOne_vs_general` (establishing exact agreement of
  `c' = -i V c` with Eq. (22) at `ℏ = 1` and its breakdown for `ℏ ≠ 1` unless `i ℏ c' = V c`).
* **Joint non-vacuity witnesses (`N = 2` and `N = 3`)**: concrete normalized differentiable curves
  with non-diagonal Hermitian Hamiltonians simultaneously inhabiting forward and converse dynamics.
-/

public section

namespace Papers.arxiv_2108_07219

open Matrix Complex LieAlgebra.Unitary

/-! ### Two-Level Generator Enumeration, Levi-Civita Symbol, and Erratum 2 (`main.tex:293`) -/

/-- Canonical enumeration of the 3 `GellMannLabel 2` generators (`S_x`, `S_y`, `S_z`). -/
def finTwoLabel : Fin 3 → GellMannLabel 2
  | 0 => .symm 0 1 (by decide)
  | 1 => .asymm 0 1 (by decide)
  | 2 => .diag 1 (by decide)

/-- Equivalence between `Fin 3` and `GellMannLabel 2`. -/
def finThreeEquivGellMannLabelTwo : Fin 3 ≃ GellMannLabel 2 where
  toFun := finTwoLabel
  invFun
    | .symm _ _ _ => 0
    | .asymm _ _ _ => 1
    | .diag _ _ => 2
  left_inv k := by fin_cases k <;> rfl
  right_inv α := by
    cases α with
    | symm m n h =>
      have hm : m = 0 := by fin_cases m <;> fin_cases n <;> simp_all
      have hn : n = 1 := by fin_cases m <;> fin_cases n <;> simp_all
      subst hm hn; rfl
    | asymm m n h =>
      have hm : m = 0 := by fin_cases m <;> fin_cases n <;> simp_all
      have hn : n = 1 := by fin_cases m <;> fin_cases n <;> simp_all
      subst hm hn; rfl
    | diag k hk =>
      have hk1 : k = 1 := by fin_cases k <;> simp_all
      subst hk1; rfl

/-- Three-dimensional Levi-Civita tensor `ε_{ijk}` on `Fin 3`. -/
def leviCivita (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

/-- For `N = 2`, `structF` on `finTwoLabel` equals the Levi-Civita symbol `leviCivita`. -/
theorem structF_finTwoLabel_eq_leviCivita (i j k : Fin 3) :
    structF (finTwoLabel i) (finTwoLabel j) (finTwoLabel k) = leviCivita i j k := by
  have h012 : structF (finTwoLabel 0) (finTwoLabel 1) (finTwoLabel 2) = 1 :=
    structF_finTwo_eq_one
  have h120 : structF (finTwoLabel 1) (finTwoLabel 2) (finTwoLabel 0) = 1 := by
    rw [← structF_cyclic]; exact h012
  have h201 : structF (finTwoLabel 2) (finTwoLabel 0) (finTwoLabel 1) = 1 := by
    rw [← structF_cyclic]; exact h120
  have h021 : structF (finTwoLabel 0) (finTwoLabel 2) (finTwoLabel 1) = -1 := by
    rw [structF_swap_right, h012]
  have h210 : structF (finTwoLabel 2) (finTwoLabel 1) (finTwoLabel 0) = -1 := by
    rw [structF_swap_outer, h012]
  have h102 : structF (finTwoLabel 1) (finTwoLabel 0) (finTwoLabel 2) = -1 := by
    rw [structF_swap_left, h012]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [leviCivita, h012, h120, h201, h021, h210, h102]

/-- Zero-point shift `H_0 = (V_{11} + V_{22}) / 2` for a `2 × 2` Hamiltonian `V`. -/
noncomputable def twoLevelZeroPoint (V : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ((V 0 0 + V 1 1) / 2).re

/-- Literal printed field vector `H_k` in `main.tex:293`: `(2 Re(V₁₂), +2 Im(V₁₂), V₁₁ - V₂₂)`. -/
def printedTwoLevelField (V : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ
  | 0 => 2 * (V 0 1).re
  | 1 => 2 * (V 0 1).im
  | 2 => (V 0 0 - V 1 1).re

/-- Repaired field vector `H_k` in `main.tex:293`: `(2 Re(V₁₂), -2 Im(V₁₂), V₁₁ - V₂₂)`. -/
def twoLevelField (V : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ
  | 0 => 2 * (V 0 1).re
  | 1 => -2 * (V 0 1).im
  | 2 => (V 0 0 - V 1 1).re

/-- Literal printed two-level mapping Hamiltonian `H_0 I + (1/ℏ) ∑ H_k Ŝ_k` (`main.tex:293`). -/
noncomputable def printedTwoLevelHam (ℏ : ℝ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (twoLevelZeroPoint V : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (1 / (ℏ : ℂ)) • ∑ k : Fin 3, (printedTwoLevelField V k : ℂ) • genS ℏ (finTwoLabel k)

/-- Repaired two-level mapping Hamiltonian with `- 2 Im(V₁₂) Ŝ_y`. -/
noncomputable def repairedTwoLevelHam (ℏ : ℝ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (twoLevelZeroPoint V : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (1 / (ℏ : ℂ)) • ∑ k : Fin 3, (twoLevelField V k : ℂ) • genS ℏ (finTwoLabel k)

private lemma inv_hbar_smul_genS_finTwo {ℏ : ℝ} (hℏ : ℏ ≠ 0) (k : Fin 3) :
    (1 / (ℏ : ℂ)) • genS ℏ (finTwoLabel k) =
      (1 / 2 : ℂ) • TauCeti.pauli (Pi.single k 1) := by
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hgen : genS ℏ (finTwoLabel k) = ((ℏ : ℂ) / 2) • TauCeti.pauli (Pi.single k 1) := by
    fin_cases k
    · change genS ℏ (.symm 0 1 (by decide)) = ((ℏ : ℂ) / 2) • TauCeti.pauli (Pi.single 0 1)
      rw [← two_smul_gellMannGenerator_finTwo_symm, genS_def, smul_smul]
      congr 1; ring
    · change genS ℏ (.asymm 0 1 (by decide)) = ((ℏ : ℂ) / 2) • TauCeti.pauli (Pi.single 1 1)
      rw [← two_smul_gellMannGenerator_finTwo_asymm, genS_def, smul_smul]
      congr 1; ring
    · change genS ℏ (.diag 1 (by decide)) = ((ℏ : ℂ) / 2) • TauCeti.pauli (Pi.single 2 1)
      rw [← two_smul_gellMannGenerator_finTwo_diag, genS_def, smul_smul]
      congr 1; ring
  rw [hgen, smul_smul]
  congr 1
  field_simp [hℏc]

/-- **Erratum 2 (`main.tex:293`)**: for any `ℏ ≠ 0` and Hermitian `V`, the literal printed
two-level mapping Hamiltonian evaluates to `Vᵀ` rather than `V`. -/
theorem erratum2_printedTwoLevelHam_eq_transpose {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V.IsHermitian) :
    printedTwoLevelHam ℏ V = Vᵀ := by
  have h00_im : (V 0 0).im = 0 := by
    have h0 := congrArg Complex.im (congrFun (congrFun hV.eq 0) 0)
    simp at h0
    linarith
  have h11_im : (V 1 1).im = 0 := by
    have h1 := congrArg Complex.im (congrFun (congrFun hV.eq 1) 1)
    simp at h1
    linarith
  have h10 : V 1 0 = star (V 0 1) := (congrFun (congrFun hV.eq 1) 0).symm
  simp only [printedTwoLevelHam, Finset.smul_sum]
  have hterm : ∀ k : Fin 3,
      (1 / (ℏ : ℂ)) • ((printedTwoLevelField V k : ℂ) • genS ℏ (finTwoLabel k)) =
        (printedTwoLevelField V k : ℂ) • ((1 / 2 : ℂ) • TauCeti.pauli (Pi.single k 1)) := by
    intro k
    rw [smul_comm, inv_hbar_smul_genS_finTwo hℏ k]
  simp_rw [hterm]
  ext i j
  simp only [Fin.sum_univ_three, printedTwoLevelField, twoLevelZeroPoint, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul, TauCeti.pauli_apply,
    Pi.single_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num
  · apply Complex.ext <;> simp [h00_im]; ring
  · rw [h10, Complex.star_def]
    apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp [h11_im]; ring

/-- **Erratum 2 counterexample (`main.tex:293`)**: on the Pauli matrix `σ₂ = TauCeti.pauli e₂`,
`printedTwoLevelHam ℏ σ₂ ≠ σ₂` for all `ℏ ≠ 0`. -/
theorem erratum2_printedTwoLevelHam_ne_self {ℏ : ℝ} (hℏ : ℏ ≠ 0) :
    printedTwoLevelHam ℏ (TauCeti.pauli (Pi.single 1 1)) ≠ TauCeti.pauli (Pi.single 1 1) := by
  have hV : (TauCeti.pauli (Pi.single 1 1)).IsHermitian := by
    rw [← two_smul_gellMannGenerator_finTwo_asymm]
    have h2 : (2 : ℂ) • gellMannGenerator (N := 2) (.asymm 0 1 (by decide)) =
        (2 : ℝ) • gellMannGenerator (N := 2) (.asymm 0 1 (by decide)) := by
      ext i j; simp [Complex.real_smul]
    rw [h2]
    exact (isHermitian_gellMannGenerator (.asymm 0 1 (by decide))).smul (IsSelfAdjoint.all (2 : ℝ))
  rw [erratum2_printedTwoLevelHam_eq_transpose hℏ hV]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.transpose_apply, TauCeti.pauli_apply, Pi.single_apply] at h01
  norm_num at h01
  have him := congrArg Complex.im h01
  norm_num at him

/-- **Sharp repair of two-level mapping Hamiltonian (`main.tex:293`)**: with `- 2 Im(V₁₂) Ŝ_y`,
`repairedTwoLevelHam ℏ V = V` for all `ℏ ≠ 0` and Hermitian `V`. -/
theorem repairedTwoLevelHam_eq_self {ℏ : ℝ} (hℏ : ℏ ≠ 0) {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V.IsHermitian) :
    repairedTwoLevelHam ℏ V = V := by
  have h00_im : (V 0 0).im = 0 := by
    have h0 := congrArg Complex.im (congrFun (congrFun hV.eq 0) 0)
    simp at h0
    linarith
  have h11_im : (V 1 1).im = 0 := by
    have h1 := congrArg Complex.im (congrFun (congrFun hV.eq 1) 1)
    simp at h1
    linarith
  have h10 : V 1 0 = star (V 0 1) := (congrFun (congrFun hV.eq 1) 0).symm
  simp only [repairedTwoLevelHam, Finset.smul_sum]
  have hterm : ∀ k : Fin 3,
      (1 / (ℏ : ℂ)) • ((twoLevelField V k : ℂ) • genS ℏ (finTwoLabel k)) =
        (twoLevelField V k : ℂ) • ((1 / 2 : ℂ) • TauCeti.pauli (Pi.single k 1)) := by
    intro k
    rw [smul_comm, inv_hbar_smul_genS_finTwo hℏ k]
  simp_rw [hterm]
  ext i j
  simp only [Fin.sum_univ_three, twoLevelField, twoLevelZeroPoint, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul, TauCeti.pauli_apply,
    Pi.single_apply]
  fin_cases i <;> fin_cases j <;> norm_num
  · apply Complex.ext <;> simp [h00_im]; ring
  · apply Complex.ext <;> simp <;> ring
  · rw [h10, Complex.star_def]
    apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp [h11_im]; ring

/-- Agreement of the repaired two-level field `twoLevelField V` with the general-$N$
`hamiltonianCoeff ℏ V` for Hermitian `V` and `ℏ ≠ 0`. -/
theorem twoLevelField_eq_hamiltonianCoeff {ℏ : ℝ} (hℏ : ℏ ≠ 0) {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V.IsHermitian) (k : Fin 3) :
    twoLevelField V k = hamiltonianCoeff ℏ V (finTwoLabel k) := by
  have h10 : V 1 0 = star (V 0 1) := (congrFun (congrFun hV.eq 1) 0).symm
  have hp : (2 : ℂ) • gellMannGenerator (finTwoLabel k) = TauCeti.pauli (Pi.single k 1) := by
    fin_cases k
    · exact two_smul_gellMannGenerator_finTwo_symm
    · exact two_smul_gellMannGenerator_finTwo_asymm
    · exact two_smul_gellMannGenerator_finTwo_diag
  rw [hamiltonianCoeff_eq_two_trace_gellMann hℏ]
  have htr : (2 * (V * gellMannGenerator (finTwoLabel k)).trace).re =
      (V * TauCeti.pauli (Pi.single k 1)).trace.re := by
    congr 1
    rw [← hp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have h2re : 2 * (V * gellMannGenerator (finTwoLabel k)).trace.re =
      (2 * (V * gellMannGenerator (finTwoLabel k)).trace).re := by
    simp
  rw [h2re, htr]
  fin_cases k
  · simp only [twoLevelField, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, TauCeti.pauli_apply, Pi.single_apply, h10, Complex.star_def]
    norm_num [Complex.add_re, Complex.mul_re, Complex.conj_re]
    ring
  · simp only [twoLevelField, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, TauCeti.pauli_apply, Pi.single_apply, h10, Complex.star_def]
    norm_num [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [twoLevelField, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, TauCeti.pauli_apply, Pi.single_apply]
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re]
    ring

/-! ### Two-Level Bloch Equation Eq. (22) `\label{bloch}` (`main.tex:295-299`) -/

private lemma sum_gellMannLabel_two {α : Type*} [AddCommMonoid α] (f : GellMannLabel 2 → α) :
    ∑ γ : GellMannLabel 2, f γ = ∑ k : Fin 3, f (finTwoLabel k) :=
  (Fintype.sum_equiv finThreeEquivGellMannLabelTwo (fun k ↦ f (finTwoLabel k)) f
    fun _ ↦ rfl).symm

/-- Explicit two-level pure-state spin components (`main.tex:298`):
`S_x = Re(c₀^* c₁)`, `S_y = Im(c₀^* c₁)`, and `S_z = (|c₀|^2 - |c₁|^2) / 2`. -/
theorem pureStateS_finTwo (c : Fin 2 → ℂ) :
    pureStateS c (finTwoLabel 0) = (star (c 0) * c 1).re ∧
      pureStateS c (finTwoLabel 1) = (star (c 0) * c 1).im ∧
      pureStateS c (finTwoLabel 2) = (‖c 0‖ ^ 2 - ‖c 1‖ ^ 2) / 2 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, hsqrt4]
  refine ⟨by simp [finTwoLabel], by simp [finTwoLabel], ?_⟩
  simp only [finTwoLabel, pureStateS_diag, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  norm_num [hsqrt4, hsqrt_quarter]
  ring

/-- **Two-level Bloch equation (Eq. (22) `\label{bloch}`, `main.tex:295-297`)**: equivalence
between quantum Liouville `i ℏ ρ' = [V, ρ]` and `(d/dt) 𝒮_i = (1/ℏ) ∑_{j,k} ε_{ijk} H_j 𝒮_k`. -/
theorem twoLevelBloch_iff_liouville {ℏ : ℝ} (hℏ : ℏ ≠ 0) {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V.IsHermitian) {ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {ρ' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hρ_deriv : ∀ i j : Fin 2, HasDerivAt (fun s ↦ ρ s i j) (ρ' i j) t)
    (hρ_herm : ∀ s, (ρ s).IsHermitian) (hρ_tr : ∀ s, (ρ s).trace = 1) :
    (Complex.I * (ℏ : ℂ)) • ρ' = V * ρ t - ρ t * V ↔
      ∀ i : Fin 3,
        (ρ' * genS ℏ (finTwoLabel i)).trace.re =
          (1 / ℏ) * ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita i j k * twoLevelField V j * spinExpectation ℏ (ρ t) (finTwoLabel k) := by
  rw [quantumLiouville_iff_spinPrecession hℏ hV hρ_deriv hρ_herm hρ_tr]
  constructor
  · intro h i
    rw [h (finTwoLabel i)]
    simp only [sum_gellMannLabel_two, structF_finTwoLabel_eq_leviCivita,
      ← twoLevelField_eq_hamiltonianCoeff hℏ hV]
  · intro h α
    obtain ⟨i, hi⟩ := finThreeEquivGellMannLabelTwo.surjective α
    change finTwoLabel i = α at hi
    subst hi
    rw [h i]
    simp only [sum_gellMannLabel_two, structF_finTwoLabel_eq_leviCivita,
      ← twoLevelField_eq_hamiltonianCoeff hℏ hV]

/-- **Two-level TDSE implies Bloch equation (Eq. (22) `\label{bloch}`)**: for both
`spinExpectation` and `pureStateS` (`S_x = Re(c₀^* c₁)`, `S_y = Im(c₀^* c₁)`,
`S_z = (|c₀|^2 - |c₁|^2)/2`). -/
theorem tdse_implies_twoLevelBloch {ℏ : ℝ} (hℏ : ℏ ≠ 0) {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V.IsHermitian) {c : ℝ → Fin 2 → ℂ} {c' : Fin 2 → ℂ} {t : ℝ}
    (hc_deriv : HasDerivAt c c' t) (hc_norm : ∀ s, ∑ i : Fin 2, ‖c s i‖ ^ 2 = 1)
    (htdse : (Complex.I * (ℏ : ℂ)) • c' = V *ᵥ c t) (i : Fin 3) :
    HasDerivAt (fun s ↦ spinExpectation ℏ (pureDensity (c s)) (finTwoLabel i))
        ((1 / ℏ) * ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita i j k * twoLevelField V j *
            spinExpectation ℏ (pureDensity (c t)) (finTwoLabel k)) t ∧
      HasDerivAt (fun s ↦ pureStateS (c s) (finTwoLabel i))
        ((1 / ℏ) * ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita i j k * twoLevelField V j * pureStateS (c t) (finTwoLabel k)) t := by
  have hsp := tdse_implies_spinPrecession_pureState hℏ hV hc_deriv hc_norm htdse (finTwoLabel i)
  simp only [sum_gellMannLabel_two, structF_finTwoLabel_eq_leviCivita,
    ← twoLevelField_eq_hamiltonianCoeff hℏ hV] at hsp
  exact hsp

/-- **Normalization check for `main.tex:298`**: the dimensionless TDSE `c' = -i V *ᵥ c` matches
the `1 / ℏ` Bloch equation `\label{bloch}` when `ℏ = 1`, whereas for `ℏ ≠ 1` (`ℏ ≠ 0`) a
normalized solution to `c' = -i V *ᵥ c` differs from `(1 / ℏ) (H × S)` unless `ℏ` is restored in
`i ℏ c' = V *ᵥ c`. -/
theorem mainTex298_hbarOne_vs_general :
    (∀ {V : Matrix (Fin 2) (Fin 2) ℂ} (_ : V.IsHermitian) {c : ℝ → Fin 2 → ℂ} {c' : Fin 2 → ℂ}
        {t : ℝ} (_ : HasDerivAt c c' t) (_ : ∀ s, ∑ i : Fin 2, ‖c s i‖ ^ 2 = 1)
        (_ : c' = -Complex.I • (V *ᵥ c t)) (i : Fin 3),
      HasDerivAt (fun s ↦ pureStateS (c s) (finTwoLabel i))
        ((1 / (1 : ℝ)) * ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita i j k * twoLevelField V j * pureStateS (c t) (finTwoLabel k)) t) ∧
    (∀ {ℏ : ℝ}, ℏ ≠ 0 → ℏ ≠ 1 →
      ∃ (V : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ → Fin 2 → ℂ) (c' : Fin 2 → ℂ),
        V.IsHermitian ∧ HasDerivAt c c' 0 ∧ (∀ s, ∑ i : Fin 2, ‖c s i‖ ^ 2 = 1) ∧
          c' = -Complex.I • (V *ᵥ c 0) ∧
          ¬HasDerivAt (fun s ↦ pureStateS (c s) (finTwoLabel 1))
            ((1 / ℏ) * ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita 1 j k * twoLevelField V j * pureStateS (c 0) (finTwoLabel k)) 0) := by
  constructor
  · intro V hV c c' t hc_deriv hc_norm hc_eq i
    have htdse : (Complex.I * ((1 : ℝ) : ℂ)) • c' = V *ᵥ c t := by
      rw [hc_eq, smul_smul, Complex.ofReal_one, mul_one, mul_neg, Complex.I_mul_I, neg_neg,
        one_smul]
    exact (tdse_implies_twoLevelBloch one_ne_zero hV hc_deriv hc_norm htdse i).2
  · intro ℏ hℏ0 hℏ1
    let V : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single 0 1)
    let c : ℝ → Fin 2 → ℂ := fun s ↦
      ![(((4 - s ^ 2) / (4 + s ^ 2) : ℝ) : ℂ),
        -Complex.I * (((4 * s) / (4 + s ^ 2) : ℝ) : ℂ)]
    let c' : Fin 2 → ℂ := ![0, -Complex.I]
    have hV : V.IsHermitian := by
      rw [Matrix.IsHermitian.ext_iff]
      intro a b
      fin_cases a <;> fin_cases b <;> simp [V, TauCeti.pauli_apply]
    have hnorm : ∀ s : ℝ, ∑ i : Fin 2, ‖c s i‖ ^ 2 = 1 := by
      intro s
      have hden : (4 + s ^ 2 : ℝ) ≠ 0 := by positivity
      simp only [c, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, norm_neg, Complex.norm_I, one_mul]
      field_simp [hden]
      ring
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
      simpa [pow_two] using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
    have hd0 : HasDerivAt (fun s : ℝ ↦ ((4 - s ^ 2) / (4 + s ^ 2) : ℝ)) 0 0 := by
      have hnum : HasDerivAt (fun s : ℝ ↦ 4 - s ^ 2) 0 0 := by
        simpa using (hasDerivAt_const 0 (4 : ℝ)).fun_sub hsq
      have hden : HasDerivAt (fun s : ℝ ↦ 4 + s ^ 2) 0 0 := by
        simpa using (hasDerivAt_const 0 (4 : ℝ)).fun_add hsq
      exact (hnum.div hden (by norm_num)).congr_deriv (by simp)
    have hd1 : HasDerivAt (fun s : ℝ ↦ (4 * s) / (4 + s ^ 2)) 1 0 := by
      have hnum : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 4
      have hden : HasDerivAt (fun s : ℝ ↦ 4 + s ^ 2) 0 0 := by
        simpa using (hasDerivAt_const 0 (4 : ℝ)).fun_add hsq
      exact (hnum.div hden (by norm_num)).congr_deriv (by norm_num)
    have hderiv : HasDerivAt c c' 0 := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · have h0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd0
        simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_zero] at h0
        dsimp only [c, c']
        exact h0
      · have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd1).const_mul (-Complex.I)
        simp only [Function.comp_def, Complex.ofRealCLM_apply] at h1
        dsimp only [c, c']
        exact h1.congr_deriv (by push_cast; ring)
    have htdse1 : c' = -Complex.I • (V *ᵥ c 0) := by
      ext i
      fin_cases i <;> simp [c, c', V, TauCeti.pauli_apply]
    refine ⟨V, c, c', hV, hderiv, hnorm, htdse1, ?_⟩
    intro hbloch
    have h1 := (tdse_implies_twoLevelBloch one_ne_zero hV hderiv hnorm
      (by rw [htdse1, smul_smul, Complex.ofReal_one, mul_one, mul_neg, Complex.I_mul_I, neg_neg,
        one_smul]) 1).2
    have hu := h1.unique hbloch
    have hsqrt2 : (Real.sqrt (1 + 1))⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      norm_num [show (1 + 1 : ℝ) = 2 by norm_num]
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hsum1 : ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita 1 j k * twoLevelField V j * pureStateS (c 0) (finTwoLabel k) = -1 := by
      simp [Fin.sum_univ_three, leviCivita, twoLevelField, V, TauCeti.pauli_apply, finTwoLabel, c,
        hsqrt2]
    rw [hsum1] at hu
    have hinv : 1 = 1 / ℏ := by linarith
    exact hℏ1 (by field_simp [hℏ0] at hinv; exact hinv)

/-! ### Joint Non-Vacuity Witnesses (`N = 2` and `N = 3`) -/

private lemma hasDerivAt_sixteen_even :
    HasDerivAt (fun s : ℝ ↦ ((16 - s ^ 2) / (16 + s ^ 2) : ℝ)) 0 0 := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
    simpa [pow_two] using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
  have hnum : HasDerivAt (fun s : ℝ ↦ 16 - s ^ 2) 0 0 := by
    simpa using (hasDerivAt_const 0 (16 : ℝ)).fun_sub hsq
  have hden : HasDerivAt (fun s : ℝ ↦ 16 + s ^ 2) 0 0 := by
    simpa using (hasDerivAt_const 0 (16 : ℝ)).fun_add hsq
  exact (hnum.div hden (by norm_num)).congr_deriv (by simp)

private lemma hasDerivAt_eight_odd :
    HasDerivAt (fun s : ℝ ↦ (8 * s) / (16 + s ^ 2)) (1 / 2) 0 := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
    simpa [pow_two] using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
  have hnum : HasDerivAt (fun s : ℝ ↦ 8 * s) 8 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 8
  have hden : HasDerivAt (fun s : ℝ ↦ 16 + s ^ 2) 0 0 := by
    simpa using (hasDerivAt_const 0 (16 : ℝ)).fun_add hsq
  exact (hnum.div hden (by norm_num)).congr_deriv (by norm_num)

/-- Joint non-vacuity witness at `N = 2` with `ℏ = 2` and `V = σ₁`: all hypotheses of
`tdse_implies_twoLevelBloch` and `twoLevelBloch_iff_liouville` hold simultaneously with a
strictly nonzero Bloch derivative (`(d/dt) S_y = -1 / 2 ≠ 0`). -/
theorem nonVacuity_finTwo_bloch :
    let ℏ : ℝ := 2
    let V : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single 0 1)
    let c : ℝ → Fin 2 → ℂ := fun s ↦
      ![(((16 - s ^ 2) / (16 + s ^ 2) : ℝ) : ℂ),
        -Complex.I * (((8 * s) / (16 + s ^ 2) : ℝ) : ℂ)]
    let c' : Fin 2 → ℂ := ![0, -Complex.I / 2]
    V.IsHermitian ∧
      HasDerivAt c c' 0 ∧
      (∀ s, ∑ i : Fin 2, ‖c s i‖ ^ 2 = 1) ∧
      (Complex.I * (ℏ : ℂ)) • c' = V *ᵥ c 0 ∧
      (∀ i : Fin 3,
        HasDerivAt (fun s ↦ pureStateS (c s) (finTwoLabel i))
          ((1 / ℏ) * ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita i j k * twoLevelField V j * pureStateS (c 0) (finTwoLabel k)) 0) ∧
      ((1 / ℏ) * ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita 1 j k * twoLevelField V j * pureStateS (c 0) (finTwoLabel k) = -(1 / 2)) := by
  intro ℏ V c c'
  have hV : V.IsHermitian := by
    rw [Matrix.IsHermitian.ext_iff]
    intro a b
    fin_cases a <;> fin_cases b <;> simp [V, TauCeti.pauli_apply]
  have hnorm : ∀ s : ℝ, ∑ i : Fin 2, ‖c s i‖ ^ 2 = 1 := by
    intro s
    have hden : (16 + s ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [c, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, norm_neg, Complex.norm_I, one_mul]
    field_simp [hden]
    ring
  have hderiv : HasDerivAt c c' 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hasDerivAt_sixteen_even
      simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_zero] at h0
      dsimp only [c, c']
      exact h0
    · have h1 :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hasDerivAt_eight_odd).const_mul
          (-Complex.I)
      simp only [Function.comp_def, Complex.ofRealCLM_apply] at h1
      dsimp only [c, c']
      exact h1.congr_deriv (by push_cast; ring)
  have htdse : (Complex.I * (ℏ : ℂ)) • c' = V *ᵥ c 0 := by
    ext i
    fin_cases i
    · simp [c, c', ℏ, V, Matrix.mulVec, TauCeti.pauli_apply]
    · simp only [Pi.smul_apply, smul_eq_mul, c, c', ℏ, V, Matrix.mulVec, dotProduct,
        TauCeti.pauli_apply]
      norm_num
      ring_nf
      rw [Complex.I_sq]
      ring
  refine ⟨hV, hderiv, hnorm, htdse,
    fun i ↦ (tdse_implies_twoLevelBloch (by norm_num : ℏ ≠ 0) hV hderiv hnorm htdse i).2, ?_⟩
  have hsqrt2 : (Real.sqrt (1 + 1))⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    norm_num [show (1 + 1 : ℝ) = 2 by norm_num]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp [ℏ, Fin.sum_univ_three, leviCivita, twoLevelField, V, TauCeti.pauli_apply, finTwoLabel, c,
    hsqrt2]

/-- Joint non-vacuity witness at `N = 3` (`su(3)`) with `ℏ = 2` and non-diagonal coupled
Hamiltonian `H = 2 T_{S_{01}} + 2 T_{A_{12}}`: all hypotheses of
`tdse_implies_spinPrecession_pureState`, `spinPrecession_pureState_iff_tdse_upToPhase`, and
`quantumLiouville_iff_spinPrecession` hold simultaneously with a nonzero `S_{A_{01}}` rate
`-(1 / 2) ≠ 0`. -/
theorem nonVacuity_finThree_spinPrecession :
    let ℏ : ℝ := 2
    let H : Matrix (Fin 3) (Fin 3) ℂ :=
      (2 : ℂ) • gellMannGenerator (.symm 0 1 (by decide)) +
        (2 : ℂ) • gellMannGenerator (.asymm 1 2 (by decide))
    let c : ℝ → Fin 3 → ℂ := fun s ↦
      ![(((16 - s ^ 2) / (16 + s ^ 2) : ℝ) : ℂ),
        -Complex.I * (((8 * s) / (16 + s ^ 2) : ℝ) : ℂ), 0]
    let c' : Fin 3 → ℂ := ![0, -Complex.I / 2, 0]
    H.IsHermitian ∧
      HasDerivAt c c' 0 ∧
      (∀ s, ∑ i : Fin 3, ‖c s i‖ ^ 2 = 1) ∧
      (Complex.I * (ℏ : ℂ)) • c' = H *ᵥ c 0 ∧
      (∀ α : GellMannLabel 3,
        HasDerivAt (fun s ↦ pureStateS (c s) α)
          ((1 / ℏ) * ∑ β : GellMannLabel 3, ∑ γ : GellMannLabel 3,
            structF α β γ * hamiltonianCoeff ℏ H β * pureStateS (c 0) γ) 0) ∧
      HasDerivAt (fun s ↦ pureStateS (c s) (.asymm 0 1 (by decide))) (-(1 / 2)) 0 := by
  intro ℏ H c c'
  have hH : H.IsHermitian := by
    have h2 : ∀ α : GellMannLabel 3,
        (2 : ℂ) • gellMannGenerator α = (2 : ℝ) • gellMannGenerator α := fun α ↦ by
      ext i j; simp [Complex.real_smul]
    rw [show H = (2 : ℝ) • gellMannGenerator (.symm 0 1 (by decide)) +
        (2 : ℝ) • gellMannGenerator (.asymm 1 2 (by decide)) by simp only [H, h2]]
    exact ((isHermitian_gellMannGenerator _).smul (IsSelfAdjoint.all (2 : ℝ))).add
      ((isHermitian_gellMannGenerator _).smul (IsSelfAdjoint.all (2 : ℝ)))
  have hnorm : ∀ s : ℝ, ∑ i : Fin 3, ‖c s i‖ ^ 2 = 1 := by
    intro s
    have hden : (16 + s ^ 2 : ℝ) ≠ 0 := by positivity
    have h0 : c s 0 = (((16 - s ^ 2) / (16 + s ^ 2) : ℝ) : ℂ) := (rfl)
    have h1 : c s 1 = -Complex.I * (((8 * s) / (16 + s ^ 2) : ℝ) : ℂ) := (rfl)
    have h2 : c s 2 = 0 := (rfl)
    rw [Fin.sum_univ_three]
    change ‖c s 0‖ ^ 2 + ‖c s 1‖ ^ 2 + ‖c s 2‖ ^ 2 = 1
    rw [h0, h1, h2]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, norm_neg, Complex.norm_I,
      one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    field_simp [hden]
    ring
  have hderiv : HasDerivAt c c' 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hasDerivAt_sixteen_even
      simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_zero] at h0
      dsimp only [c, c']
      exact h0
    · have h1 :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hasDerivAt_eight_odd).const_mul
          (-Complex.I)
      simp only [Function.comp_def, Complex.ofRealCLM_apply] at h1
      dsimp only [c, c']
      exact h1.congr_deriv (by push_cast; ring)
    · dsimp only [c, c']
      exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have htdse : (Complex.I * (ℏ : ℂ)) • c' = H *ᵥ c 0 := by
    ext i
    fin_cases i
    · simp [c, c', ℏ, H, Matrix.mulVec, dotProduct]
    · simp only [Pi.smul_apply, smul_eq_mul, c, c', ℏ, H, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, gellMannGenerator_symm_apply,
        gellMannGenerator_asymm_apply]
      norm_num
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [c, c', ℏ, H, Matrix.mulVec, dotProduct]
  have hsp : ∀ α : GellMannLabel 3,
      HasDerivAt (fun s ↦ pureStateS (c s) α)
        ((1 / ℏ) * ∑ β : GellMannLabel 3, ∑ γ : GellMannLabel 3,
          structF α β γ * hamiltonianCoeff ℏ H β * pureStateS (c 0) γ) 0 :=
    fun α ↦ (tdse_implies_spinPrecession_pureState (by norm_num : ℏ ≠ 0) hH hderiv hnorm
      htdse α).2
  have hrate : HasDerivAt (fun s ↦ pureStateS (c s) (.asymm 0 1 (by decide))) (-(1 / 2)) 0 := by
    have hfun : (fun s ↦ pureStateS (c s) (.asymm 0 1 (by decide))) =
        fun s ↦ -((16 - s ^ 2) / (16 + s ^ 2)) * ((8 * s) / (16 + s ^ 2)) := by
      ext s
      have h0 : c s 0 = (((16 - s ^ 2) / (16 + s ^ 2) : ℝ) : ℂ) := (rfl)
      have h1 : c s 1 = -Complex.I * (((8 * s) / (16 + s ^ 2) : ℝ) : ℂ) := (rfl)
      rw [pureStateS_asymm, h0, h1]
      have hz : (star (((16 - s ^ 2) / (16 + s ^ 2) : ℝ) : ℂ)) *
          (-Complex.I * (((8 * s) / (16 + s ^ 2) : ℝ) : ℂ)) =
          (-Complex.I) *
            (((((16 - s ^ 2) / (16 + s ^ 2)) * ((8 * s) / (16 + s ^ 2)) : ℝ) : ℂ)) := by
        rw [Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      rw [hz]
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hfun]
    have hprod := hasDerivAt_sixteen_even.neg.fun_mul hasDerivAt_eight_odd
    refine hprod.congr_deriv ?_
    norm_num
  exact ⟨hH, hderiv, hnorm, htdse, hsp, hrate⟩

end Papers.arxiv_2108_07219
