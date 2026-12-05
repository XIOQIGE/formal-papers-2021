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

public import Papers.arxiv_2108_07219.Commutators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Anticommutators of Generalized Gell-Mann Generators (Eqs. (15)–(20))

This module formalizes the anticommutator derivations leading to $d_{ijk}$ in Duncan Bossion and
Pengfei Huo (`arXiv:2108.07219v1`, `main.tex:223-279`):

* Explicit anticommutators `{S_{nm}, S_{n'm'}}` (Eq. (15)), `{S_{nm}, A_{n'm'}}`
  (Eq. (17)), `{A_{nm}, A_{n'm'}}` (Eq. (18)), and
  `{D_n, D_{n'}}` (Eq. (19)).
* Diagonal projector-sum identities Eq. (16) (`\label{SS-diag}`, `diagProjAdd_eq_sum_genS_diag`)
  and Eq. (20) (`diagSqSum_eq_sum_genS_diag`) proved via `diagProjPrefix_eq_tailSum`.
-/

public section

namespace Papers.arxiv_2108_07219

open Matrix Complex LieAlgebra.Unitary

private lemma single_one_mul_single_one' {N : ℕ} (a b c d : Fin N) :
    Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) =
      if b = c then Matrix.single a d (1 : ℂ) else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hbc : b = c
  · subst hbc
    rw [ite_eq_left rfl, Finset.sum_eq_single b]
    · by_cases ha : a = i <;> by_cases hd : d = j <;> simp [ha, hd]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  · rw [ite_eq_right hbc, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkb : k = b
    · subst hkb; simp [Ne.symm hbc]
    · simp [Ne.symm hkb]

private lemma inv_sqrt_mul_sqrt_two_div_eq {d : ℝ} (hd : 0 < d) :
    Real.sqrt (2 / d) * (1 / Real.sqrt (2 * d)) = 1 / d := by
  have h2d : 0 < 2 * d := by positivity
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  calc (Real.sqrt 2 / Real.sqrt d) * (1 / (Real.sqrt 2 * Real.sqrt d))
    _ = 1 / (Real.sqrt d * Real.sqrt d) := by field_simp [hs2, hsd]
    _ = 1 / d := by rw [Real.mul_self_sqrt hd.le]

private lemma smul_ite_add_smul_ite {N : ℕ} {p : Prop} [Decidable p] (a b : ℂ)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    a • (if p then A else 0) + b • (if p then B else 0) =
      if p then a • A + b • B else 0 := by
  by_cases hp : p <;> simp [hp]

private lemma offdiag_anticomm_single {N : ℕ} (m n m' n' : Fin N) (σ τ : ℂ) :
    (Matrix.single m n (1 : ℂ) + σ • Matrix.single n m 1) *
        (Matrix.single m' n' (1 : ℂ) + τ • Matrix.single n' m' 1) +
      (Matrix.single m' n' (1 : ℂ) + τ • Matrix.single n' m' 1) *
        (Matrix.single m n (1 : ℂ) + σ • Matrix.single n m 1) =
      (if n = m' then Matrix.single m n' (1 : ℂ) + (σ * τ) • Matrix.single n' m 1 else 0) +
        (if n = n' then τ • Matrix.single m m' (1 : ℂ) + σ • Matrix.single m' m 1 else 0) +
        (if m = m' then σ • Matrix.single n n' (1 : ℂ) + τ • Matrix.single n' n 1 else 0) +
        (if m = n' then (σ * τ) • Matrix.single n m' (1 : ℂ) + Matrix.single m' n 1 else 0) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    single_one_mul_single_one']
  have hflip : ∀ {p q : Prop} [Decidable p] [Decidable q],
      (p ↔ q) → ∀ A : Matrix (Fin N) (Fin N) ℂ, (if p then A else 0) = if q then A else 0 :=
    fun {p q} _ _ hpq A ↦ by simp [hpq]
  rw [hflip eq_comm (Matrix.single n' m (1 : ℂ)), hflip eq_comm (Matrix.single m' m (1 : ℂ)),
    hflip eq_comm (Matrix.single n' n (1 : ℂ)), hflip eq_comm (Matrix.single m' n (1 : ℂ))]
  have h1 := smul_ite_add_smul_ite (p := n = m') 1 (σ * τ)
    (Matrix.single m n' (1 : ℂ)) (Matrix.single n' m 1)
  have h2 := smul_ite_add_smul_ite (p := n = n') τ σ
    (Matrix.single m m' (1 : ℂ)) (Matrix.single m' m 1)
  have h3 := smul_ite_add_smul_ite (p := m = m') σ τ
    (Matrix.single n n' (1 : ℂ)) (Matrix.single n' n 1)
  have h4 := smul_ite_add_smul_ite (p := m = n') (σ * τ) 1
    (Matrix.single n m' (1 : ℂ)) (Matrix.single m' n 1)
  simp only [one_smul] at h1 h4
  rw [← h1, ← h2, ← h3, ← h4]
  simp only [smul_add, smul_smul, mul_comm τ σ]
  abel

/-! ### Off-Diagonal Anticommutators (Eqs. (15), (17), (18)) -/

/-- Anticommutator of two symmetric generators Eq. (15) (`\label{dSS}`, `main.tex:225-232`). -/
theorem anticomm_genS_symm_symm (ℏ : ℝ) {N : ℕ} {m n m' n' : Fin N} (h : m < n) (h' : m' < n') :
    genS ℏ (.symm m n h) * genS ℏ (.symm m' n' h') +
        genS ℏ (.symm m' n' h') * genS ℏ (.symm m n h) =
      ((ℏ : ℂ) / 2) •
        ((if n = m' then extGenS_symm ℏ m n' else 0) +
          (if n = n' then extGenS_symm ℏ m m' + extGenS_symm ℏ m' m else 0) +
          (if m = m' then extGenS_symm ℏ n n' + extGenS_symm ℏ n' n else 0) +
          (if m = n' then extGenS_symm ℏ m' n else 0)) +
        (if m = m' ∧ n = n' then
          ((ℏ : ℂ) ^ 2 / 2) • (Matrix.single m m 1 + Matrix.single n n 1)
        else 0) := by
  have h1 : (if n = m' then extGenS_symm ℏ m n' else 0) =
      if n = m' then extGenS_symm ℏ m n' + extGenS_symm ℏ n' m else 0 := by
    by_cases hnm' : n = m'
    · subst hnm'; simp [extGenS_symm_of_not_lt ℏ (not_lt_of_gt (lt_trans h h'))]
    · simp [hnm']
  have h4 : (if m = n' then extGenS_symm ℏ m' n else 0) =
      if m = n' then extGenS_symm ℏ m' n + extGenS_symm ℏ n m' else 0 := by
    by_cases hmn' : m = n'
    · subst hmn'; simp [extGenS_symm_of_not_lt ℏ (not_lt_of_gt (lt_trans h' h))]
    · simp [hmn']
  rw [h1, h4, genS_symm, genS_symm]
  have hmul : (((ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) + Matrix.single n m 1)) *
        (((ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) + Matrix.single n' m' 1)) +
      (((ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) + Matrix.single n' m' 1)) *
        (((ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) + Matrix.single n m 1)) =
      ((ℏ : ℂ) ^ 2 / 4) •
        ((Matrix.single m n (1 : ℂ) + (1 : ℂ) • Matrix.single n m 1) *
          (Matrix.single m' n' (1 : ℂ) + (1 : ℂ) • Matrix.single n' m' 1) +
        (Matrix.single m' n' (1 : ℂ) + (1 : ℂ) • Matrix.single n' m' 1) *
          (Matrix.single m n (1 : ℂ) + (1 : ℂ) • Matrix.single n m 1)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_smul]
    rw [← smul_add]
    congr 1; ring
  rw [hmul, offdiag_anticomm_single]
  have expand_if : ∀ {p : Prop} [Decidable p] (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ),
      c • (if p then M else 0) = if p then c • M else 0 := fun _ M ↦ by split_ifs <;> simp
  have hexp : ∀ a b : Fin N,
      ((ℏ : ℂ) / 2) • (extGenS_symm ℏ a b + extGenS_symm ℏ b a) =
        ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single a b (1 : ℂ) + Matrix.single b a 1) -
          (if a = b then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single a a (1 : ℂ) else 0) :=
    fun a b ↦ eq_sub_of_add_eq (smul_extGenS_symm_add ℏ a b)
  simp only [smul_add, one_mul, one_smul]
  simp_rw [expand_if]
  rw [hexp m n', hexp m m', hexp n n', hexp m' n]
  have hp1 : (if n = m' then ((ℏ : ℂ) ^ 2 / 4) •
      (Matrix.single m n' (1 : ℂ) + Matrix.single n' m 1) else 0) =
      (if n = m' then ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single m n' (1 : ℂ) + Matrix.single n' m 1) -
        (if m = n' then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m m 1 else 0) else 0) := by
    by_cases hnm' : n = m'
    · subst hnm'; simp [(lt_trans h h').ne]
    · simp [hnm']
  have hp4 : (if m = n' then ((ℏ : ℂ) ^ 2 / 4) •
      (Matrix.single n m' (1 : ℂ) + Matrix.single m' n 1) else 0) =
      (if m = n' then ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single m' n (1 : ℂ) + Matrix.single n m' 1) -
        (if m' = n then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m' m' 1 else 0) else 0) := by
    by_cases hmn' : m = n'
    · subst hmn'; simp [(lt_trans h' h).ne, add_comm]
    · simp [hmn']
  have hp23 : (if n = n' then ((ℏ : ℂ) ^ 2 / 4) •
        (Matrix.single m m' (1 : ℂ) + Matrix.single m' m 1) else 0) +
      (if m = m' then ((ℏ : ℂ) ^ 2 / 4) •
        (Matrix.single n n' (1 : ℂ) + Matrix.single n' n 1) else 0) =
      (if n = n' then ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single m m' (1 : ℂ) + Matrix.single m' m 1) -
        (if m = m' then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m m 1 else 0) else 0) +
      (if m = m' then ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single n n' (1 : ℂ) + Matrix.single n' n 1) -
        (if n = n' then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single n n 1 else 0) else 0) +
      (if m = m' ∧ n = n' then
        ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m m 1 + ((ℏ : ℂ) ^ 2 / 2) • Matrix.single n n 1
      else 0) := by
    ext i j
    by_cases hnn' : n = n' <;> by_cases hmm' : m = m' <;>
      simp [hnn', hmm', Matrix.single_apply]; split_ifs <;> ring
  rw [hp1, hp4]
  have hrearr : ∀ A B C D : Matrix (Fin N) (Fin N) ℂ,
      (A + B + C + D) = A + (B + C) + D := fun _ _ _ _ ↦ by abel
  rw [hrearr, hp23]
  abel

/-- Anticommutator of a symmetric and an antisymmetric generator Eq. (17) (`\label{SA-anti}`,
`main.tex:243-248`). -/
theorem anticomm_genS_symm_asymm (ℏ : ℝ) {N : ℕ} {m n m' n' : Fin N} (h : m < n) (h' : m' < n') :
    genS ℏ (.symm m n h) * genS ℏ (.asymm m' n' h') +
        genS ℏ (.asymm m' n' h') * genS ℏ (.symm m n h) =
      ((ℏ : ℂ) / 2) •
        ((if n = m' then extGenS_asymm ℏ m n' else 0) +
          (if n = n' then extGenS_asymm ℏ m' m - extGenS_asymm ℏ m m' else 0) +
          (if m = m' then extGenS_asymm ℏ n n' - extGenS_asymm ℏ n' n else 0) +
          (if m = n' then extGenS_asymm ℏ m' n else 0)) := by
  have h1 : (if n = m' then extGenS_asymm ℏ m n' else 0) =
      if n = m' then extGenS_asymm ℏ m n' - extGenS_asymm ℏ n' m else 0 := by
    by_cases hnm' : n = m'
    · subst hnm'; simp [extGenS_asymm_of_not_lt ℏ (not_lt_of_gt (lt_trans h h'))]
    · simp [hnm']
  have h4 : (if m = n' then extGenS_asymm ℏ m' n else 0) =
      if m = n' then extGenS_asymm ℏ m' n - extGenS_asymm ℏ n m' else 0 := by
    by_cases hmn' : m = n'
    · subst hmn'; simp [extGenS_asymm_of_not_lt ℏ (not_lt_of_gt (lt_trans h' h))]
    · simp [hmn']
  rw [h1, h4, genS_symm, genS_asymm]
  have hmul : (((ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) + Matrix.single n m 1)) *
        ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) - Matrix.single n' m' 1)) +
      ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) - Matrix.single n' m' 1)) *
        (((ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) + Matrix.single n m 1)) =
      (-Complex.I * (ℏ : ℂ) ^ 2 / 4) •
        ((Matrix.single m n (1 : ℂ) + (1 : ℂ) • Matrix.single n m 1) *
          (Matrix.single m' n' (1 : ℂ) + (-1 : ℂ) • Matrix.single n' m' 1) +
        (Matrix.single m' n' (1 : ℂ) + (-1 : ℂ) • Matrix.single n' m' 1) *
          (Matrix.single m n (1 : ℂ) + (1 : ℂ) • Matrix.single n m 1)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_smul, neg_one_smul,
      ← sub_eq_add_neg]
    rw [show ((ℏ : ℂ) / 2 * (-Complex.I * (ℏ : ℂ) / 2)) =
        (-Complex.I * (ℏ : ℂ) / 2 * ((ℏ : ℂ) / 2)) by ring, ← smul_add]
    congr 1; ring
  rw [hmul, offdiag_anticomm_single]
  have expand_if : ∀ {p : Prop} [Decidable p] (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ),
      c • (if p then M else 0) = if p then c • M else 0 := fun _ M ↦ by split_ifs <;> simp
  have hexp : ∀ a b : Fin N,
      ((ℏ : ℂ) / 2) • (extGenS_asymm ℏ a b - extGenS_asymm ℏ b a) =
        (-Complex.I * (ℏ : ℂ) ^ 2 / 4) • (Matrix.single a b (1 : ℂ) - Matrix.single b a 1) := by
    intro a b
    have hs := congrArg (fun M ↦ (-Complex.I) • M) (smul_extGenS_asymm_sub ℏ a b)
    rw [smul_smul, smul_smul] at hs
    have hi1 : -Complex.I * (Complex.I * (ℏ : ℂ) / 2) = (ℏ : ℂ) / 2 := by
      calc -Complex.I * (Complex.I * (ℏ : ℂ) / 2)
        _ = -(Complex.I * Complex.I) * (ℏ : ℂ) / 2 := by ring
        _ = (ℏ : ℂ) / 2 := by rw [Complex.I_mul_I]; ring
    have hi2 : -Complex.I * ((ℏ : ℂ) ^ 2 / 4) = -Complex.I * (ℏ : ℂ) ^ 2 / 4 := by ring
    rwa [hi1, hi2] at hs
  simp only [smul_add, one_mul, mul_neg, one_smul, neg_one_smul]
  simp_rw [expand_if]
  rw [hexp m n', hexp m' m, hexp n n', hexp m' n]
  have hf2 : (if n = n' then (-Complex.I * (ℏ : ℂ) ^ 2 / 4) •
      (-(Matrix.single m m' (1 : ℂ)) + Matrix.single m' m 1) else 0) =
      (if n = n' then (-Complex.I * (ℏ : ℂ) ^ 2 / 4) •
        (Matrix.single m' m (1 : ℂ) - Matrix.single m m' 1) else 0) := by
    by_cases hnn' : n = n' <;> simp [hnn', sub_eq_add_neg, add_comm]
  have hf4 : (if m = n' then (-Complex.I * (ℏ : ℂ) ^ 2 / 4) •
      (-(Matrix.single n m' (1 : ℂ)) + Matrix.single m' n 1) else 0) =
      (if m = n' then (-Complex.I * (ℏ : ℂ) ^ 2 / 4) •
        (Matrix.single m' n (1 : ℂ) - Matrix.single n m' 1) else 0) := by
    by_cases hmn' : m = n' <;> simp [hmn', sub_eq_add_neg, add_comm]
  rw [hf2, hf4]
  simp [sub_eq_add_neg]

/-- Anticommutator of two antisymmetric generators Eq. (18) (`\label{eq:AA-anti}`,
`main.tex:253-259`). -/
theorem anticomm_genS_asymm_asymm (ℏ : ℝ) {N : ℕ} {m n m' n' : Fin N} (h : m < n) (h' : m' < n') :
    genS ℏ (.asymm m n h) * genS ℏ (.asymm m' n' h') +
        genS ℏ (.asymm m' n' h') * genS ℏ (.asymm m n h) =
      ((ℏ : ℂ) / 2) •
        ((if n = n' then extGenS_symm ℏ m m' + extGenS_symm ℏ m' m else 0) -
          (if n = m' then extGenS_symm ℏ m n' else 0) +
          (if m = m' then extGenS_symm ℏ n n' + extGenS_symm ℏ n' n else 0) -
          (if m = n' then extGenS_symm ℏ m' n else 0)) +
        (if m = m' ∧ n = n' then
          ((ℏ : ℂ) ^ 2 / 2) • (Matrix.single m m 1 + Matrix.single n n 1)
        else 0) := by
  have h2 : (if n = m' then extGenS_symm ℏ m n' else 0) =
      if n = m' then extGenS_symm ℏ m n' + extGenS_symm ℏ n' m else 0 := by
    by_cases hnm' : n = m'
    · subst hnm'; simp [extGenS_symm_of_not_lt ℏ (not_lt_of_gt (lt_trans h h'))]
    · simp [hnm']
  have h4 : (if m = n' then extGenS_symm ℏ m' n else 0) =
      if m = n' then extGenS_symm ℏ m' n + extGenS_symm ℏ n m' else 0 := by
    by_cases hmn' : m = n'
    · subst hmn'; simp [extGenS_symm_of_not_lt ℏ (not_lt_of_gt (lt_trans h' h))]
    · simp [hmn']
  rw [h2, h4, genS_asymm, genS_asymm]
  have hmul : ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) - Matrix.single n m 1)) *
        ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) - Matrix.single n' m' 1)) +
      ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) - Matrix.single n' m' 1)) *
        ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) - Matrix.single n m 1)) =
      -((ℏ : ℂ) ^ 2 / 4) •
        ((Matrix.single m n (1 : ℂ) + (-1 : ℂ) • Matrix.single n m 1) *
          (Matrix.single m' n' (1 : ℂ) + (-1 : ℂ) • Matrix.single n' m' 1) +
        (Matrix.single m' n' (1 : ℂ) + (-1 : ℂ) • Matrix.single n' m' 1) *
          (Matrix.single m n (1 : ℂ) + (-1 : ℂ) • Matrix.single n m 1)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sub_eq_add_neg, neg_smul]
    rw [← smul_add, ← neg_smul]
    congr 1
    · calc (-Complex.I * (ℏ : ℂ) / 2) * (-Complex.I * (ℏ : ℂ) / 2)
        _ = (Complex.I * Complex.I) * (ℏ : ℂ) ^ 2 / 4 := by ring
        _ = -((ℏ : ℂ) ^ 2 / 4) := by rw [Complex.I_mul_I]; ring
    · simp only [one_smul]
  rw [hmul, offdiag_anticomm_single]
  have expand_if : ∀ {p : Prop} [Decidable p] (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ),
      c • (if p then M else 0) = if p then c • M else 0 := fun _ M ↦ by split_ifs <;> simp
  have hexp : ∀ a b : Fin N,
      ((ℏ : ℂ) / 2) • (extGenS_symm ℏ a b + extGenS_symm ℏ b a) =
        ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single a b (1 : ℂ) + Matrix.single b a 1) -
          (if a = b then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single a a (1 : ℂ) else 0) :=
    fun a b ↦ eq_sub_of_add_eq (smul_extGenS_symm_add ℏ a b)
  simp only [smul_add, smul_sub, neg_smul]
  simp_rw [expand_if]
  rw [hexp m m', hexp m n', hexp n n', hexp m' n]
  have hmul1 : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
  simp only [hmul1, one_smul]
  have hp1 : -(if n = m' then ((ℏ : ℂ) ^ 2 / 4) •
      (Matrix.single m n' (1 : ℂ) + Matrix.single n' m 1) else 0) =
      -(if n = m' then ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single m n' (1 : ℂ) + Matrix.single n' m 1) -
        (if m = n' then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m m 1 else 0) else 0) := by
    by_cases hnm' : n = m'
    · subst hnm'; simp [(lt_trans h h').ne]
    · simp [hnm']
  have hp4 : -(if m = n' then ((ℏ : ℂ) ^ 2 / 4) •
      (Matrix.single n m' (1 : ℂ) + Matrix.single m' n 1) else 0) =
      -(if m = n' then ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single m' n (1 : ℂ) + Matrix.single n m' 1) -
        (if m' = n then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m' m' 1 else 0) else 0) := by
    by_cases hmn' : m = n'
    · subst hmn'; simp [(lt_trans h' h).ne, add_comm]
    · simp [hmn']
  have hp23 : -(if n = n' then ((ℏ : ℂ) ^ 2 / 4) •
        (-(Matrix.single m m' (1 : ℂ)) + -(Matrix.single m' m 1)) else 0) +
      -(if m = m' then ((ℏ : ℂ) ^ 2 / 4) •
        (-(Matrix.single n n' (1 : ℂ)) + -(Matrix.single n' n 1)) else 0) =
      (if n = n' then ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single m m' (1 : ℂ) + Matrix.single m' m 1) -
        (if m = m' then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m m 1 else 0) else 0) +
      (if m = m' then ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single n n' (1 : ℂ) + Matrix.single n' n 1) -
        (if n = n' then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single n n 1 else 0) else 0) +
      (if m = m' ∧ n = n' then
        ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m m 1 + ((ℏ : ℂ) ^ 2 / 2) • Matrix.single n n 1
      else 0) := by
    ext i j
    by_cases hnn' : n = n' <;> by_cases hmm' : m = m' <;>
      simp [hnn', hmm', Matrix.single_apply] <;> split_ifs <;> ring
  rw [hp1, hp4]
  have hrearr : ∀ A B C D : Matrix (Fin N) (Fin N) ℂ,
      (A + B + C + D) = (B + C) + A + D := fun _ _ _ _ ↦ by abel
  rw [hrearr, hp23]
  abel

/-! ### Diagonal Tail-Sum Helper and Eqs. (16), (19), (20) -/

private lemma diagProjPrefix_eq_tailSum {N : ℕ} (n : Fin N) :
    Matrix.diagonal (fun i : Fin N ↦
        if i.val ≤ n.val then ((1 / ((n.val : ℝ) + 1) : ℝ) : ℂ) else 0) =
      (1 / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        ∑ d : Fin N, if hd : n < d then
          (Real.sqrt (2 / (((d.val : ℝ) + 1) * d.val)) : ℂ) •
            gellMannGenerator (.diag d (by have : n.val < d.val := hd; omega)) else 0 := by
  have hNpos : 0 < N := Fin.pos n
  have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hsum_two : ∀ (a b : ℕ), 0 < a → a ≤ b → b ≤ N →
      (∑ k : Fin N,
        if a ≤ k.val ∧ k.val < b then (1 : ℝ) / (((k.val : ℝ) + 1) * k.val) else 0) =
        1 / (a : ℝ) - 1 / (b : ℝ) := by
    intro a b ha hab hbN
    have hs := congrArg (fun x : ℝ ↦ 2 * x) (sum_fin_inv_two_mul_succ (N := N) a b ha hab hbN)
    rw [Finset.mul_sum] at hs
    have hcongr : (∑ k : Fin N, 2 *
        if a ≤ k.val ∧ k.val < b then (1 : ℝ) / (2 * ((k.val : ℝ) + 1) * k.val) else 0) =
        ∑ k : Fin N,
          if a ≤ k.val ∧ k.val < b then (1 : ℝ) / (((k.val : ℝ) + 1) * k.val) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · have hkpos : 0 < k.val := Nat.lt_of_lt_of_le ha hk.1
        have hk0 : (k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
        have hk1 : ((k.val : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk0, hk1]
      · ring
    rw [hcongr] at hs
    exact hs.trans (by ring)
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag_term : ∀ d : Fin N,
        (if hd : n < d then
          (Real.sqrt (2 / (((d.val : ℝ) + 1) * d.val)) : ℂ) •
            gellMannGenerator (.diag d (by have : n.val < d.val := hd; omega)) else 0) i i =
          ((if n.val < d.val then
            if i.val < d.val then (1 : ℝ) / (((d.val : ℝ) + 1) * d.val)
            else if i = d then -(1 : ℝ) / ((d.val : ℝ) + 1) else 0 else 0 : ℝ) : ℂ) := by
      intro d
      by_cases hnd : n.val < d.val
      · have hnd' : n < d := hnd
        have hdpos : 0 < d.val := by omega
        have hden : 0 < ((d.val : ℝ) + 1) * d.val := by positivity
        have hd0 : (d.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
        have hd1 : ((d.val : ℝ) + 1) ≠ 0 := by positivity
        rw [dite_eq_left hnd', ite_eq_left hnd, Matrix.smul_apply,
          gellMannGenerator_diag_apply hdpos, ite_eq_left rfl, smul_eq_mul]
        by_cases hid : i.val < d.val
        · rw [ite_eq_left hid, ite_eq_left hid, ← Complex.ofReal_mul,
            show 2 * ((d.val : ℝ) + 1) * d.val = 2 * (((d.val : ℝ) + 1) * d.val) by ring,
            inv_sqrt_mul_sqrt_two_div_eq hden]
        · rw [ite_eq_right hid, ite_eq_right hid]
          by_cases heq : i = d
          · rw [ite_eq_left heq, ite_eq_left heq, ← Complex.ofReal_mul]
            congr 1
            have hm : Real.sqrt (2 / (((d.val : ℝ) + 1) * d.val)) *
                (-(d.val : ℝ) / Real.sqrt (2 * ((d.val : ℝ) + 1) * d.val)) =
                -(d.val : ℝ) * (Real.sqrt (2 / (((d.val : ℝ) + 1) * d.val)) *
                  (1 / Real.sqrt (2 * (((d.val : ℝ) + 1) * d.val)))) := by ring
            rw [hm, inv_sqrt_mul_sqrt_two_div_eq hden]
            field_simp [hd0, hd1]
          · rw [ite_eq_right heq, ite_eq_right heq, mul_zero, Complex.ofReal_zero]
      · have hnd' : ¬n < d := hnd
        rw [dite_eq_right hnd', ite_eq_right hnd, Matrix.zero_apply, Complex.ofReal_zero]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.sum_apply,
      Matrix.diagonal_apply_eq, smul_eq_mul, mul_one]
    simp_rw [hdiag_term, ← Complex.ofReal_sum]
    have hinvN : (1 / (N : ℂ)) = ((1 / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hinvN, ← Complex.ofReal_add]
    by_cases hin : i.val ≤ n.val
    · rw [ite_eq_left hin]
      apply congrArg Complex.ofReal
      have hsame : ∀ d : Fin N,
          (if n.val < d.val then
            if i.val < d.val then (1 : ℝ) / (((d.val : ℝ) + 1) * d.val)
            else if i = d then -1 / ((d.val : ℝ) + 1) else 0 else 0) =
          if n.val + 1 ≤ d.val ∧ d.val < N then
            1 / (((d.val : ℝ) + 1) * d.val) else 0 := by
        intro d
        by_cases hnd : n.val < d.val
        · have hid : i.val < d.val := by omega
          have hdn : n.val + 1 ≤ d.val ∧ d.val < N := ⟨hnd, d.isLt⟩
          rw [ite_eq_left hnd, ite_eq_left hid, ite_eq_left hdn]
        · have hdn : ¬(n.val + 1 ≤ d.val ∧ d.val < N) := by omega
          rw [ite_eq_right hnd, ite_eq_right hdn]
      simp_rw [hsame]
      rw [hsum_two (n.val + 1) N (by omega) n.isLt N.le_refl]
      push_cast
      ring
    · rw [ite_eq_right hin, ← Complex.ofReal_zero]
      apply congrArg Complex.ofReal
      have hni : n.val < i.val := by omega
      have hsplit : ∀ d : Fin N,
          (if n.val < d.val then
            if i.val < d.val then (1 : ℝ) / (((d.val : ℝ) + 1) * d.val)
            else if i = d then -1 / ((d.val : ℝ) + 1) else 0 else 0) =
          (if i.val + 1 ≤ d.val ∧ d.val < N then
            1 / (((d.val : ℝ) + 1) * d.val) else 0) +
          (if d = i then -1 / ((i.val : ℝ) + 1) else 0) := by
        intro d
        by_cases hnd : n.val < d.val
        · by_cases hid : i.val < d.val
          · have hdi : d ≠ i := fun hc ↦ by subst hc; omega
            have hd1 : i.val + 1 ≤ d.val ∧ d.val < N := ⟨hid, d.isLt⟩
            rw [ite_eq_left hnd, ite_eq_left hid, ite_eq_left hd1, ite_eq_right hdi, add_zero]
          · by_cases hdi : d = i
            · subst hdi
              have hd1 : ¬(d.val + 1 ≤ d.val ∧ d.val < N) := by omega
              rw [ite_eq_left hnd, ite_eq_right hid, ite_eq_left rfl, ite_eq_right hd1, zero_add]
            · have hdi' : i ≠ d := fun hc ↦ hdi hc.symm
              have hd1 : ¬(i.val + 1 ≤ d.val ∧ d.val < N) := by omega
              rw [ite_eq_left hnd, ite_eq_right hid, ite_eq_right hdi', ite_eq_right hd1,
                ite_eq_right hdi, add_zero]
        · have hd1 : ¬(i.val + 1 ≤ d.val ∧ d.val < N) := by omega
          have hdi : d ≠ i := fun hc ↦ by subst hc; exact hnd hni
          rw [ite_eq_right hnd, ite_eq_right hd1, ite_eq_right hdi, add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [hsum_two (i.val + 1) N (by omega) i.isLt N.le_refl]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      push_cast
      ring
  · have hsum0 : (∑ d : Fin N, if hd : n < d then
        (Real.sqrt (2 / (((d.val : ℝ) + 1) * d.val)) : ℂ) •
          gellMannGenerator (.diag d (by have : n.val < d.val := hd; omega)) else 0) i j = 0 := by
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases hnd : n < d
      · rw [dite_eq_left hnd, Matrix.smul_apply, gellMannGenerator_diag_apply,
          ite_eq_right hij, smul_zero]
      · rw [dite_eq_right hnd, Matrix.zero_apply]
    rw [Matrix.diagonal_apply_ne _ hij, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_zero, zero_add, hsum0]

/-- Diagonal sum identity Eq. (20) (`main.tex:275-276`) at `ℏ = 1` in `gellMannGenerator`. -/
theorem diagSqSum_eq_sum_gellMannGenerator_diag {N : ℕ} (n : Fin N) (hn : 0 < n.val) :
    (1 / (((n.val : ℝ) + 1) * n.val) : ℂ) •
        ((∑ k : Fin N, if k.val < n.val then Matrix.single k k (1 : ℂ) else 0) +
          ((n.val : ℂ) ^ 2) • Matrix.single n n 1) =
      (1 / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (∑ k : Fin N, if hnk : n < k then
          (Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) : ℂ) •
            gellMannGenerator (.diag k (by have : n.val < k.val := hnk; omega)) else 0) +
        (((1 - (n.val : ℝ)) * Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val)) : ℝ) : ℂ) •
          gellMannGenerator (.diag n hn) := by
  rw [← diagProjPrefix_eq_tailSum n]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsum_single : (∑ k : Fin N, if k.val < n.val then
        (Matrix.single k k (1 : ℂ)) i i else 0) =
        if i.val < n.val then (1 : ℂ) else 0 := by
      have hterm : ∀ k : Fin N, (if k.val < n.val then (Matrix.single k k (1 : ℂ)) i i else 0) =
          if k = i then if i.val < n.val then (1 : ℂ) else 0 else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; by_cases hik : k.val < n.val <;> simp [hik]
        · by_cases hk : k.val < n.val <;> simp [hk, hki]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
    have hsum_single' : (∑ k : Fin N,
        (if k.val < n.val then Matrix.single k k (1 : ℂ) else 0) i i) =
        if i.val < n.val then (1 : ℂ) else 0 := by
      have hcongr : ∀ k : Fin N,
          (if k.val < n.val then Matrix.single k k (1 : ℂ) else 0) i i =
            if k.val < n.val then (Matrix.single k k (1 : ℂ)) i i else 0 := by
        intro k; split_ifs <;> simp
      simp_rw [hcongr]
      exact hsum_single
    rw [hsum_single', Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      gellMannGenerator_diag_apply hn, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hden : 0 < ((n.val : ℝ) + 1) * n.val := by positivity
    have hmul : Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val)) *
        (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) =
        1 / (((n.val : ℝ) + 1) * n.val) := by
      rw [show 2 * ((n.val : ℝ) + 1) * n.val = 2 * (((n.val : ℝ) + 1) * n.val) by ring]
      exact inv_sqrt_mul_sqrt_two_div_eq hden
    have hn0 : (n.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn1 : ((n.val : ℝ) + 1) ≠ 0 := by positivity
    rcases lt_trichotomy i.val n.val with hin | heq | hni
    · have hle : i.val ≤ n.val := hin.le
      have hne : i ≠ n := fun hc ↦ by subst hc; omega
      have hl0 : (1 / (((n.val : ℝ) + 1) * n.val) : ℂ) =
          ((1 / (((n.val : ℝ) + 1) * n.val) : ℝ) : ℂ) := by push_cast; rfl
      rw [ite_eq_left hin, ite_eq_left hle,
        Matrix.single_apply_of_ne n n (1 : ℂ) i i (fun ⟨h1, _⟩ ↦ hne h1.symm),
        ite_eq_right hne, mul_zero, add_zero, mul_one, ite_eq_left hin, hl0]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have hm : (1 - (n.val : ℝ)) * Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val)) *
          (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) =
          (1 - (n.val : ℝ)) * (Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val)) *
            (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val))) := by ring
      rw [hm, hmul]
      field_simp [hn0, hn1]
      ring
    · have hfin : i = n := Fin.ext heq
      subst hfin
      have hle : i.val ≤ i.val := le_refl _
      rw [ite_eq_right (lt_irrefl i.val), zero_add, ite_eq_left hle, Matrix.single_apply_same,
        ite_eq_left rfl, mul_one, ite_eq_right (lt_irrefl i.val)]
      have hl : (1 / (((i.val : ℝ) + 1) * i.val) : ℂ) * (i.val : ℂ) ^ 2 =
          (((i.val : ℝ) ^ 2 / (((i.val : ℝ) + 1) * i.val) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hl, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have hm : (1 - (i.val : ℝ)) * Real.sqrt (2 / (((i.val : ℝ) + 1) * i.val)) *
          (-(i.val : ℝ) / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val)) =
          -((i.val : ℝ) * (1 - (i.val : ℝ))) * (Real.sqrt (2 / (((i.val : ℝ) + 1) * i.val)) *
            (1 / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val))) := by ring
      rw [hm, hmul]
      field_simp [hn0, hn1]
      ring
    · have hle : ¬i.val ≤ n.val := by omega
      have hne : i ≠ n := fun hc ↦ by subst hc; omega
      rw [ite_eq_right (by omega : ¬i.val < n.val), zero_add, ite_eq_right hle,
        Matrix.single_apply_of_ne n n (1 : ℂ) i i (fun ⟨h1, _⟩ ↦ hne h1.symm),
        ite_eq_right (by omega : ¬i.val < n.val), ite_eq_right hne]
      simp
  · have hsum_single : (∑ k : Fin N,
        (if k.val < n.val then Matrix.single k k (1 : ℂ) else 0) i j) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · exact Matrix.single_apply_of_ne k k (1 : ℂ) i j (fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2))
      · rfl
    have hnn : Matrix.single n n (1 : ℂ) i j = 0 :=
      Matrix.single_apply_of_ne n n (1 : ℂ) i j (fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2))
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, hsum_single, hnn, smul_zero,
      add_zero, Matrix.diagonal_apply_ne _ hij, gellMannGenerator_diag_apply hn, ite_eq_right hij]

/-- Diagonal sum identity Eq. (20) (`main.tex:275-276`) in physical generators `genS`. -/
theorem diagSqSum_eq_sum_genS_diag (ℏ : ℝ) {N : ℕ} (n : Fin N) (hn : 0 < n.val) :
    ((ℏ : ℂ) ^ 2 / (((n.val : ℝ) + 1) * n.val : ℂ)) •
        ((∑ k : Fin N, if k.val < n.val then Matrix.single k k (1 : ℂ) else 0) +
          ((n.val : ℂ) ^ 2) • Matrix.single n n 1) =
      ((ℏ : ℂ) ^ 2 / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (ℏ : ℂ) •
          ((∑ k : Fin N, if hnk : n < k then
            (Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) : ℂ) •
              genS ℏ (.diag k (by have : n.val < k.val := hnk; omega)) else 0) +
          (((1 - (n.val : ℝ)) * Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val)) : ℝ) : ℂ) •
            genS ℏ (.diag n hn)) := by
  have h1 := congrArg (fun M ↦ ((ℏ : ℂ) ^ 2) • M) (diagSqSum_eq_sum_gellMannGenerator_diag n hn)
  rw [smul_smul] at h1
  have hc : (ℏ : ℂ) ^ 2 * (1 / (((n.val : ℝ) + 1) * n.val) : ℂ) =
      (ℏ : ℂ) ^ 2 / (((n.val : ℝ) + 1) * n.val : ℂ) := by ring
  rw [hc] at h1
  rw [h1]
  simp only [smul_add, Finset.smul_sum, smul_smul]
  rw [add_assoc]
  congr 1
  · congr 1; ring
  · congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hnk : n < k
      · simp only [hnk, ↓reduceDIte, genS_def, smul_smul]; congr 1; ring
      · simp only [hnk, ↓reduceDIte, smul_zero]
    · simp only [genS_def, smul_smul]; congr 1; ring

/-- Diagonal projector sum Eq. (16) (`\label{SS-diag}`, `main.tex:234-237`) at `ℏ = 1`. -/
theorem diagProjAdd_eq_sum_gellMannGenerator_diag {N : ℕ} (m n : Fin N) (h : m < n) :
    (1 / 2 : ℂ) • (Matrix.single m m (1 : ℂ) + Matrix.single n n 1) =
      (1 / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (∑ k : Fin N, if hnk : n < k then
          (Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) : ℂ) •
            gellMannGenerator (.diag k (by have : n.val < k.val := hnk; omega)) else 0) +
        (((1 - (n.val : ℝ)) / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val) : ℝ) : ℂ) •
          gellMannGenerator (.diag n (by have : m.val < n.val := h; omega)) +
        (∑ k : Fin N, if mk : m < k ∧ k < n then
          ((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val) : ℝ) : ℂ) •
            gellMannGenerator (.diag k (by have : m.val < k.val := mk.1; omega)) else 0) -
        (if hm : 0 < m.val then
          (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) : ℂ) •
            gellMannGenerator (.diag m hm) else 0) := by
  have hhn : 0 < n.val := by have : m.val < n.val := h; omega
  have hsplit : (1 / 2 : ℂ) • (Matrix.single m m (1 : ℂ) + Matrix.single n n 1) =
      (1 / 2 : ℂ) • (Matrix.single m m (1 : ℂ) - Matrix.single n n 1) +
        Matrix.single n n 1 := by
    ext i j; simp; ring
  have hdiag_bridge :
      (Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ))) : ℂ) • gellMannGenerator (.diag n hhn) +
          Matrix.single n n 1 =
        (1 / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          (∑ k : Fin N, if hnk : n < k then
            (Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) : ℂ) •
              gellMannGenerator (.diag k (by have : n.val < k.val := hnk; omega)) else 0) +
          (((1 - (n.val : ℝ)) / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val) : ℝ) : ℂ) •
            gellMannGenerator (.diag n hhn) := by
    rw [← diagProjPrefix_eq_tailSum n]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, gellMannGenerator_diag_apply hhn, ite_eq_left rfl,
        smul_eq_mul, smul_eq_mul]
      have hn0 : (n.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hhn.ne'
      have hn1 : ((n.val : ℝ) + 1) ≠ 0 := by positivity
      have hden : 0 < 2 * ((n.val : ℝ) + 1) * n.val := by positivity
      have hsq1 : Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ))) *
          (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) = 1 / (2 * (n.val : ℝ)) := by
        rw [show 2 * ((n.val : ℝ) + 1) * n.val = (2 * (n.val : ℝ)) * ((n.val : ℝ) + 1) by ring,
          Real.sqrt_div (by positivity),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (n.val : ℝ)) ((n.val : ℝ) + 1)]
        have ha : Real.sqrt ((n.val : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hb : Real.sqrt (2 * (n.val : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        calc (Real.sqrt ((n.val : ℝ) + 1) / Real.sqrt (2 * (n.val : ℝ))) *
              (1 / (Real.sqrt (2 * (n.val : ℝ)) * Real.sqrt ((n.val : ℝ) + 1)))
          _ = 1 / (Real.sqrt (2 * (n.val : ℝ)) * Real.sqrt (2 * (n.val : ℝ))) := by
              field_simp [ha, hb]
          _ = 1 / (2 * (n.val : ℝ)) := by rw [Real.mul_self_sqrt (by positivity)]
      have hsq2 : (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) *
          (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) =
          1 / (2 * ((n.val : ℝ) + 1) * n.val) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hden.le]
      rcases lt_trichotomy i.val n.val with hin | heq | hni
      · have hle : i.val ≤ n.val := hin.le
        have hne : i ≠ n := fun hc ↦ by subst hc; omega
        rw [ite_eq_left hin, ite_eq_left hle,
          Matrix.single_apply_of_ne n n (1 : ℂ) i i (fun ⟨h1, _⟩ ↦ hne h1.symm),
          add_zero, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        congr 1
        rw [hsq1, show ((1 - (n.val : ℝ)) / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) *
            (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) =
            (1 - (n.val : ℝ)) * ((1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) *
              (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val))) by ring, hsq2]
        field_simp [hn0, hn1]
        ring
      · have hfin : i = n := Fin.ext heq
        subst hfin
        have hle : i.val ≤ i.val := le_refl _
        rw [ite_eq_right (lt_irrefl i.val), ite_eq_left rfl, ite_eq_left hle,
          Matrix.single_apply_same, ← Complex.ofReal_one, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
        congr 1
        have h1 : Real.sqrt (((i.val : ℝ) + 1) / (2 * (i.val : ℝ))) *
            (-(i.val : ℝ) / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val)) =
            -(i.val : ℝ) * (Real.sqrt (((i.val : ℝ) + 1) / (2 * (i.val : ℝ))) *
              (1 / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val))) := by ring
        have h2 : ((1 - (i.val : ℝ)) / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val)) *
            (-(i.val : ℝ) / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val)) =
            -((i.val : ℝ) * (1 - (i.val : ℝ))) * ((1 / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val)) *
              (1 / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val))) := by ring
        rw [h1, h2, hsq1, hsq2]
        field_simp [hn0, hn1]
        ring
      · have hle : ¬i.val ≤ n.val := by omega
        have hne : i ≠ n := fun hc ↦ by subst hc; omega
        rw [ite_eq_right (by omega : ¬i.val < n.val), ite_eq_right hne, ite_eq_right hle,
          Matrix.single_apply_of_ne n n (1 : ℂ) i i (fun ⟨h1, _⟩ ↦ hne h1.symm),
          mul_zero, add_zero, mul_zero, add_zero]
    · have hnn : Matrix.single n n (1 : ℂ) i j = 0 :=
        Matrix.single_apply_of_ne n n (1 : ℂ) i j (fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2))
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
        gellMannGenerator_diag_apply hhn, ite_eq_right hij, smul_zero, hnn, add_zero]
  rw [hsplit, diagProjSub_eq_sum_gellMannGenerator_diag m n h]
  calc (Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ))) : ℂ) •
          gellMannGenerator (.diag n hhn) +
        (∑ k : Fin N, if mk : m < k ∧ k < n then
          ((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val) : ℝ) : ℂ) •
            gellMannGenerator (.diag k (by have : m.val < k.val := mk.1; omega)) else 0) -
        (if hm : 0 < m.val then
          (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) : ℂ) •
            gellMannGenerator (.diag m hm) else 0) +
        Matrix.single n n 1
    _ = ((Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ))) : ℂ) •
            gellMannGenerator (.diag n hhn) + Matrix.single n n 1) +
          (∑ k : Fin N, if mk : m < k ∧ k < n then
            ((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val) : ℝ) : ℂ) •
              gellMannGenerator (.diag k (by have : m.val < k.val := mk.1; omega)) else 0) -
          (if hm : 0 < m.val then
            (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) : ℂ) •
              gellMannGenerator (.diag m hm) else 0) := by abel
    _ = _ := by rw [hdiag_bridge]

/-- Diagonal projector sum Eq. (16) (`\label{SS-diag}`, `main.tex:234-237`) in `genS`. -/
theorem diagProjAdd_eq_sum_genS_diag (ℏ : ℝ) {N : ℕ} (m n : Fin N) (h : m < n) :
    ((ℏ : ℂ) ^ 2 / 2) • (Matrix.single m m (1 : ℂ) + Matrix.single n n 1) =
      ((ℏ : ℂ) ^ 2 / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (ℏ : ℂ) •
          ((∑ k : Fin N, if hnk : n < k then
            (Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) : ℂ) •
              genS ℏ (.diag k (by have : n.val < k.val := hnk; omega)) else 0) +
          (((1 - (n.val : ℝ)) / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val) : ℝ) : ℂ) •
            genS ℏ (.diag n (by have : m.val < n.val := h; omega)) +
          (∑ k : Fin N, if mk : m < k ∧ k < n then
            ((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val) : ℝ) : ℂ) •
              genS ℏ (.diag k (by have : m.val < k.val := mk.1; omega)) else 0) -
          (if hm : 0 < m.val then
            (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) : ℂ) •
              genS ℏ (.diag m hm) else 0)) := by
  have h1 := congrArg (fun M ↦ ((ℏ : ℂ) ^ 2) • M) (diagProjAdd_eq_sum_gellMannGenerator_diag m n h)
  rw [smul_smul] at h1
  have hc : (ℏ : ℂ) ^ 2 * (1 / 2 : ℂ) = (ℏ : ℂ) ^ 2 / 2 := by ring
  rw [hc] at h1
  rw [h1]
  have hlhs_assoc : ∀ A B C D E : Matrix (Fin N) (Fin N) ℂ,
      A + B + C + D - E = A + (B + C + D - E) := fun _ _ _ _ _ ↦ by abel
  simp only [smul_sub, smul_add]
  rw [hlhs_assoc]
  congr 1
  · rw [smul_smul]; congr 1; ring
  · simp only [genS_def, Finset.smul_sum, smul_smul]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hnk : n < k
          · simp only [hnk, ↓reduceDIte, smul_smul]; congr 1; ring
          · simp only [hnk, ↓reduceDIte, smul_zero]
        · congr 1; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hmk : m < k ∧ k < n
        · rw [dite_eq_left hmk, dite_eq_left hmk]; simp only [smul_smul]; congr 1; ring
        · rw [dite_eq_right hmk, dite_eq_right hmk, smul_zero, smul_zero]
    · by_cases hm : 0 < m.val
      · simp only [hm, ↓reduceDIte, smul_smul]; congr 1; ring
      · simp only [hm, ↓reduceDIte, smul_zero]

private lemma anticomm_genS_diag_diag_of_lt (ℏ : ℝ) {N : ℕ} {n n' : Fin N}
    (hn : 0 < n.val) (hn' : 0 < n'.val) (hlt : n' < n) :
    genS ℏ (.diag n hn) * genS ℏ (.diag n' hn') +
        genS ℏ (.diag n' hn') * genS ℏ (.diag n hn) =
      ((ℏ : ℂ) * Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val))) • genS ℏ (.diag n' hn') := by
  have htwo : 2 * (ℏ / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) =
      ℏ * Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val)) := by
    have hden : 0 < ((n.val : ℝ) + 1) * n.val := by positivity
    rw [Real.sqrt_div zero_le_two,
      show 2 * ((n.val : ℝ) + 1) * n.val = 2 * (((n.val : ℝ) + 1) * n.val) by ring,
      Real.sqrt_mul zero_le_two]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsd : Real.sqrt (((n.val : ℝ) + 1) * n.val) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc 2 * (ℏ / (Real.sqrt 2 * Real.sqrt (((n.val : ℝ) + 1) * n.val)))
      _ = (Real.sqrt 2 * Real.sqrt 2) *
            (ℏ / (Real.sqrt 2 * Real.sqrt (((n.val : ℝ) + 1) * n.val))) := by rw [h2]
      _ = ℏ * (Real.sqrt 2 / Real.sqrt (((n.val : ℝ) + 1) * n.val)) := by field_simp [hs2, hsd]
  have hdiag_mul : ∀ a b : Fin N, ∀ ha : 0 < a.val, ∀ hb : 0 < b.val, ∀ i j : Fin N,
      (genS ℏ (.diag a ha) * genS ℏ (.diag b hb)) i j =
        if i = j then genS ℏ (.diag a ha) i i * genS ℏ (.diag b hb) i i else 0 := by
    intro a b ha hb i j
    rw [Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · intro k _ hk; simp [hk, hk.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hik]
  ext i j
  rw [Matrix.add_apply, hdiag_mul n n' hn hn', hdiag_mul n' n hn' hn, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hi : i.val ≤ n'.val
    · have hin : i.val < n.val := lt_of_le_of_lt hi hlt
      rw [genS_diag_apply ℏ hn, ite_eq_left rfl, ite_eq_left hin]
      have hcast : (ℏ : ℂ) * (Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val)) : ℂ) =
          2 * ((ℏ / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← htwo]
        push_cast
        ring
      rw [hcast]
      ring
    · have hin' : ¬i.val < n'.val := by omega
      have hne' : i ≠ n' := fun hc ↦ hi (by subst hc; exact le_refl _)
      rw [genS_diag_apply ℏ hn', ite_eq_left rfl, ite_eq_right hin', ite_eq_right hne']
      ring
  · rw [ite_eq_right hij, ite_eq_right hij, add_zero, genS_diag_apply ℏ hn', ite_eq_right hij,
      mul_zero]

/-- Anticommutator of two Cartan diagonal generators Eq. (19) (`\label{dd-anti}`,
`main.tex:264-272`). -/
theorem anticomm_genS_diag_diag (ℏ : ℝ) {N : ℕ} {n n' : Fin N}
    (hn : 0 < n.val) (hn' : 0 < n'.val) :
    genS ℏ (.diag n hn) * genS ℏ (.diag n' hn') +
        genS ℏ (.diag n' hn') * genS ℏ (.diag n hn) =
      if n' < n then
        ((ℏ : ℂ) * Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val))) • genS ℏ (.diag n' hn')
      else if n < n' then
        ((ℏ : ℂ) * Real.sqrt (2 / (((n'.val : ℝ) + 1) * n'.val))) • genS ℏ (.diag n hn)
      else
        ((ℏ : ℂ) ^ 2 / (((n.val : ℝ) + 1) * n.val : ℂ)) •
          ((∑ k : Fin N, if k.val < n.val then Matrix.single k k (1 : ℂ) else 0) +
            ((n.val : ℂ) ^ 2) • Matrix.single n n 1) := by
  rcases lt_trichotomy n' n with hlt | heq | hgt
  · rw [ite_eq_left hlt]
    exact anticomm_genS_diag_diag_of_lt ℏ hn hn' hlt
  · subst heq
    rw [ite_eq_right (lt_irrefl n'), ite_eq_right (lt_irrefl n')]
    have hden : (0 : ℝ) < 2 * ((n'.val : ℝ) + 1) * n'.val := by positivity
    have hsq_eq : (Real.sqrt (2 * ((n'.val : ℝ) + 1) * n'.val) : ℂ) ^ 2 =
        ((2 * ((n'.val : ℝ) + 1) * n'.val : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hden.le]
    have hn0 : (n'.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn'.ne'
    have hn1 : ((n'.val : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n'.val
    have hdiag_mul : ∀ i j : Fin N,
        (genS ℏ (.diag n' hn') * genS ℏ (.diag n' hn')) i j =
          if i = j then genS ℏ (.diag n' hn') i i * genS ℏ (.diag n' hn') i i else 0 := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, Finset.sum_eq_single i]
        · intro k _ hk; simp [hk, hk.symm]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      · rw [ite_eq_right hij]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp [hij]
        · simp [hik]
    ext i j
    rw [Matrix.add_apply, hdiag_mul i j, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hsum_single : (∑ k : Fin N,
          (if k.val < n'.val then Matrix.single k k (1 : ℂ) else 0) i i) =
          if i.val < n'.val then (1 : ℂ) else 0 := by
        have hterm : ∀ k : Fin N,
            (if k.val < n'.val then Matrix.single k k (1 : ℂ) else 0) i i =
              if k = i then if i.val < n'.val then (1 : ℂ) else 0 else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; by_cases hik : k.val < n'.val <;> simp [hik]
          · by_cases hk : k.val < n'.val <;> simp [hk, hki]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum_single]
      rcases lt_trichotomy i.val n'.val with hin | heq | hni
      · have hne : i ≠ n' := fun hc ↦ by subst hc; omega
        rw [genS_diag_apply ℏ hn', ite_eq_left rfl, ite_eq_left hin, ite_eq_left hin,
          Matrix.single_apply_of_ne n' n' (1 : ℂ) i i (fun ⟨h1, _⟩ ↦ hne h1.symm),
          mul_zero, add_zero, mul_one]
        push_cast
        have hne_sq : (Real.sqrt (2 * ((n'.val : ℝ) + 1) * n'.val) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hden).ne'
        calc ((ℏ : ℂ) / Real.sqrt (2 * ((n'.val : ℝ) + 1) * n'.val)) *
              ((ℏ : ℂ) / Real.sqrt (2 * ((n'.val : ℝ) + 1) * n'.val)) +
              ((ℏ : ℂ) / Real.sqrt (2 * ((n'.val : ℝ) + 1) * n'.val)) *
              ((ℏ : ℂ) / Real.sqrt (2 * ((n'.val : ℝ) + 1) * n'.val))
          _ = 2 * (ℏ : ℂ) ^ 2 / (Real.sqrt (2 * ((n'.val : ℝ) + 1) * n'.val) : ℂ) ^ 2 := by
              ring
          _ = 2 * (ℏ : ℂ) ^ 2 / ((2 * ((n'.val : ℝ) + 1) * n'.val : ℝ) : ℂ) := by
              rw [hsq_eq]
          _ = (ℏ : ℂ) ^ 2 / (((n'.val : ℂ) + 1) * n'.val) := by
              push_cast; field_simp [hn0, hn1]
      · have hfin : i = n' := Fin.ext heq
        subst hfin
        rw [genS_diag_apply ℏ hn', ite_eq_left rfl, ite_eq_right (lt_irrefl i.val),
          ite_eq_left rfl, ite_eq_right (lt_irrefl i.val), Matrix.single_apply_same, zero_add,
          mul_one]
        push_cast
        have hne_sq : (Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hden).ne'
        calc (-((i.val : ℂ)) * (ℏ : ℂ) / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val)) *
              (-((i.val : ℂ)) * (ℏ : ℂ) / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val)) +
              (-((i.val : ℂ)) * (ℏ : ℂ) / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val)) *
              (-((i.val : ℂ)) * (ℏ : ℂ) / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val))
          _ = 2 * (i.val : ℂ) ^ 2 * (ℏ : ℂ) ^ 2 /
                (Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val) : ℂ) ^ 2 := by ring
          _ = 2 * (i.val : ℂ) ^ 2 * (ℏ : ℂ) ^ 2 / ((2 * ((i.val : ℝ) + 1) * i.val : ℝ) : ℂ) := by
              rw [hsq_eq]
          _ = (ℏ : ℂ) ^ 2 / (((i.val : ℂ) + 1) * i.val) * (i.val : ℂ) ^ 2 := by
              push_cast; field_simp [hn0, hn1]
      · have hne : i ≠ n' := fun hc ↦ by subst hc; omega
        rw [genS_diag_apply ℏ hn', ite_eq_left rfl, ite_eq_right (by omega : ¬i.val < n'.val),
          ite_eq_right hne, ite_eq_right (by omega : ¬i.val < n'.val),
          Matrix.single_apply_of_ne n' n' (1 : ℂ) i i (fun ⟨h1, _⟩ ↦ hne h1.symm),
          mul_zero, add_zero, mul_zero]
        ring
    · have hsum_single : (∑ k : Fin N,
          (if k.val < n'.val then Matrix.single k k (1 : ℂ) else 0) i j) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk
        · exact Matrix.single_apply_of_ne k k (1 : ℂ) i j (fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2))
        · rfl
      have hnn : Matrix.single n' n' (1 : ℂ) i j = 0 :=
        Matrix.single_apply_of_ne n' n' (1 : ℂ) i j (fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2))
      rw [ite_eq_right hij, add_zero, hsum_single, hnn, mul_zero, add_zero, mul_zero]
  · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt, add_comm]
    exact anticomm_genS_diag_diag_of_lt ℏ hn' hn hgt

/-- Fully expanded Cartan anticommutator combining Eqs. (19) and (20). -/
theorem anticomm_genS_diag_diag_expanded (ℏ : ℝ) {N : ℕ} {n n' : Fin N}
    (hn : 0 < n.val) (hn' : 0 < n'.val) :
    genS ℏ (.diag n hn) * genS ℏ (.diag n' hn') +
        genS ℏ (.diag n' hn') * genS ℏ (.diag n hn) =
      if n' < n then
        ((ℏ : ℂ) * Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val))) • genS ℏ (.diag n' hn')
      else if n < n' then
        ((ℏ : ℂ) * Real.sqrt (2 / (((n'.val : ℝ) + 1) * n'.val))) • genS ℏ (.diag n hn)
      else
        ((ℏ : ℂ) ^ 2 / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          (ℏ : ℂ) •
            ((∑ k : Fin N, if hnk : n < k then
              (Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) : ℂ) •
                genS ℏ (.diag k (by have : n.val < k.val := hnk; omega)) else 0) +
            (((1 - (n.val : ℝ)) * Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val)) : ℝ) : ℂ) •
              genS ℏ (.diag n hn)) := by
  rw [anticomm_genS_diag_diag ℏ hn hn']
  split_ifs
  · rfl
  · rfl
  · exact diagSqSum_eq_sum_genS_diag ℏ n hn

end Papers.arxiv_2108_07219
