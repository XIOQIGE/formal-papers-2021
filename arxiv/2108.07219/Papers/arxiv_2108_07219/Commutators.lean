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

public import Papers.arxiv_2108_07219.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Commutators of Generalized Gell-Mann Generators (Eqs. (10)–(13))

This module formalizes the commutator derivations leading to $f_{ijk}$ in Duncan Bossion and
Pengfei Huo (`arXiv:2108.07219v1`, `main.tex:175-213`):

* Total ordered-pair extensions `extGenS_symm` and `extGenS_asymm` with matrix-unit bridges.
* Telescoping sum helper `sum_fin_inv_two_mul_succ` for diagonal generator expansions.
* Explicit commutators `[S_{nm}, S_{n'm'}]` (Eq. (10)), `[S_{nm}, A_{n'm'}]` (Eq. (11)),
  `[A_{nm}, A_{n'm'}]` (Eq. (13)), and `[D_n, D_{n'}] = 0`.
* Diagonal difference identity Eq. (12) (`diagProjSub_eq_sum_genS_diag`).
-/

public section

namespace Papers.arxiv_2108_07219

open Matrix Complex LieAlgebra.Unitary

/-! ### Total Unordered Generator Helpers and Matrix-Unit Bridges -/

/-- Total symmetric generator extended to arbitrary `(a, b : Fin N)`, vanishing unless `a < b`. -/
noncomputable def extGenS_symm (ℏ : ℝ) {N : ℕ} (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  if h : a < b then genS ℏ (.symm a b h) else 0

/-- Definitional formula for `extGenS_symm`. -/
theorem extGenS_symm_def (ℏ : ℝ) {N : ℕ} (a b : Fin N) :
    extGenS_symm ℏ a b = if h : a < b then genS ℏ (.symm a b h) else 0 :=
  (rfl)

/-- Total antisymmetric generator extended to arbitrary `(a, b : Fin N)`, vanishing unless
`a < b`. -/
noncomputable def extGenS_asymm (ℏ : ℝ) {N : ℕ} (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  if h : a < b then genS ℏ (.asymm a b h) else 0

/-- Definitional formula for `extGenS_asymm`. -/
theorem extGenS_asymm_def (ℏ : ℝ) {N : ℕ} (a b : Fin N) :
    extGenS_asymm ℏ a b = if h : a < b then genS ℏ (.asymm a b h) else 0 :=
  (rfl)

/-- Evaluation of `extGenS_symm` when `a < b`. -/
@[simp]
theorem extGenS_symm_of_lt (ℏ : ℝ) {N : ℕ} {a b : Fin N} (h : a < b) :
    extGenS_symm ℏ a b = genS ℏ (.symm a b h) := by
  rw [extGenS_symm_def, dite_eq_left_of_eq_true (eq_true h)]

/-- Evaluation of `extGenS_symm` when `¬a < b`. -/
@[simp]
theorem extGenS_symm_of_not_lt (ℏ : ℝ) {N : ℕ} {a b : Fin N} (h : ¬a < b) :
    extGenS_symm ℏ a b = 0 := by
  rw [extGenS_symm_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Evaluation of `extGenS_asymm` when `a < b`. -/
@[simp]
theorem extGenS_asymm_of_lt (ℏ : ℝ) {N : ℕ} {a b : Fin N} (h : a < b) :
    extGenS_asymm ℏ a b = genS ℏ (.asymm a b h) := by
  rw [extGenS_asymm_def, dite_eq_left_of_eq_true (eq_true h)]

/-- Evaluation of `extGenS_asymm` when `¬a < b`. -/
@[simp]
theorem extGenS_asymm_of_not_lt (ℏ : ℝ) {N : ℕ} {a b : Fin N} (h : ¬a < b) :
    extGenS_asymm ℏ a b = 0 := by
  rw [extGenS_asymm_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Key antisymmetric matrix-unit combination identity for all `a b : Fin N`. -/
theorem smul_extGenS_asymm_sub (ℏ : ℝ) {N : ℕ} (a b : Fin N) :
    (Complex.I * (ℏ : ℂ) / 2) • (extGenS_asymm ℏ a b - extGenS_asymm ℏ b a) =
      ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single a b (1 : ℂ) - Matrix.single b a 1) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [extGenS_asymm_of_lt ℏ hlt, extGenS_asymm_of_not_lt ℏ (not_lt_of_gt hlt), sub_zero,
      genS_asymm, smul_smul]
    congr 1
    calc (Complex.I * (ℏ : ℂ) / 2) * (-Complex.I * (ℏ : ℂ) / 2)
      _ = -(Complex.I * Complex.I) * (ℏ : ℂ) ^ 2 / 4 := by ring
      _ = (ℏ : ℂ) ^ 2 / 4 := by rw [Complex.I_mul_I]; ring
  · simp
  · rw [extGenS_asymm_of_not_lt ℏ (not_lt_of_gt hgt), extGenS_asymm_of_lt ℏ hgt, zero_sub,
      smul_neg, genS_asymm, smul_smul, ← smul_neg, neg_sub]
    congr 1
    calc (Complex.I * (ℏ : ℂ) / 2) * (-Complex.I * (ℏ : ℂ) / 2)
      _ = -(Complex.I * Complex.I) * (ℏ : ℂ) ^ 2 / 4 := by ring
      _ = (ℏ : ℂ) ^ 2 / 4 := by rw [Complex.I_mul_I]; ring

/-- Key symmetric matrix-unit combination identity for distinct `a ≠ b`. -/
theorem smul_extGenS_symm_add_of_ne (ℏ : ℝ) {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    ((ℏ : ℂ) / 2) • (extGenS_symm ℏ a b + extGenS_symm ℏ b a) =
      ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single a b (1 : ℂ) + Matrix.single b a 1) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [extGenS_symm_of_lt ℏ hlt, extGenS_symm_of_not_lt ℏ (not_lt_of_gt hlt), add_zero,
      genS_symm, smul_smul]
    congr 1; ring
  · rw [extGenS_symm_of_not_lt ℏ (not_lt_of_gt hgt), extGenS_symm_of_lt ℏ hgt, zero_add,
      genS_symm, smul_smul, add_comm (Matrix.single b a (1 : ℂ))]
    congr 1; ring

/-- Key symmetric matrix-unit combination identity for arbitrary `a b : Fin N` (including
the diagonal case `a = b`). -/
theorem smul_extGenS_symm_add (ℏ : ℝ) {N : ℕ} (a b : Fin N) :
    ((ℏ : ℂ) / 2) • (extGenS_symm ℏ a b + extGenS_symm ℏ b a) +
        (if a = b then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single a a (1 : ℂ) else 0) =
      ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single a b (1 : ℂ) + Matrix.single b a 1) := by
  by_cases hab : a = b
  · subst hab
    simp only [extGenS_symm_of_not_lt ℏ (lt_irrefl a), add_zero, smul_zero, zero_add, ↓reduceIte]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [hab, ↓reduceIte, add_zero]
    exact smul_extGenS_symm_add_of_ne ℏ hab

private lemma single_one_mul_single_one {N : ℕ} (a b c d : Fin N) :
    Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) =
      if b = c then Matrix.single a d (1 : ℂ) else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · by_cases ha : a = i <;> by_cases hd : d = j <;> simp [ha, hd]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkb : k = b
    · subst hkb; simp [Ne.symm hbc]
    · simp [Ne.symm hkb]

/-- Telescoping sum helper `∑_{a ≤ k < b} 1/(2(k+1)k) = 1/(2a) - 1/(2b)` on `Fin N`. -/
theorem sum_fin_inv_two_mul_succ {N : ℕ} (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hbN : b ≤ N) :
    (∑ k : Fin N,
      if a ≤ k.val ∧ k.val < b then (1 : ℝ) / (2 * ((k.val : ℝ) + 1) * k.val) else 0) =
      1 / (2 * (a : ℝ)) - 1 / (2 * (b : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hempty : ∀ k : Fin N, ¬(a ≤ k.val ∧ k.val < a) := fun k ⟨h1, h2⟩ ↦ by omega
    simp [hempty]
  | succ b hle ih =>
    have hsplit : ∀ k : Fin N,
        (if a ≤ k.val ∧ k.val < b + 1 then
          (1 : ℝ) / (2 * ((k.val : ℝ) + 1) * k.val) else 0) =
          (if a ≤ k.val ∧ k.val < b then
            (1 : ℝ) / (2 * ((k.val : ℝ) + 1) * k.val) else 0) +
          (if k.val = b then (1 : ℝ) / (2 * ((k.val : ℝ) + 1) * k.val) else 0) := by
      intro k
      by_cases hkb : k.val = b
      · have h1 : a ≤ k.val ∧ k.val < b + 1 := ⟨hkb ▸ hle, by omega⟩
        have h2 : ¬(a ≤ k.val ∧ k.val < b) := by omega
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left hkb, zero_add]
      · have hiff : (a ≤ k.val ∧ k.val < b + 1) ↔ (a ≤ k.val ∧ k.val < b) := by omega
        simp only [hkb, ite_false, add_zero, hiff]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih (by omega)]
    have hterm : (∑ k : Fin N,
        if k.val = b then (1 : ℝ) / (2 * ((k.val : ℝ) + 1) * k.val) else 0) =
        1 / (2 * ((b : ℝ) + 1) * (b : ℝ)) := by
      let bFin : Fin N := ⟨b, by omega⟩
      rw [Finset.sum_eq_single bFin]
      · simp [bFin]
      · intro k _ hk
        have hne : k.val ≠ b := fun h ↦ hk (Fin.ext h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ bFin) hmem
    rw [hterm]
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le ha hle).ne'
    have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [ha0, hb0, hb1]
    ring

private lemma smul_ite_sub_smul_ite {N : ℕ} {p : Prop} [Decidable p] (a b : ℂ)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    a • (if p then A else 0) - b • (if p then B else 0) =
      if p then a • A - b • B else 0 := by
  by_cases hp : p <;> simp [hp]

private lemma offdiag_comm_single {N : ℕ} (m n m' n' : Fin N) (σ τ : ℂ) :
    (Matrix.single m n (1 : ℂ) + σ • Matrix.single n m 1) *
        (Matrix.single m' n' (1 : ℂ) + τ • Matrix.single n' m' 1) -
      (Matrix.single m' n' (1 : ℂ) + τ • Matrix.single n' m' 1) *
        (Matrix.single m n (1 : ℂ) + σ • Matrix.single n m 1) =
      (if n = m' then Matrix.single m n' (1 : ℂ) - (σ * τ) • Matrix.single n' m 1 else 0) +
        (if n = n' then τ • Matrix.single m m' (1 : ℂ) - σ • Matrix.single m' m 1 else 0) +
        (if m = m' then σ • Matrix.single n n' (1 : ℂ) - τ • Matrix.single n' n 1 else 0) +
        (if m = n' then (σ * τ) • Matrix.single n m' (1 : ℂ) - Matrix.single m' n 1 else 0) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    single_one_mul_single_one]
  have hflip : ∀ {p q : Prop} [Decidable p] [Decidable q],
      (p ↔ q) → ∀ A : Matrix (Fin N) (Fin N) ℂ, (if p then A else 0) = if q then A else 0 :=
    fun {p q} _ _ hpq A ↦ by simp [hpq]
  rw [hflip eq_comm (Matrix.single n' m (1 : ℂ)), hflip eq_comm (Matrix.single m' m (1 : ℂ)),
    hflip eq_comm (Matrix.single n' n (1 : ℂ)), hflip eq_comm (Matrix.single m' n (1 : ℂ))]
  have h1 := smul_ite_sub_smul_ite (p := n = m') 1 (σ * τ)
    (Matrix.single m n' (1 : ℂ)) (Matrix.single n' m 1)
  have h2 := smul_ite_sub_smul_ite (p := n = n') τ σ
    (Matrix.single m m' (1 : ℂ)) (Matrix.single m' m 1)
  have h3 := smul_ite_sub_smul_ite (p := m = m') σ τ
    (Matrix.single n n' (1 : ℂ)) (Matrix.single n' n 1)
  have h4 := smul_ite_sub_smul_ite (p := m = n') (σ * τ) 1
    (Matrix.single n m' (1 : ℂ)) (Matrix.single m' n 1)
  simp only [one_smul] at h1 h4
  rw [← h1, ← h2, ← h3, ← h4]
  simp only [smul_add, smul_smul, mul_comm τ σ]
  abel

/-! ### Explicit Generator Commutators (Eqs. (10)–(13)) -/

/-- Commutator of two symmetric generators Eq. (10) (`main.tex:178-183`). Note 0-based `.symm m n`
(`m < n`) corresponds to paper subscript $\mathrm{S}_{nm}$. -/
theorem comm_genS_symm_symm (ℏ : ℝ) {N : ℕ} {m n m' n' : Fin N} (h : m < n) (h' : m' < n') :
    genS ℏ (.symm m n h) * genS ℏ (.symm m' n' h') -
        genS ℏ (.symm m' n' h') * genS ℏ (.symm m n h) =
      (Complex.I * (ℏ : ℂ) / 2) •
        ((if n = m' then extGenS_asymm ℏ m n' else 0) +
          (if n = n' then extGenS_asymm ℏ m m' - extGenS_asymm ℏ m' m else 0) +
          (if m = m' then extGenS_asymm ℏ n n' - extGenS_asymm ℏ n' n else 0) -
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
  rw [h1, h4]
  simp only [smul_add, smul_sub]
  have expand_if : ∀ (p : Prop) [Decidable p] (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ),
      c • (if p then M else 0) = if p then c • M else 0 := fun p _ M c ↦ by split_ifs <;> simp
  rw [expand_if, expand_if, expand_if, expand_if,
    smul_extGenS_asymm_sub ℏ m n', smul_extGenS_asymm_sub ℏ m m',
    smul_extGenS_asymm_sub ℏ n n', smul_extGenS_asymm_sub ℏ m' n]
  rw [genS_symm, genS_symm]
  have hmul : (((ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) + Matrix.single n m 1)) *
        (((ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) + Matrix.single n' m' 1)) -
      (((ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) + Matrix.single n' m' 1)) *
        (((ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) + Matrix.single n m 1)) =
      ((ℏ : ℂ) ^ 2 / 4) •
        ((Matrix.single m n (1 : ℂ) + (1 : ℂ) • Matrix.single n m 1) *
          (Matrix.single m' n' (1 : ℂ) + (1 : ℂ) • Matrix.single n' m' 1) -
        (Matrix.single m' n' (1 : ℂ) + (1 : ℂ) • Matrix.single n' m' 1) *
          (Matrix.single m n (1 : ℂ) + (1 : ℂ) • Matrix.single n m 1)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub, one_smul]
    congr 1; ring
  rw [hmul, offdiag_comm_single]
  simp only [one_mul, one_smul]
  rw [← expand_if, ← expand_if, ← expand_if, ← expand_if]
  have hsub4 : (if m = n' then Matrix.single n m' (1 : ℂ) - Matrix.single m' n 1 else 0) =
      -(if m = n' then Matrix.single m' n (1 : ℂ) - Matrix.single n m' 1 else 0) := by
    by_cases hmn' : m = n' <;> simp [hmn']
  rw [hsub4, ← smul_add, ← smul_add, ← sub_eq_add_neg, ← smul_sub]

/-- Commutator of a symmetric and an antisymmetric generator Eq. (11) (`\label{SAcomm}`,
`main.tex:188-194`). -/
theorem comm_genS_symm_asymm (ℏ : ℝ) {N : ℕ} {m n m' n' : Fin N} (h : m < n) (h' : m' < n') :
    genS ℏ (.symm m n h) * genS ℏ (.asymm m' n' h') -
        genS ℏ (.asymm m' n' h') * genS ℏ (.symm m n h) =
      (Complex.I * (ℏ : ℂ) / 2) •
        ((if n = n' then extGenS_symm ℏ m m' + extGenS_symm ℏ m' m else 0) -
          (if n = m' then extGenS_symm ℏ m n' else 0) +
          (if m = n' then extGenS_symm ℏ m' n else 0) -
          (if m = m' then extGenS_symm ℏ n n' + extGenS_symm ℏ n' n else 0)) +
        (if m = m' ∧ n = n' then
          (Complex.I * (ℏ : ℂ) ^ 2 / 2) • (Matrix.single m m 1 - Matrix.single n n 1)
        else 0) := by
  have h2 : (if n = m' then extGenS_symm ℏ m n' else 0) =
      if n = m' then extGenS_symm ℏ m n' + extGenS_symm ℏ n' m else 0 := by
    by_cases hnm' : n = m'
    · subst hnm'; simp [extGenS_symm_of_not_lt ℏ (not_lt_of_gt (lt_trans h h'))]
    · simp [hnm']
  have h3 : (if m = n' then extGenS_symm ℏ m' n else 0) =
      if m = n' then extGenS_symm ℏ m' n + extGenS_symm ℏ n m' else 0 := by
    by_cases hmn' : m = n'
    · subst hmn'; simp [extGenS_symm_of_not_lt ℏ (not_lt_of_gt (lt_trans h' h))]
    · simp [hmn']
  rw [h2, h3, genS_symm, genS_asymm]
  have hmul : (((ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) + Matrix.single n m 1)) *
        ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) - Matrix.single n' m' 1)) -
      ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) - Matrix.single n' m' 1)) *
        (((ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) + Matrix.single n m 1)) =
      (-Complex.I * (ℏ : ℂ) ^ 2 / 4) •
        ((Matrix.single m n (1 : ℂ) + (1 : ℂ) • Matrix.single n m 1) *
          (Matrix.single m' n' (1 : ℂ) + (-1 : ℂ) • Matrix.single n' m' 1) -
        (Matrix.single m' n' (1 : ℂ) + (-1 : ℂ) • Matrix.single n' m' 1) *
          (Matrix.single m n (1 : ℂ) + (1 : ℂ) • Matrix.single n m 1)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_smul, neg_one_smul,
      ← sub_eq_add_neg]
    rw [show ((ℏ : ℂ) / 2 * (-Complex.I * (ℏ : ℂ) / 2)) =
        (-Complex.I * (ℏ : ℂ) / 2 * ((ℏ : ℂ) / 2)) by ring, ← smul_sub]
    congr 1; ring
  rw [hmul, offdiag_comm_single]
  have hexp : ∀ a b : Fin N,
      (Complex.I * (ℏ : ℂ) / 2) • (extGenS_symm ℏ a b + extGenS_symm ℏ b a) =
        Complex.I • (((ℏ : ℂ) ^ 2 / 4) • (Matrix.single a b (1 : ℂ) + Matrix.single b a 1) -
          (if a = b then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single a a 1 else 0)) := by
    intro a b
    have hs := congrArg (fun M ↦ Complex.I • M) (smul_extGenS_symm_add ℏ a b)
    rw [smul_add, smul_smul] at hs
    have hi : Complex.I * ((ℏ : ℂ) / 2) = Complex.I * (ℏ : ℂ) / 2 := by ring
    rw [hi] at hs
    exact (eq_sub_of_add_eq hs).trans (smul_sub Complex.I _ _).symm
  have expand_if : ∀ {p : Prop} [Decidable p] (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ),
      c • (if p then M else 0) = if p then c • M else 0 := fun _ M ↦ by split_ifs <;> simp
  simp only [smul_sub, smul_add]
  simp_rw [expand_if]
  rw [hexp m m', hexp m n', hexp m' n, hexp n n']
  have h1 : (if n = m' then (-Complex.I * (ℏ : ℂ) ^ 2 / 4) •
      (Matrix.single m n' (1 : ℂ) - (1 * -1 : ℂ) • Matrix.single n' m 1) else 0) =
      -(if n = m' then Complex.I • (((ℏ : ℂ) ^ 2 / 4) •
          (Matrix.single m n' (1 : ℂ) + Matrix.single n' m 1) -
        (if m = n' then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m m 1 else 0)) else 0) := by
    by_cases hnm' : n = m'
    · subst hnm'
      have hmne : m ≠ n' := (lt_trans h h').ne
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hmne, sub_zero]
      ext i j; simp [Matrix.single_apply]; split_ifs <;> ring
    · simp [hnm']
  have h4 : (if m = n' then (-Complex.I * (ℏ : ℂ) ^ 2 / 4) •
      ((1 * -1 : ℂ) • Matrix.single n m' (1 : ℂ) - Matrix.single m' n 1) else 0) =
      (if m = n' then Complex.I • (((ℏ : ℂ) ^ 2 / 4) •
          (Matrix.single m' n (1 : ℂ) + Matrix.single n m' 1) -
        (if m' = n then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m' m' 1 else 0)) else 0) := by
    by_cases hmn' : m = n'
    · subst hmn'
      have hne : m' ≠ n := (lt_trans h' h).ne
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, sub_zero]
      ext i j; simp [Matrix.single_apply]; split_ifs <;> ring
    · simp [hmn']
  have h23 : (if n = n' then (-Complex.I * (ℏ : ℂ) ^ 2 / 4) •
        ((-1 : ℂ) • Matrix.single m m' (1 : ℂ) - (1 : ℂ) • Matrix.single m' m 1) else 0) +
      (if m = m' then (-Complex.I * (ℏ : ℂ) ^ 2 / 4) •
        ((1 : ℂ) • Matrix.single n n' (1 : ℂ) - (-1 : ℂ) • Matrix.single n' n 1) else 0) =
      (if n = n' then Complex.I • (((ℏ : ℂ) ^ 2 / 4) •
          (Matrix.single m m' (1 : ℂ) + Matrix.single m' m 1) -
        (if m = m' then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single m m 1 else 0)) else 0) -
      (if m = m' then Complex.I • (((ℏ : ℂ) ^ 2 / 4) •
          (Matrix.single n n' (1 : ℂ) + Matrix.single n' n 1) -
        (if n = n' then ((ℏ : ℂ) ^ 2 / 2) • Matrix.single n n 1 else 0)) else 0) +
      (if m = m' ∧ n = n' then
        (Complex.I * (ℏ : ℂ) ^ 2 / 2) • (Matrix.single m m 1 - Matrix.single n n 1) else 0) := by
    ext i j
    by_cases hnn' : n = n' <;> by_cases hmm' : m = m' <;>
      simp [hnn', hmm', Matrix.single_apply] <;> split_ifs <;> ring
  rw [h1, h4]
  have hrearr : ∀ A B C D : Matrix (Fin N) (Fin N) ℂ,
      (A + B + C + D) = (B + C) + D + A := fun _ _ _ _ ↦ by abel
  rw [hrearr, h23]
  simp only [smul_sub]
  abel

private lemma sqrt_div_mul_div_sqrt_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * (c / Real.sqrt (b * a)) = c / b := by
  rw [Real.sqrt_div ha.le, Real.sqrt_mul hb.le, mul_comm (Real.sqrt b) (Real.sqrt a)]
  have hs_a : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs_b : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  calc (Real.sqrt a / Real.sqrt b) * (c / (Real.sqrt a * Real.sqrt b))
    _ = c / (Real.sqrt b * Real.sqrt b) := by field_simp [hs_a, hs_b]
    _ = c / b := by rw [Real.mul_self_sqrt hb.le]

private lemma inv_sqrt_mul_div_sqrt_eq {d c : ℝ} (hd : 0 < d) :
    (1 / Real.sqrt d) * (c / Real.sqrt d) = c / d := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  calc (1 / Real.sqrt d) * (c / Real.sqrt d)
    _ = c / (Real.sqrt d * Real.sqrt d) := by ring
    _ = c / d := by rw [Real.mul_self_sqrt hd.le]

/-- Normalized diagonal difference `(1/2)(|m⟩⟨m| - |n⟩⟨n|)` expanded in `gellMannGenerator`
Cartan elements. -/
theorem diagProjSub_eq_sum_gellMannGenerator_diag {N : ℕ} (m n : Fin N) (h : m < n) :
    (1 / 2 : ℂ) • (Matrix.single m m (1 : ℂ) - Matrix.single n n 1) =
      (Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ))) : ℂ) •
        gellMannGenerator (.diag n (by have : m.val < n.val := h; omega)) +
      (∑ k : Fin N, if mk : m < k ∧ k < n then
        ((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val) : ℝ) : ℂ) •
          gellMannGenerator (.diag k (by have : m.val < k.val := mk.1; omega)) else 0) -
      (if hm : 0 < m.val then
        (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) : ℂ) •
          gellMannGenerator (.diag m hm) else 0) := by
  have hmn : m.val < n.val := h
  let diagReal : ℕ → ℝ → Fin N → ℝ := fun d w i ↦
    if i.val < d then w * (1 / Real.sqrt (2 * ((d : ℝ) + 1) * d))
    else if i.val = d then w * (-(d : ℝ) / Real.sqrt (2 * ((d : ℝ) + 1) * d))
    else 0
  have hgen_diag_real : ∀ (d : Fin N) (hd : 0 < d.val) (w : ℝ) (i : Fin N),
      ((w : ℂ) • gellMannGenerator (.diag d hd)) i i = ((diagReal d.val w i : ℝ) : ℂ) := by
    intro d hd w i
    simp only [Matrix.smul_apply, gellMannGenerator_diag_apply, ↓reduceIte, smul_eq_mul,
      diagReal, Fin.ext_iff]
    split_ifs <;> push_cast <;> ring
  have hmid_real : ∀ i : Fin N,
      (∑ k : Fin N, if m.val < k.val ∧ k.val < n.val then
        diagReal k.val (1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val)) i else 0) =
      if i.val ≤ m.val then 1 / (2 * ((m.val : ℝ) + 1)) - 1 / (2 * (n.val : ℝ))
      else if i.val < n.val then -1 / (2 * (n.val : ℝ))
      else 0 := by
    intro i
    have hterm : ∀ k : Fin N,
        (if m.val < k.val ∧ k.val < n.val then
          diagReal k.val (1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val)) i else 0) =
        if m.val < k.val ∧ k.val < n.val then
          if i.val < k.val then 1 / (2 * ((k.val : ℝ) + 1) * k.val)
          else if i.val = k.val then -1 / (2 * ((k.val : ℝ) + 1))
          else 0 else 0 := by
      intro k
      by_cases hmk : m.val < k.val ∧ k.val < n.val
      · have hkpos : 0 < k.val := by omega
        have hden : 0 < 2 * ((k.val : ℝ) + 1) * k.val := by positivity
        have hk0 : (k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
        have hk1 : ((k.val : ℝ) + 1) ≠ 0 := by positivity
        rw [ite_eq_left hmk, ite_eq_left hmk]
        dsimp only [diagReal]
        by_cases hik : i.val < k.val
        · rw [ite_eq_left hik, ite_eq_left hik]
          exact inv_sqrt_mul_div_sqrt_eq hden
        · rw [ite_eq_right hik, ite_eq_right hik]
          by_cases heq : i.val = k.val
          · rw [ite_eq_left heq, ite_eq_left heq, inv_sqrt_mul_div_sqrt_eq hden]
            field_simp [hk0, hk1]
          · rw [ite_eq_right heq, ite_eq_right heq]
      · rw [ite_eq_right hmk, ite_eq_right hmk]
    simp_rw [hterm]
    by_cases him : i.val ≤ m.val
    · rw [ite_eq_left him]
      have hsame : ∀ k : Fin N,
          (if m.val < k.val ∧ k.val < n.val then
            if i.val < k.val then 1 / (2 * ((k.val : ℝ) + 1) * k.val)
            else if i.val = k.val then -1 / (2 * ((k.val : ℝ) + 1)) else 0 else 0) =
          if m.val + 1 ≤ k.val ∧ k.val < n.val then
            1 / (2 * ((k.val : ℝ) + 1) * k.val) else 0 := by
        intro k
        by_cases hmk : m.val < k.val ∧ k.val < n.val
        · have hik : i.val < k.val := by omega
          have hk1 : m.val + 1 ≤ k.val ∧ k.val < n.val := by omega
          rw [ite_eq_left hmk, ite_eq_left hik, ite_eq_left hk1]
        · have hk1 : ¬(m.val + 1 ≤ k.val ∧ k.val < n.val) := by omega
          rw [ite_eq_right hmk, ite_eq_right hk1]
      simp_rw [hsame]
      simpa [Nat.cast_add, Nat.cast_one] using
        sum_fin_inv_two_mul_succ (m.val + 1) n.val (by omega) hmn n.isLt.le
    · rw [ite_eq_right him]
      by_cases hin : i.val < n.val
      · rw [ite_eq_left hin]
        have hsplit : ∀ k : Fin N,
            (if m.val < k.val ∧ k.val < n.val then
              if i.val < k.val then 1 / (2 * ((k.val : ℝ) + 1) * k.val)
              else if i.val = k.val then -1 / (2 * ((k.val : ℝ) + 1)) else 0 else 0) =
            (if i.val + 1 ≤ k.val ∧ k.val < n.val then
              1 / (2 * ((k.val : ℝ) + 1) * k.val) else 0) +
            (if k = i then -1 / (2 * ((i.val : ℝ) + 1)) else 0) := by
          intro k
          by_cases hmk : m.val < k.val ∧ k.val < n.val
          · by_cases hik : i.val < k.val
            · have hki : k ≠ i := fun hc ↦ by subst hc; omega
              have hk1 : i.val + 1 ≤ k.val ∧ k.val < n.val := ⟨hik, hmk.2⟩
              rw [ite_eq_left hmk, ite_eq_left hik, ite_eq_left hk1, ite_eq_right hki, add_zero]
            · by_cases hki : k = i
              · subst hki
                have hk1 : ¬(k.val + 1 ≤ k.val ∧ k.val < n.val) := by omega
                rw [ite_eq_left hmk, ite_eq_right hik, ite_eq_left rfl, ite_eq_right hk1,
                  ite_eq_left rfl, zero_add]
              · have hkval : i.val ≠ k.val := fun hv ↦ hki (Fin.ext hv.symm)
                have hk1 : ¬(i.val + 1 ≤ k.val ∧ k.val < n.val) := by omega
                rw [ite_eq_left hmk, ite_eq_right hik, ite_eq_right hkval, ite_eq_right hk1,
                  ite_eq_right hki, add_zero]
          · have hk1 : ¬(i.val + 1 ≤ k.val ∧ k.val < n.val) := by omega
            have hki : k ≠ i := fun hc ↦ by subst hc; exact hmk ⟨by omega, hin⟩
            rw [ite_eq_right hmk, ite_eq_right hk1, ite_eq_right hki, add_zero]
        simp_rw [hsplit, Finset.sum_add_distrib]
        rw [sum_fin_inv_two_mul_succ (i.val + 1) n.val (by omega) hin n.isLt.le]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        push_cast
        ring
      · rw [ite_eq_right hin]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hmk : m.val < k.val ∧ k.val < n.val
        · have hik : ¬i.val < k.val := by omega
          have hki : i.val ≠ k.val := by omega
          rw [ite_eq_left hmk, ite_eq_right hik, ite_eq_right hki]
        · rw [ite_eq_right hmk]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hmid_entry : (∑ k : Fin N, if mk : m < k ∧ k < n then
        ((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val) : ℝ) : ℂ) •
          gellMannGenerator (.diag k (by have : m.val < k.val := mk.1; omega)) else 0) i i =
        ((∑ k : Fin N, if m.val < k.val ∧ k.val < n.val then
          diagReal k.val (1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val)) i else 0 : ℝ) : ℂ) := by
      simp only [Matrix.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hmk : m.val < k.val ∧ k.val < n.val
      · have hk' : m < k ∧ k < n := hmk
        rw [dite_eq_left hk', ite_eq_left hmk]
        exact hgen_diag_real k (by omega) _ i
      · have hk' : ¬(m < k ∧ k < n) := hmk
        rw [dite_eq_right hk', ite_eq_right hmk, Matrix.zero_apply, Complex.ofReal_zero]
    have hlast_entry : (if hm : 0 < m.val then
        (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) : ℂ) •
          gellMannGenerator (.diag m hm) else 0) i i =
        ((if 0 < m.val then
          diagReal m.val (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1)))) i
          else 0 : ℝ) : ℂ) := by
      by_cases hm0 : 0 < m.val
      · rw [dite_eq_left hm0, ite_eq_left hm0]
        exact hgen_diag_real m hm0 _ i
      · rw [dite_eq_right hm0, ite_eq_right hm0, Matrix.zero_apply, Complex.ofReal_zero]
    have hlhs_entry : (((1 / 2 : ℂ) •
        (Matrix.single m m (1 : ℂ) - Matrix.single n n 1)) : Matrix (Fin N) (Fin N) ℂ) i i =
        ((if i = m then (1 / 2 : ℝ) else if i = n then (-1 / 2 : ℝ) else 0 : ℝ) : ℂ) := by
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      by_cases him : i = m
      · subst him; simp [h.ne']
      · by_cases hin : i = n
        · subst hin; simp [him, Ne.symm him]; norm_num
        · simp [him, hin, Ne.symm him, Ne.symm hin]
    rw [Matrix.sub_apply, Matrix.add_apply, hlhs_entry,
      hgen_diag_real n (by omega) _ i, hmid_entry, hmid_real i, hlast_entry,
      ← Complex.ofReal_add, ← Complex.ofReal_sub]
    congr 1
    have hn_pos : 0 < n.val := by omega
    have hn1_pos : (0 : ℝ) < (n.val : ℝ) + 1 := by positivity
    have hn2_pos : (0 : ℝ) < 2 * (n.val : ℝ) := by positivity
    have hn_t1 : Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ))) *
        (1 / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) = 1 / (2 * (n.val : ℝ)) := by
      rw [show 2 * ((n.val : ℝ) + 1) * n.val = (2 * (n.val : ℝ)) * ((n.val : ℝ) + 1) by ring]
      exact sqrt_div_mul_div_sqrt_eq hn1_pos hn2_pos
    have hn_t2 : Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ))) *
        -(n.val : ℝ) / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val) = -(1 / 2 : ℝ) := by
      have hn0 : (n.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      rw [mul_div_assoc,
        show 2 * ((n.val : ℝ) + 1) * n.val = (2 * (n.val : ℝ)) * ((n.val : ℝ) + 1) by ring,
        sqrt_div_mul_div_sqrt_eq hn1_pos hn2_pos]
      field_simp [hn0]
    rcases lt_trichotomy i m with him | rfl | hmi
    · have hin : i.val < n.val := lt_trans him hmn
      have hm_pos : 0 < m.val := by omega
      have hm1_pos : (0 : ℝ) < 2 * ((m.val : ℝ) + 1) := by positivity
      have hm_t1 : Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) *
          (1 / Real.sqrt (2 * ((m.val : ℝ) + 1) * m.val)) = 1 / (2 * ((m.val : ℝ) + 1)) := by
        rw [show 2 * ((m.val : ℝ) + 1) * m.val = (2 * ((m.val : ℝ) + 1)) * m.val by ring]
        exact sqrt_div_mul_div_sqrt_eq (Nat.cast_pos.mpr hm_pos) hm1_pos
      have hne_n : i ≠ n := fun hc ↦ by subst hc; exact lt_asymm h him
      have hd1 : diagReal n.val (Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ)))) i =
          1 / (2 * (n.val : ℝ)) := by
        dsimp only [diagReal]; rw [ite_eq_left hin]; exact hn_t1
      have hd2 : diagReal m.val (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1)))) i =
          1 / (2 * ((m.val : ℝ) + 1)) := by
        dsimp only [diagReal]; rw [ite_eq_left (show i.val < m.val from him)]; exact hm_t1
      rw [ite_eq_right him.ne, ite_eq_right hne_n, hd1,
        ite_eq_left (show i.val ≤ m.val from him.le), ite_eq_left hm_pos, hd2]
      ring
    · have hin : i.val < n.val := hmn
      have hd1 : diagReal n.val (Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ)))) i =
          1 / (2 * (n.val : ℝ)) := by
        dsimp only [diagReal]; rw [ite_eq_left hin]; exact hn_t1
      rw [ite_eq_left rfl, hd1, ite_eq_left (le_refl i.val)]
      by_cases hm0 : 0 < i.val
      · have hm1_pos : (0 : ℝ) < 2 * ((i.val : ℝ) + 1) := by positivity
        have hm_t2 : Real.sqrt ((i.val : ℝ) / (2 * ((i.val : ℝ) + 1))) *
            -(i.val : ℝ) / Real.sqrt (2 * ((i.val : ℝ) + 1) * i.val) =
            -(i.val : ℝ) / (2 * ((i.val : ℝ) + 1)) := by
          rw [mul_div_assoc,
            show 2 * ((i.val : ℝ) + 1) * i.val = (2 * ((i.val : ℝ) + 1)) * i.val by ring]
          exact sqrt_div_mul_div_sqrt_eq (Nat.cast_pos.mpr hm0) hm1_pos
        have hd2 : diagReal i.val (Real.sqrt ((i.val : ℝ) / (2 * ((i.val : ℝ) + 1)))) i =
            -(i.val : ℝ) / (2 * ((i.val : ℝ) + 1)) := by
          dsimp only [diagReal]
          rw [ite_eq_right (lt_irrefl i.val), ite_eq_left rfl]
          exact (mul_div_assoc _ _ _).symm.trans hm_t2
        rw [ite_eq_left hm0, hd2]
        have hi1 : ((i.val : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hi1]
        ring
      · have hi0 : i.val = 0 := by omega
        rw [ite_eq_right hm0, hi0]
        norm_num
    · have hnot_le : ¬i.val ≤ m.val := not_le_of_gt hmi
      have hterm3 : (if 0 < m.val then
          diagReal m.val (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1)))) i else 0) = 0 := by
        split_ifs with hm0
        · dsimp only [diagReal]
          rw [ite_eq_right (show ¬i.val < m.val by omega),
            ite_eq_right (show i.val ≠ m.val by omega)]
        · rfl
      rw [ite_eq_right hmi.ne', ite_eq_right hnot_le, hterm3, sub_zero]
      rcases lt_trichotomy i n with hin | rfl | hni
      · have hd1 : diagReal n.val (Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ)))) i =
            1 / (2 * (n.val : ℝ)) := by
          dsimp only [diagReal]; rw [ite_eq_left (show i.val < n.val from hin)]; exact hn_t1
        rw [ite_eq_right hin.ne, hd1, ite_eq_left (show i.val < n.val from hin)]
        ring
      · have hd1 : diagReal i.val (Real.sqrt (((i.val : ℝ) + 1) / (2 * (i.val : ℝ)))) i =
            -(1 / 2 : ℝ) := by
          dsimp only [diagReal]
          rw [ite_eq_right (lt_irrefl i.val), ite_eq_left rfl]
          exact (mul_div_assoc _ _ _).symm.trans hn_t2
        rw [ite_eq_left rfl, hd1, ite_eq_right (lt_irrefl i.val)]
        ring
      · have hd1 : diagReal n.val (Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ)))) i = 0 := by
          dsimp only [diagReal]
          rw [ite_eq_right (show ¬i.val < n.val by omega),
            ite_eq_right (show i.val ≠ n.val by omega)]
        rw [ite_eq_right hni.ne', hd1, ite_eq_right (show ¬i.val < n.val by omega)]
        ring
  · have hm_ne : ¬(m = i ∧ m = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    have hn_ne : ¬(n = i ∧ n = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    have hmid_entry : (∑ k : Fin N, if mk : m < k ∧ k < n then
        ((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val) : ℝ) : ℂ) •
          gellMannGenerator (.diag k (by have : m.val < k.val := mk.1; omega)) else 0) i j = 0 := by
      simp only [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> simp [gellMannGenerator_diag_apply, hij]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      hm_ne, hn_ne, ↓reduceIte, sub_zero, mul_zero, gellMannGenerator_diag_apply, hij,
      hmid_entry, smul_eq_mul]
    by_cases hm0 : 0 < m.val <;> simp [hm0, hij]

/-- Diagonal difference expansion Eq. (12) (`main.tex:198-200`). -/
theorem diagProjSub_eq_sum_genS_diag (ℏ : ℝ) {N : ℕ} (m n : Fin N) (h : m < n) :
    (Complex.I * (ℏ : ℂ) ^ 2 / 2) • (Matrix.single m m (1 : ℂ) - Matrix.single n n 1) =
      (Complex.I * (ℏ : ℂ)) •
        ((Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ))) : ℂ) •
          genS ℏ (.diag n (by have : m.val < n.val := h; omega)) +
        (∑ k : Fin N, if mk : m < k ∧ k < n then
          ((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val) : ℝ) : ℂ) •
            genS ℏ (.diag k (by have : m.val < k.val := mk.1; omega)) else 0) -
        (if hm : 0 < m.val then
          (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) : ℂ) •
            genS ℏ (.diag m hm) else 0)) := by
  have h1 := congrArg (fun M ↦ (Complex.I * (ℏ : ℂ) ^ 2) • M)
    (diagProjSub_eq_sum_gellMannGenerator_diag m n h)
  rw [smul_smul] at h1
  have hc : (Complex.I * (ℏ : ℂ) ^ 2) * (1 / 2 : ℂ) = Complex.I * (ℏ : ℂ) ^ 2 / 2 := by ring
  rw [hc] at h1
  rw [h1]
  simp only [genS_def, smul_sub, smul_add, Finset.smul_sum, smul_smul]
  congr 1
  · congr 1
    · congr 1; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hmk : m < k ∧ k < n
      · simp [hmk, smul_smul]; ring
      · simp [hmk]
  · by_cases hm : 0 < m.val
    · simp [hm, smul_smul]; ring
    · simp [hm]

/-- Commutator of two antisymmetric generators Eq. (13) (`main.tex:206-210`). -/
theorem comm_genS_asymm_asymm (ℏ : ℝ) {N : ℕ} {m n m' n' : Fin N} (h : m < n) (h' : m' < n') :
    genS ℏ (.asymm m n h) * genS ℏ (.asymm m' n' h') -
        genS ℏ (.asymm m' n' h') * genS ℏ (.asymm m n h) =
      (Complex.I * (ℏ : ℂ) / 2) •
        (-(if n = m' then extGenS_asymm ℏ m n' else 0) +
          (if n = n' then extGenS_asymm ℏ m m' - extGenS_asymm ℏ m' m else 0) +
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
  rw [h1, h4]
  simp only [smul_add, smul_neg]
  have expand_if : ∀ (p : Prop) [Decidable p] (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ),
      c • (if p then M else 0) = if p then c • M else 0 := fun p _ M c ↦ by split_ifs <;> simp
  rw [expand_if, expand_if, expand_if, expand_if,
    smul_extGenS_asymm_sub ℏ m n', smul_extGenS_asymm_sub ℏ m m',
    smul_extGenS_asymm_sub ℏ n n', smul_extGenS_asymm_sub ℏ m' n]
  rw [genS_asymm, genS_asymm]
  have hmul : ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) - Matrix.single n m 1)) *
        ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) - Matrix.single n' m' 1)) -
      ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m' n' (1 : ℂ) - Matrix.single n' m' 1)) *
        ((-Complex.I * (ℏ : ℂ) / 2) • (Matrix.single m n (1 : ℂ) - Matrix.single n m 1)) =
      -((ℏ : ℂ) ^ 2 / 4) •
        ((Matrix.single m n (1 : ℂ) + (-1 : ℂ) • Matrix.single n m 1) *
          (Matrix.single m' n' (1 : ℂ) + (-1 : ℂ) • Matrix.single n' m' 1) -
        (Matrix.single m' n' (1 : ℂ) + (-1 : ℂ) • Matrix.single n' m' 1) *
          (Matrix.single m n (1 : ℂ) + (-1 : ℂ) • Matrix.single n m 1)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sub_eq_add_neg, neg_smul]
    rw [← smul_sub, ← neg_smul]
    congr 1
    · calc (-Complex.I * (ℏ : ℂ) / 2) * (-Complex.I * (ℏ : ℂ) / 2)
        _ = (Complex.I * Complex.I) * (ℏ : ℂ) ^ 2 / 4 := by ring
        _ = -((ℏ : ℂ) ^ 2 / 4) := by rw [Complex.I_mul_I]; ring
    · simp only [one_smul]
  rw [hmul, offdiag_comm_single]
  have hmul1 : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
  simp only [hmul1, one_smul, neg_sub_neg, smul_add, neg_smul]
  simp_rw [expand_if]
  have hneg : ∀ {p : Prop} [Decidable p] (a b : Fin N),
      -(if p then ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single a b (1 : ℂ) - Matrix.single b a 1) else 0) =
        if p then ((ℏ : ℂ) ^ 2 / 4) • (Matrix.single b a (1 : ℂ) - Matrix.single a b 1) else 0 :=
    fun {p} _ a b ↦ by
      by_cases hp : p
      · rw [ite_eq_left hp, ite_eq_left hp]
        ext i j; simp [Matrix.single_apply]; split_ifs <;> ring
      · simp [hp]
  rw [hneg (p := n = n'), hneg (p := m = m'), hneg (p := m = n')]

/-- Commutator of two Cartan diagonal generators vanishes (`main.tex:212`). -/
theorem comm_genS_diag_diag (ℏ : ℝ) {N : ℕ} {n n' : Fin N}
    (hn : 0 < n.val) (hn' : 0 < n'.val) :
    genS ℏ (.diag n hn) * genS ℏ (.diag n' hn') -
      genS ℏ (.diag n' hn') * genS ℏ (.diag n hn) = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.mul_apply, genS_diag_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · ring
    · intro k _ hk; simp [hk, hk.symm]
    · intro hm; exact absurd (Finset.mem_univ i) hm
    · intro k _ hk; simp [hk, hk.symm]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · have h0 : ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
        (∀ a b, a ≠ b → X a b = 0) → (∀ a b, a ≠ b → Y a b = 0) →
        ∑ k : Fin N, X i k * Y k j = 0 := by
      intro X Y hX hY
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; rw [hY i j hij, mul_zero]
      · rw [hX i k hik, zero_mul]
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      h0 _ _ (fun a b h ↦ by simp [h]) (fun a b h ↦ by simp [h]),
      h0 _ _ (fun a b h ↦ by simp [h]) (fun a b h ↦ by simp [h]), sub_zero, Matrix.zero_apply]

end Papers.arxiv_2108_07219
