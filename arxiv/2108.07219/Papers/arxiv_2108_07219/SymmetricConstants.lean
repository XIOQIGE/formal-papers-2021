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

public import Papers.arxiv_2108_07219.Anticommutators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed Formulas for the Totally Symmetric Structure Constants $d_{ijk}$ (Eq. (21))

This module derives the closed analytic formulas of Eq. (21) (`\label{eq:dijk}`,
`main.tex:280-290`) from the explicit generator anticommutators in `Anticommutators`:

* `closedStructDSSS`, `closedStructDSAA`, `closedStructDQuad`, `closedStructDDDD`, and
  `closedStructD`: index-only closed formulas on `GellMannLabel N`.
* `structD_eq_closedStructD`: exhaustive theorem `structD α β γ = closedStructD α β γ` for all
  triples `α β γ : GellMannLabel N`.
* `structD_symm_asymm_diag_eq_zero` (`d_{SAD} = 0`, `main.tex:249`), all nonzero families of
  Eq. (21), and concrete `N = 2` (all `0`) and `N = 3` evaluations.
-/

public section

namespace Papers.arxiv_2108_07219

open Matrix Complex LieAlgebra.Unitary

/-! ### Closed Formulas for $d_{ijk}$ (Eq. (21) `\label{eq:dijk}`) -/

/-- Closed-form analytic formula on `(S, S, S)` triples (in 0-based indices). -/
noncomputable def closedStructDSSS (m₁ n₁ m₂ n₂ m₃ n₃ : ℕ) : ℝ :=
  (if n₁ = m₂ ∧ m₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) +
    (if n₁ = n₂ ∧ m₁ = m₃ ∧ m₂ = n₃ then (1 / 2 : ℝ) else 0) +
    (if n₁ = n₂ ∧ m₂ = m₃ ∧ m₁ = n₃ then (1 / 2 : ℝ) else 0) +
    (if m₁ = m₂ ∧ n₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) +
    (if m₁ = m₂ ∧ n₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0) +
    (if m₁ = n₂ ∧ m₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0)

/-- Definitional formula for `closedStructDSSS`. -/
theorem closedStructDSSS_def (m₁ n₁ m₂ n₂ m₃ n₃ : ℕ) :
    closedStructDSSS m₁ n₁ m₂ n₂ m₃ n₃ =
      (if n₁ = m₂ ∧ m₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) +
        (if n₁ = n₂ ∧ m₁ = m₃ ∧ m₂ = n₃ then (1 / 2 : ℝ) else 0) +
        (if n₁ = n₂ ∧ m₂ = m₃ ∧ m₁ = n₃ then (1 / 2 : ℝ) else 0) +
        (if m₁ = m₂ ∧ n₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) +
        (if m₁ = m₂ ∧ n₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0) +
        (if m₁ = n₂ ∧ m₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0) :=
  (rfl)

/-- Closed-form analytic formula on `(S, A, A)` triples (in 0-based indices). -/
noncomputable def closedStructDSAA (m₁ n₁ m₂ n₂ m₃ n₃ : ℕ) : ℝ :=
  (if n₁ = m₂ ∧ m₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) +
    (if n₁ = n₂ ∧ m₂ = m₃ ∧ m₁ = n₃ then (1 / 2 : ℝ) else 0) -
    (if n₁ = n₂ ∧ m₁ = m₃ ∧ m₂ = n₃ then (1 / 2 : ℝ) else 0) +
    (if m₁ = m₂ ∧ n₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) -
    (if m₁ = m₂ ∧ n₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0) +
    (if m₁ = n₂ ∧ m₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0)

/-- Definitional formula for `closedStructDSAA`. -/
theorem closedStructDSAA_def (m₁ n₁ m₂ n₂ m₃ n₃ : ℕ) :
    closedStructDSAA m₁ n₁ m₂ n₂ m₃ n₃ =
      (if n₁ = m₂ ∧ m₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) +
        (if n₁ = n₂ ∧ m₂ = m₃ ∧ m₁ = n₃ then (1 / 2 : ℝ) else 0) -
        (if n₁ = n₂ ∧ m₁ = m₃ ∧ m₂ = n₃ then (1 / 2 : ℝ) else 0) +
        (if m₁ = m₂ ∧ n₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) -
        (if m₁ = m₂ ∧ n₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0) +
        (if m₁ = n₂ ∧ m₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0) :=
  (rfl)

/-- Closed-form analytic formula shared by `(S, S, D)` and `(A, A, D)` triples (in 0-based
indices). -/
noncomputable def closedStructDQuad (m₁ n₁ m₂ n₂ k : ℕ) : ℝ :=
  if m₁ = m₂ ∧ n₁ = n₂ then
    if k = m₁ then -Real.sqrt ((m₁ : ℝ) / (2 * ((m₁ : ℝ) + 1)))
    else if m₁ < k ∧ k < n₁ then Real.sqrt (1 / (2 * ((k : ℝ) + 1) * k))
    else if k = n₁ then (1 - (n₁ : ℝ)) / Real.sqrt (2 * ((n₁ : ℝ) + 1) * n₁)
    else if n₁ < k then Real.sqrt (2 / (((k : ℝ) + 1) * k))
    else 0
  else 0

/-- Definitional formula for `closedStructDQuad`. -/
theorem closedStructDQuad_def (m₁ n₁ m₂ n₂ k : ℕ) :
    closedStructDQuad m₁ n₁ m₂ n₂ k =
      if m₁ = m₂ ∧ n₁ = n₂ then
        if k = m₁ then -Real.sqrt ((m₁ : ℝ) / (2 * ((m₁ : ℝ) + 1)))
        else if m₁ < k ∧ k < n₁ then Real.sqrt (1 / (2 * ((k : ℝ) + 1) * k))
        else if k = n₁ then (1 - (n₁ : ℝ)) / Real.sqrt (2 * ((n₁ : ℝ) + 1) * n₁)
        else if n₁ < k then Real.sqrt (2 / (((k : ℝ) + 1) * k))
        else 0
      else 0 :=
  (rfl)

/-- Closed-form analytic formula on `(D, D, D)` triples (in 0-based indices). -/
noncomputable def closedStructDDDD (n₁ n₂ n₃ : ℕ) : ℝ :=
  if n₁ = n₂ ∧ n₂ = n₃ then (1 - (n₁ : ℝ)) * Real.sqrt (2 / (((n₁ : ℝ) + 1) * n₁))
  else if n₁ = n₂ ∧ n₂ < n₃ then Real.sqrt (2 / (((n₃ : ℝ) + 1) * n₃))
  else if n₁ = n₃ ∧ n₃ < n₂ then Real.sqrt (2 / (((n₂ : ℝ) + 1) * n₂))
  else if n₂ = n₃ ∧ n₃ < n₁ then Real.sqrt (2 / (((n₁ : ℝ) + 1) * n₁))
  else 0

/-- Definitional formula for `closedStructDDDD`. -/
theorem closedStructDDDD_def (n₁ n₂ n₃ : ℕ) :
    closedStructDDDD n₁ n₂ n₃ =
      if n₁ = n₂ ∧ n₂ = n₃ then (1 - (n₁ : ℝ)) * Real.sqrt (2 / (((n₁ : ℝ) + 1) * n₁))
      else if n₁ = n₂ ∧ n₂ < n₃ then Real.sqrt (2 / (((n₃ : ℝ) + 1) * n₃))
      else if n₁ = n₃ ∧ n₃ < n₂ then Real.sqrt (2 / (((n₂ : ℝ) + 1) * n₂))
      else if n₂ = n₃ ∧ n₃ < n₁ then Real.sqrt (2 / (((n₁ : ℝ) + 1) * n₁))
      else 0 :=
  (rfl)

/-- Exhaustive index-only closed formula `closedStructD α β γ` matching Eq. (21) on every triple
of `GellMannLabel N`. -/
noncomputable def closedStructD {N : ℕ} (α β γ : GellMannLabel N) : ℝ :=
  match α, β, γ with
  | .symm m₁ n₁ _, .symm m₂ n₂ _, .symm m₃ n₃ _ =>
      closedStructDSSS m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
  | .symm m₁ n₁ _, .asymm m₂ n₂ _, .asymm m₃ n₃ _ =>
      closedStructDSAA m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
  | .asymm m₂ n₂ _, .symm m₁ n₁ _, .asymm m₃ n₃ _ =>
      closedStructDSAA m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
  | .asymm m₂ n₂ _, .asymm m₃ n₃ _, .symm m₁ n₁ _ =>
      closedStructDSAA m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
  | .symm m₁ n₁ _, .symm m₂ n₂ _, .diag k _ =>
      closedStructDQuad m₁.val n₁.val m₂.val n₂.val k.val
  | .symm m₁ n₁ _, .diag k _, .symm m₂ n₂ _ =>
      closedStructDQuad m₁.val n₁.val m₂.val n₂.val k.val
  | .diag k _, .symm m₁ n₁ _, .symm m₂ n₂ _ =>
      closedStructDQuad m₁.val n₁.val m₂.val n₂.val k.val
  | .asymm m₁ n₁ _, .asymm m₂ n₂ _, .diag k _ =>
      closedStructDQuad m₁.val n₁.val m₂.val n₂.val k.val
  | .asymm m₁ n₁ _, .diag k _, .asymm m₂ n₂ _ =>
      closedStructDQuad m₁.val n₁.val m₂.val n₂.val k.val
  | .diag k _, .asymm m₁ n₁ _, .asymm m₂ n₂ _ =>
      closedStructDQuad m₁.val n₁.val m₂.val n₂.val k.val
  | .diag n₁ _, .diag n₂ _, .diag n₃ _ =>
      closedStructDDDD n₁.val n₂.val n₃.val
  | _, _, _ => 0

private lemma two_trace_extGenS_symm_mul_re {N : ℕ} (a b c d : Fin N) (hcd : c < d) :
    (extGenS_symm 1 a b * gellMannGenerator (.symm c d hcd)).trace.re =
      if a = c ∧ b = d then (1 / 2 : ℝ) else 0 := by
  by_cases hab : a < b
  · rw [extGenS_symm_of_lt 1 hab, genS_one, trace_gellMannGenerator_mul]
    by_cases hcd' : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := hcd'; simp
    · have hne : GellMannLabel.symm a b hab ≠ .symm c d hcd := by
        intro hc; cases hc; exact hcd' ⟨rfl, rfl⟩
      simp [hne, hcd']
  · have hne : ¬(a = c ∧ b = d) := fun ⟨hc, hd⟩ ↦ hab (hc ▸ hd ▸ hcd)
    simp [extGenS_symm_of_not_lt 1 hab, hne]

private lemma two_trace_extGenS_asymm_mul_re {N : ℕ} (a b c d : Fin N) (hcd : c < d) :
    (extGenS_asymm 1 a b * gellMannGenerator (.asymm c d hcd)).trace.re =
      if a = c ∧ b = d then (1 / 2 : ℝ) else 0 := by
  by_cases hab : a < b
  · rw [extGenS_asymm_of_lt 1 hab, genS_one, trace_gellMannGenerator_mul]
    by_cases hcd' : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := hcd'; simp
    · have hne : GellMannLabel.asymm a b hab ≠ .asymm c d hcd := by
        intro hc; cases hc; exact hcd' ⟨rfl, rfl⟩
      simp [hne, hcd']
  · have hne : ¬(a = c ∧ b = d) := fun ⟨hc, hd⟩ ↦ hab (hc ▸ hd ▸ hcd)
    simp [extGenS_asymm_of_not_lt 1 hab, hne]

private lemma trace_extGenS_symm_mul_other {N : ℕ} (a b : Fin N) (γ : GellMannLabel N)
    (hγ : ∀ m n h, γ ≠ .symm m n h) :
    (extGenS_symm 1 a b * gellMannGenerator γ).trace = 0 := by
  by_cases hab : a < b
  · rw [extGenS_symm_of_lt 1 hab, genS_one, trace_gellMannGenerator_mul_of_ne]
    exact fun hc ↦ hγ a b hab hc.symm
  · simp [extGenS_symm_of_not_lt 1 hab]

private lemma trace_extGenS_asymm_mul_other {N : ℕ} (a b : Fin N) (γ : GellMannLabel N)
    (hγ : ∀ m n h, γ ≠ .asymm m n h) :
    (extGenS_asymm 1 a b * gellMannGenerator γ).trace = 0 := by
  by_cases hab : a < b
  · rw [extGenS_asymm_of_lt 1 hab, genS_one, trace_gellMannGenerator_mul_of_ne]
    exact fun hc ↦ hγ a b hab hc.symm
  · simp [extGenS_asymm_of_not_lt 1 hab]

private lemma two_trace_half_smul_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (γ : GellMannLabel N) :
    (2 * (((1 / 2 : ℂ) • M) * gellMannGenerator γ).trace).re =
      (M * gellMannGenerator γ).trace.re := by
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hc : (2 : ℂ) * ((1 / 2 : ℂ) * (M * gellMannGenerator γ).trace) =
      (M * gellMannGenerator γ).trace := by ring
  rw [hc]

private lemma trace_ite_mul {N : ℕ} (p : Prop) [Decidable p] (M : Matrix (Fin N) (Fin N) ℂ)
    (γ : GellMannLabel N) :
    ((if p then M else 0) * gellMannGenerator γ).trace =
      if p then (M * gellMannGenerator γ).trace else 0 := by
  split_ifs <;> simp

private lemma ite_ite_and_const' {p q : Prop} [Decidable p] [Decidable q] (c : ℝ) :
    (if p then (if q then c else 0) else 0) = if p ∧ q then c else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma ite_ite_add_const {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (c : ℝ) :
    (if p then (if q then c else 0) + (if r then c else 0) else 0) =
      (if p ∧ q then c else 0) + (if p ∧ r then c else 0) := by
  by_cases hp : p <;> simp [hp]

private lemma ite_ite_sub_const' {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (c : ℝ) :
    (if p then (if q then c else 0) - (if r then c else 0) else 0) =
      (if p ∧ q then c else 0) - (if p ∧ r then c else 0) := by
  by_cases hp : p <;> simp [hp]

private lemma two_trace_diagProjAdd_mul_diag {N : ℕ} {m n k : Fin N} (h : m < n) (hk : 0 < k.val) :
    ((2 : ℂ) * (((1 / 2 : ℂ) • (Matrix.single m m (1 : ℂ) + Matrix.single n n 1)) *
      gellMannGenerator (.diag k hk)).trace).re =
      closedStructDQuad m.val n.val m.val n.val k.val := by
  rw [diagProjAdd_eq_sum_gellMannGenerator_diag m n h]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum,
    trace_gellMannGenerator, smul_eq_mul, mul_zero, zero_add]
  have htr_diag : ∀ d : Fin N, ∀ hd : 0 < d.val,
      (gellMannGenerator (.diag d hd) * gellMannGenerator (.diag k hk)).trace =
        if d = k then (1 / 2 : ℂ) else 0 := fun d hd ↦ by
    rw [trace_gellMannGenerator_mul]; simp [GellMannLabel.diag.injEq]
  have htail_tr : (∑ x : Fin N,
      ((if hnx : n < x then
        (Real.sqrt (2 / (((x.val : ℝ) + 1) * x.val)) : ℂ) •
          gellMannGenerator (.diag x (by have : n.val < x.val := hnx; omega)) else 0) *
        gellMannGenerator (.diag k hk)).trace) =
      if n < k then
        ((Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) * (1 / 2) : ℝ) : ℂ) else 0 := by
    have hterm : ∀ x : Fin N,
        ((if hnx : n < x then
          (Real.sqrt (2 / (((x.val : ℝ) + 1) * x.val)) : ℂ) •
            gellMannGenerator (.diag x (by have : n.val < x.val := hnx; omega)) else 0) *
          gellMannGenerator (.diag k hk)).trace =
        if x = k then
          if n < k then
            ((Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) * (1 / 2) : ℝ) : ℂ) else 0
        else 0 := by
      intro x
      by_cases hnx : n < x
      · rw [dite_eq_left hnx, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_diag]
        by_cases hxk : x = k
        · subst hxk; simp [hnx, Complex.ofReal_mul]
        · simp [hxk]
      · rw [dite_eq_right hnx, Matrix.zero_mul, Matrix.trace_zero]
        by_cases hxk : x = k
        · subst hxk; simp [hnx]
        · simp [hxk]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hself_tr :
      (((1 - (n.val : ℝ)) / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val) : ℝ) : ℂ) *
          (gellMannGenerator (.diag n (by have : m.val < n.val := h; omega)) *
            gellMannGenerator (.diag k hk)).trace =
        if k = n then
          ((((1 - (n.val : ℝ)) / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val)) *
            (1 / 2) : ℝ) : ℂ)
        else 0 := by
    rw [htr_diag]
    by_cases hkn : k = n
    · subst hkn; simp [Complex.ofReal_mul]
    · simp [hkn, Ne.symm hkn]
  have hmid_tr : (∑ x : Fin N,
      ((if mk : m < x ∧ x < n then
        ((1 / Real.sqrt (2 * ((x.val : ℝ) + 1) * x.val) : ℝ) : ℂ) •
          gellMannGenerator (.diag x (by have : m.val < x.val := mk.1; omega)) else 0) *
        gellMannGenerator (.diag k hk)).trace) =
      if m < k ∧ k < n then
        (((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val)) * (1 / 2) : ℝ) : ℂ) else 0 := by
    have hterm : ∀ x : Fin N,
        ((if mk : m < x ∧ x < n then
          ((1 / Real.sqrt (2 * ((x.val : ℝ) + 1) * x.val) : ℝ) : ℂ) •
            gellMannGenerator (.diag x (by have : m.val < x.val := mk.1; omega)) else 0) *
          gellMannGenerator (.diag k hk)).trace =
        if x = k then
          if m < k ∧ k < n then
            (((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val)) * (1 / 2) : ℝ) : ℂ) else 0
        else 0 := by
      intro x
      by_cases hmk : m < x ∧ x < n
      · rw [dite_eq_left hmk, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_diag]
        by_cases hxk : x = k
        · subst hxk; simp [hmk, Complex.ofReal_mul]
        · simp [hxk]
      · rw [dite_eq_right hmk, Matrix.zero_mul, Matrix.trace_zero]
        by_cases hxk : x = k
        · subst hxk; simp [hmk]
        · simp [hxk]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hleft_tr : ((if hm : 0 < m.val then
      (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) : ℂ) •
        gellMannGenerator (.diag m hm) else 0) *
      gellMannGenerator (.diag k hk)).trace =
      if k = m then
        ((Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) * (1 / 2) : ℝ) : ℂ) else 0 := by
    by_cases hm0 : 0 < m.val
    · rw [dite_eq_left hm0, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_diag]
      by_cases hkm : k = m
      · subst hkm; simp [Complex.ofReal_mul]
      · simp [Ne.symm hkm, hkm]
    · rw [dite_eq_right hm0, Matrix.zero_mul, Matrix.trace_zero]
      have hkm : k ≠ m := fun hc ↦ hm0 (hc ▸ hk)
      simp [hkm]
  have h2mul : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z ↦ by simp
  rw [htail_tr, hself_tr, hmid_tr, hleft_tr, h2mul]
  simp only [Complex.sub_re, Complex.add_re, apply_ite Complex.re, Complex.ofReal_re,
    Complex.zero_re, closedStructDQuad_def, and_self, ↓reduceIte]
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · have hn1 : k ≠ n := (lt_trans hkm h).ne
    have hn2 : ¬n < k := not_lt_of_gt (lt_trans hkm h)
    have hmid : ¬(m < k ∧ k < n) := fun ⟨a, _⟩ ↦ lt_asymm hkm a
    have hkmv : k.val ≠ m.val := Fin.val_ne_of_ne hkm.ne
    have hknv : k.val ≠ n.val := Fin.val_ne_of_ne hn1
    have hmidv : ¬(m.val < k.val ∧ k.val < n.val) := hmid
    have hnv : ¬n.val < k.val := hn2
    rw [ite_eq_right hn2, ite_eq_right hn1, ite_eq_right hmid, ite_eq_right hkm.ne,
      ite_eq_right hkmv, ite_eq_right hmidv, ite_eq_right hknv, ite_eq_right hnv]
    ring
  · have hkn : k ≠ n := h.ne
    have hnk : ¬n < k := not_lt_of_gt h
    have hmid : ¬(k < k ∧ k < n) := fun ⟨a, _⟩ ↦ lt_irrefl k a
    rw [ite_eq_right hnk, ite_eq_right hkn, ite_eq_right hmid, ite_eq_left rfl, ite_eq_left rfl]
    ring
  · rcases lt_trichotomy k n with hkn | rfl | hnk
    · have hkmv : k.val ≠ m.val := Fin.val_ne_of_ne hmk.ne'
      have hknv : k.val ≠ n.val := Fin.val_ne_of_ne hkn.ne
      have hmid : m < k ∧ k < n := ⟨hmk, hkn⟩
      have hmidv : m.val < k.val ∧ k.val < n.val := hmid
      have hnk' : ¬n < k := not_lt_of_gt hkn
      rw [ite_eq_right hnk', ite_eq_right hkn.ne, ite_eq_left hmid, ite_eq_right hmk.ne',
        ite_eq_right hkmv, ite_eq_left hmidv, Real.sqrt_div zero_le_one, Real.sqrt_one]
      ring
    · have hmk' : k ≠ m := h.ne'
      have hkmv : k.val ≠ m.val := Fin.val_ne_of_ne h.ne'
      have hmid : ¬(m < k ∧ k < k) := fun ⟨_, a⟩ ↦ lt_irrefl k a
      have hmidv : ¬(m.val < k.val ∧ k.val < k.val) := hmid
      rw [ite_eq_right (lt_irrefl k), ite_eq_left rfl, ite_eq_right hmid, ite_eq_right hmk',
        ite_eq_right hkmv, ite_eq_right hmidv, ite_eq_left rfl]
      ring
    · have hmkn : k ≠ m := (lt_trans h hnk).ne'
      have hkmv : k.val ≠ m.val := Fin.val_ne_of_ne hmkn
      have hknv : k.val ≠ n.val := Fin.val_ne_of_ne hnk.ne'
      have hmid : ¬(m < k ∧ k < n) := fun ⟨_, a⟩ ↦ lt_asymm hnk a
      have hmidv : ¬(m.val < k.val ∧ k.val < n.val) := hmid
      have hnkv : n.val < k.val := hnk
      rw [ite_eq_left hnk, ite_eq_right hnk.ne', ite_eq_right hmid, ite_eq_right hmkn,
        ite_eq_right hkmv, ite_eq_right hmidv, ite_eq_right hknv, ite_eq_left hnkv]
      ring

private lemma two_trace_diagProjAdd_mul_offdiag {N : ℕ} {m n : Fin N} (h : m < n)
    (γ : GellMannLabel N) (hγ : ∀ k hk, γ ≠ .diag k hk) :
    (((1 / 2 : ℂ) • (Matrix.single m m (1 : ℂ) + Matrix.single n n 1)) *
      gellMannGenerator γ).trace = 0 := by
  rw [diagProjAdd_eq_sum_gellMannGenerator_diag m n h]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum,
    trace_gellMannGenerator, smul_eq_mul, mul_zero, zero_add]
  have htr : ∀ d : Fin N, ∀ hd : 0 < d.val,
      (gellMannGenerator (.diag d hd) * gellMannGenerator γ).trace = 0 := fun d hd ↦
    trace_gellMannGenerator_mul_of_ne (fun hc ↦ hγ d hd hc.symm)
  have h1 : (∑ x : Fin N,
      ((if hnx : n < x then
        (Real.sqrt (2 / (((x.val : ℝ) + 1) * x.val)) : ℂ) •
          gellMannGenerator (.diag x (by have : n.val < x.val := hnx; omega)) else 0) *
        gellMannGenerator γ).trace) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hnx : n < x
    · rw [dite_eq_left hnx, Matrix.smul_mul, Matrix.trace_smul, htr, smul_zero]
    · rw [dite_eq_right hnx, Matrix.zero_mul, Matrix.trace_zero]
  have h2 : (∑ x : Fin N,
      ((if mk : m < x ∧ x < n then
        ((1 / Real.sqrt (2 * ((x.val : ℝ) + 1) * x.val) : ℝ) : ℂ) •
          gellMannGenerator (.diag x (by have : m.val < x.val := mk.1; omega)) else 0) *
        gellMannGenerator γ).trace) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hmk : m < x ∧ x < n
    · rw [dite_eq_left hmk, Matrix.smul_mul, Matrix.trace_smul, htr, smul_zero]
    · rw [dite_eq_right hmk, Matrix.zero_mul, Matrix.trace_zero]
  have h3 : ((if hm : 0 < m.val then
      (Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) : ℂ) •
        gellMannGenerator (.diag m hm) else 0) * gellMannGenerator γ).trace = 0 := by
    by_cases hm0 : 0 < m.val
    · rw [dite_eq_left hm0, Matrix.smul_mul, Matrix.trace_smul, htr, smul_zero]
    · rw [dite_eq_right hm0, Matrix.zero_mul, Matrix.trace_zero]
  rw [h1, h2, h3, htr, mul_zero, add_zero, add_zero, sub_zero]

private lemma structD_symm_symm_aux {N : ℕ} {m₁ n₁ m₂ n₂ : Fin N}
    (h₁ : m₁ < n₁) (h₂ : m₂ < n₂) (γ : GellMannLabel N) :
    structD (.symm m₁ n₁ h₁) (.symm m₂ n₂ h₂) γ =
      match γ with
      | .symm m₃ n₃ _ => closedStructDSSS m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
      | .diag k _ => closedStructDQuad m₁.val n₁.val m₂.val n₂.val k.val
      | .asymm _ _ _ => 0 := by
  have hanti := anticomm_genS_symm_symm 1 h₁ h₂
  simp only [genS_one, Complex.ofReal_one, one_pow] at hanti
  rw [structD_def, hanti, Matrix.add_mul, Matrix.trace_add, mul_add, Complex.add_re]
  have hdiag_zero : ((2 : ℂ) * ((if m₁ = m₂ ∧ n₁ = n₂ then
      (1 / 2 : ℂ) • (Matrix.single m₁ m₁ (1 : ℂ) + Matrix.single n₁ n₁ 1) else 0) *
      gellMannGenerator γ).trace).re =
      match γ with
      | .diag k _ => closedStructDQuad m₁.val n₁.val m₂.val n₂.val k.val
      | _ => 0 := by
    by_cases heq : m₁ = m₂ ∧ n₁ = n₂
    · rw [ite_eq_left heq]
      rcases heq with ⟨rfl, rfl⟩
      cases γ with
      | diag k hk => exact two_trace_diagProjAdd_mul_diag h₁ hk
      | symm m₃ n₃ h₃ =>
        rw [two_trace_diagProjAdd_mul_offdiag h₁ _ (fun _ _ hc ↦ by cases hc), mul_zero,
          Complex.zero_re]
      | asymm m₃ n₃ h₃ =>
        rw [two_trace_diagProjAdd_mul_offdiag h₁ _ (fun _ _ hc ↦ by cases hc), mul_zero,
          Complex.zero_re]
    · rw [ite_eq_right heq, Matrix.zero_mul, Matrix.trace_zero, mul_zero, Complex.zero_re]
      have hne : ¬(m₁.val = m₂.val ∧ n₁.val = n₂.val) := fun ⟨a, b⟩ ↦ heq ⟨Fin.ext a, Fin.ext b⟩
      cases γ with
      | diag k hk => simp [closedStructDQuad_def, hne]
      | symm _ _ _ => rfl
      | asymm _ _ _ => rfl
  rw [two_trace_half_smul_eq, hdiag_zero]
  cases γ with
  | asymm m₃ n₃ h₃ =>
    have hnot : ∀ a b h, GellMannLabel.asymm m₃ n₃ h₃ ≠ .symm a b h := fun _ _ _ hc ↦ by cases hc
    simp only [Matrix.add_mul, Matrix.trace_add, trace_ite_mul]
    simp [trace_extGenS_symm_mul_other _ _ _ hnot]
  | diag k hk =>
    have hnot : ∀ a b h, GellMannLabel.diag k hk ≠ .symm a b h := fun _ _ _ hc ↦ by cases hc
    simp only [Matrix.add_mul, Matrix.trace_add, trace_ite_mul]
    simp [trace_extGenS_symm_mul_other _ _ _ hnot]
  | symm m₃ n₃ h₃ =>
    simp only [Matrix.add_mul, Matrix.trace_add, trace_ite_mul]
    simp only [Complex.add_re, apply_ite Complex.re, Complex.zero_re,
      two_trace_extGenS_symm_mul_re _ _ m₃ n₃ h₃, ite_ite_and_const', ite_ite_add_const,
      Fin.ext_iff, closedStructDSSS_def]
    ring

private lemma structD_symm_asymm_aux {N : ℕ} {m₁ n₁ m₂ n₂ : Fin N}
    (h₁ : m₁ < n₁) (h₂ : m₂ < n₂) (γ : GellMannLabel N) :
    structD (.symm m₁ n₁ h₁) (.asymm m₂ n₂ h₂) γ =
      match γ with
      | .asymm m₃ n₃ _ => closedStructDSAA m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
      | _ => 0 := by
  have hanti := anticomm_genS_symm_asymm 1 h₁ h₂
  simp only [genS_one, Complex.ofReal_one] at hanti
  rw [structD_def, hanti, two_trace_half_smul_eq]
  cases γ with
  | symm m₃ n₃ h₃ =>
    have hnot : ∀ a b h, GellMannLabel.symm m₃ n₃ h₃ ≠ .asymm a b h := fun _ _ _ hc ↦ by cases hc
    simp only [Matrix.add_mul, Matrix.trace_add, trace_ite_mul]
    simp [Matrix.sub_mul, Matrix.trace_sub, trace_extGenS_asymm_mul_other _ _ _ hnot]
  | diag k hk =>
    have hnot : ∀ a b h, GellMannLabel.diag k hk ≠ .asymm a b h := fun _ _ _ hc ↦ by cases hc
    simp only [Matrix.add_mul, Matrix.trace_add, trace_ite_mul]
    simp [Matrix.sub_mul, Matrix.trace_sub, trace_extGenS_asymm_mul_other _ _ _ hnot]
  | asymm m₃ n₃ h₃ =>
    simp only [Matrix.add_mul, Matrix.trace_add, trace_ite_mul]
    simp only [Complex.add_re, Complex.sub_re, apply_ite Complex.re, Complex.zero_re,
      Matrix.sub_mul, Matrix.trace_sub, two_trace_extGenS_asymm_mul_re _ _ m₃ n₃ h₃,
      ite_ite_and_const', ite_ite_sub_const', Fin.ext_iff, closedStructDSAA_def]
    ring

private lemma structD_asymm_asymm_non_symm {N : ℕ} {m₁ n₁ m₂ n₂ : Fin N}
    (h₁ : m₁ < n₁) (h₂ : m₂ < n₂) (γ : GellMannLabel N) (hγ : ∀ a b h, γ ≠ .symm a b h) :
    structD (.asymm m₁ n₁ h₁) (.asymm m₂ n₂ h₂) γ =
      match γ with
      | .diag k _ => closedStructDQuad m₁.val n₁.val m₂.val n₂.val k.val
      | _ => 0 := by
  have hanti := anticomm_genS_asymm_asymm 1 h₁ h₂
  simp only [genS_one, Complex.ofReal_one, one_pow] at hanti
  rw [structD_def, hanti, Matrix.add_mul, Matrix.trace_add, mul_add, Complex.add_re,
    two_trace_half_smul_eq]
  have hoff_zero :
      Matrix.trace (((if n₁ = n₂ then extGenS_symm 1 m₁ m₂ + extGenS_symm 1 m₂ m₁ else 0) -
        (if n₁ = m₂ then extGenS_symm 1 m₁ n₂ else 0) +
        (if m₁ = m₂ then extGenS_symm 1 n₁ n₂ + extGenS_symm 1 n₂ n₁ else 0) -
        (if m₁ = n₂ then extGenS_symm 1 m₂ n₁ else 0)) * gellMannGenerator γ) = 0 := by
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add, trace_ite_mul]
    simp [trace_extGenS_symm_mul_other _ _ _ hγ]
  rw [hoff_zero, Complex.zero_re, zero_add]
  by_cases heq : m₁ = m₂ ∧ n₁ = n₂
  · rw [ite_eq_left heq]
    rcases heq with ⟨rfl, rfl⟩
    cases γ with
    | symm a b h => exact absurd rfl (hγ a b h)
    | asymm a b h =>
      rw [two_trace_diagProjAdd_mul_offdiag h₁ _ (fun _ _ hc ↦ by cases hc), mul_zero,
        Complex.zero_re]
    | diag k hk => exact two_trace_diagProjAdd_mul_diag h₁ hk
  · rw [ite_eq_right heq, Matrix.zero_mul, Matrix.trace_zero, mul_zero, Complex.zero_re]
    have hne : ¬(m₁.val = m₂.val ∧ n₁.val = n₂.val) := fun ⟨a, b⟩ ↦ heq ⟨Fin.ext a, Fin.ext b⟩
    cases γ with
    | symm a b h => exact absurd rfl (hγ a b h)
    | asymm _ _ _ => rfl
    | diag k hk => simp [closedStructDQuad_def, hne]

private lemma structD_scale_diag_re {N : ℕ} (r : ℝ) {a : Fin N} (ha : 0 < a.val)
    (γ : GellMannLabel N) :
    (2 * (((r : ℂ) • gellMannGenerator (.diag a ha)) * gellMannGenerator γ).trace).re =
      match γ with
      | .diag c _ => if a = c then r else 0
      | _ => 0 := by
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  cases γ with
  | symm _ _ _ =>
    rw [trace_gellMannGenerator_mul_of_ne (by simp), mul_zero, mul_zero, Complex.zero_re]
  | asymm _ _ _ =>
    rw [trace_gellMannGenerator_mul_of_ne (by simp), mul_zero, mul_zero, Complex.zero_re]
  | diag c hc =>
    dsimp only
    rw [trace_gellMannGenerator_mul]
    by_cases hac : a = c
    · subst hac
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have h2r : (2 : ℂ) * ((r : ℂ) * (1 / 2 : ℂ)) = (r : ℂ) := by ring
      rw [h2r, Complex.ofReal_re]
    · have hne : GellMannLabel.diag a ha ≠ .diag c hc := fun h ↦ hac (by cases h; rfl)
      rw [ite_eq_right hne, ite_eq_right hac, mul_zero, mul_zero, Complex.zero_re]

private lemma structD_diag_diag_aux {N : ℕ} {n₁ n₂ : Fin N}
    (hn₁ : 0 < n₁.val) (hn₂ : 0 < n₂.val) (γ : GellMannLabel N) :
    structD (.diag n₁ hn₁) (.diag n₂ hn₂) γ =
      match γ with
      | .diag n₃ _ => closedStructDDDD n₁.val n₂.val n₃.val
      | _ => 0 := by
  have hanti := anticomm_genS_diag_diag_expanded 1 hn₁ hn₂
  simp only [genS_one, Complex.ofReal_one, one_mul, one_smul, one_pow] at hanti
  rw [structD_def, hanti]
  rcases lt_trichotomy n₂ n₁ with hlt | heq | hgt
  · rw [ite_eq_left hlt, structD_scale_diag_re]
    cases γ with
    | symm _ _ _ => rfl
    | asymm _ _ _ => rfl
    | diag n₃ hn₃ =>
      have hltv : n₂.val < n₁.val := hlt
      have h12v : n₁.val ≠ n₂.val := Nat.ne_of_gt hltv
      by_cases h23 : n₂ = n₃
      · subst h23
        simp [closedStructDDDD_def, h12v, hltv]
      · have h23v : n₂.val ≠ n₃.val := Fin.val_ne_of_ne h23
        have h13v : ¬(n₁.val = n₃.val ∧ n₃.val < n₂.val) := fun ⟨a, b⟩ ↦ by omega
        simp only [ite_eq_right h23, closedStructDDDD_def, h12v, false_and, ↓reduceIte,
          h23v, h13v]
  · subst heq
    rw [ite_eq_right (lt_irrefl n₂), ite_eq_right (lt_irrefl n₂),
      Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_smul, trace_gellMannGenerator, smul_zero, zero_add,
      Matrix.sum_mul, Matrix.trace_sum, mul_add, Complex.add_re]
    have htail : (2 * ∑ k : Fin N,
        ((if hnk : n₂ < k then
          (Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) : ℂ) •
            gellMannGenerator (.diag k (by have : n₂.val < k.val := hnk; omega)) else 0) *
          gellMannGenerator γ).trace).re =
        match γ with
        | .diag n₃ _ =>
            if n₂ < n₃ then Real.sqrt (2 / (((n₃.val : ℝ) + 1) * n₃.val)) else 0
        | _ => 0 := by
      have hterm : ∀ k : Fin N,
          2 * ((if hnk : n₂ < k then
            (Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) : ℂ) •
              gellMannGenerator (.diag k (by have : n₂.val < k.val := hnk; omega)) else 0) *
            gellMannGenerator γ).trace =
            if hnk : n₂ < k then
              2 * (((Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) : ℂ) •
                gellMannGenerator (.diag k (by have : n₂.val < k.val := hnk; omega))) *
                gellMannGenerator γ).trace else 0 := by
        intro k; split_ifs <;> simp
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [Complex.re_sum]
      have hre : ∀ k : Fin N,
          (if hnk : n₂ < k then
            2 * (((Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) : ℂ) •
              gellMannGenerator (.diag k (by have : n₂.val < k.val := hnk; omega))) *
              gellMannGenerator γ).trace else 0).re =
            match γ with
            | .diag n₃ _ =>
                if k = n₃ then
                  if n₂ < n₃ then Real.sqrt (2 / (((n₃.val : ℝ) + 1) * n₃.val)) else 0
                else 0
            | _ => 0 := by
        intro k
        by_cases hnk : n₂ < k
        · rw [dite_eq_left hnk, structD_scale_diag_re]
          cases γ with
          | symm _ _ _ => rfl
          | asymm _ _ _ => rfl
          | diag n₃ hn₃ =>
            by_cases hkn : k = n₃
            · subst hkn; simp [hnk]
            · simp [hkn]
        · rw [dite_eq_right hnk, Complex.zero_re]
          cases γ with
          | symm _ _ _ => rfl
          | asymm _ _ _ => rfl
          | diag n₃ hn₃ =>
            by_cases hkn : k = n₃
            · subst hkn; simp [hnk]
            · simp [hkn]
      simp_rw [hre]
      cases γ with
      | symm _ _ _ => simp
      | asymm _ _ _ => simp
      | diag n₃ hn₃ => simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [htail, structD_scale_diag_re]
    cases γ with
    | symm _ _ _ => norm_num
    | asymm _ _ _ => norm_num
    | diag n₃ hn₃ =>
      rcases lt_trichotomy n₂ n₃ with h13 | rfl | h31
      · have hne : n₂ ≠ n₃ := h13.ne
        have hnev : n₂.val ≠ n₃.val := Fin.val_ne_of_ne hne
        have h13v : n₂.val < n₃.val := h13
        simp [closedStructDDDD_def, hne, hnev, h13, h13v]
      · simp [closedStructDDDD_def]
      · have hne : n₂ ≠ n₃ := h31.ne'
        have hnev : n₂.val ≠ n₃.val := Fin.val_ne_of_ne hne
        have hn13 : ¬n₂ < n₃ := not_lt_of_gt h31
        have hn13v : ¬n₂.val < n₃.val := hn13
        simp [closedStructDDDD_def, hne, hnev, hn13, hn13v]
  · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt, structD_scale_diag_re]
    cases γ with
    | symm _ _ _ => rfl
    | asymm _ _ _ => rfl
    | diag n₃ hn₃ =>
      have hgtv : n₁.val < n₂.val := hgt
      have h12v : n₁.val ≠ n₂.val := Nat.ne_of_lt hgtv
      by_cases h13 : n₁ = n₃
      · subst h13
        simp [closedStructDDDD_def, h12v, hgtv]
      · have h13v : n₁.val ≠ n₃.val := Fin.val_ne_of_ne h13
        have h23v : ¬(n₂.val = n₃.val ∧ n₃.val < n₁.val) := fun ⟨a, b⟩ ↦ by omega
        simp only [ite_eq_right h13, closedStructDDDD_def, h12v, false_and, ↓reduceIte,
          h13v, h23v]

/-- **Exhaustive closed formula (Eq. (21))**: for every triple
`α β γ : GellMannLabel N`, `structD α β γ` equals the index-only formula `closedStructD α β γ`. -/
theorem structD_eq_closedStructD {N : ℕ} (α β γ : GellMannLabel N) :
    structD α β γ = closedStructD α β γ := by
  cases α with
  | symm m₁ n₁ h₁ =>
    cases β with
    | symm m₂ n₂ h₂ =>
      exact (structD_symm_symm_aux h₁ h₂ γ).trans (by cases γ <;> rfl)
    | asymm m₂ n₂ h₂ =>
      exact (structD_symm_asymm_aux h₁ h₂ γ).trans (by cases γ <;> rfl)
    | diag k hk =>
      cases γ with
      | symm m₂ n₂ h₂ =>
        rw [structD_swap_right]
        simpa [closedStructD] using structD_symm_symm_aux h₁ h₂ (.diag k hk)
      | asymm m₂ n₂ h₂ =>
        rw [structD_swap_right]
        simpa [closedStructD] using structD_symm_asymm_aux h₁ h₂ (.diag k hk)
      | diag k' hk' =>
        rw [structD_cyclic]
        simpa [closedStructD] using structD_diag_diag_aux hk hk' (.symm m₁ n₁ h₁)
  | asymm m₁ n₁ h₁ =>
    cases β with
    | symm m₂ n₂ h₂ =>
      rw [structD_swap_left]
      exact (structD_symm_asymm_aux h₂ h₁ γ).trans (by cases γ <;> rfl)
    | asymm m₂ n₂ h₂ =>
      cases γ with
      | symm m₃ n₃ h₃ =>
        rw [← structD_cyclic]
        simpa [closedStructD] using structD_symm_asymm_aux h₃ h₁ (.asymm m₂ n₂ h₂)
      | asymm m₃ n₃ h₃ =>
        simpa [closedStructD] using structD_asymm_asymm_non_symm h₁ h₂ _ (by simp)
      | diag k hk =>
        simpa [closedStructD] using structD_asymm_asymm_non_symm h₁ h₂ _ (by simp)
    | diag k hk =>
      cases γ with
      | symm m₂ n₂ h₂ =>
        rw [← structD_cyclic]
        simpa [closedStructD] using structD_symm_asymm_aux h₂ h₁ (.diag k hk)
      | asymm m₂ n₂ h₂ =>
        rw [structD_swap_right]
        simpa [closedStructD] using structD_asymm_asymm_non_symm h₁ h₂ (.diag k hk) (by simp)
      | diag k' hk' =>
        rw [structD_cyclic]
        simpa [closedStructD] using structD_diag_diag_aux hk hk' (.asymm m₁ n₁ h₁)
  | diag k hk =>
    cases β with
    | symm m₁ n₁ h₁ =>
      cases γ with
      | symm m₂ n₂ h₂ =>
        rw [structD_cyclic]
        simpa [closedStructD] using structD_symm_symm_aux h₁ h₂ (.diag k hk)
      | asymm m₂ n₂ h₂ =>
        rw [structD_cyclic]
        simpa [closedStructD] using structD_symm_asymm_aux h₁ h₂ (.diag k hk)
      | diag k' hk' =>
        rw [← structD_cyclic]
        simpa [closedStructD] using structD_diag_diag_aux hk' hk (.symm m₁ n₁ h₁)
    | asymm m₁ n₁ h₁ =>
      cases γ with
      | symm m₂ n₂ h₂ =>
        rw [structD_swap_outer]
        simpa [closedStructD] using structD_symm_asymm_aux h₂ h₁ (.diag k hk)
      | asymm m₂ n₂ h₂ =>
        rw [structD_cyclic]
        simpa [closedStructD] using structD_asymm_asymm_non_symm h₁ h₂ (.diag k hk) (by simp)
      | diag k' hk' =>
        rw [← structD_cyclic]
        simpa [closedStructD] using structD_diag_diag_aux hk' hk (.asymm m₁ n₁ h₁)
    | diag k' hk' =>
      exact (structD_diag_diag_aux hk hk' γ).trans (by cases γ <;> rfl)

/-! ### Explicit Corollaries for Eq. (21) and Concrete Checks (`main.tex:249, 280-290`) -/

/-- All `(S, A, D)` symmetric structure constants vanish (`main.tex:249`). -/
theorem structD_symm_asymm_diag_eq_zero {N : ℕ} {m₁ n₁ m₂ n₂ k : Fin N}
    (h₁ : m₁ < n₁) (h₂ : m₂ < n₂) (hk : 0 < k.val) :
    structD (.symm m₁ n₁ h₁) (.asymm m₂ n₂ h₂) (.diag k hk) = 0 := by
  rw [structD_eq_closedStructD]
  rfl

/-- `d_{S_{nm}, S_{kn}, S_{km}} = 1 / 2` for `m < n < k`. -/
theorem structD_symm_symm_symm {N : ℕ} {m n k : Fin N} (hmn : m < n) (hnk : n < k) :
    structD (.symm m n hmn) (.symm n k hnk) (.symm m k (lt_trans hmn hnk)) = 1 / 2 := by
  rw [structD_eq_closedStructD]
  have h1 : m.val < n.val := hmn
  have h2 : n.val < k.val := hnk
  simp [closedStructD, closedStructDSSS_def, show n.val ≠ k.val by omega,
    show m.val ≠ n.val by omega, show m.val ≠ k.val by omega]

/-- `d_{S_{nm}, A_{kn}, A_{km}} = 1 / 2` for `m < n < k`. -/
theorem structD_symm_asymm_asymm_one {N : ℕ} {m n k : Fin N} (hmn : m < n) (hnk : n < k) :
    structD (.symm m n hmn) (.asymm n k hnk) (.asymm m k (lt_trans hmn hnk)) = 1 / 2 := by
  rw [structD_eq_closedStructD]
  have h1 : m.val < n.val := hmn
  have h2 : n.val < k.val := hnk
  simp [closedStructD, closedStructDSAA_def, show n.val ≠ k.val by omega,
    show m.val ≠ n.val by omega, show m.val ≠ k.val by omega]

/-- `d_{S_{nm}, A_{mk}, A_{nk}} = 1 / 2` for `k < m < n`. -/
theorem structD_symm_asymm_asymm_two {N : ℕ} {k m n : Fin N} (hkm : k < m) (hmn : m < n) :
    structD (.symm m n hmn) (.asymm k m hkm) (.asymm k n (lt_trans hkm hmn)) = 1 / 2 := by
  rw [structD_eq_closedStructD]
  have h1 : k.val < m.val := hkm
  have h2 : m.val < n.val := hmn
  simp [closedStructD, closedStructDSAA_def, show m.val ≠ k.val by omega,
    show n.val ≠ k.val by omega, show m.val ≠ n.val by omega]

/-- `d_{S_{nm}, A_{nk}, A_{km}} = -1 / 2` for `m < k < n`. -/
theorem structD_symm_asymm_asymm_three {N : ℕ} {m k n : Fin N} (hmk : m < k) (hkn : k < n) :
    structD (.symm m n (lt_trans hmk hkn)) (.asymm k n hkn) (.asymm m k hmk) = -(1 / 2) := by
  rw [structD_eq_closedStructD]
  have h1 : m.val < k.val := hmk
  have h2 : k.val < n.val := hkn
  simp [closedStructD, closedStructDSAA_def, show n.val ≠ k.val by omega,
    show m.val ≠ k.val by omega, show m.val ≠ n.val by omega]

/-- `d_{S_{nm}, S_{nm}, D_m} = -√(m.val / (2*(m.val + 1)))` (`m ≥ 1` in 0-based). -/
theorem structD_symm_symm_diag_left {N : ℕ} {m n : Fin N} (hmn : m < n) (hm : 0 < m.val) :
    structD (.symm m n hmn) (.symm m n hmn) (.diag m hm) =
      -Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) := by
  rw [structD_eq_closedStructD]
  simp [closedStructD, closedStructDQuad_def]

/-- `d_{A_{nm}, A_{nm}, D_m} = -√(m.val / (2*(m.val + 1)))` (`m ≥ 1` in 0-based). -/
theorem structD_asymm_asymm_diag_left {N : ℕ} {m n : Fin N} (hmn : m < n) (hm : 0 < m.val) :
    structD (.asymm m n hmn) (.asymm m n hmn) (.diag m hm) =
      -Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) := by
  rw [structD_eq_closedStructD]
  simp [closedStructD, closedStructDQuad_def]

/-- `d_{S_{nm}, S_{nm}, D_k} = √(1 / (2*(k.val + 1)*k.val))` for `m < k < n`. -/
theorem structD_symm_symm_diag_mid {N : ℕ} {m k n : Fin N} (hmk : m < k) (hkn : k < n) :
    structD (.symm m n (lt_trans hmk hkn)) (.symm m n (lt_trans hmk hkn))
        (.diag k (by have : m.val < k.val := hmk; omega)) =
      Real.sqrt (1 / (2 * ((k.val : ℝ) + 1) * k.val)) := by
  rw [structD_eq_closedStructD]
  have h1 : m.val < k.val := hmk
  have h2 : k.val < n.val := hkn
  simp [closedStructD, closedStructDQuad_def, show k.val ≠ m.val by omega, h1, h2]

/-- `d_{A_{nm}, A_{nm}, D_k} = √(1 / (2*(k.val + 1)*k.val))` for `m < k < n`. -/
theorem structD_asymm_asymm_diag_mid {N : ℕ} {m k n : Fin N} (hmk : m < k) (hkn : k < n) :
    structD (.asymm m n (lt_trans hmk hkn)) (.asymm m n (lt_trans hmk hkn))
        (.diag k (by have : m.val < k.val := hmk; omega)) =
      Real.sqrt (1 / (2 * ((k.val : ℝ) + 1) * k.val)) := by
  rw [structD_eq_closedStructD]
  have h1 : m.val < k.val := hmk
  have h2 : k.val < n.val := hkn
  simp [closedStructD, closedStructDQuad_def, show k.val ≠ m.val by omega, h1, h2]

/-- `d_{S_{nm}, S_{nm}, D_n} = (1 - n.val) / √(2*(n.val + 1)*n.val)`. -/
theorem structD_symm_symm_diag_self {N : ℕ} {m n : Fin N} (hmn : m < n) :
    structD (.symm m n hmn) (.symm m n hmn)
        (.diag n (by have : m.val < n.val := hmn; omega)) =
      (1 - (n.val : ℝ)) / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val) := by
  rw [structD_eq_closedStructD]
  have h1 : m.val < n.val := hmn
  simp [closedStructD, closedStructDQuad_def, show n.val ≠ m.val by omega]

/-- `d_{A_{nm}, A_{nm}, D_n} = (1 - n.val) / √(2*(n.val + 1)*n.val)`. -/
theorem structD_asymm_asymm_diag_self {N : ℕ} {m n : Fin N} (hmn : m < n) :
    structD (.asymm m n hmn) (.asymm m n hmn)
        (.diag n (by have : m.val < n.val := hmn; omega)) =
      (1 - (n.val : ℝ)) / Real.sqrt (2 * ((n.val : ℝ) + 1) * n.val) := by
  rw [structD_eq_closedStructD]
  have h1 : m.val < n.val := hmn
  simp [closedStructD, closedStructDQuad_def, show n.val ≠ m.val by omega]

/-- `d_{S_{nm}, S_{nm}, D_k} = √(2 / ((k.val + 1)*k.val))` for `m < n < k`. -/
theorem structD_symm_symm_diag_right {N : ℕ} {m n k : Fin N} (hmn : m < n) (hnk : n < k) :
    structD (.symm m n hmn) (.symm m n hmn)
        (.diag k (by have : m.val < n.val := hmn; have : n.val < k.val := hnk; omega)) =
      Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) := by
  rw [structD_eq_closedStructD]
  have hkm : k.val ≠ m.val := by
    have : m.val < n.val := hmn; have : n.val < k.val := hnk; omega
  have hkn : k.val ≠ n.val := by
    have : n.val < k.val := hnk; omega
  have hnot : ¬(m.val < k.val ∧ k.val < n.val) := by
    have : n.val < k.val := hnk; omega
  have hnk' : n.val < k.val := hnk
  simp only [closedStructD, closedStructDQuad_def, and_self, ↓reduceIte, hkm, hnot,
    hkn, hnk']

/-- `d_{A_{nm}, A_{nm}, D_k} = √(2 / ((k.val + 1)*k.val))` for `m < n < k`. -/
theorem structD_asymm_asymm_diag_right {N : ℕ} {m n k : Fin N} (hmn : m < n) (hnk : n < k) :
    structD (.asymm m n hmn) (.asymm m n hmn)
        (.diag k (by have : m.val < n.val := hmn; have : n.val < k.val := hnk; omega)) =
      Real.sqrt (2 / (((k.val : ℝ) + 1) * k.val)) := by
  rw [structD_eq_closedStructD]
  have hkm : k.val ≠ m.val := by
    have : m.val < n.val := hmn; have : n.val < k.val := hnk; omega
  have hkn : k.val ≠ n.val := by
    have : n.val < k.val := hnk; omega
  have hnot : ¬(m.val < k.val ∧ k.val < n.val) := by
    have : n.val < k.val := hnk; omega
  have hnk' : n.val < k.val := hnk
  simp only [closedStructD, closedStructDQuad_def, and_self, ↓reduceIte, hkm, hnot,
    hkn, hnk']

/-- `d_{D_n, D_k, D_k} = √(2 / ((n.val + 1)*n.val))` for `0 < k < n`. -/
theorem structD_diag_diag_diag_of_lt {N : ℕ} {k n : Fin N} (hk : 0 < k.val) (hkn : k < n) :
    structD (.diag n (by have : k.val < n.val := hkn; omega)) (.diag k hk) (.diag k hk) =
      Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val)) := by
  rw [structD_eq_closedStructD]
  have hknv : k.val < n.val := hkn
  simp [closedStructD, closedStructDDDD_def, hknv.ne', hknv]

/-- `d_{D_n, D_n, D_n} = (1 - n.val) * √(2 / ((n.val + 1)*n.val))`. -/
theorem structD_diag_diag_diag_self {N : ℕ} {n : Fin N} (hn : 0 < n.val) :
    structD (.diag n hn) (.diag n hn) (.diag n hn) =
      (1 - (n.val : ℝ)) * Real.sqrt (2 / (((n.val : ℝ) + 1) * n.val)) := by
  rw [structD_eq_closedStructD]
  simp [closedStructD, closedStructDDDD_def]

/-- For `N = 2`, all totally symmetric structure constants `structD α β γ` vanish. -/
theorem structD_finTwo_eq_zero (α β γ : GellMannLabel 2) : structD α β γ = 0 := by
  rw [structD_eq_closedStructD]
  have fin2_pair : ∀ {a b : Fin 2}, a < b → a.val = 0 ∧ b.val = 1 := fun {a b} h ↦ by
    have ha : a.val < 2 := a.isLt
    have hb : b.val < 2 := b.isLt
    have hab : a.val < b.val := h
    omega
  have fin2_diag : ∀ {a : Fin 2}, 0 < a.val → a.val = 1 := fun {a} ha ↦ by
    have ha2 : a.val < 2 := a.isLt
    omega
  cases α with
  | symm m₁ n₁ h₁ =>
    obtain ⟨hm₁, hn₁⟩ := fin2_pair h₁
    cases β with
    | symm m₂ n₂ h₂ =>
      obtain ⟨hm₂, hn₂⟩ := fin2_pair h₂
      cases γ with
      | symm m₃ n₃ h₃ =>
        obtain ⟨hm₃, hn₃⟩ := fin2_pair h₃
        simp [closedStructD, closedStructDSSS_def, hm₁, hn₁, hm₂, hn₂, hm₃, hn₃]
      | asymm _ _ _ => rfl
      | diag k hk =>
        obtain rfl_k := fin2_diag hk
        simp [closedStructD, closedStructDQuad_def, hm₁, hn₁, hm₂, hn₂, rfl_k]
    | asymm m₂ n₂ h₂ =>
      obtain ⟨hm₂, hn₂⟩ := fin2_pair h₂
      cases γ with
      | symm _ _ _ => rfl
      | asymm m₃ n₃ h₃ =>
        obtain ⟨hm₃, hn₃⟩ := fin2_pair h₃
        simp [closedStructD, closedStructDSAA_def, hm₁, hn₁, hm₂, hn₂, hm₃, hn₃]
      | diag _ _ => rfl
    | diag k hk =>
      obtain rfl_k := fin2_diag hk
      cases γ with
      | symm m₂ n₂ h₂ =>
        obtain ⟨hm₂, hn₂⟩ := fin2_pair h₂
        simp [closedStructD, closedStructDQuad_def, hm₁, hn₁, hm₂, hn₂, rfl_k]
      | asymm _ _ _ => rfl
      | diag _ _ => rfl
  | asymm m₁ n₁ h₁ =>
    obtain ⟨hm₁, hn₁⟩ := fin2_pair h₁
    cases β with
    | symm m₂ n₂ h₂ =>
      obtain ⟨hm₂, hn₂⟩ := fin2_pair h₂
      cases γ with
      | symm _ _ _ => rfl
      | asymm m₃ n₃ h₃ =>
        obtain ⟨hm₃, hn₃⟩ := fin2_pair h₃
        simp [closedStructD, closedStructDSAA_def, hm₁, hn₁, hm₂, hn₂, hm₃, hn₃]
      | diag _ _ => rfl
    | asymm m₂ n₂ h₂ =>
      obtain ⟨hm₂, hn₂⟩ := fin2_pair h₂
      cases γ with
      | symm m₃ n₃ h₃ =>
        obtain ⟨hm₃, hn₃⟩ := fin2_pair h₃
        simp [closedStructD, closedStructDSAA_def, hm₁, hn₁, hm₂, hn₂, hm₃, hn₃]
      | asymm _ _ _ => rfl
      | diag k hk =>
        obtain rfl_k := fin2_diag hk
        simp [closedStructD, closedStructDQuad_def, hm₁, hn₁, hm₂, hn₂, rfl_k]
    | diag k hk =>
      obtain rfl_k := fin2_diag hk
      cases γ with
      | symm _ _ _ => rfl
      | asymm m₂ n₂ h₂ =>
        obtain ⟨hm₂, hn₂⟩ := fin2_pair h₂
        simp [closedStructD, closedStructDQuad_def, hm₁, hn₁, hm₂, hn₂, rfl_k]
      | diag _ _ => rfl
  | diag k hk =>
    obtain rfl_k := fin2_diag hk
    cases β with
    | symm m₁ n₁ h₁ =>
      obtain ⟨hm₁, hn₁⟩ := fin2_pair h₁
      cases γ with
      | symm m₂ n₂ h₂ =>
        obtain ⟨hm₂, hn₂⟩ := fin2_pair h₂
        simp [closedStructD, closedStructDQuad_def, hm₁, hn₁, hm₂, hn₂, rfl_k]
      | asymm _ _ _ => rfl
      | diag _ _ => rfl
    | asymm m₁ n₁ h₁ =>
      obtain ⟨hm₁, hn₁⟩ := fin2_pair h₁
      cases γ with
      | symm _ _ _ => rfl
      | asymm m₂ n₂ h₂ =>
        obtain ⟨hm₂, hn₂⟩ := fin2_pair h₂
        simp [closedStructD, closedStructDQuad_def, hm₁, hn₁, hm₂, hn₂, rfl_k]
      | diag _ _ => rfl
    | diag k' hk' =>
      obtain rfl_k' := fin2_diag hk'
      cases γ with
      | symm _ _ _ => rfl
      | asymm _ _ _ => rfl
      | diag k'' hk'' =>
        obtain rfl_k'' := fin2_diag hk''
        simp [closedStructD, closedStructDDDD_def, rfl_k, rfl_k', rfl_k'']

/-- Concrete `N = 3` non-vacuity checks: `d_{146} = 1/2`, `d_{157} = 1/2`, `d_{247} = -1/2`,
`d_{118} = 1/√3`, `d_{448} = -1/(2√3)`, and `d_{888} = -1/√3`. -/
theorem structD_finThree_examples :
    structD (N := 3) (.symm 0 1 (by decide)) (.symm 0 2 (by decide)) (.symm 1 2 (by decide)) =
      1 / 2 ∧
    structD (N := 3) (.symm 0 1 (by decide)) (.asymm 0 2 (by decide)) (.asymm 1 2 (by decide)) =
      1 / 2 ∧
    structD (N := 3) (.asymm 0 1 (by decide)) (.symm 0 2 (by decide)) (.asymm 1 2 (by decide)) =
      -(1 / 2) ∧
    structD (N := 3) (.symm 0 1 (by decide)) (.symm 0 1 (by decide)) (.diag 2 (by decide)) =
      1 / Real.sqrt 3 ∧
    structD (N := 3) (.symm 0 2 (by decide)) (.symm 0 2 (by decide)) (.diag 2 (by decide)) =
      -(1 / (2 * Real.sqrt 3)) ∧
    structD (N := 3) (.diag 2 (by decide)) (.diag 2 (by decide)) (.diag 2 (by decide)) =
      -(1 / Real.sqrt 3) := by
  have hsqrt12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsqrt_div : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [structD_swap_right]
    exact structD_symm_symm_symm (N := 3) (by decide : (0 : Fin 3) < 1) (by decide)
  · rw [structD_swap_right]
    exact structD_symm_asymm_asymm_one (N := 3) (by decide : (0 : Fin 3) < 1) (by decide)
  · rw [structD_swap_left, structD_swap_right]
    exact structD_symm_asymm_asymm_three (N := 3) (by decide : (0 : Fin 3) < 1)
      (by decide : (1 : Fin 3) < 2)
  · rw [structD_symm_symm_diag_right (N := 3) (by decide : (0 : Fin 3) < 1) (by decide)]
    norm_num [hsqrt_div]
  · rw [structD_symm_symm_diag_self (N := 3) (by decide : (0 : Fin 3) < 2)]
    norm_num [hsqrt12]
    ring
  · rw [structD_diag_diag_diag_self (N := 3) (by decide : 0 < (2 : Fin 3).val)]
    norm_num [hsqrt_div]

end Papers.arxiv_2108_07219
