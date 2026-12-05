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

import Mathlib.Tactic.Ring

/-!
# Closed Formulas for the Totally Antisymmetric Structure Constants $f_{ijk}$ (Eq. (14))

This module derives the closed analytic formulas of Eq. (14) (`\label{eq:fijk}`,
`main.tex:214-220`) from the explicit generator commutators in `Commutators`:

* `closedStructFSSA`, `closedStructFAAA`, `closedStructFSAD`, and `closedStructF`: index-only
  closed formulas on `GellMannLabel N`.
* `structF_eq_closedStructF`: exhaustive theorem `structF α β γ = closedStructF α β γ` for all
  triples `α β γ : GellMannLabel N`.
* Explicit corollaries matching every nonzero family in Eq. (14), plus concrete `N = 2` and
  `N = 3` evaluations.
-/

public section

namespace Papers.arxiv_2108_07219

open Matrix Complex LieAlgebra.Unitary

/-! ### Closed Formulas for $f_{ijk}$ (Eq. (14) `\label{eq:fijk}`) -/

/-- Closed-form analytic formula on `(S, S, A)` triples (in 0-based indices). -/
noncomputable def closedStructFSSA (m₁ n₁ m₂ n₂ m₃ n₃ : ℕ) : ℝ :=
  (if n₁ = m₂ ∧ m₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) +
    (if n₁ = n₂ ∧ m₁ = m₃ ∧ m₂ = n₃ then (1 / 2 : ℝ) else 0) -
    (if n₁ = n₂ ∧ m₂ = m₃ ∧ m₁ = n₃ then (1 / 2 : ℝ) else 0) +
    (if m₁ = m₂ ∧ n₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) -
    (if m₁ = m₂ ∧ n₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0) -
    (if m₁ = n₂ ∧ m₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0)

/-- Closed-form analytic formula on `(A, A, A)` triples (in 0-based indices). -/
noncomputable def closedStructFAAA (m₁ n₁ m₂ n₂ m₃ n₃ : ℕ) : ℝ :=
  -(if n₁ = m₂ ∧ m₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) +
    (if n₁ = n₂ ∧ m₁ = m₃ ∧ m₂ = n₃ then (1 / 2 : ℝ) else 0) -
    (if n₁ = n₂ ∧ m₂ = m₃ ∧ m₁ = n₃ then (1 / 2 : ℝ) else 0) +
    (if m₁ = m₂ ∧ n₁ = m₃ ∧ n₂ = n₃ then (1 / 2 : ℝ) else 0) -
    (if m₁ = m₂ ∧ n₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0) +
    (if m₁ = n₂ ∧ m₂ = m₃ ∧ n₁ = n₃ then (1 / 2 : ℝ) else 0)

/-- Closed-form analytic formula on `(S, A, D)` triples (in 0-based indices). -/
noncomputable def closedStructFSAD (m₁ n₁ m₂ n₂ k : ℕ) : ℝ :=
  if m₁ = m₂ ∧ n₁ = n₂ then
    if k = m₁ then -Real.sqrt ((m₁ : ℝ) / (2 * ((m₁ : ℝ) + 1)))
    else if m₁ < k ∧ k < n₁ then Real.sqrt (1 / (2 * ((k : ℝ) + 1) * k))
    else if k = n₁ then Real.sqrt (((n₁ : ℝ) + 1) / (2 * (n₁ : ℝ)))
    else 0
  else 0

/-- Exhaustive index-only closed formula `closedStructF α β γ` matching Eq. (14) on every triple
of `GellMannLabel N`. -/
noncomputable def closedStructF {N : ℕ} (α β γ : GellMannLabel N) : ℝ :=
  match α, β, γ with
  | .symm m₁ n₁ _, .symm m₂ n₂ _, .asymm m₃ n₃ _ =>
      closedStructFSSA m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
  | .symm m₁ n₁ _, .asymm m₃ n₃ _, .symm m₂ n₂ _ =>
      -closedStructFSSA m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
  | .asymm m₃ n₃ _, .symm m₁ n₁ _, .symm m₂ n₂ _ =>
      closedStructFSSA m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
  | .asymm m₁ n₁ _, .asymm m₂ n₂ _, .asymm m₃ n₃ _ =>
      closedStructFAAA m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
  | .symm m₁ n₁ _, .asymm m₂ n₂ _, .diag k _ =>
      closedStructFSAD m₁.val n₁.val m₂.val n₂.val k.val
  | .asymm m₂ n₂ _, .diag k _, .symm m₁ n₁ _ =>
      closedStructFSAD m₁.val n₁.val m₂.val n₂.val k.val
  | .diag k _, .symm m₁ n₁ _, .asymm m₂ n₂ _ =>
      closedStructFSAD m₁.val n₁.val m₂.val n₂.val k.val
  | .asymm m₂ n₂ _, .symm m₁ n₁ _, .diag k _ =>
      -closedStructFSAD m₁.val n₁.val m₂.val n₂.val k.val
  | .symm m₁ n₁ _, .diag k _, .asymm m₂ n₂ _ =>
      -closedStructFSAD m₁.val n₁.val m₂.val n₂.val k.val
  | .diag k _, .asymm m₂ n₂ _, .symm m₁ n₁ _ =>
      -closedStructFSAD m₁.val n₁.val m₂.val n₂.val k.val
  | _, _, _ => 0

private lemma two_trace_extGenS_asymm_mul {N : ℕ} (a b c d : Fin N) (hcd : c < d) :
    2 * (extGenS_asymm 1 a b * gellMannGenerator (.asymm c d hcd)).trace =
      if a = c ∧ b = d then (1 : ℂ) else 0 := by
  by_cases hab : a < b
  · rw [extGenS_asymm_of_lt 1 hab, genS_one, trace_gellMannGenerator_mul]
    by_cases hac : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := hac; simp only [↓reduceIte]; norm_num
    · have hne : GellMannLabel.asymm a b hab ≠ GellMannLabel.asymm c d hcd := by
        intro hc; cases hc; exact hac ⟨rfl, rfl⟩
      simp [hne, hac]
  · have hne : ¬(a = c ∧ b = d) := fun ⟨hc, hd⟩ ↦ hab (hc ▸ hd ▸ hcd)
    simp [extGenS_asymm_of_not_lt 1 hab, hne]

private lemma trace_extGenS_asymm_mul_other {N : ℕ} (a b : Fin N) (γ : GellMannLabel N)
    (hγ : ∀ m n h, γ ≠ .asymm m n h) :
    (extGenS_asymm 1 a b * gellMannGenerator γ).trace = 0 := by
  by_cases hab : a < b
  · rw [extGenS_asymm_of_lt 1 hab, genS_one, trace_gellMannGenerator_mul_of_ne]
    exact fun hc ↦ hγ a b hab hc.symm
  · simp [extGenS_asymm_of_not_lt 1 hab]

private lemma trace_extGenS_symm_mul_diag {N : ℕ} (a b n : Fin N) (hn : 0 < n.val) :
    (extGenS_symm 1 a b * gellMannGenerator (.diag n hn)).trace = 0 := by
  by_cases hab : a < b
  · rw [extGenS_symm_of_lt 1 hab, genS_one, trace_gellMannGenerator_mul_of_ne (by simp)]
  · simp [extGenS_symm_of_not_lt 1 hab]

private lemma ite_ite_and_const {p q : Prop} [Decidable p] [Decidable q] (c : ℝ) :
    (if p then (if q then c else 0) else 0) = if p ∧ q then c else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma ite_ite_sub_const {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (c : ℝ) :
    (if p then (if q then c else 0) - (if r then c else 0) else 0) =
      (if p ∧ q then c else 0) - (if p ∧ r then c else 0) := by
  by_cases hp : p <;> simp [hp]

private lemma structF_symm_symm_aux {N : ℕ} {m₁ n₁ m₂ n₂ : Fin N}
    (h₁ : m₁ < n₁) (h₂ : m₂ < n₂) (γ : GellMannLabel N) :
    structF (.symm m₁ n₁ h₁) (.symm m₂ n₂ h₂) γ =
      match γ with
      | .asymm m₃ n₃ _ => closedStructFSSA m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
      | _ => 0 := by
  have hcomm := comm_genS_symm_symm 1 h₁ h₂
  simp only [genS_one, Complex.ofReal_one, mul_one] at hcomm
  rw [structF_def, hcomm]
  have htrace_simp : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      (-2 * Complex.I * (((Complex.I / 2) • M) * gellMannGenerator γ).trace).re =
        (M * gellMannGenerator γ).trace.re := by
    intro M
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hc : (-2 * Complex.I) * (Complex.I / 2 * (M * gellMannGenerator γ).trace) =
        (M * gellMannGenerator γ).trace := by
      calc (-2 * Complex.I) * (Complex.I / 2 * (M * gellMannGenerator γ).trace)
        _ = -(Complex.I * Complex.I) * (M * gellMannGenerator γ).trace := by ring
        _ = (M * gellMannGenerator γ).trace := by rw [Complex.I_mul_I]; ring
    rw [hc]
  have hif : ∀ (p : Prop) [Decidable p] (M : Matrix (Fin N) (Fin N) ℂ),
      ((if p then M else 0) * gellMannGenerator γ).trace =
        if p then (M * gellMannGenerator γ).trace else 0 := by
    intro p _ M; split_ifs <;> simp
  rw [htrace_simp]
  cases γ with
  | symm m₃ n₃ h₃ =>
    have hnot : ∀ a b h, GellMannLabel.symm m₃ n₃ h₃ ≠ .asymm a b h :=
      fun _ _ _ hc ↦ by cases hc
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub]
    rw [hif, hif, hif, hif]
    simp [Matrix.sub_mul, Matrix.trace_sub, trace_extGenS_asymm_mul_other _ _ _ hnot]
  | diag n₃ hn₃ =>
    have hnot : ∀ a b h, GellMannLabel.diag n₃ hn₃ ≠ .asymm a b h :=
      fun _ _ _ hc ↦ by cases hc
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub]
    rw [hif, hif, hif, hif]
    simp [Matrix.sub_mul, Matrix.trace_sub, trace_extGenS_asymm_mul_other _ _ _ hnot]
  | asymm m₃ n₃ h₃ =>
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub]
    have htr_eq : ∀ a b : Fin N,
        (extGenS_asymm 1 a b * gellMannGenerator (.asymm m₃ n₃ h₃)).trace.re =
          if a = m₃ ∧ b = n₃ then (1 / 2 : ℝ) else 0 := by
      intro a b
      have h2 := congrArg (fun z : ℂ ↦ (z / 2).re) (two_trace_extGenS_asymm_mul a b m₃ n₃ h₃)
      have lhs_eq :
          ((2 * (extGenS_asymm 1 a b * gellMannGenerator (.asymm m₃ n₃ h₃)).trace) / 2).re =
            (extGenS_asymm 1 a b * gellMannGenerator (.asymm m₃ n₃ h₃)).trace.re := by
        congr 1; ring
      rw [lhs_eq] at h2
      rw [h2]
      split_ifs <;> norm_num
    rw [hif, hif, hif, hif]
    simp only [Complex.add_re, Complex.sub_re, apply_ite Complex.re, Complex.zero_re,
      Matrix.sub_mul, Matrix.trace_sub, htr_eq, ite_ite_and_const, ite_ite_sub_const,
      Fin.ext_iff, closedStructFSSA]
    ring

private lemma structF_asymm_asymm_aux {N : ℕ} {m₁ n₁ m₂ n₂ : Fin N}
    (h₁ : m₁ < n₁) (h₂ : m₂ < n₂) (γ : GellMannLabel N) :
    structF (.asymm m₁ n₁ h₁) (.asymm m₂ n₂ h₂) γ =
      match γ with
      | .asymm m₃ n₃ _ => closedStructFAAA m₁.val n₁.val m₂.val n₂.val m₃.val n₃.val
      | _ => 0 := by
  have hcomm := comm_genS_asymm_asymm 1 h₁ h₂
  simp only [genS_one, Complex.ofReal_one, mul_one] at hcomm
  rw [structF_def, hcomm]
  have htrace_simp : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      (-2 * Complex.I * (((Complex.I / 2) • M) * gellMannGenerator γ).trace).re =
        (M * gellMannGenerator γ).trace.re := by
    intro M
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hc : (-2 * Complex.I) * (Complex.I / 2 * (M * gellMannGenerator γ).trace) =
        (M * gellMannGenerator γ).trace := by
      calc (-2 * Complex.I) * (Complex.I / 2 * (M * gellMannGenerator γ).trace)
        _ = -(Complex.I * Complex.I) * (M * gellMannGenerator γ).trace := by ring
        _ = (M * gellMannGenerator γ).trace := by rw [Complex.I_mul_I]; ring
    rw [hc]
  have hif : ∀ (p : Prop) [Decidable p] (M : Matrix (Fin N) (Fin N) ℂ),
      ((if p then M else 0) * gellMannGenerator γ).trace =
        if p then (M * gellMannGenerator γ).trace else 0 := by
    intro p _ M; split_ifs <;> simp
  rw [htrace_simp]
  cases γ with
  | symm m₃ n₃ h₃ =>
    have hnot : ∀ a b h, GellMannLabel.symm m₃ n₃ h₃ ≠ .asymm a b h :=
      fun _ _ _ hc ↦ by cases hc
    simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg]
    rw [hif, hif, hif, hif]
    simp [Matrix.sub_mul, Matrix.trace_sub, trace_extGenS_asymm_mul_other _ _ _ hnot]
  | diag n₃ hn₃ =>
    have hnot : ∀ a b h, GellMannLabel.diag n₃ hn₃ ≠ .asymm a b h :=
      fun _ _ _ hc ↦ by cases hc
    simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg]
    rw [hif, hif, hif, hif]
    simp [Matrix.sub_mul, Matrix.trace_sub, trace_extGenS_asymm_mul_other _ _ _ hnot]
  | asymm m₃ n₃ h₃ =>
    simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg]
    have htr_eq : ∀ a b : Fin N,
        (extGenS_asymm 1 a b * gellMannGenerator (.asymm m₃ n₃ h₃)).trace.re =
          if a = m₃ ∧ b = n₃ then (1 / 2 : ℝ) else 0 := by
      intro a b
      have h2 := congrArg (fun z : ℂ ↦ (z / 2).re) (two_trace_extGenS_asymm_mul a b m₃ n₃ h₃)
      have lhs_eq :
          ((2 * (extGenS_asymm 1 a b * gellMannGenerator (.asymm m₃ n₃ h₃)).trace) / 2).re =
            (extGenS_asymm 1 a b * gellMannGenerator (.asymm m₃ n₃ h₃)).trace.re := by
        congr 1; ring
      rw [lhs_eq] at h2
      rw [h2]
      split_ifs <;> norm_num
    rw [hif, hif, hif, hif]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, apply_ite Complex.re,
      Complex.zero_re, Matrix.sub_mul, Matrix.trace_sub, htr_eq, ite_ite_and_const,
      ite_ite_sub_const, Fin.ext_iff, closedStructFAAA]
    ring

private lemma structF_symm_asymm_diag {N : ℕ} {m₁ n₁ m₂ n₂ k : Fin N}
    (h₁ : m₁ < n₁) (h₂ : m₂ < n₂) (hk : 0 < k.val) :
    structF (.symm m₁ n₁ h₁) (.asymm m₂ n₂ h₂) (.diag k hk) =
      closedStructFSAD m₁.val n₁.val m₂.val n₂.val k.val := by
  have hcomm := comm_genS_symm_asymm 1 h₁ h₂
  simp only [genS_one, Complex.ofReal_one, mul_one] at hcomm
  rw [structF_def, hcomm]
  have hdiag_part : (if m₁ = m₂ ∧ n₁ = n₂ then
      (Complex.I * 1 ^ 2 / 2) • (Matrix.single m₁ m₁ (1 : ℂ) - Matrix.single n₁ n₁ 1) else 0) =
      if m₁ = m₂ ∧ n₁ = n₂ then
        Complex.I • ((1 / 2 : ℂ) • (Matrix.single m₁ m₁ (1 : ℂ) - Matrix.single n₁ n₁ 1))
      else 0 := by
    by_cases h : m₁ = m₂ ∧ n₁ = n₂
    · rw [ite_eq_left h, ite_eq_left h, smul_smul]; congr 1; ring
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hdiag_part, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul]
  have hzero_symm : ((((if n₁ = n₂ then extGenS_symm 1 m₁ m₂ + extGenS_symm 1 m₂ m₁ else 0) -
      (if n₁ = m₂ then extGenS_symm 1 m₁ n₂ else 0) +
      (if m₁ = n₂ then extGenS_symm 1 m₂ n₁ else 0) -
      (if m₁ = m₂ then extGenS_symm 1 n₁ n₂ + extGenS_symm 1 n₂ n₁ else 0)) *
      gellMannGenerator (.diag k hk)).trace) = 0 := by
    have hif : ∀ (p : Prop) [Decidable p] (M : Matrix (Fin N) (Fin N) ℂ),
        ((if p then M else 0) * gellMannGenerator (.diag k hk)).trace =
          if p then (M * gellMannGenerator (.diag k hk)).trace else 0 := by
      intro p _ M; split_ifs <;> simp
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub]
    rw [hif, hif, hif, hif]
    simp [Matrix.add_mul, Matrix.trace_add, trace_extGenS_symm_mul_diag]
  rw [hzero_symm, mul_zero, zero_add]
  by_cases heq : m₁ = m₂ ∧ n₁ = n₂
  · rw [ite_eq_left heq]
    rcases heq with ⟨rfl, rfl⟩
    rw [diagProjSub_eq_sum_gellMannGenerator_diag m₁ n₁ h₁]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr_diag : ∀ d : Fin N, ∀ hd : 0 < d.val,
        (gellMannGenerator (.diag d hd) * gellMannGenerator (.diag k hk)).trace =
          if d = k then (1 / 2 : ℂ) else 0 := fun d hd ↦ by
      rw [trace_gellMannGenerator_mul]; simp [GellMannLabel.diag.injEq]
    have hfirst_tr :
        (Real.sqrt (((n₁.val : ℝ) + 1) / (2 * (n₁.val : ℝ))) : ℂ) *
            (gellMannGenerator (.diag n₁ (by have : m₁.val < n₁.val := h₁; omega)) *
              gellMannGenerator (.diag k hk)).trace =
          if k = n₁ then
            ((Real.sqrt (((n₁.val : ℝ) + 1) / (2 * (n₁.val : ℝ))) * (1 / 2) : ℝ) : ℂ)
          else 0 := by
      rw [htr_diag]
      by_cases hkn : k = n₁
      · subst hkn; simp [Complex.ofReal_mul]
      · simp [hkn, Ne.symm hkn]
    have hmid_tr : (∑ x : Fin N,
        ((if mk : m₁ < x ∧ x < n₁ then
          ((1 / Real.sqrt (2 * ((x.val : ℝ) + 1) * x.val) : ℝ) : ℂ) •
            gellMannGenerator (.diag x (by have : m₁.val < x.val := mk.1; omega)) else 0) *
          gellMannGenerator (.diag k hk)).trace) =
        if m₁ < k ∧ k < n₁ then
          (((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val)) * (1 / 2) : ℝ) : ℂ) else 0 := by
      have hterm : ∀ x : Fin N,
          ((if mk : m₁ < x ∧ x < n₁ then
            ((1 / Real.sqrt (2 * ((x.val : ℝ) + 1) * x.val) : ℝ) : ℂ) •
              gellMannGenerator (.diag x (by have : m₁.val < x.val := mk.1; omega)) else 0) *
            gellMannGenerator (.diag k hk)).trace =
          if x = k then
            if m₁ < k ∧ k < n₁ then
              (((1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * k.val)) * (1 / 2) : ℝ) : ℂ) else 0
          else 0 := by
        intro x
        by_cases hmk : m₁ < x ∧ x < n₁
        · rw [dite_eq_left hmk, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_diag]
          by_cases hxk : x = k
          · subst hxk
            rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hmk]
            push_cast
            rfl
          · rw [ite_eq_right hxk, mul_zero, ite_eq_right hxk]
        · rw [dite_eq_right hmk, Matrix.zero_mul, Matrix.trace_zero]
          by_cases hxk : x = k
          · subst hxk; rw [ite_eq_left rfl, ite_eq_right hmk]
          · rw [ite_eq_right hxk]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial]
    have hlast_tr : ((if hm : 0 < m₁.val then
        ((Real.sqrt ((m₁.val : ℝ) / (2 * ((m₁.val : ℝ) + 1))) : ℂ) •
          gellMannGenerator (.diag m₁ hm)) else 0) *
        gellMannGenerator (.diag k hk)).trace =
        if k = m₁ then
          ((Real.sqrt ((m₁.val : ℝ) / (2 * ((m₁.val : ℝ) + 1))) * (1 / 2) : ℝ) : ℂ) else 0 := by
      by_cases hm0 : 0 < m₁.val
      · rw [dite_eq_left hm0, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_diag]
        by_cases hkm : k = m₁
        · subst hkm; simp [Complex.ofReal_mul]
        · simp [Ne.symm hkm, hkm]
      · rw [dite_eq_right hm0, Matrix.zero_mul, Matrix.trace_zero]
        have hkm : k ≠ m₁ := fun hc ↦ hm0 (hc ▸ hk)
        rw [ite_eq_right hkm]
    rw [hfirst_tr, hmid_tr, hlast_tr]
    have hcoeff : ∀ z : ℂ, (-2 * Complex.I * (Complex.I * z)).re = 2 * z.re := by
      intro z
      calc (-2 * Complex.I * (Complex.I * z)).re
        _ = (-(2 * (Complex.I * Complex.I)) * z).re := by ring_nf
        _ = (2 * z).re := by rw [Complex.I_mul_I]; ring_nf
        _ = 2 * z.re := by simp
    rw [hcoeff]
    simp only [Complex.sub_re, Complex.add_re, apply_ite Complex.re, Complex.ofReal_re,
      Complex.zero_re, closedStructFSAD, and_self, ite_true]
    by_cases hkm : k = m₁
    · subst hkm
      have hkn : k ≠ n₁ := h₁.ne
      have hmid : ¬(k < k ∧ k < n₁) := fun ⟨a, _⟩ ↦ lt_irrefl k a
      rw [ite_eq_right hkn, ite_eq_right hmid, ite_eq_left rfl, ite_eq_left rfl]
      ring
    · by_cases hmid : m₁ < k ∧ k < n₁
      · have hkn : k ≠ n₁ := hmid.2.ne
        have hkm_val : k.val ≠ m₁.val := fun hv ↦ hkm (Fin.ext hv)
        have hmid_val : m₁.val < k.val ∧ k.val < n₁.val := hmid
        rw [ite_eq_right hkn, ite_eq_left hmid, ite_eq_right hkm,
          ite_eq_right hkm_val, ite_eq_left hmid_val, Real.sqrt_div zero_le_one, Real.sqrt_one]
        ring
      · by_cases hkn : k = n₁
        · subst hkn
          have hkm_val : k.val ≠ m₁.val := fun hv ↦ hkm (Fin.ext hv)
          have hmid_val : ¬(m₁.val < k.val ∧ k.val < k.val) := fun a ↦ hmid a
          rw [ite_eq_left rfl, ite_eq_right hmid, ite_eq_right hkm,
            ite_eq_right hkm_val, ite_eq_right hmid_val, ite_eq_left rfl]
          ring
        · have hkm_val : k.val ≠ m₁.val := fun hv ↦ hkm (Fin.ext hv)
          have hmid_val : ¬(m₁.val < k.val ∧ k.val < n₁.val) := hmid
          have hkn_val : k.val ≠ n₁.val := fun hv ↦ hkn (Fin.ext hv)
          rw [ite_eq_right hkn, ite_eq_right hmid, ite_eq_right hkm,
            ite_eq_right hkm_val, ite_eq_right hmid_val, ite_eq_right hkn_val]
          ring
  · rw [ite_eq_right heq, Matrix.zero_mul, Matrix.trace_zero, mul_zero,
      Complex.zero_re]
    have hne : ¬(m₁.val = m₂.val ∧ n₁.val = n₂.val) := fun ⟨a, b⟩ ↦ heq ⟨Fin.ext a, Fin.ext b⟩
    simp only [closedStructFSAD, hne, ite_false]

private lemma structF_diag_diag_aux {N : ℕ} {n n' : Fin N} (hn : 0 < n.val) (hn' : 0 < n'.val)
    (γ : GellMannLabel N) : structF (.diag n hn) (.diag n' hn') γ = 0 := by
  have hc := comm_genS_diag_diag 1 hn hn'
  simp only [genS_one] at hc
  rw [structF_def, hc, Matrix.zero_mul, Matrix.trace_zero, mul_zero, Complex.zero_re]

/-- **Exhaustive closed formula (Eq. (14))**: for every triple
`α β γ : GellMannLabel N`, `structF α β γ` equals the index-only formula `closedStructF α β γ`. -/
theorem structF_eq_closedStructF {N : ℕ} (α β γ : GellMannLabel N) :
    structF α β γ = closedStructF α β γ := by
  cases α with
  | symm m₁ n₁ h₁ =>
    cases β with
    | symm m₂ n₂ h₂ =>
      exact (structF_symm_symm_aux h₁ h₂ γ).trans (by cases γ <;> rfl)
    | asymm m₂ n₂ h₂ =>
      cases γ with
      | symm m₃ n₃ h₃ =>
        rw [structF_swap_right]
        simpa [closedStructF] using congrArg Neg.neg
          (structF_symm_symm_aux h₁ h₃ (.asymm m₂ n₂ h₂))
      | asymm m₃ n₃ h₃ =>
        rw [structF_cyclic]
        simpa [closedStructF] using structF_asymm_asymm_aux h₂ h₃ (.symm m₁ n₁ h₁)
      | diag k hk =>
        simpa [closedStructF] using structF_symm_asymm_diag h₁ h₂ hk
    | diag k hk =>
      cases γ with
      | symm m₃ n₃ h₃ =>
        rw [structF_swap_right]
        simpa [closedStructF] using congrArg Neg.neg
          (structF_symm_symm_aux h₁ h₃ (.diag k hk))
      | asymm m₃ n₃ h₃ =>
        rw [structF_swap_right]
        simpa [closedStructF] using congrArg Neg.neg (structF_symm_asymm_diag h₁ h₃ hk)
      | diag k' hk' =>
        rw [structF_cyclic]
        simpa [closedStructF] using structF_diag_diag_aux hk hk' (.symm m₁ n₁ h₁)
  | asymm m₁ n₁ h₁ =>
    cases β with
    | symm m₂ n₂ h₂ =>
      cases γ with
      | symm m₃ n₃ h₃ =>
        rw [structF_cyclic]
        simpa [closedStructF] using structF_symm_symm_aux h₂ h₃ (.asymm m₁ n₁ h₁)
      | asymm m₃ n₃ h₃ =>
        rw [structF_swap_right]
        simpa [closedStructF] using congrArg Neg.neg
          (structF_asymm_asymm_aux h₁ h₃ (.symm m₂ n₂ h₂))
      | diag k hk =>
        rw [structF_swap_left]
        simpa [closedStructF] using congrArg Neg.neg (structF_symm_asymm_diag h₂ h₁ hk)
    | asymm m₂ n₂ h₂ =>
      exact (structF_asymm_asymm_aux h₁ h₂ γ).trans (by cases γ <;> rfl)
    | diag k hk =>
      cases γ with
      | symm m₃ n₃ h₃ =>
        rw [← structF_cyclic]
        simpa [closedStructF] using structF_symm_asymm_diag h₃ h₁ hk
      | asymm m₃ n₃ h₃ =>
        rw [structF_swap_right]
        simpa [closedStructF] using congrArg Neg.neg
          (structF_asymm_asymm_aux h₁ h₃ (.diag k hk))
      | diag k' hk' =>
        rw [structF_cyclic]
        simpa [closedStructF] using structF_diag_diag_aux hk hk' (.asymm m₁ n₁ h₁)
  | diag k hk =>
    cases β with
    | symm m₂ n₂ h₂ =>
      cases γ with
      | symm m₃ n₃ h₃ =>
        rw [structF_cyclic]
        simpa [closedStructF] using structF_symm_symm_aux h₂ h₃ (.diag k hk)
      | asymm m₃ n₃ h₃ =>
        rw [structF_cyclic]
        simpa [closedStructF] using structF_symm_asymm_diag h₂ h₃ hk
      | diag k' hk' =>
        rw [← structF_cyclic]
        simpa [closedStructF] using structF_diag_diag_aux hk' hk (.symm m₂ n₂ h₂)
    | asymm m₂ n₂ h₂ =>
      cases γ with
      | symm m₃ n₃ h₃ =>
        rw [structF_swap_outer]
        simpa [closedStructF] using congrArg Neg.neg (structF_symm_asymm_diag h₃ h₂ hk)
      | asymm m₃ n₃ h₃ =>
        rw [structF_cyclic]
        simpa [closedStructF] using structF_asymm_asymm_aux h₂ h₃ (.diag k hk)
      | diag k' hk' =>
        rw [← structF_cyclic]
        simpa [closedStructF] using structF_diag_diag_aux hk' hk (.asymm m₂ n₂ h₂)
    | diag k' hk' =>
      exact structF_diag_diag_aux hk hk' γ

/-! ### Explicit Corollaries for Eq. (14) (`main.tex:215-220`) -/

/-- `f_{S_{nm}, S_{kn}, A_{km}} = 1 / 2` for `m < n < k`. -/
theorem structF_symm_symm_asymm_one {N : ℕ} {m n k : Fin N}
    (hmn : m < n) (hnk : n < k) :
    structF (.symm m n hmn) (.symm n k hnk) (.asymm m k (lt_trans hmn hnk)) = 1 / 2 := by
  rw [structF_eq_closedStructF]
  have h1 : m.val < n.val := hmn
  have h2 : n.val < k.val := hnk
  simp [closedStructF, closedStructFSSA, show n.val ≠ k.val by omega,
    show m.val ≠ n.val by omega, show m.val ≠ k.val by omega]

/-- `f_{S_{nm}, S_{nk}, A_{km}} = 1 / 2` for `m < k < n`. -/
theorem structF_symm_symm_asymm_two {N : ℕ} {m k n : Fin N}
    (hmk : m < k) (hkn : k < n) :
    structF (.symm m n (lt_trans hmk hkn)) (.symm k n hkn) (.asymm m k hmk) = 1 / 2 := by
  rw [structF_eq_closedStructF]
  have h1 : m.val < k.val := hmk
  have h2 : k.val < n.val := hkn
  simp [closedStructF, closedStructFSSA, show n.val ≠ k.val by omega,
    show m.val ≠ k.val by omega, show m.val ≠ n.val by omega]

/-- `f_{S_{nm}, S_{km}, A_{kn}} = 1 / 2` for `m < n < k`. -/
theorem structF_symm_symm_asymm_three {N : ℕ} {m n k : Fin N}
    (hmn : m < n) (hnk : n < k) :
    structF (.symm m n hmn) (.symm m k (lt_trans hmn hnk)) (.asymm n k hnk) = 1 / 2 := by
  rw [structF_eq_closedStructF]
  have h1 : m.val < n.val := hmn
  have h2 : n.val < k.val := hnk
  simp [closedStructF, closedStructFSSA, show n.val ≠ m.val by omega,
    show n.val ≠ k.val by omega, show m.val ≠ k.val by omega]

/-- `f_{A_{nm}, A_{km}, A_{kn}} = 1 / 2` for `m < n < k`. -/
theorem structF_asymm_asymm_asymm {N : ℕ} {m n k : Fin N}
    (hmn : m < n) (hnk : n < k) :
    structF (.asymm m n hmn) (.asymm m k (lt_trans hmn hnk)) (.asymm n k hnk) = 1 / 2 := by
  rw [structF_eq_closedStructF]
  have h1 : m.val < n.val := hmn
  have h2 : n.val < k.val := hnk
  simp [closedStructF, closedStructFAAA, show n.val ≠ m.val by omega,
    show n.val ≠ k.val by omega, show m.val ≠ k.val by omega]

/-- `f_{S_{nm}, A_{nm}, D_m} = -√((m.val) / (2*(m.val + 1)))` (`m ≥ 1` in 0-based). -/
theorem structF_symm_asymm_diag_left {N : ℕ} {m n : Fin N} (hmn : m < n) (hm : 0 < m.val) :
    structF (.symm m n hmn) (.asymm m n hmn) (.diag m hm) =
      -Real.sqrt ((m.val : ℝ) / (2 * ((m.val : ℝ) + 1))) := by
  rw [structF_eq_closedStructF]
  simp [closedStructF, closedStructFSAD]

/-- `f_{S_{nm}, A_{nm}, D_k} = √(1 / (2*(k.val + 1)*k.val))` for `m < k < n`. -/
theorem structF_symm_asymm_diag_mid {N : ℕ} {m k n : Fin N}
    (hmk : m < k) (hkn : k < n) :
    structF (.symm m n (lt_trans hmk hkn)) (.asymm m n (lt_trans hmk hkn))
        (.diag k (by have : m.val < k.val := hmk; omega)) =
      Real.sqrt (1 / (2 * ((k.val : ℝ) + 1) * k.val)) := by
  rw [structF_eq_closedStructF]
  have h1 : m.val < k.val := hmk
  have h2 : k.val < n.val := hkn
  simp [closedStructF, closedStructFSAD, show k.val ≠ m.val by omega, h1, h2]

/-- `f_{S_{nm}, A_{nm}, D_n} = √((n.val + 1) / (2*n.val))`. -/
theorem structF_symm_asymm_diag_right {N : ℕ} {m n : Fin N} (hmn : m < n) :
    structF (.symm m n hmn) (.asymm m n hmn) (.diag n (by have : m.val < n.val := hmn; omega)) =
      Real.sqrt (((n.val : ℝ) + 1) / (2 * (n.val : ℝ))) := by
  rw [structF_eq_closedStructF]
  have h1 : m.val < n.val := hmn
  simp [closedStructF, closedStructFSAD, show n.val ≠ m.val by omega]

/-- `N = 2` check: `structF` on `(S_{01}, A_{01}, D_1)` equals `+1` (`main.tex:296-297`). -/
theorem structF_finTwo_eq_one :
    structF (N := 2) (.symm 0 1 (by decide)) (.asymm 0 1 (by decide))
      (.diag 1 (by decide)) = 1 := by
  rw [structF_symm_asymm_diag_right]
  norm_num

/-- `N = 3` non-vacuity check: `f_{458} = √3 / 2` and `f_{673} = -1 / 2`. -/
theorem structF_finThree_examples :
    structF (N := 3) (.symm 0 2 (by decide)) (.asymm 0 2 (by decide)) (.diag 2 (by decide)) =
      Real.sqrt 3 / 2 ∧
    structF (N := 3) (.symm 1 2 (by decide)) (.asymm 1 2 (by decide)) (.diag 1 (by decide)) =
      -(1 / 2) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · rw [structF_symm_asymm_diag_right]
    norm_num [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), hsqrt4]
  · rw [structF_symm_asymm_diag_left]
    norm_num [Real.sqrt_div zero_le_one, hsqrt4]

end Papers.arxiv_2108_07219
