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

import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Based Generator Indexing and Recursive $\mathfrak{su}(N) \hookrightarrow \mathfrak{su}(N+1)$

This module formalizes Eqs. (9a)–(9c) (`main.tex:166-173`) and Footnote 2 (`main.tex:165`) of
Duncan Bossion and Pengfei Huo, *General Formulas of the Structure Constants in the
$\mathfrak{su}(N)$ Lie Algebra* (`arXiv:2108.07219v1`):

* `symmOneBased`, `asymmOneBased`, `diagOneBased`: the one-based index formulas
  $\mathrm{S}_{nm} = n^2 + 2(m - n) - 1$, $\mathrm{A}_{nm} = n^2 + 2(m - n)$, and
  $\mathrm{D}_n = n^2 - 1$.
* `labelEquivOneBased`: explicit bijection between `GellMannLabel N` and
  `{i : ℕ // 1 ≤ i ∧ i ≤ N^2 - 1}`.
* `embedLabel`, `padMatrixZero`, `suEmbedLieHom`: recursive embedding of generators and
  $\mathfrak{su}(N) \hookrightarrow \mathfrak{su}(N+1)$, showing preservation of the first
  `N^2 - 1` indices and characterizing the new `(N+1)`-th layer.
-/

public section

namespace Papers.arxiv_2108_07219

open Matrix Complex LieAlgebra.Unitary

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### One-Based Indexing (Eqs. (9a)–(9c)) -/

/-- One-based index formula for symmetric generators (Eq. (9a)): `n^2 - 2*(n - m) - 1`. -/
def symmOneBased (m n : ℕ) : ℕ := n ^ 2 - 2 * (n - m) - 1

/-- Definitional formula for `symmOneBased`. -/
theorem symmOneBased_def (m n : ℕ) : symmOneBased m n = n ^ 2 - 2 * (n - m) - 1 := (rfl)

/-- One-based index formula for antisymmetric generators (Eq. (9b)): `n^2 - 2*(n - m)`. -/
def asymmOneBased (m n : ℕ) : ℕ := n ^ 2 - 2 * (n - m)

/-- Definitional formula for `asymmOneBased`. -/
theorem asymmOneBased_def (m n : ℕ) : asymmOneBased m n = n ^ 2 - 2 * (n - m) := (rfl)

/-- One-based index formula for diagonal Cartan generators (Eq. (9c)): `n^2 - 1`. -/
def diagOneBased (n : ℕ) : ℕ := n ^ 2 - 1

/-- Definitional formula for `diagOneBased`. -/
theorem diagOneBased_def (n : ℕ) : diagOneBased n = n ^ 2 - 1 := (rfl)

/-- For `1 ≤ m < n`, `symmOneBased m n` casts to `n^2 + 2*(m - n) - 1` in `ℤ` (Eq. (9a)). -/
theorem coe_symmOneBased {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (symmOneBased m n : ℤ) = (n : ℤ) ^ 2 + 2 * ((m : ℤ) - (n : ℤ)) - 1 := by
  have hn2 : 2 ≤ n := by omega
  have h1 : 2 * (n - m) ≤ n ^ 2 := by nlinarith [show n - m ≤ n by omega]
  have h2 : 1 ≤ n ^ 2 - 2 * (n - m) := by
    have : 2 * (n - m) + 1 ≤ n ^ 2 := by nlinarith [show n - m + 1 ≤ n by omega]
    omega
  rw [symmOneBased_def, Nat.cast_sub h2, Nat.cast_sub h1]
  push_cast [show m ≤ n by omega]
  ring

/-- For `1 ≤ m < n`, `asymmOneBased m n` casts to `n^2 + 2*(m - n)` in `ℤ` (Eq. (9b)). -/
theorem coe_asymmOneBased {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (asymmOneBased m n : ℤ) = (n : ℤ) ^ 2 + 2 * ((m : ℤ) - (n : ℤ)) := by
  have hn2 : 2 ≤ n := by omega
  have h1 : 2 * (n - m) ≤ n ^ 2 := by nlinarith [show n - m ≤ n by omega]
  rw [asymmOneBased_def, Nat.cast_sub h1]
  push_cast [show m ≤ n by omega]
  ring

/-- For `1 ≤ n`, `diagOneBased n` casts to `n^2 - 1` in `ℤ` (Eq. (9c)). -/
theorem coe_diagOneBased {n : ℕ} (hn : 1 ≤ n) :
    (diagOneBased n : ℤ) = (n : ℤ) ^ 2 - 1 := by
  have h1 : 1 ≤ n ^ 2 := by nlinarith
  rw [diagOneBased_def, Nat.cast_sub h1]
  push_cast
  ring

private lemma symmOneBased_succ (m₀ n₀ : ℕ) (h : m₀ < n₀) :
    symmOneBased (m₀ + 1) (n₀ + 1) = n₀ ^ 2 + 2 * m₀ := by
  have hc := coe_symmOneBased (m := m₀ + 1) (n := n₀ + 1) (by omega) (by omega)
  zify
  rw [hc]
  push_cast
  ring

private lemma asymmOneBased_succ (m₀ n₀ : ℕ) (h : m₀ < n₀) :
    asymmOneBased (m₀ + 1) (n₀ + 1) = n₀ ^ 2 + 2 * m₀ + 1 := by
  have hc := coe_asymmOneBased (m := m₀ + 1) (n := n₀ + 1) (by omega) (by omega)
  zify
  rw [hc]
  push_cast
  ring

private lemma diagOneBased_succ (n₀ : ℕ) :
    diagOneBased (n₀ + 1) = n₀ ^ 2 + 2 * n₀ := by
  have hc := coe_diagOneBased (n := n₀ + 1) (by omega)
  zify
  rw [hc]
  push_cast
  ring

private def toOneBased {N : ℕ} (α : GellMannLabel N) : {i : ℕ // 1 ≤ i ∧ i ≤ N ^ 2 - 1} :=
  match α with
  | .symm m n h => ⟨symmOneBased (m.val + 1) (n.val + 1), by
      rw [symmOneBased_succ m.val n.val h]
      have hn1 : 1 ≤ n.val := by omega
      have hn1sq : 1 ≤ n.val ^ 2 := by nlinarith
      have hN : (n.val + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left n.isLt 2
      have hsq : (n.val + 1) ^ 2 = n.val ^ 2 + 2 * n.val + 1 := by ring
      refine ⟨by omega, by omega⟩⟩
  | .asymm m n h => ⟨asymmOneBased (m.val + 1) (n.val + 1), by
      rw [asymmOneBased_succ m.val n.val h]
      have hN : (n.val + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left n.isLt 2
      have hsq : (n.val + 1) ^ 2 = n.val ^ 2 + 2 * n.val + 1 := by ring
      refine ⟨by omega, by omega⟩⟩
  | .diag n hn => ⟨diagOneBased (n.val + 1), by
      rw [diagOneBased_succ n.val]
      have hn1sq : 1 ≤ n.val ^ 2 := by nlinarith
      have hN : (n.val + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left n.isLt 2
      have hsq : (n.val + 1) ^ 2 = n.val ^ 2 + 2 * n.val + 1 := by ring
      refine ⟨by omega, by omega⟩⟩

private def ofOneBased {N : ℕ} (x : {i : ℕ // 1 ≤ i ∧ i ≤ N ^ 2 - 1}) : GellMannLabel N :=
  let i := x.1
  if hsq : i + 1 = Nat.sqrt (i + 1) ^ 2 then
    let r := Nat.sqrt (i + 1)
    have hr2 : 2 ≤ r := by
      have : 2 ≤ r ^ 2 := by rw [← hsq]; exact Nat.succ_le_succ x.2.1
      nlinarith
    have hrN : r ≤ N := by
      have hNpos : 1 ≤ N ^ 2 := by
        by_contra h0
        have := x.2.1; have := x.2.2; omega
      have hN1 : r ^ 2 ≤ N ^ 2 := by rw [← hsq]; have := x.2.2; omega
      by_contra hc
      have hlt : N + 1 ≤ r := not_le.mp hc
      have : N ^ 2 < r ^ 2 := by nlinarith
      omega
    .diag ⟨r - 1, by omega⟩ (by change 0 < r - 1; omega)
  else
    let n₀ := Nat.sqrt i
    have hle : n₀ ^ 2 ≤ i := Nat.sqrt_le' i
    have hlt : i < (n₀ + 1) ^ 2 := Nat.lt_succ_sqrt' i
    have hneq : i + 1 ≠ (n₀ + 1) ^ 2 := by
      intro hc
      have hsqrt : Nat.sqrt (i + 1) = n₀ + 1 := by rw [hc, Nat.sqrt_eq']
      exact hsq (by rw [hsqrt, hc])
    have hn₀_pos : 1 ≤ n₀ := by
      have := x.2.1
      nlinarith
    have hn₀_lt : n₀ < N := by
      have hNpos : 1 ≤ N ^ 2 := by
        by_contra h0
        have := x.2.1; have := x.2.2; omega
      have hltN : n₀ ^ 2 < N ^ 2 := by have := x.2.2; omega
      by_contra hc
      have : N ^ 2 ≤ n₀ ^ 2 := Nat.pow_le_pow_left (not_lt.mp hc) 2
      omega
    let off := i - n₀ ^ 2
    have hsq_eq : (n₀ + 1) ^ 2 = n₀ ^ 2 + 2 * n₀ + 1 := by ring
    have hoff : off < 2 * n₀ := by omega
    let m₀ := off / 2
    have hm₀ : m₀ < n₀ := by omega
    if hev : off % 2 = 0 then
      .symm ⟨m₀, lt_trans hm₀ hn₀_lt⟩ ⟨n₀, hn₀_lt⟩ hm₀
    else
      .asymm ⟨m₀, lt_trans hm₀ hn₀_lt⟩ ⟨n₀, hn₀_lt⟩ hm₀

private lemma symm_eq_of_val {N : ℕ} {a b c d : Fin N} (hab : a < b) (hcd : c < d)
    (ha : a.val = c.val) (hb : b.val = d.val) :
    GellMannLabel.symm a b hab = GellMannLabel.symm c d hcd := by
  obtain rfl := Fin.ext ha
  obtain rfl := Fin.ext hb
  rfl

private lemma asymm_eq_of_val {N : ℕ} {a b c d : Fin N} (hab : a < b) (hcd : c < d)
    (ha : a.val = c.val) (hb : b.val = d.val) :
    GellMannLabel.asymm a b hab = GellMannLabel.asymm c d hcd := by
  obtain rfl := Fin.ext ha
  obtain rfl := Fin.ext hb
  rfl

private lemma diag_eq_of_val {N : ℕ} {a b : Fin N} (ha : 0 < a.val) (hb : 0 < b.val)
    (h : a.val = b.val) : GellMannLabel.diag a ha = GellMannLabel.diag b hb := by
  obtain rfl := Fin.ext h
  rfl

/-- Explicit bijection between `GellMannLabel N` and `{1, ..., N^2 - 1}` given by Eqs. (9a)–(9c). -/
def labelEquivOneBased (N : ℕ) : GellMannLabel N ≃ {i : ℕ // 1 ≤ i ∧ i ≤ N ^ 2 - 1} where
  toFun := toOneBased
  invFun := ofOneBased
  left_inv α := by
    cases α with
    | symm m n h =>
      have himp : symmOneBased (m.val + 1) (n.val + 1) + 1 ≠
          Nat.sqrt (symmOneBased (m.val + 1) (n.val + 1) + 1) ^ 2 := by
        rw [symmOneBased_succ m.val n.val h]
        intro hc
        have hlt1 : n.val ^ 2 < n.val ^ 2 + 2 * m.val + 1 := by omega
        have hlt2 : n.val ^ 2 + 2 * m.val + 1 < (n.val + 1) ^ 2 := by
          have : (n.val + 1) ^ 2 = n.val ^ 2 + 2 * n.val + 1 := by ring
          omega
        exact Nat.not_exists_sq' hlt1 hlt2 ⟨_, hc.symm⟩
      have hsqrt : Nat.sqrt (symmOneBased (m.val + 1) (n.val + 1)) = n.val := by
        rw [symmOneBased_succ m.val n.val h]
        symm
        rw [Nat.eq_sqrt']
        have : (n.val + 1) ^ 2 = n.val ^ 2 + 2 * n.val + 1 := by ring
        exact ⟨by omega, by omega⟩
      have hoff : symmOneBased (m.val + 1) (n.val + 1) -
          Nat.sqrt (symmOneBased (m.val + 1) (n.val + 1)) ^ 2 = 2 * m.val := by
        rw [hsqrt, symmOneBased_succ m.val n.val h]; omega
      have hev : (symmOneBased (m.val + 1) (n.val + 1) -
          Nat.sqrt (symmOneBased (m.val + 1) (n.val + 1)) ^ 2) % 2 = 0 := by
        rw [hoff]; omega
      dsimp only [toOneBased, ofOneBased]
      rw [dite_eq_right_of_eq_false (eq_false himp), dite_eq_left_of_eq_true (eq_true hev)]
      exact symm_eq_of_val _ h (by dsimp only; rw [hoff]; omega) hsqrt
    | asymm m n h =>
      have himp : asymmOneBased (m.val + 1) (n.val + 1) + 1 ≠
          Nat.sqrt (asymmOneBased (m.val + 1) (n.val + 1) + 1) ^ 2 := by
        rw [asymmOneBased_succ m.val n.val h]
        intro hc
        have hlt1 : n.val ^ 2 < n.val ^ 2 + 2 * m.val + 1 + 1 := by omega
        have hlt2 : n.val ^ 2 + 2 * m.val + 1 + 1 < (n.val + 1) ^ 2 := by
          have : (n.val + 1) ^ 2 = n.val ^ 2 + 2 * n.val + 1 := by ring
          omega
        exact Nat.not_exists_sq' hlt1 hlt2 ⟨_, hc.symm⟩
      have hsqrt : Nat.sqrt (asymmOneBased (m.val + 1) (n.val + 1)) = n.val := by
        rw [asymmOneBased_succ m.val n.val h]
        symm
        rw [Nat.eq_sqrt']
        have : (n.val + 1) ^ 2 = n.val ^ 2 + 2 * n.val + 1 := by ring
        exact ⟨by omega, by omega⟩
      have hoff : asymmOneBased (m.val + 1) (n.val + 1) -
          Nat.sqrt (asymmOneBased (m.val + 1) (n.val + 1)) ^ 2 = 2 * m.val + 1 := by
        rw [hsqrt, asymmOneBased_succ m.val n.val h]; omega
      have hodd : (asymmOneBased (m.val + 1) (n.val + 1) -
          Nat.sqrt (asymmOneBased (m.val + 1) (n.val + 1)) ^ 2) % 2 ≠ 0 := by
        rw [hoff]; omega
      dsimp only [toOneBased, ofOneBased]
      rw [dite_eq_right_of_eq_false (eq_false himp), dite_eq_right_of_eq_false (eq_false hodd)]
      exact asymm_eq_of_val _ h (by dsimp only; rw [hoff]; omega) hsqrt
    | diag n hn =>
      have hsq : diagOneBased (n.val + 1) + 1 =
          Nat.sqrt (diagOneBased (n.val + 1) + 1) ^ 2 := by
        rw [diagOneBased_succ n.val]
        have hid : n.val ^ 2 + 2 * n.val + 1 = (n.val + 1) ^ 2 := by ring
        rw [hid, Nat.sqrt_eq']
      have hsqrt : Nat.sqrt (diagOneBased (n.val + 1) + 1) = n.val + 1 := by
        rw [diagOneBased_succ n.val]
        have hid : n.val ^ 2 + 2 * n.val + 1 = (n.val + 1) ^ 2 := by ring
        rw [hid, Nat.sqrt_eq']
      dsimp only [toOneBased, ofOneBased]
      rw [dite_eq_left_of_eq_true (eq_true hsq)]
      exact diag_eq_of_val _ hn (by dsimp only; rw [hsqrt]; omega)
  right_inv x := by
    rcases x with ⟨i, hi1, hiN⟩
    dsimp only [toOneBased, ofOneBased]
    split_ifs with hsq hev
    · ext
      dsimp only
      rw [diagOneBased_def]
      have hr2 : 2 ≤ Nat.sqrt (i + 1) := by
        have : 2 ≤ Nat.sqrt (i + 1) ^ 2 := by rw [← hsq]; exact Nat.succ_le_succ hi1
        nlinarith
      have hid : Nat.sqrt (i + 1) - 1 + 1 = Nat.sqrt (i + 1) := Nat.sub_add_cancel (by omega)
      rw [hid, ← hsq]
      omega
    · set n₀ := Nat.sqrt i
      set off := i - n₀ ^ 2
      have hle : n₀ ^ 2 ≤ i := Nat.sqrt_le' i
      have hlt : i < (n₀ + 1) ^ 2 := Nat.lt_succ_sqrt' i
      have hneq : i + 1 ≠ (n₀ + 1) ^ 2 := fun hc ↦ by
        have hsqrt : Nat.sqrt (i + 1) = n₀ + 1 := by rw [hc, Nat.sqrt_eq']
        exact hsq (by rw [hsqrt, hc])
      have hsq_eq : (n₀ + 1) ^ 2 = n₀ ^ 2 + 2 * n₀ + 1 := by ring
      have hoff : off < 2 * n₀ := by omega
      ext
      dsimp only
      rw [symmOneBased_succ (off / 2) n₀ (by omega)]
      omega
    · set n₀ := Nat.sqrt i
      set off := i - n₀ ^ 2
      have hle : n₀ ^ 2 ≤ i := Nat.sqrt_le' i
      have hlt : i < (n₀ + 1) ^ 2 := Nat.lt_succ_sqrt' i
      have hneq : i + 1 ≠ (n₀ + 1) ^ 2 := fun hc ↦ by
        have hsqrt : Nat.sqrt (i + 1) = n₀ + 1 := by rw [hc, Nat.sqrt_eq']
        exact hsq (by rw [hsqrt, hc])
      have hsq_eq : (n₀ + 1) ^ 2 = n₀ ^ 2 + 2 * n₀ + 1 := by ring
      have hoff : off < 2 * n₀ := by omega
      ext
      dsimp only
      rw [asymmOneBased_succ (off / 2) n₀ (by omega)]
      omega

/-- Value of `labelEquivOneBased` on a symmetric label (Eq. (9a)). -/
@[simp]
theorem labelEquivOneBased_symm {N : ℕ} {m n : Fin N} (h : m < n) :
    (labelEquivOneBased N (.symm m n h)).val = symmOneBased (m.val + 1) (n.val + 1) :=
  (rfl)

/-- Value of `labelEquivOneBased` on an antisymmetric label (Eq. (9b)). -/
@[simp]
theorem labelEquivOneBased_asymm {N : ℕ} {m n : Fin N} (h : m < n) :
    (labelEquivOneBased N (.asymm m n h)).val = asymmOneBased (m.val + 1) (n.val + 1) :=
  (rfl)

/-- Value of `labelEquivOneBased` on a diagonal label (Eq. (9c)). -/
@[simp]
theorem labelEquivOneBased_diag {N : ℕ} {n : Fin N} (hn : 0 < n.val) :
    (labelEquivOneBased N (.diag n hn)).val = diagOneBased (n.val + 1) :=
  (rfl)

/-! ### Recursive Embedding $\mathfrak{su}(N) \hookrightarrow \mathfrak{su}(N + 1)$ (Footnote 2) -/

/-- Canonical recursive label inclusion `GellMannLabel N → GellMannLabel (N + 1)`
(Footnote 2 of `main.tex:165`). -/
def embedLabel {N : ℕ} : GellMannLabel N → GellMannLabel (N + 1)
  | .symm m n h => .symm m.castSucc n.castSucc h
  | .asymm m n h => .asymm m.castSucc n.castSucc h
  | .diag n hn => .diag n.castSucc hn

/-- Definitional action of `embedLabel` on symmetric labels. -/
@[simp]
theorem embedLabel_symm {N : ℕ} {m n : Fin N} (h : m < n) :
    embedLabel (.symm m n h) = .symm m.castSucc n.castSucc h := (rfl)

/-- Definitional action of `embedLabel` on antisymmetric labels. -/
@[simp]
theorem embedLabel_asymm {N : ℕ} {m n : Fin N} (h : m < n) :
    embedLabel (.asymm m n h) = .asymm m.castSucc n.castSucc h := (rfl)

/-- Definitional action of `embedLabel` on diagonal labels. -/
@[simp]
theorem embedLabel_diag {N : ℕ} {n : Fin N} (hn : 0 < n.val) :
    embedLabel (.diag n hn) = .diag n.castSucc hn := (rfl)

/-- `embedLabel` is injective. -/
theorem embedLabel_injective {N : ℕ} : Function.Injective (embedLabel (N := N)) := by
  intro α β h
  cases α with
  | symm m n hmn =>
    cases β with
    | symm m' n' hmn' =>
      rw [embedLabel_symm, embedLabel_symm, GellMannLabel.symm.injEq] at h
      rcases h with ⟨hm, hn⟩
      obtain rfl := Fin.castSucc_inj.mp hm
      obtain rfl := Fin.castSucc_inj.mp hn
      rfl
    | asymm _ _ _ => cases h
    | diag _ _ => cases h
  | asymm m n hmn =>
    cases β with
    | symm _ _ _ => cases h
    | asymm m' n' hmn' =>
      rw [embedLabel_asymm, embedLabel_asymm, GellMannLabel.asymm.injEq] at h
      rcases h with ⟨hm, hn⟩
      obtain rfl := Fin.castSucc_inj.mp hm
      obtain rfl := Fin.castSucc_inj.mp hn
      rfl
    | diag _ _ => cases h
  | diag n hn =>
    cases β with
    | symm _ _ _ => cases h
    | asymm _ _ _ => cases h
    | diag n' hn' =>
      rw [embedLabel_diag, embedLabel_diag, GellMannLabel.diag.injEq] at h
      obtain rfl := Fin.castSucc_inj.mp h
      rfl

/-- `embedLabel` preserves the one-based index in `{1, ..., N^2 - 1}` (Footnote 2). -/
theorem oneBased_embedLabel {N : ℕ} (α : GellMannLabel N) :
    (labelEquivOneBased (N + 1) (embedLabel α)).val = (labelEquivOneBased N α).val := by
  cases α <;> rfl

/-- In `GellMannLabel (N + 1)`, the new layer `{N^2, ..., (N+1)^2 - 1}` consists of alternating
`S_{m, N+1}` and `A_{m, N+1}` followed by `D_{N+1}` (Footnote 2). -/
theorem oneBased_newLayer {N : ℕ} (hN : 0 < N) :
    (∀ m : Fin N,
      (labelEquivOneBased (N + 1) (.symm m.castSucc (Fin.last N) m.isLt)).val =
        N ^ 2 + 2 * m.val) ∧
    (∀ m : Fin N,
      (labelEquivOneBased (N + 1) (.asymm m.castSucc (Fin.last N) m.isLt)).val =
        N ^ 2 + 2 * m.val + 1) ∧
    (labelEquivOneBased (N + 1) (.diag (Fin.last N) hN)).val = (N + 1) ^ 2 - 1 := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, ?_⟩
  · simpa using symmOneBased_succ m.val N m.isLt
  · simpa using asymmOneBased_succ m.val N m.isLt
  · rfl

/-- Zero-padding of an `N × N` complex matrix to `(N + 1) × (N + 1)` by appending a zero row and
zero column (Footnote 2). -/
def padMatrixZero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j ↦
    if hi : i.val < N then if hj : j.val < N then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

/-- Evaluation of `padMatrixZero` on embedded indices `(i.castSucc, j.castSucc)`. -/
@[simp]
theorem padMatrixZero_castSucc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    padMatrixZero A i.castSucc j.castSucc = A i j := by
  simp [padMatrixZero, i.isLt, j.isLt]

/-- Evaluation of `padMatrixZero` on the appended row `Fin.last N`. -/
@[simp]
theorem padMatrixZero_last_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (j : Fin (N + 1)) :
    padMatrixZero A (Fin.last N) j = 0 := by
  simp [padMatrixZero]

/-- Evaluation of `padMatrixZero` on the appended column `Fin.last N`. -/
@[simp]
theorem padMatrixZero_last_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i : Fin (N + 1)) :
    padMatrixZero A i (Fin.last N) = 0 := by
  simp [padMatrixZero]

/-- Entrywise evaluation of `padMatrixZero`. -/
theorem padMatrixZero_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin (N + 1)) :
    padMatrixZero A i j =
      if hi : i.val < N then if hj : j.val < N then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 :=
  (rfl)

private lemma padMatrixZero_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    padMatrixZero (A + B) = padMatrixZero A + padMatrixZero B := by
  ext i j
  rw [Matrix.add_apply, padMatrixZero_apply, padMatrixZero_apply, padMatrixZero_apply]
  split_ifs <;> simp

private lemma padMatrixZero_smul {N : ℕ} (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    padMatrixZero (r • A) = r • padMatrixZero A := by
  ext i j
  rw [Matrix.smul_apply, padMatrixZero_apply, padMatrixZero_apply]
  split_ifs <;> simp

private lemma padMatrixZero_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    padMatrixZero (A * B) = padMatrixZero A * padMatrixZero B := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun j' ↦ ?_) j) i
  · rw [padMatrixZero_last_left]
    simp [Matrix.mul_apply, padMatrixZero_last_left]
  · rw [padMatrixZero_last_right]
    simp [Matrix.mul_apply, padMatrixZero_last_right]
  · rw [padMatrixZero_castSucc, Matrix.mul_apply]
    conv_rhs =>
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, padMatrixZero_last_right,
        padMatrixZero_last_left, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [padMatrixZero_castSucc, padMatrixZero_castSucc]

private lemma padMatrixZero_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (padMatrixZero A)ᴴ = padMatrixZero Aᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, padMatrixZero_apply, padMatrixZero_apply]
  split_ifs <;> simp [Matrix.conjTranspose_apply]

private lemma trace_padMatrixZero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (padMatrixZero A).trace = A.trace := by
  change (∑ i : Fin (N + 1), padMatrixZero A i i) = ∑ i : Fin N, A i i
  rw [Fin.sum_univ_castSucc, padMatrixZero_last_left, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ padMatrixZero_castSucc A i i

/-- Every embedded generator `T_{embedLabel α}` equals `padMatrixZero T_α`. -/
theorem gellMannGenerator_embedLabel {N : ℕ} (α : GellMannLabel N) :
    gellMannGenerator (embedLabel α) = padMatrixZero (gellMannGenerator α) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun j' ↦ ?_) j) i
  · rw [padMatrixZero_last_left]
    cases α with
    | symm m n h => simp [(Fin.castSucc_lt_last m).ne', (Fin.castSucc_lt_last n).ne']
    | asymm m n h => simp [(Fin.castSucc_lt_last m).ne', (Fin.castSucc_lt_last n).ne']
    | diag n hn => simp [(Fin.castSucc_lt_last n).ne']
  · rw [padMatrixZero_last_right]
    cases α with
    | symm m n h => simp [(Fin.castSucc_lt_last m).ne', (Fin.castSucc_lt_last n).ne']
    | asymm m n h => simp [(Fin.castSucc_lt_last m).ne', (Fin.castSucc_lt_last n).ne']
    | diag n hn => simp
  · rw [padMatrixZero_castSucc]
    cases α with
    | symm m n h => simp [gellMannGenerator_symm_apply, Fin.castSucc_inj]
    | asymm m n h => simp [gellMannGenerator_asymm_apply, Fin.castSucc_inj]
    | diag n hn => simp [gellMannGenerator_diag_apply, Fin.castSucc_inj]

/-- Recursive Lie algebra embedding $\mathfrak{su}(N) \hookrightarrow \mathfrak{su}(N+1)$
by appending a zero row and column (Footnote 2). -/
noncomputable def suEmbedLieHom (N : ℕ) : su (Fin N) →ₗ⁅ℝ⁆ su (Fin (N + 1)) where
  toFun A := ⟨padMatrixZero (A : Matrix (Fin N) (Fin N) ℂ), by
    rw [mem_su]
    refine ⟨?_, ?_⟩
    · rw [padMatrixZero_conjTranspose, conjTranspose_eq_neg_of_mem_su A.2]
      ext i j; rw [Matrix.neg_apply, padMatrixZero_apply, padMatrixZero_apply]; split_ifs <;> simp
    · rw [trace_padMatrixZero, trace_eq_zero_of_mem_su A.2]⟩
  map_add' A B := Subtype.ext (padMatrixZero_add A.1 B.1)
  map_smul' r A := Subtype.ext (padMatrixZero_smul r A.1)
  map_lie' {A B} := Subtype.ext (by
    change padMatrixZero (A.1 * B.1 - B.1 * A.1) =
      padMatrixZero A.1 * padMatrixZero B.1 - padMatrixZero B.1 * padMatrixZero A.1
    rw [show A.1 * B.1 - B.1 * A.1 = A.1 * B.1 + (-1 : ℝ) • (B.1 * A.1) by
      ext i j; simp; ring]
    rw [padMatrixZero_add, padMatrixZero_smul, padMatrixZero_mul, padMatrixZero_mul]
    ext i j; simp; ring)

/-- Underlying matrix of `suEmbedLieHom N A`. -/
@[simp]
theorem coe_suEmbedLieHom {N : ℕ} (A : su (Fin N)) :
    (suEmbedLieHom N A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) =
      padMatrixZero (A : Matrix (Fin N) (Fin N) ℂ) :=
  (rfl)

/-- `suEmbedLieHom` sends `gellMannSu α` to `gellMannSu (embedLabel α)`. -/
theorem suEmbedLieHom_gellMannSu {N : ℕ} (α : GellMannLabel N) :
    suEmbedLieHom N (gellMannSu α) = gellMannSu (embedLabel α) := by
  apply Subtype.ext
  rw [coe_suEmbedLieHom, coe_gellMannSu, coe_gellMannSu, gellMannGenerator_embedLabel]
  ext i j
  simp only [padMatrixZero_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

end Papers.arxiv_2108_07219
