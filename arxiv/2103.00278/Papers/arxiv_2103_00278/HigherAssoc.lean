module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili,
   "Right-cancellable protomodular algebras", arXiv:2103.00278 (v1),
   https://arxiv.org/abs/2103.00278. Original paper copyright (c) 2021 Dali Zangurashvili,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Order.Heyting.Semilattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.SymmDiff
public import Papers.arxiv_2103_00278.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Higher Associativity Conditions and Canonical Protomodular Algebras

Higher associativity conditions on `(n + 1)`-ary operations and canonical examples of protomodular
algebras, following Section 2 of Dali Zangurashvili, *Right-cancellable protomodular algebras*
(`arXiv:2103.00278v1`):

- **Higher associativity**: `1`-associativity (`shiftApply`, `IsOneAssocOp`,
  `ProtomodularAlgebra.IsOneAssoc`), `2`-associativity / consociativity (`IsConsociativeOp`,
  `ProtomodularAlgebra.IsConsociative`), equivalence for `n = 1`, the ternary implication
  `IsOneAssocOp.isAssocMalcev` (`n = 2`), and all five separating witnesses on `ℤ` and `Bool`
  showing no other implications hold among `IsAssocMalcev`, `IsOneAssocOp`, and `IsConsociativeOp`.
- **Canonical protomodular algebra examples**: groups (`ProtomodularAlgebra.ofGroup`), Boolean
  algebras via symmetric difference (`ProtomodularAlgebra.ofBooleanAlgebraGroup`) and via the
  `2`-ary consociative lattice terms (`ProtomodularAlgebra.ofBooleanAlgebra`), loops
  (`LeftSemiloop.ofLoop`, `ProtomodularAlgebra.ofLoop`), Heyting semi-lattices
  (`HeytingSemilattice`, including join-free infinite Heyting semi-lattices as well as generalized
  Heyting algebras and Heyting algebras via `HeytingSemilattice.instOfGeneralizedHeytingAlgebra`,
  giving `ProtomodularAlgebra.ofHeytingSemilattice`), and generalized Boolean algebras / locally
  Boolean distributive lattices (`ProtomodularAlgebra.ofGeneralizedBooleanAlgebra`).

## Main declarations

- `Papers.«arxiv-2103.00278».shiftApply`, `Papers.«arxiv-2103.00278».IsOneAssocOp`,
  `Papers.«arxiv-2103.00278».IsOneAssocOp.apply_last_eq_apply_zero`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.IsOneAssoc`,
  `Papers.«arxiv-2103.00278».IsConsociativeOp`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.IsConsociative`,
  `Papers.«arxiv-2103.00278».IsOneAssocOp.isAssocMalcev`.
- `Papers.«arxiv-2103.00278».exists_isAssocMalcev_not_isOneAssocOp`,
  `Papers.«arxiv-2103.00278».exists_isAssocMalcev_not_isConsociativeOp`,
  `Papers.«arxiv-2103.00278».exists_isOneAssocOp_not_isConsociativeOp`,
  `Papers.«arxiv-2103.00278».exists_isConsociativeOp_not_isAssocMalcev`,
  `Papers.«arxiv-2103.00278».exists_isConsociativeOp_not_isOneAssocOp`.
- `Papers.«arxiv-2103.00278».ProtomodularAlgebra.ofGroup`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.isStrict_ofGroup`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.ofBooleanAlgebraGroup`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.isStrict_ofBooleanAlgebraGroup`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.ofBooleanAlgebra`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.isConsociative_ofBooleanAlgebra`,
  `Papers.«arxiv-2103.00278».LeftSemiloop.ofLoop`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.ofLoop`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.isStrict_ofLoop`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.ofHeytingSemilattice`,
  `Papers.«arxiv-2103.00278».ProtomodularAlgebra.ofGeneralizedBooleanAlgebra`.

## Source correspondence

`arXiv:2103.00278v1`:

- Section 2, ll. 183–198 and eq. (2.10): `shiftApply`, `IsOneAssocOp`,
  `ProtomodularAlgebra.IsOneAssoc`, `IsConsociativeOp`, `ProtomodularAlgebra.IsConsociative`,
  `IsOneAssocOp.isAssocMalcev`, and the five non-implication witnesses on `ℤ` and `Bool`.
- Section 2, eqs. (2.3)–(2.7) and ll. 132–157: `ProtomodularAlgebra.ofGroup`,
  `ProtomodularAlgebra.ofBooleanAlgebraGroup`, `ProtomodularAlgebra.ofBooleanAlgebra`,
  `LeftSemiloop.ofLoop`, `ProtomodularAlgebra.ofLoop`,
  `ProtomodularAlgebra.ofHeytingSemilattice`, `ProtomodularAlgebra.ofGeneralizedBooleanAlgebra`.
-/

public section

namespace Papers.arxiv_2103_00278

attribute [local simp, local grind =] ProtomodularAlgebra.alpha_self
attribute [local simp] ProtomodularAlgebra.theta_alpha
attribute [local simp, local grind =] LeftSemiloop.div_self LeftSemiloop.div_mul_cancel
attribute [local simp, local grind =] RightSemiloop.ldiv_self RightSemiloop.mul_ldiv_cancel
/-! ### 1. 1-Associativity, 2-Associativity (Consociativity), and Ternary Comparison -/

/-- Shifts the inner `(n + 1)`-ary application of `θ` to position `k : Fin (n + 1)` inside a
`(2 * n + 1)`-tuple `x`. -/
@[expose] def shiftApply {n : ℕ} {A : Type*} (θ : (Fin n → A) → A → A) (k : Fin (n + 1))
    (x : Fin (2 * n + 1) → A) : A :=
  θ (fun j : Fin n ↦
      if _ : j.val < k.val then x ⟨j.val, by omega⟩
      else if _ : j.val = k.val then
        θ (fun i : Fin n ↦ x ⟨k.val + i.val, by omega⟩) (x ⟨k.val + n, by omega⟩)
      else x ⟨j.val + n, by omega⟩)
    (if _ : k.val = n then
      θ (fun i : Fin n ↦ x ⟨k.val + i.val, by omega⟩) (x ⟨k.val + n, by omega⟩)
    else x ⟨2 * n, by omega⟩)

/-- Definitional unfolding of `shiftApply`. -/
theorem shiftApply_def {n : ℕ} {A : Type*} (θ : (Fin n → A) → A → A) (k : Fin (n + 1))
    (x : Fin (2 * n + 1) → A) :
    shiftApply θ k x =
      θ (fun j : Fin n ↦
          if _ : j.val < k.val then x ⟨j.val, by omega⟩
          else if _ : j.val = k.val then
            θ (fun i : Fin n ↦ x ⟨k.val + i.val, by omega⟩) (x ⟨k.val + n, by omega⟩)
          else x ⟨j.val + n, by omega⟩)
        (if _ : k.val = n then
          θ (fun i : Fin n ↦ x ⟨k.val + i.val, by omega⟩) (x ⟨k.val + n, by omega⟩)
        else x ⟨2 * n, by omega⟩) := by rfl

/-- Evaluation of `shiftApply θ (Fin.last n) x`: inner `θ` sits in the last argument slot. -/
@[simp, grind =] theorem shiftApply_last {n : ℕ} {A : Type*} (θ : (Fin n → A) → A → A)
    (x : Fin (2 * n + 1) → A) :
    shiftApply θ (Fin.last n) x =
      θ (fun j : Fin n ↦ x ⟨j.val, by omega⟩)
        (θ (fun i : Fin n ↦ x ⟨n + i.val, by omega⟩) (x ⟨2 * n, by omega⟩)) := by
  rw [shiftApply_def]; have hk : (Fin.last n).val = n := Fin.val_last n; congr 1
  · funext j; have hj : j.val < (Fin.last n).val := by rw [hk]; exact j.isLt
    simp only [hj, ↓reduceDIte]
  · simp only [hk, ↓reduceDIte]; congr 1; apply congrArg x; apply Fin.ext; dsimp only; omega

/-- Evaluation of `shiftApply θ 0 x` when `1 ≤ n`: the inner `θ` sits in slot `0`. -/
theorem shiftApply_zero {n : ℕ} (hn : 1 ≤ n) {A : Type*} (θ : (Fin n → A) → A → A)
    (x : Fin (2 * n + 1) → A) :
    shiftApply θ 0 x =
      θ (fun j : Fin n ↦
          if j.val = 0 then θ (fun i : Fin n ↦ x ⟨i.val, by omega⟩) (x ⟨n, by omega⟩)
          else x ⟨j.val + n, by omega⟩)
        (x ⟨2 * n, by omega⟩) := by
  rw [shiftApply_def]
  have h0 : (0 : Fin (n + 1)).val = 0 := Fin.val_zero (n + 1)
  have hne : (0 : Fin (n + 1)).val ≠ n := by rw [h0]; omega
  congr 1
  · funext j; have hnlt : ¬ j.val < 0 := Nat.not_lt_zero j.val
    simp only [h0, hnlt, ↓reduceDIte]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, ↓reduceIte]; congr 1
      · funext i; apply congrArg x; apply Fin.ext; dsimp only; omega
      · apply congrArg x; apply Fin.ext; dsimp only; omega
    · simp only [hj0, ↓reduceDIte, ↓reduceIte]
  · simp only [hne, ↓reduceDIte]

/-- An `(n + 1)`-ary operation `θ` is *`1`-associative* if shifting the inner `θ` preserves
`shiftApply θ k x`. -/
@[expose] def IsOneAssocOp {n : ℕ} {A : Type*} (θ : (Fin n → A) → A → A) : Prop :=
  ∀ (k : Fin (n + 1)) (x : Fin (2 * n + 1) → A), shiftApply θ k x = shiftApply θ (Fin.last n) x

/-- Definitional unfolding of `IsOneAssocOp`. -/
theorem isOneAssocOp_def {n : ℕ} {A : Type*} (θ : (Fin n → A) → A → A) :
    IsOneAssocOp θ = ∀ (k : Fin (n + 1)) (x : Fin (2 * n + 1) → A),
      shiftApply θ k x = shiftApply θ (Fin.last n) x := by rfl

/-- Unfolding equivalence for `IsOneAssocOp`. -/
@[grind =] theorem isOneAssocOp_iff {n : ℕ} {A : Type*} {θ : (Fin n → A) → A → A} :
    IsOneAssocOp θ ↔ ∀ (k : Fin (n + 1)) (x : Fin (2 * n + 1) → A),
      shiftApply θ k x = shiftApply θ (Fin.last n) x := by exact Iff.rfl

/-- For `1 ≤ n`, a `1`-associative operation `θ` satisfies
`θ a (θ b c) = θ (fun j ↦ if j.val = 0 then θ a (b ⟨0, hn⟩) else b j) c`. -/
theorem IsOneAssocOp.apply_last_eq_apply_zero {n : ℕ} (hn : 1 ≤ n) {A : Type*}
    {θ : (Fin n → A) → A → A} (h : IsOneAssocOp θ) (a b : Fin n → A) (c : A) :
    θ a (θ b c) = θ (fun j : Fin n ↦ if j.val = 0 then θ a (b ⟨0, hn⟩) else b j) c := by
  let x : Fin (2 * n + 1) → A := fun k ↦
    if h1 : k.val < n then a ⟨k.val, h1⟩
    else if h2 : k.val < 2 * n then b ⟨k.val - n, by omega⟩ else c
  have ha : (fun j : Fin n ↦ x ⟨j.val, by omega⟩) = a := by
    funext j; simp only [x, j.isLt, ↓reduceDIte, Fin.eta]
  have hb : (fun i : Fin n ↦ x ⟨n + i.val, by omega⟩) = b := by
    funext i
    have hnlt : ¬ n + i.val < n := by omega
    have hlt2 : n + i.val < 2 * n := by omega
    simp only [x, hnlt, ↓reduceDIte, hlt2]; apply congrArg b; apply Fin.ext; dsimp only; omega
  have hc : x ⟨2 * n, by omega⟩ = c := by
    have hn1 : ¬ 2 * n < n := by omega
    have hn2 : ¬ 2 * n < 2 * n := Nat.lt_irrefl _
    simp only [x, hn1, ↓reduceDIte, hn2]
  have hlast : shiftApply θ (Fin.last n) x = θ a (θ b c) := by rw [shiftApply_last, ha, hb, hc]
  have hzero : shiftApply θ 0 x =
      θ (fun j : Fin n ↦ if j.val = 0 then θ a (b ⟨0, hn⟩) else b j) c := by
    have hb0 : x ⟨n, by omega⟩ = b ⟨0, hn⟩ := by
      have hn1 : ¬ n < n := Nat.lt_irrefl _
      have hn2 : n < 2 * n := by omega
      simp only [x, hn1, ↓reduceDIte, hn2]; apply congrArg b; apply Fin.ext; dsimp only; omega
    rw [shiftApply_zero hn, ha, hb0, hc]; congr 1; funext j
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
    · have hn1 : ¬ j.val + n < n := by omega
      have hn2 : j.val + n < 2 * n := by omega
      simp only [hj, ↓reduceIte, x, hn1, ↓reduceDIte, hn2]
      apply congrArg b; apply Fin.ext; dsimp only; omega
  rw [← hlast, ← hzero]; exact (isOneAssocOp_iff.mp h 0 x).symm

/-- A protomodular algebra is *`1`-associative* if its operation `theta` is `1`-associative. -/
@[expose] def ProtomodularAlgebra.IsOneAssoc (n : ℕ) (A : Type*) [ProtomodularAlgebra n A] :
    Prop :=
  IsOneAssocOp (ProtomodularAlgebra.theta (n := n) (A := A))

/-- Definitional unfolding of `ProtomodularAlgebra.IsOneAssoc`. -/
theorem ProtomodularAlgebra.isOneAssoc_def (n : ℕ) (A : Type*) [ProtomodularAlgebra n A] :
    ProtomodularAlgebra.IsOneAssoc n A =
      IsOneAssocOp (ProtomodularAlgebra.theta (n := n) (A := A)) := by rfl

/-- Unfolding equivalence for `ProtomodularAlgebra.IsOneAssoc`. -/
@[grind =] theorem ProtomodularAlgebra.isOneAssoc_iff (n : ℕ) (A : Type*)
    [ProtomodularAlgebra n A] :
    ProtomodularAlgebra.IsOneAssoc n A ↔
      IsOneAssocOp (ProtomodularAlgebra.theta (n := n) (A := A)) := by exact Iff.rfl

/-- An `(n + 1)`-ary operation `θ` is *`2`-associative* (or *consociative*) if
`θ a (θ b c) = θ (fun i ↦ θ a (b i)) c` for all `a, b, c`. -/
@[expose] def IsConsociativeOp {n : ℕ} {A : Type*} (θ : (Fin n → A) → A → A) : Prop :=
  ∀ (a b : Fin n → A) (c : A), θ a (θ b c) = θ (fun i ↦ θ a (b i)) c

/-- Definitional unfolding of `IsConsociativeOp`. -/
theorem isConsociativeOp_def {n : ℕ} {A : Type*} (θ : (Fin n → A) → A → A) :
    IsConsociativeOp θ = ∀ (a b : Fin n → A) (c : A), θ a (θ b c) = θ (fun i ↦ θ a (b i)) c := by
  rfl

/-- Unfolding equivalence for `IsConsociativeOp`. -/
@[grind =] theorem isConsociativeOp_iff {n : ℕ} {A : Type*} {θ : (Fin n → A) → A → A} :
    IsConsociativeOp θ ↔ ∀ (a b : Fin n → A) (c : A), θ a (θ b c) = θ (fun i ↦ θ a (b i)) c := by
  exact Iff.rfl

/-- A protomodular algebra is *`2`-associative* (or *consociative*) if `theta` is consociative. -/
@[expose] def ProtomodularAlgebra.IsConsociative (n : ℕ) (A : Type*) [ProtomodularAlgebra n A] :
    Prop :=
  IsConsociativeOp (ProtomodularAlgebra.theta (n := n) (A := A))

/-- Definitional unfolding of `ProtomodularAlgebra.IsConsociative`. -/
theorem ProtomodularAlgebra.isConsociative_def (n : ℕ) (A : Type*) [ProtomodularAlgebra n A] :
    ProtomodularAlgebra.IsConsociative n A =
      IsConsociativeOp (ProtomodularAlgebra.theta (n := n) (A := A)) := by rfl

/-- Unfolding equivalence for `ProtomodularAlgebra.IsConsociative`. -/
@[grind =] theorem ProtomodularAlgebra.isConsociative_iff (n : ℕ) (A : Type*)
    [ProtomodularAlgebra n A] :
    ProtomodularAlgebra.IsConsociative n A ↔
      IsConsociativeOp (ProtomodularAlgebra.theta (n := n) (A := A)) := by exact Iff.rfl

/-- For binary operations (`n = 1`), `1`-associativity and consociativity coincide. -/
theorem isOneAssocOp_one_iff_isConsociativeOp {A : Type*} (θ : (Fin 1 → A) → A → A) :
    IsOneAssocOp θ ↔ IsConsociativeOp θ := by
  rw [isOneAssocOp_iff, isConsociativeOp_iff]
  constructor
  · intro h a b c
    have h0 := h 0 ![a 0, b 0, c]
    have hlhs : shiftApply θ (Fin.last 1) ![a 0, b 0, c] = θ a (θ b c) := by
      rw [shiftApply_last]; congr 1
      · funext j; fin_cases j; rfl
      · congr 1; funext i; fin_cases i; rfl
    have hrhs : shiftApply θ 0 ![a 0, b 0, c] = θ (fun i ↦ θ a (b i)) c := by
      rw [shiftApply_zero (le_refl 1)]; congr 1
      · funext j; fin_cases j
        change θ (fun i ↦ ![a 0, b 0, c] ⟨i.val, by omega⟩) (![a 0, b 0, c] ⟨1, by omega⟩) =
          θ a (b 0)
        congr 1; funext i; fin_cases i; rfl
    exact hlhs.symm.trans (h0.symm.trans hrhs)
  · intro h k x
    fin_cases k
    · change shiftApply θ 0 x = shiftApply θ (Fin.last 1) x
      rw [shiftApply_zero (le_refl 1), shiftApply_last]
      have hl : (fun j : Fin 1 ↦
          if j.val = 0 then θ (fun i : Fin 1 ↦ x ⟨i.val, by omega⟩) (x ⟨1, by omega⟩)
          else x ⟨j.val + 1, by omega⟩) =
          fun _ : Fin 1 ↦ θ (fun i : Fin 1 ↦ x ⟨i.val, by omega⟩) (x ⟨1, by omega⟩) := by
        funext j; fin_cases j; rfl
      have hr : θ (fun i : Fin 1 ↦ x ⟨1 + i.val, by omega⟩) (x ⟨2, by omega⟩) =
          θ (fun _ : Fin 1 ↦ x ⟨1, by omega⟩) (x ⟨2, by omega⟩) := by
        congr 1; funext i; fin_cases i; rfl
      rw [hl, hr]
      exact (h (fun i ↦ x ⟨i.val, by omega⟩) (fun _ ↦ x ⟨1, by omega⟩) (x ⟨2, by omega⟩)).symm
    · rfl

/-- For ternary operations (`n = 2`), `1`-associativity implies associativity (`IsAssocMalcev`). -/
theorem IsOneAssocOp.isAssocMalcev {A : Type*} {θ : (Fin 2 → A) → A → A} (h : IsOneAssocOp θ) :
    IsAssocMalcev (fun x y z ↦ θ ![x, y] z) := by
  rw [isAssocMalcev_iff]
  intro x t s y z
  have h0 := IsOneAssocOp.apply_last_eq_apply_zero (by decide : 1 ≤ 2) h ![x, t] ![s, y] z
  have harg :
      (fun j : Fin 2 ↦ if j.val = 0 then θ ![x, t] (![s, y] ⟨0, by decide⟩) else ![s, y] j) =
      ![θ ![x, t] s, y] := by funext j; fin_cases j <;> rfl
  rwa [harg] at h0

/-! ### 2. Separating Witnesses for Ternary Associativity Conditions -/

private def intWeightedTernary (a : Fin 2 → ℤ) (c : ℤ) : ℤ := a 0 + 2 * a 1 + c

private theorem isAssocMalcev_intWeightedTernary :
    IsAssocMalcev (fun x y z ↦ intWeightedTernary ![x, y] z) := by
  rw [isAssocMalcev_iff]
  intro x t s y z
  simp only [intWeightedTernary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem not_isOneAssocOp_intWeightedTernary : ¬ IsOneAssocOp intWeightedTernary := by
  intro h; have h1 := isOneAssocOp_iff.mp h 1 ![0, 0, 1, 0, 0]; revert h1; decide

private theorem not_isConsociativeOp_intWeightedTernary :
    ¬ IsConsociativeOp intWeightedTernary := by
  intro h; have h1 := isConsociativeOp_iff.mp h ![1, 0] ![0, 0] 0; revert h1; decide

private def intSumTernary (a : Fin 2 → ℤ) (c : ℤ) : ℤ := a 0 + a 1 + c

private theorem isOneAssocOp_intSumTernary : IsOneAssocOp intSumTernary := by
  rw [isOneAssocOp_iff]
  intro k x; rw [shiftApply_def, shiftApply_last]
  fin_cases k
  · simp only [intSumTernary, Fin.zero_eta, Fin.isValue, Fin.val_zero, Fin.val_one,
      Nat.not_lt_zero, Nat.lt_irrefl, ↓reduceDIte]
    change (x 0 + x 1 + x 2) + x 3 + x 4 = x 0 + x 1 + (x 2 + x 3 + x 4); omega
  · simp only [intSumTernary, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one,
      Nat.zero_lt_one, Nat.lt_irrefl, ↓reduceDIte]
    change x 0 + (x 1 + x 2 + x 3) + x 4 = x 0 + x 1 + (x 2 + x 3 + x 4); omega
  · simp only [intSumTernary, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_lt_succ,
      Nat.one_lt_succ_succ, ↓reduceDIte]

private theorem not_isConsociativeOp_intSumTernary : ¬ IsConsociativeOp intSumTernary := by
  intro h; have h1 := isConsociativeOp_iff.mp h ![1, 0] ![0, 0] 0; revert h1; decide

private def boolConsocTernary (a : Fin 2 → Bool) (c : Bool) : Bool := (a 0 || c) && a 1

private theorem isConsociativeOp_boolConsocTernary : IsConsociativeOp boolConsocTernary := by
  rw [isConsociativeOp_iff]
  intro a b c; dsimp only [boolConsocTernary]
  cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;> cases c <;> rfl

private theorem not_isAssocMalcev_boolConsocTernary :
    ¬ IsAssocMalcev (fun x y z ↦ boolConsocTernary ![x, y] z) := by
  intro h
  have h1 := isAssocMalcev_iff.mp h false false true true true
  revert h1; decide

private theorem not_isOneAssocOp_boolConsocTernary : ¬ IsOneAssocOp boolConsocTernary :=
  fun h ↦ not_isAssocMalcev_boolConsocTernary (IsOneAssocOp.isAssocMalcev h)

/-- Non-implication witness: `IsAssocMalcev` does not imply `IsOneAssocOp` (`n = 2`). -/
theorem exists_isAssocMalcev_not_isOneAssocOp :
    ∃ (A : Type) (θ : (Fin 2 → A) → A → A),
      IsAssocMalcev (fun x y z ↦ θ ![x, y] z) ∧ ¬ IsOneAssocOp θ :=
  ⟨ℤ, intWeightedTernary, isAssocMalcev_intWeightedTernary, not_isOneAssocOp_intWeightedTernary⟩

/-- Non-implication witness: `IsAssocMalcev` does not imply `IsConsociativeOp` (`n = 2`). -/
theorem exists_isAssocMalcev_not_isConsociativeOp :
    ∃ (A : Type) (θ : (Fin 2 → A) → A → A),
      IsAssocMalcev (fun x y z ↦ θ ![x, y] z) ∧ ¬ IsConsociativeOp θ :=
  ⟨ℤ, intWeightedTernary, isAssocMalcev_intWeightedTernary,
    not_isConsociativeOp_intWeightedTernary⟩

/-- Non-implication witness: `IsOneAssocOp` does not imply `IsConsociativeOp` (`n = 2`). -/
theorem exists_isOneAssocOp_not_isConsociativeOp :
    ∃ (A : Type) (θ : (Fin 2 → A) → A → A), IsOneAssocOp θ ∧ ¬ IsConsociativeOp θ :=
  ⟨ℤ, intSumTernary, isOneAssocOp_intSumTernary, not_isConsociativeOp_intSumTernary⟩

/-- Non-implication witness: `IsConsociativeOp` does not imply `IsAssocMalcev` (`n = 2`). -/
theorem exists_isConsociativeOp_not_isAssocMalcev :
    ∃ (A : Type) (θ : (Fin 2 → A) → A → A),
      IsConsociativeOp θ ∧ ¬ IsAssocMalcev (fun x y z ↦ θ ![x, y] z) :=
  ⟨Bool, boolConsocTernary, isConsociativeOp_boolConsocTernary,
    not_isAssocMalcev_boolConsocTernary⟩

/-- Non-implication witness: `IsConsociativeOp` does not imply `IsOneAssocOp` (`n = 2`). -/
theorem exists_isConsociativeOp_not_isOneAssocOp :
    ∃ (A : Type) (θ : (Fin 2 → A) → A → A), IsConsociativeOp θ ∧ ¬ IsOneAssocOp θ :=
  ⟨Bool, boolConsocTernary, isConsociativeOp_boolConsocTernary,
    not_isOneAssocOp_boolConsocTernary⟩

/-! ### 3. Canonical Examples of Protomodular Algebras -/

namespace ProtomodularAlgebra

/-- Every group `G` carries a `1`-ary protomodular algebra structure (`a * b`, `a * b⁻¹`, `1`). -/
@[expose, instance_reducible] def ofGroup (G : Type*) [Group G] : ProtomodularAlgebra 1 G where
  theta a b := a 0 * b; alpha _ a b := a * b⁻¹; const _ := 1
  alpha_self _ a := mul_inv_cancel a; theta_alpha a b := inv_mul_cancel_right a b

/-- Evaluation of `theta` in `ProtomodularAlgebra.ofGroup`. -/
@[simp, grind =] theorem ofGroup_theta {G : Type*} [Group G] (a : Fin 1 → G) (b : G) :
    (ofGroup G).theta a b = a 0 * b := rfl

/-- Evaluation of `alpha` in `ProtomodularAlgebra.ofGroup`. -/
@[simp, grind =] theorem ofGroup_alpha {G : Type*} [Group G] (i : Fin 1) (a b : G) :
    (ofGroup G).alpha i a b = a * b⁻¹ := rfl

/-- Evaluation of `const` in `ProtomodularAlgebra.ofGroup`. -/
@[simp, grind =] theorem ofGroup_const {G : Type*} [Group G] (i : Fin 1) :
    (ofGroup G).const i = (1 : G) := rfl

/-- The `1`-ary protomodular algebra on a group `G` is strict. -/
theorem isStrict_ofGroup (G : Type*) [Group G] : @IsStrict 1 G (ofGroup G) := by
  let _ : ProtomodularAlgebra 1 G := ofGroup G
  rw [isStrict_iff]; intro i a b; fin_cases i; exact mul_inv_cancel_right (a 0) b

/-- The `1`-ary protomodular algebra on a group `G` is consociative. -/
theorem isConsociative_ofGroup (G : Type*) [Group G] : @IsConsociative 1 G (ofGroup G) := by
  let _ : ProtomodularAlgebra 1 G := ofGroup G
  rw [isConsociative_iff, isConsociativeOp_iff]
  intro a b c; dsimp only [ofGroup_theta]; exact (mul_assoc _ _ _).symm

/-- The `1`-ary protomodular algebra on a group `G` is `1`-associative. -/
theorem isOneAssoc_ofGroup (G : Type*) [Group G] : @IsOneAssoc 1 G (ofGroup G) := by
  let _ : ProtomodularAlgebra 1 G := ofGroup G
  rw [isOneAssoc_iff, isOneAssocOp_one_iff_isConsociativeOp, ← isConsociative_iff]
  exact isConsociative_ofGroup G

/-- Every Boolean algebra `B` carries a `1`-ary protomodular algebra structure via `symmDiff`. -/
@[expose, instance_reducible]
def ofBooleanAlgebraGroup (B : Type*) [BooleanAlgebra B] : ProtomodularAlgebra 1 B where
  theta a b := symmDiff (a 0) b; alpha _ a b := symmDiff a b; const _ := ⊥
  alpha_self _ a := symmDiff_self a; theta_alpha a b := symmDiff_symmDiff_cancel_right b a

/-- Evaluation of `theta` in `ProtomodularAlgebra.ofBooleanAlgebraGroup`. -/
@[simp, grind =] theorem ofBooleanAlgebraGroup_theta {B : Type*} [BooleanAlgebra B] (a : Fin 1 → B)
    (b : B) : (ofBooleanAlgebraGroup B).theta a b = symmDiff (a 0) b := rfl

/-- Evaluation of `alpha` in `ProtomodularAlgebra.ofBooleanAlgebraGroup`. -/
@[simp, grind =] theorem ofBooleanAlgebraGroup_alpha {B : Type*} [BooleanAlgebra B] (i : Fin 1)
    (a b : B) : (ofBooleanAlgebraGroup B).alpha i a b = symmDiff a b := rfl

/-- Evaluation of `const` in `ProtomodularAlgebra.ofBooleanAlgebraGroup`. -/
@[simp, grind =] theorem ofBooleanAlgebraGroup_const {B : Type*} [BooleanAlgebra B] (i : Fin 1) :
    (ofBooleanAlgebraGroup B).const i = (⊥ : B) := rfl

/-- The `1`-ary symmetric-difference protomodular algebra on a Boolean algebra `B` is strict. -/
theorem isStrict_ofBooleanAlgebraGroup (B : Type*) [BooleanAlgebra B] :
    @IsStrict 1 B (ofBooleanAlgebraGroup B) := by
  let _ : ProtomodularAlgebra 1 B := ofBooleanAlgebraGroup B
  rw [isStrict_iff]; intro i a b; fin_cases i; exact symmDiff_symmDiff_cancel_right b (a 0)

/-- The `1`-ary symmetric-difference protomodular algebra on a Boolean algebra `B` is consociative.
-/
theorem isConsociative_ofBooleanAlgebraGroup (B : Type*) [BooleanAlgebra B] :
    @IsConsociative 1 B (ofBooleanAlgebraGroup B) := by
  let _ : ProtomodularAlgebra 1 B := ofBooleanAlgebraGroup B
  rw [isConsociative_iff, isConsociativeOp_iff]
  intro a b c; dsimp only [ofBooleanAlgebraGroup_theta]; exact (symmDiff_assoc _ _ _).symm

/-- The `1`-ary symmetric-difference protomodular algebra on a Boolean algebra `B` is
`1`-associative. -/
theorem isOneAssoc_ofBooleanAlgebraGroup (B : Type*) [BooleanAlgebra B] :
    @IsOneAssoc 1 B (ofBooleanAlgebraGroup B) := by
  let _ : ProtomodularAlgebra 1 B := ofBooleanAlgebraGroup B
  rw [isOneAssoc_iff, isOneAssocOp_one_iff_isConsociativeOp, ← isConsociative_iff]
  exact isConsociative_ofBooleanAlgebraGroup B

/-- Every Boolean algebra `B` carries a `2`-ary protomodular algebra structure with
`theta a c = (a 0 ⊔ c) ⊓ a 1`, `alpha = ![a ⊓ bᶜ, a ⊔ bᶜ]`, and `const = ![⊥, ⊤]`. -/
@[expose, instance_reducible]
def ofBooleanAlgebra (B : Type*) [BooleanAlgebra B] : ProtomodularAlgebra 2 B where
  theta a c := (a 0 ⊔ c) ⊓ a 1; alpha := ![fun a b ↦ a ⊓ bᶜ, fun a b ↦ a ⊔ bᶜ]; const := ![⊥, ⊤]
  alpha_self i a := by
    fin_cases i
    · exact inf_compl_eq_bot
    · exact sup_compl_eq_top
  theta_alpha a b := by
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [sup_inf_right, compl_sup_eq_top, inf_top_eq, ← sup_inf_left, inf_compl_eq_bot, sup_bot_eq]

/-- Evaluation of `theta` in `ProtomodularAlgebra.ofBooleanAlgebra`. -/
@[simp, grind =] theorem ofBooleanAlgebra_theta {B : Type*} [BooleanAlgebra B] (a : Fin 2 → B)
    (c : B) : (ofBooleanAlgebra B).theta a c = (a 0 ⊔ c) ⊓ a 1 := rfl

/-- Evaluation of `alpha 0` in `ProtomodularAlgebra.ofBooleanAlgebra`. -/
@[simp, grind =] theorem ofBooleanAlgebra_alpha_zero {B : Type*} [BooleanAlgebra B] (a b : B) :
    (ofBooleanAlgebra B).alpha 0 a b = a ⊓ bᶜ := rfl

/-- Evaluation of `alpha 1` in `ProtomodularAlgebra.ofBooleanAlgebra`. -/
@[simp, grind =] theorem ofBooleanAlgebra_alpha_one {B : Type*} [BooleanAlgebra B] (a b : B) :
    (ofBooleanAlgebra B).alpha 1 a b = a ⊔ bᶜ := rfl

/-- Evaluation of `const 0` in `ProtomodularAlgebra.ofBooleanAlgebra`. -/
@[simp, grind =] theorem ofBooleanAlgebra_const_zero {B : Type*} [BooleanAlgebra B] :
    (ofBooleanAlgebra B).const 0 = (⊥ : B) := rfl

/-- Evaluation of `const 1` in `ProtomodularAlgebra.ofBooleanAlgebra`. -/
@[simp, grind =] theorem ofBooleanAlgebra_const_one {B : Type*} [BooleanAlgebra B] :
    (ofBooleanAlgebra B).const 1 = (⊤ : B) := rfl

/-- The `2`-ary protomodular algebra `ProtomodularAlgebra.ofBooleanAlgebra B` is consociative. -/
theorem isConsociative_ofBooleanAlgebra (B : Type*) [BooleanAlgebra B] :
    @IsConsociative 2 B (ofBooleanAlgebra B) := by
  let _ : ProtomodularAlgebra 2 B := ofBooleanAlgebra B
  rw [isConsociative_iff, isConsociativeOp_iff]
  intro a b c; dsimp only [ofBooleanAlgebra_theta]
  have hlhs : (a 0 ⊔ (b 0 ⊔ c) ⊓ b 1) ⊓ a 1 = ((a 0 ⊔ b 0 ⊔ c) ⊓ (a 0 ⊔ b 1)) ⊓ a 1 := by
    rw [sup_inf_left, sup_assoc]
  have hrhs : ((a 0 ⊔ b 0) ⊓ a 1 ⊔ c) ⊓ ((a 0 ⊔ b 1) ⊓ a 1) =
      ((a 0 ⊔ b 0 ⊔ c) ⊓ (a 0 ⊔ b 1)) ⊓ a 1 := by
    rw [sup_inf_right, inf_assoc]
    have hab : (a 1 ⊔ c) ⊓ ((a 0 ⊔ b 1) ⊓ a 1) = (a 0 ⊔ b 1) ⊓ a 1 :=
      inf_eq_right.mpr (inf_le_right.trans le_sup_left)
    rw [hab, ← inf_assoc]
  exact hlhs.trans hrhs.symm

end ProtomodularAlgebra

namespace LeftSemiloop

/-- Every loop `Q` determines a `LeftSemiloop Q` via `*`, `Quasigroup.rdiv`, and `1`. -/
@[expose, instance_reducible] def ofLoop (Q : Type*) [Loop Q] : LeftSemiloop Q where
  mul := (· * ·); div := Quasigroup.rdiv; one := 1
  div_self := Loop.rdiv_self; div_mul_cancel := Quasigroup.rdiv_mul_cancel
  mul_div_cancel := Quasigroup.mul_rdiv_cancel

/-- Multiplication in `LeftSemiloop.ofLoop` coincides with loop multiplication. -/
@[simp] theorem ofLoop_mul {Q : Type*} [Loop Q] (x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (ofLoop Q).toMul) x y = x * y := rfl

/-- Division in `LeftSemiloop.ofLoop` coincides with `Quasigroup.rdiv`. -/
@[simp] theorem ofLoop_div {Q : Type*} [Loop Q] (x y : Q) :
    @HDiv.hDiv Q Q Q (@instHDiv Q (ofLoop Q).toDiv) x y = Quasigroup.rdiv x y := rfl

/-- Unit in `LeftSemiloop.ofLoop` coincides with `1`. -/
@[simp] theorem ofLoop_one {Q : Type*} [Loop Q] :
    @One.one Q (ofLoop Q).toOne = (1 : Q) := rfl

end LeftSemiloop

namespace RightSemiloop

/-- Every loop `Q` determines a `RightSemiloop Q` via `*`, `Quasigroup.ldiv`, and `1`. -/
@[expose, instance_reducible] def ofLoop (Q : Type*) [Loop Q] : RightSemiloop Q where
  mul := (· * ·); ldiv := Quasigroup.ldiv; one := 1
  ldiv_self := Loop.ldiv_self
  mul_ldiv_cancel _ _ := Quasigroup.mul_ldiv_cancel _ _
  ldiv_mul_cancel _ _ := Quasigroup.ldiv_mul_cancel _ _

/-- Multiplication in `RightSemiloop.ofLoop` coincides with loop multiplication. -/
@[simp] theorem ofLoop_mul {Q : Type*} [Loop Q] (x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (ofLoop Q).toMul) x y = x * y := rfl

/-- Left division in `RightSemiloop.ofLoop` coincides with `Quasigroup.ldiv`. -/
@[simp] theorem ofLoop_ldiv {Q : Type*} [Loop Q] (x y : Q) :
    (ofLoop Q).ldiv x y = Quasigroup.ldiv x y := rfl

/-- Unit in `RightSemiloop.ofLoop` coincides with `1`. -/
@[simp] theorem ofLoop_one {Q : Type*} [Loop Q] :
    @One.one Q (ofLoop Q).toOne = (1 : Q) := rfl

end RightSemiloop

namespace ProtomodularAlgebra

/-- Every loop `Q` carries a `1`-ary protomodular algebra structure via `*` and `rdiv`. -/
@[expose, instance_reducible] def ofLoop (Q : Type*) [Loop Q] : ProtomodularAlgebra 1 Q where
  theta a b := a 0 * b; alpha _ a b := Quasigroup.rdiv a b; const _ := 1
  alpha_self _ a := Loop.rdiv_self a; theta_alpha a b := Quasigroup.rdiv_mul_cancel a b

/-- Evaluation of `theta` in `ProtomodularAlgebra.ofLoop`. -/
@[simp, grind =] theorem ofLoop_theta {Q : Type*} [Loop Q] (a : Fin 1 → Q) (b : Q) :
    (ofLoop Q).theta a b = a 0 * b := rfl

/-- Evaluation of `alpha` in `ProtomodularAlgebra.ofLoop`. -/
@[simp, grind =] theorem ofLoop_alpha {Q : Type*} [Loop Q] (i : Fin 1) (a b : Q) :
    (ofLoop Q).alpha i a b = Quasigroup.rdiv a b := rfl

/-- Evaluation of `const` in `ProtomodularAlgebra.ofLoop`. -/
@[simp, grind =] theorem ofLoop_const {Q : Type*} [Loop Q] (i : Fin 1) :
    (ofLoop Q).const i = (1 : Q) := rfl

/-- The `1`-ary protomodular algebra on a loop `Q` is strict. -/
theorem isStrict_ofLoop (Q : Type*) [Loop Q] : @IsStrict 1 Q (ofLoop Q) := by
  let _ : ProtomodularAlgebra 1 Q := ofLoop Q
  rw [isStrict_iff]; intro i a b; fin_cases i; exact Quasigroup.mul_rdiv_cancel (a 0) b

/-- Every Heyting semi-lattice `H` (`HeytingSemilattice`, including join-free infinite Heyting
semi-lattices as well as generalized Heyting algebras and Heyting algebras via
`HeytingSemilattice.instOfGeneralizedHeytingAlgebra`) carries a `2`-ary protomodular algebra
structure via `theta u b = (u 0 ⇨ b) ⊓ u 1`, `alpha = ![a ⇨ b, ((a ⇨ b) ⇨ b) ⇨ a]`, and
`const _ = ⊤`. -/
@[expose, instance_reducible]
def ofHeytingSemilattice (H : Type*) [HeytingSemilattice H] : ProtomodularAlgebra 2 H where
  theta u b := (u 0 ⇨ b) ⊓ u 1; alpha := ![fun a b ↦ a ⇨ b, fun a b ↦ ((a ⇨ b) ⇨ b) ⇨ a]
  const _ := ⊤
  alpha_self i a := by
    fin_cases i
    · exact HeytingSemilattice.himp_self a
    · change ((a ⇨ a) ⇨ a) ⇨ a = ⊤
      rw [HeytingSemilattice.himp_self, HeytingSemilattice.top_himp,
        HeytingSemilattice.himp_self]
  theta_alpha a b := by
    change ((a ⇨ b) ⇨ b) ⊓ (((a ⇨ b) ⇨ b) ⇨ a) = a
    rw [HeytingSemilattice.inf_himp]
    exact inf_eq_right.mpr (HeytingSemilattice.le_himp_himp_self a b)

/-- Evaluation of `theta` in `ProtomodularAlgebra.ofHeytingSemilattice`. -/
@[simp, grind =] theorem ofHeytingSemilattice_theta {H : Type*} [HeytingSemilattice H]
    (u : Fin 2 → H) (b : H) : (ofHeytingSemilattice H).theta u b = (u 0 ⇨ b) ⊓ u 1 := rfl

/-- Evaluation of `alpha 0` in `ProtomodularAlgebra.ofHeytingSemilattice`. -/
@[simp, grind =] theorem ofHeytingSemilattice_alpha_zero {H : Type*} [HeytingSemilattice H]
    (a b : H) : (ofHeytingSemilattice H).alpha 0 a b = a ⇨ b := rfl

/-- Evaluation of `alpha 1` in `ProtomodularAlgebra.ofHeytingSemilattice`. -/
@[simp, grind =] theorem ofHeytingSemilattice_alpha_one {H : Type*} [HeytingSemilattice H]
    (a b : H) : (ofHeytingSemilattice H).alpha 1 a b = ((a ⇨ b) ⇨ b) ⇨ a := rfl

/-- Evaluation of `const` in `ProtomodularAlgebra.ofHeytingSemilattice`. -/
@[simp, grind =] theorem ofHeytingSemilattice_const {H : Type*} [HeytingSemilattice H]
    (i : Fin 2) : (ofHeytingSemilattice H).const i = (⊤ : H) := rfl

/-- Every generalized Boolean algebra `L` (i.e. locally Boolean distributive lattice) carries a
`2`-ary protomodular algebra structure via `theta u b = (u 0 ⊔ b) \ u 1`,
`alpha = ![a \ b, b \ a]`, and `const _ = ⊥`. -/
@[expose, instance_reducible]
def ofGeneralizedBooleanAlgebra (L : Type*) [GeneralizedBooleanAlgebra L] :
    ProtomodularAlgebra 2 L where
  theta u b := (u 0 ⊔ b) \ u 1; alpha := ![fun a b ↦ a \ b, fun a b ↦ b \ a]; const _ := ⊥
  alpha_self i a := by fin_cases i <;> exact sdiff_self
  theta_alpha a b := by
    change ((a \ b) ⊔ b) \ (b \ a) = a
    rw [sup_sdiff, (disjoint_sdiff_sdiff (x := a) (y := b)).sdiff_eq_left,
      sdiff_sdiff_right_self, inf_comm, sup_sdiff_inf]

/-- Evaluation of `theta` in `ProtomodularAlgebra.ofGeneralizedBooleanAlgebra`. -/
@[simp, grind =] theorem ofGeneralizedBooleanAlgebra_theta {L : Type*}
    [GeneralizedBooleanAlgebra L] (u : Fin 2 → L) (b : L) :
    (ofGeneralizedBooleanAlgebra L).theta u b = (u 0 ⊔ b) \ u 1 := rfl

/-- Evaluation of `alpha 0` in `ProtomodularAlgebra.ofGeneralizedBooleanAlgebra`. -/
@[simp, grind =] theorem ofGeneralizedBooleanAlgebra_alpha_zero {L : Type*}
    [GeneralizedBooleanAlgebra L] (a b : L) :
    (ofGeneralizedBooleanAlgebra L).alpha 0 a b = a \ b := rfl

/-- Evaluation of `alpha 1` in `ProtomodularAlgebra.ofGeneralizedBooleanAlgebra`. -/
@[simp, grind =] theorem ofGeneralizedBooleanAlgebra_alpha_one {L : Type*}
    [GeneralizedBooleanAlgebra L] (a b : L) :
    (ofGeneralizedBooleanAlgebra L).alpha 1 a b = b \ a := rfl

/-- Evaluation of `const` in `ProtomodularAlgebra.ofGeneralizedBooleanAlgebra`. -/
@[simp, grind =] theorem ofGeneralizedBooleanAlgebra_const {L : Type*}
    [GeneralizedBooleanAlgebra L] (i : Fin 2) :
    (ofGeneralizedBooleanAlgebra L).const i = (⊥ : L) := rfl

end ProtomodularAlgebra

end Papers.arxiv_2103_00278
