module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boisseau, Paweł Sobociński,
   "String Diagrammatic Electrical Circuit Theory", arXiv:2106.07763,
   https://arxiv.org/abs/2106.07763, DOI: https://doi.org/10.4204/EPTCS.372.13. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07763.Relations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Graphical Linear Algebra (`GLA`) and Graphical Affine Algebra (`GAA`)

This module formalizes the free props `GLA k` and `GAA k` from Section 2 of
Guillaume Boisseau and Paweł Sobociński, *String Diagrammatic Electrical Circuit Theory*
(`arXiv:2106.07763`, `main.tex:176-268`), their compositional semantics into `LinRel k` and
`AffRel k`, the Interacting Hopf Algebras (`IH`) and affine laws, and fullness (surjectivity) of
`GLA.eval` and `GAA.eval`.
-/

namespace Papers.arxiv_2106_07763

public section

universe u

section Syntax

/-- Free prop `GLA_k` of Graphical Linear Algebra over `k` (`main.tex:177-182`). -/
inductive GLA (k : Type u) : ℕ → ℕ → Type u
  | id (n : ℕ) : GLA k n n
  | comp {m n p : ℕ} : GLA k m n → GLA k n p → GLA k m p
  | tensor {m₁ n₁ m₂ n₂ : ℕ} : GLA k m₁ n₁ → GLA k m₂ n₂ → GLA k (m₁ + m₂) (n₁ + n₂)
  | swap (m n : ℕ) : GLA k (m + n) (n + m)
  | bcounit : GLA k 1 0
  | bcomult : GLA k 1 2
  | scalar (a : k) : GLA k 1 1
  | wmult : GLA k 2 1
  | wunit : GLA k 0 1
  | bunit : GLA k 0 1
  | bmult : GLA k 2 1
  | coscalar (a : k) : GLA k 1 1
  | wcomult : GLA k 1 2
  | wcounit : GLA k 1 0

/-- Free prop `GAA_k` of Graphical Affine Algebra over `k`, extending `GLA_k` with the constant
`1` generator (`main.tex:246-251`). -/
inductive GAA (k : Type u) : ℕ → ℕ → Type u
  | id (n : ℕ) : GAA k n n
  | comp {m n p : ℕ} : GAA k m n → GAA k n p → GAA k m p
  | tensor {m₁ n₁ m₂ n₂ : ℕ} : GAA k m₁ n₁ → GAA k m₂ n₂ → GAA k (m₁ + m₂) (n₁ + n₂)
  | swap (m n : ℕ) : GAA k (m + n) (n + m)
  | bcounit : GAA k 1 0
  | bcomult : GAA k 1 2
  | scalar (a : k) : GAA k 1 1
  | wmult : GAA k 2 1
  | wunit : GAA k 0 1
  | bunit : GAA k 0 1
  | bmult : GAA k 2 1
  | coscalar (a : k) : GAA k 1 1
  | wcomult : GAA k 1 2
  | wcounit : GAA k 1 0
  | one : GAA k 0 1

/-- Cast the input and output arities of a `GAA` diagram along natural-number equalities. -/
def GAA.castHom {k : Type u} {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (d : GAA k m₁ n₁) : GAA k m₂ n₂ :=
  hm ▸ hn ▸ d

/-- Embed a `GLA` diagram into `GAA`. -/
def GLA.toGAA {k : Type u} : {m n : ℕ} → GLA k m n → GAA k m n
  | _, _, .id n => .id n
  | _, _, .comp d₁ d₂ => .comp d₁.toGAA d₂.toGAA
  | _, _, .tensor d₁ d₂ => .tensor d₁.toGAA d₂.toGAA
  | _, _, .swap m n => .swap m n
  | _, _, .bcounit => .bcounit
  | _, _, .bcomult => .bcomult
  | _, _, .scalar a => .scalar a
  | _, _, .wmult => .wmult
  | _, _, .wunit => .wunit
  | _, _, .bunit => .bunit
  | _, _, .bmult => .bmult
  | _, _, .coscalar a => .coscalar a
  | _, _, .wcomult => .wcomult
  | _, _, .wcounit => .wcounit

/-- Syntactic horizontal reflection (opposite) of a `GLA` diagram. -/
def GLA.op {k : Type u} : {m n : ℕ} → GLA k m n → GLA k n m
  | _, _, .id n => .id n
  | _, _, .comp d₁ d₂ => .comp d₂.op d₁.op
  | _, _, .tensor d₁ d₂ => .tensor d₁.op d₂.op
  | _, _, .swap m n => .swap n m
  | _, _, .bcounit => .bunit
  | _, _, .bcomult => .bmult
  | _, _, .scalar a => .coscalar a
  | _, _, .wmult => .wcomult
  | _, _, .wunit => .wcounit
  | _, _, .bunit => .bcounit
  | _, _, .bmult => .bcomult
  | _, _, .coscalar a => .scalar a
  | _, _, .wcomult => .wmult
  | _, _, .wcounit => .wunit

/-- Syntactic color-swap of a `GLA` diagram (interchanging black/white and scalar/coscalar). -/
def GLA.colorSwap {k : Type u} : {m n : ℕ} → GLA k m n → GLA k m n
  | _, _, .id n => .id n
  | _, _, .comp d₁ d₂ => .comp d₁.colorSwap d₂.colorSwap
  | _, _, .tensor d₁ d₂ => .tensor d₁.colorSwap d₂.colorSwap
  | _, _, .swap m n => .swap m n
  | _, _, .bcounit => .wcounit
  | _, _, .bcomult => .wcomult
  | _, _, .scalar a => .coscalar a
  | _, _, .wmult => .bmult
  | _, _, .wunit => .bunit
  | _, _, .bunit => .wunit
  | _, _, .bmult => .wmult
  | _, _, .coscalar a => .scalar a
  | _, _, .wcomult => .bcomult
  | _, _, .wcounit => .bcounit

/-- Predicate indicating that a `GAA` diagram lies in the linear (`GLA`) fragment (contains no
`one` generator). -/
inductive GAA.IsLinear {k : Type u} : {m n : ℕ} → GAA k m n → Prop
  | id (n : ℕ) : IsLinear (.id n)
  | comp {m n p : ℕ} {d₁ : GAA k m n} {d₂ : GAA k n p} :
      IsLinear d₁ → IsLinear d₂ → IsLinear (.comp d₁ d₂)
  | tensor {m₁ n₁ m₂ n₂ : ℕ} {d₁ : GAA k m₁ n₁} {d₂ : GAA k m₂ n₂} :
      IsLinear d₁ → IsLinear d₂ → IsLinear (.tensor d₁ d₂)
  | swap (m n : ℕ) : IsLinear (.swap m n)
  | bcounit : IsLinear .bcounit
  | bcomult : IsLinear .bcomult
  | scalar (a : k) : IsLinear (.scalar a)
  | wmult : IsLinear .wmult
  | wunit : IsLinear .wunit
  | bunit : IsLinear .bunit
  | bmult : IsLinear .bmult
  | coscalar (a : k) : IsLinear (.coscalar a)
  | wcomult : IsLinear .wcomult
  | wcounit : IsLinear .wcounit

theorem GLA.isLinear_toGAA {k : Type u} {m n : ℕ} (d : GLA k m n) : d.toGAA.IsLinear := by
  induction d with
  | id n => exact .id n
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂
  | swap m n => exact .swap m n
  | bcounit => exact .bcounit
  | bcomult => exact .bcomult
  | scalar a => exact .scalar a
  | wmult => exact .wmult
  | wunit => exact .wunit
  | bunit => exact .bunit
  | bmult => exact .bmult
  | coscalar a => exact .coscalar a
  | wcomult => exact .wcomult
  | wcounit => exact .wcounit

theorem GAA.isLinear_castHom {k : Type u} {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {d : GAA k m₁ n₁} (hd : d.IsLinear) : (GAA.castHom hm hn d).IsLinear := by
  subst hm; subst hn; exact hd

end Syntax

section Semantics

variable {k : Type u} [Field k]

/-- Linear relation for `bcounit : 1 → 0` (`{(x, •)}`). -/
def bcounitLin : LinRel k 1 0 := ⊤

/-- Linear relation for `bcomult : 1 → 2` (`{(x, (x, x))}`). -/
def bcomultLin : LinRel k 1 2 where
  carrier := {q | q.2 0 = q.1 0 ∧ q.2 1 = q.1 0}
  add_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    dsimp at h₁ h₂ h₃ h₄ ⊢
    exact ⟨by rw [h₁, h₃], by rw [h₂, h₄]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c ⟨a, b⟩ ⟨h₁, h₂⟩
    dsimp at h₁ h₂ ⊢
    exact ⟨by rw [h₁], by rw [h₂]⟩

/-- Linear relation for `scalar a : 1 → 1` (`{(x, a * x)}`). -/
def scalarLin (a : k) : LinRel k 1 1 where
  carrier := {q | q.2 0 = a * q.1 0}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h₁ h₂
    dsimp at h₁ h₂ ⊢
    rw [h₁, h₂, mul_add]
  zero_mem' := by simp
  smul_mem' := by
    rintro c ⟨u, v⟩ h
    dsimp at h ⊢
    rw [h]
    ring

/-- Linear relation for `wmult : 2 → 1` (`{((x, y), x + y)}`). -/
def wmultLin : LinRel k 2 1 where
  carrier := {q | q.2 0 = q.1 0 + q.1 1}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h₁ h₂
    dsimp at h₁ h₂ ⊢
    rw [h₁, h₂]
    ring
  zero_mem' := by simp
  smul_mem' := by
    rintro c ⟨u, v⟩ h
    dsimp at h ⊢
    rw [h]
    ring

/-- Linear relation for `wunit : 0 → 1` (`{(•, 0)}`). -/
def wunitLin : LinRel k 0 1 where
  carrier := {q | q.2 0 = 0}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h₁ h₂
    dsimp at h₁ h₂ ⊢
    rw [h₁, h₂, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    rintro c ⟨u, v⟩ h
    dsimp at h ⊢
    rw [h, mul_zero]

/-- Affine relation for `one : 0 → 1` (`{(•, 1)}`). -/
def oneAff : AffRel k 0 1 where
  carrier := {q | q.2 0 = 1}
  smul_vsub_vadd_mem' := by
    rintro c ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨u₃, v₃⟩ h₁ h₂ h₃
    change v₁ 0 = 1 at h₁
    change v₂ 0 = 1 at h₂
    change v₃ 0 = 1 at h₃
    change c * (v₁ 0 - v₂ 0) + v₃ 0 = 1
    rw [h₁, h₂, h₃]
    ring

@[simp]
theorem mem_bcounitLin_iff {u : Fin 1 → k} {v : Fin 0 → k} :
    (u, v) ∈ (bcounitLin (k := k)) ↔ True := Iff.rfl

theorem mem_bcomultLin_iff {u : Fin 1 → k} {v : Fin 2 → k} :
    (u, v) ∈ (bcomultLin (k := k)) ↔ v 0 = u 0 ∧ v 1 = u 0 := Iff.rfl

@[simp]
theorem mem_scalarLin_iff {a : k} {u v : Fin 1 → k} :
    (u, v) ∈ (scalarLin a) ↔ v 0 = a * u 0 := Iff.rfl

@[simp]
theorem mem_wmultLin_iff {u : Fin 2 → k} {v : Fin 1 → k} :
    (u, v) ∈ (wmultLin (k := k)) ↔ v 0 = u 0 + u 1 := Iff.rfl

@[simp]
theorem mem_wunitLin_iff {u : Fin 0 → k} {v : Fin 1 → k} :
    (u, v) ∈ (wunitLin (k := k)) ↔ v 0 = 0 := Iff.rfl

@[simp]
theorem mem_oneAff_iff {u : Fin 0 → k} {v : Fin 1 → k} :
    (u, v) ∈ (oneAff (k := k)) ↔ v 0 = 1 := Iff.rfl

/-- Semantics `[-]_k : GLA_k → LinRel_k` (`main.tex:188-209`). -/
def GLA.eval : {m n : ℕ} → GLA k m n → LinRel k m n
  | _, _, .id n => LinRel.id n
  | _, _, .comp d₁ d₂ => d₁.eval.comp d₂.eval
  | _, _, .tensor d₁ d₂ => d₁.eval.tensor d₂.eval
  | _, _, .swap m n => LinRel.swap m n
  | _, _, .bcounit => bcounitLin
  | _, _, .bcomult => bcomultLin
  | _, _, .scalar a => scalarLin a
  | _, _, .wmult => wmultLin
  | _, _, .wunit => wunitLin
  | _, _, .bunit => bcounitLin.conv
  | _, _, .bmult => bcomultLin.conv
  | _, _, .coscalar a => (scalarLin a).conv
  | _, _, .wcomult => wmultLin.conv
  | _, _, .wcounit => wunitLin.conv

/-- Semantics `[-]_k : GAA_k → AffRel_k` (`main.tex:250-251`). -/
def GAA.eval : {m n : ℕ} → GAA k m n → AffRel k m n
  | _, _, .id n => AffRel.id n
  | _, _, .comp d₁ d₂ => AffRel.comp d₁.eval d₂.eval
  | _, _, .tensor d₁ d₂ => AffRel.tensor d₁.eval d₂.eval
  | _, _, .swap m n => AffRel.swap m n
  | _, _, .bcounit => bcounitLin.toAffRel
  | _, _, .bcomult => bcomultLin.toAffRel
  | _, _, .scalar a => (scalarLin a).toAffRel
  | _, _, .wmult => wmultLin.toAffRel
  | _, _, .wunit => wunitLin.toAffRel
  | _, _, .bunit => bcounitLin.conv.toAffRel
  | _, _, .bmult => bcomultLin.conv.toAffRel
  | _, _, .coscalar a => (scalarLin a).conv.toAffRel
  | _, _, .wcomult => wmultLin.conv.toAffRel
  | _, _, .wcounit => wunitLin.conv.toAffRel
  | _, _, .one => oneAff

theorem GAA.eval_toGAA {m n : ℕ} (d : GLA k m n) :
    d.toGAA.eval = d.eval.toAffRel := by
  induction d with
  | id n => exact AffRel.id_eq_toAffRel n
  | comp d₁ d₂ ih₁ ih₂ =>
    simp only [GLA.toGAA, GAA.eval, GLA.eval, ih₁, ih₂, AffRel.toAffRel_comp]
  | tensor d₁ d₂ ih₁ ih₂ =>
    simp only [GLA.toGAA, GAA.eval, GLA.eval, ih₁, ih₂, AffRel.toAffRel_tensor]
  | swap m n => exact AffRel.swap_eq_toAffRel m n
  | _ => rfl

/-- Every `GAA.IsLinear` diagram evaluates to a linear relation (`LinRel`). -/
theorem GAA.exists_linRel_of_isLinear {m n : ℕ} {d : GAA k m n} (h : d.IsLinear) :
    ∃ L : LinRel k m n, d.eval = L.toAffRel := by
  induction h with
  | id n => exact ⟨LinRel.id n, AffRel.id_eq_toAffRel n⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨L₁, h₁⟩ := ih₁
    obtain ⟨L₂, h₂⟩ := ih₂
    exact ⟨L₁.comp L₂, by simp only [GAA.eval, h₁, h₂, AffRel.toAffRel_comp]⟩
  | tensor _ _ ih₁ ih₂ =>
    obtain ⟨L₁, h₁⟩ := ih₁
    obtain ⟨L₂, h₂⟩ := ih₂
    exact ⟨L₁.tensor L₂, by simp only [GAA.eval, h₁, h₂, AffRel.toAffRel_tensor]⟩
  | swap m n => exact ⟨LinRel.swap m n, AffRel.swap_eq_toAffRel m n⟩
  | bcounit => exact ⟨bcounitLin, rfl⟩
  | bcomult => exact ⟨bcomultLin, rfl⟩
  | scalar a => exact ⟨scalarLin a, rfl⟩
  | wmult => exact ⟨wmultLin, rfl⟩
  | wunit => exact ⟨wunitLin, rfl⟩
  | bunit => exact ⟨bcounitLin.conv, rfl⟩
  | bmult => exact ⟨bcomultLin.conv, rfl⟩
  | coscalar a => exact ⟨(scalarLin a).conv, rfl⟩
  | wcomult => exact ⟨wmultLin.conv, rfl⟩
  | wcounit => exact ⟨wunitLin.conv, rfl⟩

theorem mem_eval_castHom {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (d : GAA k m₁ n₁) {u : Fin m₂ → k} {v : Fin n₂ → k} :
    (u, v) ∈ (GAA.castHom hm hn d).eval ↔ (vecCast hm.symm u, vecCast hn.symm v) ∈ d.eval := by
  subst hm; subst hn; rfl

@[simp]
theorem mem_eval_id {n : ℕ} {u v : Fin n → k} :
    (u, v) ∈ (GAA.id (k := k) n).eval ↔ u = v := AffRel.mem_id_iff

theorem mem_eval_comp {m n p : ℕ} {d₁ : GAA k m n} {d₂ : GAA k n p}
    {u : Fin m → k} {w : Fin p → k} :
    (u, w) ∈ (GAA.comp d₁ d₂).eval ↔ ∃ v, (u, v) ∈ d₁.eval ∧ (v, w) ∈ d₂.eval :=
  AffRel.mem_comp_iff

theorem mem_eval_tensor {m₁ n₁ m₂ n₂ : ℕ} {d₁ : GAA k m₁ n₁} {d₂ : GAA k m₂ n₂}
    {u : Fin (m₁ + m₂) → k} {v : Fin (n₁ + n₂) → k} :
    (u, v) ∈ (GAA.tensor d₁ d₂).eval ↔
      (vecLeft u, vecLeft v) ∈ d₁.eval ∧ (vecRight u, vecRight v) ∈ d₂.eval :=
  AffRel.mem_tensor_iff

theorem mem_eval_swap {m n : ℕ} {u : Fin (m + n) → k} {v : Fin (n + m) → k} :
    (u, v) ∈ (GAA.swap (k := k) m n).eval ↔
      vecLeft u = vecRight v ∧ vecRight u = vecLeft v :=
  AffRel.mem_swap_iff

@[simp]
theorem mem_eval_bcounit {u : Fin 1 → k} {v : Fin 0 → k} :
    (u, v) ∈ (GAA.bcounit (k := k)).eval ↔ True := by
  simp [GAA.eval]

theorem mem_eval_bcomult {u : Fin 1 → k} {v : Fin 2 → k} :
    (u, v) ∈ (GAA.bcomult (k := k)).eval ↔ v 0 = u 0 ∧ v 1 = u 0 := by
  simp [GAA.eval, mem_bcomultLin_iff]

@[simp]
theorem mem_eval_scalar {a : k} {u v : Fin 1 → k} :
    (u, v) ∈ (GAA.scalar a).eval ↔ v 0 = a * u 0 := by
  simp [GAA.eval]

@[simp]
theorem mem_eval_wmult {u : Fin 2 → k} {v : Fin 1 → k} :
    (u, v) ∈ (GAA.wmult (k := k)).eval ↔ v 0 = u 0 + u 1 := by
  simp [GAA.eval]

@[simp]
theorem mem_eval_wunit {u : Fin 0 → k} {v : Fin 1 → k} :
    (u, v) ∈ (GAA.wunit (k := k)).eval ↔ v 0 = 0 := by
  simp [GAA.eval]

@[simp]
theorem mem_eval_bunit {u : Fin 0 → k} {v : Fin 1 → k} :
    (u, v) ∈ (GAA.bunit (k := k)).eval ↔ True := by
  simp [GAA.eval]

theorem mem_eval_bmult {u : Fin 2 → k} {v : Fin 1 → k} :
    (u, v) ∈ (GAA.bmult (k := k)).eval ↔ u 0 = v 0 ∧ u 1 = v 0 := by
  simp [GAA.eval, mem_bcomultLin_iff]

@[simp]
theorem mem_eval_coscalar {a : k} {u v : Fin 1 → k} :
    (u, v) ∈ (GAA.coscalar a).eval ↔ u 0 = a * v 0 := by
  simp [GAA.eval]

@[simp]
theorem mem_eval_wcomult {u : Fin 1 → k} {v : Fin 2 → k} :
    (u, v) ∈ (GAA.wcomult (k := k)).eval ↔ u 0 = v 0 + v 1 := by
  simp [GAA.eval]

@[simp]
theorem mem_eval_wcounit {u : Fin 1 → k} {v : Fin 0 → k} :
    (u, v) ∈ (GAA.wcounit (k := k)).eval ↔ u 0 = 0 := by
  simp [GAA.eval]

@[simp]
theorem mem_eval_one {u : Fin 0 → k} {v : Fin 1 → k} :
    (u, v) ∈ (GAA.one (k := k)).eval ↔ v 0 = 1 := Iff.rfl

/-- Antipode (`-1` scalar) in `GAA k`. -/
def GAA.antipode : GAA k 1 1 := .scalar (-1)

/-- Constant generator producing `a : k` on a wire (`one ; scalar a`). -/
def GAA.const (a : k) : GAA k 0 1 := .comp .one (.scalar a)

@[simp]
theorem mem_eval_antipode {u v : Fin 1 → k} :
    (u, v) ∈ (GAA.antipode (k := k)).eval ↔ v 0 = -u 0 := by
  simp [GAA.antipode]

@[simp]
theorem mem_eval_const {a : k} {u : Fin 0 → k} {v : Fin 1 → k} :
    (u, v) ∈ (GAA.const a).eval ↔ v 0 = a := by
  simp only [GAA.const, mem_eval_comp, mem_eval_one, mem_eval_scalar]
  constructor
  · rintro ⟨w, hw, hv⟩; rw [hv, hw, mul_one]
  · intro hv; exact ⟨vec1 1, rfl, by simpa [mul_one] using hv⟩

/-- Key GAA inequation: `wunit ≤ bunit` (`main.tex:265`). -/
theorem GAA.wunit_le_bunit : (GAA.wunit (k := k)).eval ≤ GAA.bunit.eval := by
  rintro ⟨_, _⟩ _
  exact mem_eval_bunit.mpr trivial

/-- GAA equation `(dup)`: copying `1` yields `1 ⊕ 1` (`main.tex:253`). -/
theorem GAA.one_dup :
    (GAA.comp (GAA.one (k := k)) .bcomult).eval = (GAA.tensor .one .one).eval := by
  ext ⟨u, v⟩
  rw [mem_eval_comp, mem_eval_tensor]
  simp only [mem_eval_one, mem_eval_bcomult]
  constructor
  · rintro ⟨w, hw, h0, h1⟩
    exact ⟨by simpa [vecLeft_apply, hw] using h0, by simpa [vecRight_apply, hw] using h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨vec1 1, rfl, by simpa [vecLeft_apply] using h0, by simpa [vecRight_apply] using h1⟩

/-- GAA equation `(del)`: deleting `1` yields the empty diagram `id 0` (`main.tex:254`). -/
theorem GAA.one_del :
    (GAA.comp (GAA.one (k := k)) .bcounit).eval = (GAA.id 0).eval := by
  ext ⟨u, v⟩
  rw [mem_eval_comp]
  simp only [mem_eval_id, mem_eval_one, mem_eval_bcounit]
  constructor
  · intro _; ext i; exact Fin.elim0 i
  · intro _; exact ⟨vec1 1, rfl, trivial⟩

/-- GAA equation `(empty)`: equating `1` with `0` yields the empty relation `⊥`
(`main.tex:255`). -/
theorem GAA.one_empty :
    (GAA.comp (GAA.one (k := k)) .wcounit).eval = ⊥ := by
  ext ⟨u, v⟩
  rw [mem_eval_comp]
  simp only [mem_eval_one, mem_eval_wcounit, AffineSubspace.notMem_bot,
    iff_false, not_exists, not_and]
  intro w h1 h0
  exact one_ne_zero (h1.symm.trans h0)

/-- Nonzero scalars are invertible in `GLA` / `GAA` (`main.tex:217-218`). -/
theorem GAA.scalar_comp_coscalar {a : k} (ha : a ≠ 0) :
    (GAA.comp (GAA.scalar a) (.coscalar a)).eval = (GAA.id 1).eval := by
  ext ⟨u, v⟩
  rw [mem_eval_comp]
  simp only [mem_eval_id, mem_eval_scalar, mem_eval_coscalar]
  constructor
  · rintro ⟨w, h1, h2⟩
    ext i; fin_cases i
    exact mul_left_cancel₀ ha (h1.symm.trans h2)
  · rintro rfl
    exact ⟨vec1 (a * u 0), rfl, rfl⟩

/-- Nonzero coscalars are left inverses to scalars (`main.tex:217-218`). -/
theorem GAA.coscalar_comp_scalar {a : k} (ha : a ≠ 0) :
    (GAA.comp (GAA.coscalar a) (.scalar a)).eval = (GAA.id 1).eval := by
  ext ⟨u, v⟩
  rw [mem_eval_comp]
  simp only [mem_eval_id, mem_eval_scalar, mem_eval_coscalar]
  constructor
  · rintro ⟨w, h1, h2⟩
    ext i; fin_cases i
    change u 0 = v 0
    rw [h2, ← h1]
  · rintro rfl
    refine ⟨vec1 (a⁻¹ * u 0), ?_, ?_⟩
    · simp [mul_inv_cancel_left₀ ha]
    · simp [mul_inv_cancel_left₀ ha]

/-- Semantic horizontal reflection matches `GLA.op`. -/
theorem GLA.eval_op {m n : ℕ} (d : GLA k m n) : d.op.eval = d.eval.conv := by
  induction d with
  | id n =>
    ext ⟨u, v⟩; simp [GLA.op, GLA.eval, eq_comm]
  | comp d₁ d₂ ih₁ ih₂ =>
    ext ⟨w, u⟩
    simp only [GLA.op, GLA.eval, ih₁, ih₂, LinRel.mem_comp_iff, LinRel.mem_conv_iff]
    exact ⟨fun ⟨v, h₂, h₁⟩ ↦ ⟨v, h₁, h₂⟩, fun ⟨v, h₁, h₂⟩ ↦ ⟨v, h₂, h₁⟩⟩
  | tensor d₁ d₂ ih₁ ih₂ =>
    ext ⟨v, u⟩
    simp [GLA.op, GLA.eval, ih₁, ih₂, LinRel.mem_tensor_iff]
  | swap m n =>
    ext ⟨v, u⟩
    simp [GLA.op, GLA.eval, LinRel.mem_swap_iff, and_comm, eq_comm]
  | bcounit => rfl
  | bcomult => rfl
  | scalar a => rfl
  | wmult => rfl
  | wunit => rfl
  | bunit => simp [GLA.op, GLA.eval]
  | bmult => simp [GLA.op, GLA.eval]
  | coscalar a => simp [GLA.op, GLA.eval]
  | wcomult => simp [GLA.op, GLA.eval]
  | wcounit => simp [GLA.op, GLA.eval]

/-- Semantic color-swap matches `GLA.colorSwap` on every `GLA` diagram. -/
theorem GLA.eval_colorSwap {m n : ℕ} (d : GLA k m n) :
    d.colorSwap.eval = d.eval.colorSwap := by
  induction d with
  | id n =>
    simp [GLA.colorSwap, GLA.eval]
  | comp d₁ d₂ ih₁ ih₂ =>
    simp [GLA.colorSwap, GLA.eval, ih₁, ih₂, LinRel.colorSwap_comp]
  | tensor d₁ d₂ ih₁ ih₂ =>
    simp [GLA.colorSwap, GLA.eval, ih₁, ih₂, LinRel.colorSwap_tensor]
  | swap m n =>
    simp [GLA.colorSwap, GLA.eval]
  | bcounit =>
    ext ⟨u', v'⟩
    simp only [GLA.colorSwap, GLA.eval, LinRel.mem_colorSwap_iff, LinRel.mem_conv_iff,
      mem_wunitLin_iff, mem_bcounitLin_iff, true_implies, vecDot_eq_sum, Fin.sum_univ_one,
      Fin.sum_univ_zero]
    constructor
    · intro h u _; rw [h, zero_mul]
    · intro h; simpa using h (vec1 1) Fin.elim0
  | bcomult =>
    ext ⟨u', v'⟩
    simp only [GLA.colorSwap, GLA.eval, LinRel.mem_colorSwap_iff, LinRel.mem_conv_iff,
      mem_wmultLin_iff, mem_bcomultLin_iff, vecDot_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two]
    constructor
    · intro h u v ⟨hv0, hv1⟩; rw [h, hv0, hv1]; ring
    · intro h; simpa using h (vec1 1) (vec2 1 1) ⟨rfl, rfl⟩
  | scalar a =>
    ext ⟨u', v'⟩
    simp only [GLA.colorSwap, GLA.eval, LinRel.mem_colorSwap_iff, LinRel.mem_conv_iff,
      mem_scalarLin_iff, vecDot_eq_sum, Fin.sum_univ_one]
    constructor
    · intro h u v hv; rw [h, hv]; ring
    · intro h; simpa [mul_comm] using h (vec1 1) (vec1 a) (by simp)
  | wmult =>
    ext ⟨u', v'⟩
    simp only [GLA.colorSwap, GLA.eval, LinRel.mem_colorSwap_iff, LinRel.mem_conv_iff,
      mem_bcomultLin_iff, mem_wmultLin_iff, vecDot_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two]
    constructor
    · rintro ⟨h0, h1⟩ u v hv; rw [h0, h1, hv]; ring
    · intro h
      exact ⟨by simpa using h (vec2 1 0) (vec1 1) (by simp),
        by simpa using h (vec2 0 1) (vec1 1) (by simp)⟩
  | wunit =>
    ext ⟨u', v'⟩
    simp only [GLA.colorSwap, GLA.eval, LinRel.mem_colorSwap_iff, LinRel.mem_conv_iff,
      mem_bcounitLin_iff, mem_wunitLin_iff, vecDot_eq_sum, Fin.sum_univ_zero, Fin.sum_univ_one,
      true_iff]
    intro _ v hv
    rw [hv, mul_zero]
  | bunit =>
    ext ⟨u', v'⟩
    simp only [GLA.colorSwap, GLA.eval, LinRel.mem_colorSwap_iff, LinRel.mem_conv_iff,
      mem_wunitLin_iff, mem_bcounitLin_iff, true_implies, vecDot_eq_sum, Fin.sum_univ_one,
      Fin.sum_univ_zero]
    constructor
    · intro h0 _ v; rw [h0, zero_mul]
    · intro h0; simpa using (h0 Fin.elim0 (vec1 1)).symm
  | bmult =>
    ext ⟨u', v'⟩
    simp only [GLA.colorSwap, GLA.eval, LinRel.mem_colorSwap_iff, LinRel.mem_conv_iff,
      mem_wmultLin_iff, mem_bcomultLin_iff, vecDot_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two]
    constructor
    · intro h u v ⟨hu0, hu1⟩; rw [h, hu0, hu1]; ring
    · intro h; simpa using (h (vec2 1 1) (vec1 1) ⟨rfl, rfl⟩).symm
  | coscalar a =>
    ext ⟨u', v'⟩
    simp only [GLA.colorSwap, GLA.eval, LinRel.mem_colorSwap_iff, LinRel.mem_conv_iff,
      mem_scalarLin_iff, vecDot_eq_sum, Fin.sum_univ_one]
    constructor
    · intro h u v hu; rw [h, hu]; ring
    · intro h; simpa [mul_comm] using (h (vec1 a) (vec1 1) (by simp)).symm
  | wcomult =>
    ext ⟨u', v'⟩
    simp only [GLA.colorSwap, GLA.eval, LinRel.mem_colorSwap_iff, LinRel.mem_conv_iff,
      mem_bcomultLin_iff, mem_wmultLin_iff, vecDot_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two]
    constructor
    · rintro ⟨h0, h1⟩ u v hu; rw [h0, h1, hu]; ring
    · intro h
      exact ⟨by simpa using (h (vec1 1) (vec2 1 0) (by simp)).symm,
        by simpa using (h (vec1 1) (vec2 0 1) (by simp)).symm⟩
  | wcounit =>
    ext ⟨u', v'⟩
    simp only [GLA.colorSwap, GLA.eval, LinRel.mem_colorSwap_iff, LinRel.mem_conv_iff,
      mem_bcounitLin_iff, mem_wunitLin_iff, vecDot_eq_sum, Fin.sum_univ_zero, Fin.sum_univ_one,
      true_iff]
    intro u _ hu
    rw [hu, mul_zero]

end Semantics

section Fullness

variable {k : Type u} [Field k]

/-- Delete `n` wires in `GLA` (`bcounit` on every wire). -/
def GLA.bdeleteN : (n : ℕ) → GLA k n 0
  | 0 => .id 0
  | n + 1 => .tensor (bdeleteN n) .bcounit

theorem GLA.eval_bdeleteN (n : ℕ) : (GLA.bdeleteN (k := k) n).eval = ⊤ := by
  induction n with
  | zero =>
    ext ⟨u, v⟩
    simp only [GLA.bdeleteN, GLA.eval, LinRel.mem_id_iff, Submodule.mem_top, iff_true]
    ext i; exact Fin.elim0 i
  | succ n ih =>
    ext ⟨u, v⟩
    change (u, v) ∈ (GLA.bdeleteN (k := k) n).eval.tensor bcounitLin ↔ True
    rw [ih, LinRel.mem_tensor_iff (n₁ := 0) (n₂ := 0)]
    simp

/-- Emit `n` free wires in `GLA` (`bunit` on every wire). -/
def GLA.bunitN : (n : ℕ) → GLA k 0 n
  | 0 => .id 0
  | n + 1 => .tensor (bunitN n) .bunit

theorem GLA.eval_bunitN (n : ℕ) : (GLA.bunitN (k := k) n).eval = ⊤ := by
  induction n with
  | zero =>
    ext ⟨u, v⟩
    simp only [GLA.bunitN, GLA.eval, LinRel.mem_id_iff, Submodule.mem_top, iff_true]
    ext i; exact Fin.elim0 i
  | succ n ih =>
    ext ⟨u, v⟩
    change (u, v) ∈ (GLA.bunitN (k := k) n).eval.tensor bcounitLin.conv ↔ True
    rw [ih, LinRel.mem_tensor_iff (m₁ := 0) (m₂ := 0)]
    simp

/-- Require `n` wires to be zero in `GLA` (`wcounit` on every wire). -/
def GLA.wzeroCounitN : (n : ℕ) → GLA k n 0
  | 0 => .id 0
  | n + 1 => .tensor (wzeroCounitN n) .wcounit

theorem GLA.mem_eval_wzeroCounitN {n : ℕ} {u : Fin n → k} {v : Fin 0 → k} :
    (u, v) ∈ (GLA.wzeroCounitN (k := k) n).eval ↔ u = 0 := by
  induction n generalizing v with
  | zero =>
    simp only [GLA.wzeroCounitN, GLA.eval, LinRel.mem_id_iff]
    constructor <;> (intro _; ext i; exact Fin.elim0 i)
  | succ n ih =>
    change (u, v) ∈ (GLA.wzeroCounitN (k := k) n).eval.tensor wunitLin.conv ↔ u = 0
    rw [LinRel.mem_tensor_iff (n₁ := 0) (n₂ := 0), ih, LinRel.mem_conv_iff, mem_wunitLin_iff]
    constructor
    · rintro ⟨hL, hR⟩
      apply vec_ext_append
      · exact hL
      · ext i; fin_cases i; exact hR
    · rintro rfl; exact ⟨rfl, rfl⟩

private def GLA.castHom {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (d : GLA k m₁ n₁) : GLA k m₂ n₂ :=
  hm ▸ hn ▸ d

private theorem GLA.mem_eval_castHom {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (d : GLA k m₁ n₁) (u : Fin m₂ → k) (v : Fin n₂ → k) :
    (u, v) ∈ (GLA.castHom hm hn d).eval ↔ (vecCast hm.symm u, vecCast hn.symm v) ∈ d.eval := by
  subst hm; subst hn; rfl

/-- Copy `n` wires into `n + n` wires (`u ↦ (u, u)`). -/
def GLA.copyN : (n : ℕ) → GLA k n (n + n)
  | 0 => .id 0
  | n + 1 =>
    .comp (.tensor (copyN n) .bcomult)
      (GLA.castHom (by omega) (by omega) (.tensor (.tensor (.id n) (.swap n 1)) (.id 1)))

theorem GLA.mem_eval_copyN {n : ℕ} {u : Fin n → k} {v : Fin (n + n) → k} :
    (u, v) ∈ (GLA.copyN (k := k) n).eval ↔ vecLeft v = u ∧ vecRight v = u := by
  induction n with
  | zero =>
    simp only [GLA.copyN, GLA.eval, LinRel.mem_id_iff]
    constructor
    · rintro rfl; exact ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
    · intro _; ext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [GLA.copyN, GLA.eval, LinRel.mem_comp_iff, LinRel.mem_tensor_iff, mem_bcomultLin_iff]
    constructor
    · rintro ⟨w, ⟨hwL, hr0, hr1⟩, hcast⟩
      rw [ih] at hwL
      rw [GLA.mem_eval_castHom] at hcast
      simp only [GLA.eval, LinRel.mem_tensor_iff, LinRel.mem_id_iff, LinRel.mem_swap_iff] at hcast
      obtain ⟨⟨h1, h2a, h2b⟩, h3⟩ := hcast
      obtain ⟨hwLL, hwLR⟩ := hwL
      constructor
      · ext i
        by_cases hi : i.1 < n
        · have h1i := congrFun h1 ⟨i.1, hi⟩
          have hwLLi := congrFun hwLL ⟨i.1, hi⟩
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h1i hwLLi ⊢
          exact (vec_congr v (by simp)).trans <|
            h1i.symm.trans <| (vec_congr w (by simp)).trans <|
            hwLLi.trans (vec_congr u (by simp))
        · have hni : i.1 = n := by omega
          have h2bi := congrFun h2b 0
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h2bi hr0 ⊢
          exact (vec_congr v (by simp [hni])).trans <|
            h2bi.symm.trans <| (vec_congr w (by simp)).trans <|
            hr0.trans (vec_congr u (by simp [hni]))
      · ext i
        by_cases hi : i.1 < n
        · have h2ai := congrFun h2a ⟨i.1, hi⟩
          have hwLRi := congrFun hwLR ⟨i.1, hi⟩
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h2ai hwLRi ⊢
          exact (vec_congr v (by simp; omega)).trans <|
            h2ai.symm.trans <| (vec_congr w (by simp; omega)).trans <|
            hwLRi.trans (vec_congr u (by simp))
        · have hni : i.1 = n := by omega
          have h3i := congrFun h3 0
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h3i hr1 ⊢
          exact (vec_congr v (by simp [hni]; omega)).trans <|
            h3i.symm.trans <| (vec_congr w (by simp; omega)).trans <|
            hr1.trans (vec_congr u (by simp [hni]))
    · rintro ⟨hL, hR⟩
      let w0 := vecAppend (vecAppend (vecLeft (n := 1) u) (vecLeft (n := 1) u))
        (vec2 (u (Fin.last n)) (u (Fin.last n)))
      refine ⟨w0, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [ih]; exact ⟨by simp [w0], by simp [w0]⟩
      · dsimp only [w0, vecRight_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        have h0 : (⟨(Fin.natAdd (n + n) (0 : Fin 2)).1 - (n + n), by simp⟩ : Fin 2) = 0 :=
          Fin.ext (by simp)
        rw [h0, vec2_zero]
        exact vec_congr u (by simp)
      · dsimp only [w0, vecRight_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        have h1 : (⟨(Fin.natAdd (n + n) (1 : Fin 2)).1 - (n + n), by simp⟩ : Fin 2) = 1 :=
          Fin.ext (by simp)
        rw [h1, vec2_one]
        exact vec_congr u (by simp)
      · rw [GLA.mem_eval_castHom]
        simp only [GLA.eval, LinRel.mem_tensor_iff, LinRel.mem_id_iff, LinRel.mem_swap_iff]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · ext j
          have hj : v (Fin.castAdd (n + 1) (Fin.castSucc j)) = u (Fin.castSucc j) :=
            congrFun hL (Fin.castSucc j)
          dsimp only [w0, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp)]
          exact (vec_congr u (by simp)).trans (hj.symm.trans (vec_congr v (by simp)))
        · ext j
          have hj : v (Fin.natAdd (n + 1) (Fin.castSucc j)) = u (Fin.castSucc j) :=
            congrFun hR (Fin.castSucc j)
          dsimp only [w0, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
          exact (vec_congr u (by simp)).trans (hj.symm.trans (vec_congr v (by simp; omega)))
        · ext j; fin_cases j
          have hj : v (Fin.castAdd (n + 1) (Fin.last n)) = u (Fin.last n) :=
            congrFun hL (Fin.last n)
          dsimp only [w0, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp)]
          exact (vec_congr (vec2 (u (Fin.last n)) (u (Fin.last n)))
              (j := 0) (by simp)).trans <|
            (vec2_zero _ _).trans (hj.symm.trans (vec_congr v (by simp)))
        · ext j; fin_cases j
          have hj : v (Fin.natAdd (n + 1) (Fin.last n)) = u (Fin.last n) :=
            congrFun hR (Fin.last n)
          dsimp only [w0, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp)]
          exact (vec_congr (vec2 (u (Fin.last n)) (u (Fin.last n)))
              (j := 1) (by simp; omega)).trans <|
            (vec2_one _ _).trans (hj.symm.trans (vec_congr v (by simp)))

/-- `n`-wire black cup `0 → n + n` (`() ↦ (v, v)`). -/
def GLA.bcupN (n : ℕ) : GLA k 0 (n + n) :=
  .comp (GLA.bunitN n) (GLA.copyN n)

theorem GLA.mem_eval_bcupN {n : ℕ} {u : Fin 0 → k} {v : Fin (n + n) → k} :
    (u, v) ∈ (GLA.bcupN (k := k) n).eval ↔ vecLeft v = vecRight v := by
  simp only [GLA.bcupN, GLA.eval, LinRel.mem_comp_iff, GLA.eval_bunitN, Submodule.mem_top,
    true_and, GLA.mem_eval_copyN]
  exact ⟨fun ⟨w, h1, h2⟩ ↦ h1.trans h2.symm, fun h ↦ ⟨vecRight v, h, rfl⟩⟩

/-- Realize a linear functional `x ↦ vecDot w x` in `GLA k n 1`. -/
def GLA.linearForm : {n : ℕ} → (Fin n → k) → GLA k n 1
  | 0, _ => .wunit
  | n + 1, w =>
    .comp (.tensor (linearForm (fun i : Fin n ↦ w (Fin.castSucc i))) (.scalar (w (Fin.last n))))
      .wmult

theorem GLA.mem_eval_linearForm {n : ℕ} (w : Fin n → k) {u : Fin n → k} {v : Fin 1 → k} :
    (u, v) ∈ (GLA.linearForm w).eval ↔ v 0 = vecDot w u := by
  induction n generalizing v with
  | zero =>
    simp [GLA.linearForm, GLA.eval, vecDot_eq_sum]
  | succ n ih =>
    simp only [GLA.linearForm, GLA.eval, LinRel.mem_comp_iff, LinRel.mem_tensor_iff,
      mem_scalarLin_iff]
    constructor
    · rintro ⟨z, ⟨hzL, hzR⟩, hv⟩
      rw [ih] at hzL
      rw [mem_wmultLin_iff] at hv
      rw [hv]
      have hz0 : z 0 = vecLeft (m := 1) (n := 1) z 0 := rfl
      have hz1 : z 1 = vecRight (m := 1) (n := 1) z 0 := rfl
      rw [hz0, hz1, hzL, hzR, vecDot_eq_sum, vecDot_eq_sum, Fin.sum_univ_castSucc]
      rfl
    · intro hv
      let s1 : k := vecDot (fun i : Fin n ↦ w (Fin.castSucc i)) (vecLeft (n := 1) u)
      let s2 : k := w (Fin.last n) * u (Fin.last n)
      refine ⟨vec2 s1 s2, ⟨?_, ?_⟩, ?_⟩
      · rw [ih]; rfl
      · rfl
      · rw [mem_wmultLin_iff]
        rw [hv, vecDot_eq_sum, Fin.sum_univ_castSucc]
        simp only [vec2_zero, vec2_one, s1, s2, vecDot_eq_sum, vecLeft_apply]
        rfl

/-- Realize a matrix multiplication `x ↦ fun j ↦ vecDot (A j) x` in `GLA k n r`. -/
def GLA.ofMatrix : {r n : ℕ} → (Fin r → Fin n → k) → GLA k n r
  | 0, n, _ => GLA.bdeleteN n
  | r + 1, n, A =>
    .comp (GLA.copyN n)
      (.tensor (ofMatrix (fun j : Fin r ↦ A (Fin.castSucc j))) (GLA.linearForm (A (Fin.last r))))

theorem GLA.mem_eval_ofMatrix {r n : ℕ} (A : Fin r → Fin n → k)
    {u : Fin n → k} {v : Fin r → k} :
    (u, v) ∈ (GLA.ofMatrix A).eval ↔ ∀ j : Fin r, v j = vecDot (A j) u := by
  induction r generalizing u with
  | zero =>
    simp [GLA.ofMatrix, GLA.eval_bdeleteN]
  | succ r ih =>
    simp only [GLA.ofMatrix, GLA.eval, LinRel.mem_comp_iff, GLA.mem_eval_copyN,
      LinRel.mem_tensor_iff]
    constructor
    · rintro ⟨w, ⟨hwL, hwR⟩, hL, hR⟩ j
      rw [ih] at hL
      rw [GLA.mem_eval_linearForm] at hR
      rw [hwL] at hL
      rw [hwR] at hR
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact hR
      · exact hL i
    · intro h
      refine ⟨vecAppend u u, ⟨by simp, by simp⟩, ?_, ?_⟩
      · rw [ih]
        intro i
        rw [vecLeft_vecAppend]
        exact (vec_congr v (by simp)).trans (h (Fin.castSucc i))
      · rw [GLA.mem_eval_linearForm, vecRight_vecAppend]
        exact (vec_congr v (by simp)).trans (h (Fin.last r))

/-- Fullness of `GLA`: every linear relation in `LinRel_k(m, n)` is the denotation of a `GLA_k`
diagram (`main.tex:223-225`). -/
theorem GLA.exists_eval_eq {m n : ℕ} (R : LinRel k m n) :
    ∃ d : GLA k m n, d.eval = R := by
  classical
  let eProd : (Fin (m + n) → k) ≃ₗ[k] ((Fin m → k) × (Fin n → k)) :=
    { toFun := fun x ↦ (vecLeft x, vecRight x)
      invFun := fun p ↦ vecAppend p.1 p.2
      left_inv := vecAppend_vecLeft_vecRight
      right_inv := fun ⟨u, v⟩ ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : Submodule k (Fin (m + n) → k) := R.comap eProd.toLinearMap
  let Q := (Fin (m + n) → k) ⧸ L
  let r := Module.finrank k Q
  let eQ : Q ≃ₗ[k] (Fin r → k) := (Module.finBasis k Q).equivFun
  let f : (Fin (m + n) → k) →ₗ[k] (Fin r → k) := eQ.toLinearMap.comp L.mkQ
  have hker : ∀ x, f x = 0 ↔ x ∈ L := by
    intro x
    change eQ (L.mkQ x) = 0 ↔ x ∈ L
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let A : Fin r → Fin (m + n) → k := fun j i ↦ f (Pi.single i 1) j
  have hf_eq : ∀ x j, f x j = vecDot (A j) x := by
    intro x j
    let gj : (Fin (m + n) → k) →ₗ[k] k :=
      { toFun := fun z ↦ f z j
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    exact linearFunctional_eq_vecDot gj x
  let dKer : GLA k (m + n) 0 := .comp (GLA.ofMatrix A) (GLA.wzeroCounitN r)
  have hdKer : ∀ x (z : Fin 0 → k), (x, z) ∈ dKer.eval ↔ x ∈ L := by
    intro x z
    simp only [dKer, GLA.eval, LinRel.mem_comp_iff, GLA.mem_eval_ofMatrix,
      GLA.mem_eval_wzeroCounitN]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← hker]
      ext j
      rw [hf_eq, ← hw j]
    · intro hx
      refine ⟨0, fun j ↦ ?_, rfl⟩
      rw [← hf_eq, (hker x).mpr hx]
  let d : GLA k m n :=
    .comp (.tensor (.id m) (GLA.bcupN n))
      (.comp (GLA.castHom (m₂ := m + (n + n)) (n₂ := 0 + n) (by omega) rfl (.tensor dKer (.id n)))
        (GLA.castHom (m₂ := 0 + n) (n₂ := n) (by omega) rfl (.id n)))
  refine ⟨d, ?_⟩
  ext ⟨u, v⟩
  simp only [d, GLA.eval, LinRel.mem_comp_iff]
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hv⟩
    rw [LinRel.mem_tensor_iff (m₁ := m) (m₂ := 0)] at hw₁
    obtain ⟨hw₁L, hw₁R⟩ := hw₁
    rw [LinRel.mem_id_iff] at hw₁L
    rw [GLA.mem_eval_bcupN] at hw₁R
    rw [GLA.mem_eval_castHom] at hw₂ hv
    simp only [GLA.eval, LinRel.mem_tensor_iff, LinRel.mem_id_iff] at hw₂ hv
    obtain ⟨hL, hR⟩ := hw₂
    rw [hdKer] at hL
    have heqL : vecLeft (vecCast (by omega : m + (n + n) = (m + n) + n) w₁) =
        vecAppend u v := by
      apply vec_ext_append
      · ext i
        have hi := congrFun hw₁L i
        dsimp only [vecLeft_apply, vecCast_apply] at hi ⊢
        rw [vecAppend_apply_lt _ _ _ (by simp)]
        exact (vec_congr w₁ (by simp)).trans (hi.symm.trans (vec_congr u (by simp)))
      · ext j
        have h1 := congrFun hw₁R j
        have h2 := congrFun hR j
        have h3 := congrFun hv j
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h1 h2 h3 ⊢
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact (vec_congr w₁ (by simp)).trans <|
          h1.trans <| (vec_congr w₁ (by simp; omega)).trans <|
          h2.trans <| (vec_congr w₂ (by simp)).trans <|
          h3.trans (vec_congr v (by simp))
    rw [heqL] at hL
    change (vecLeft (vecAppend u v), vecRight (vecAppend u v)) ∈ R at hL
    simpa using hL
  · intro huv
    let w₁ : Fin (m + (n + n)) → k := vecAppend u (vecAppend v v)
    let w₂ : Fin (0 + n) → k := vecAppend Fin.elim0 v
    refine ⟨w₁, ?_, w₂, ?_, ?_⟩
    · rw [LinRel.mem_tensor_iff (m₁ := m) (m₂ := 0)]
      refine ⟨?_, ?_⟩
      · rw [LinRel.mem_id_iff]
        ext i; dsimp only [w₁, vecLeft_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp)]
        exact vec_congr u (by simp)
      · rw [GLA.mem_eval_bcupN]
        ext j; simp [w₁]
    · rw [GLA.mem_eval_castHom]
      simp only [GLA.eval, LinRel.mem_tensor_iff, LinRel.mem_id_iff]
      refine ⟨?_, ?_⟩
      · rw [hdKer]
        have hL : vecLeft (vecCast (by omega : m + (n + n) = (m + n) + n) w₁) =
            vecAppend u v := by
          apply vec_ext_append
          · ext i
            dsimp only [w₁, vecLeft_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
            exact vec_congr u (by simp)
          · ext j
            dsimp only [w₁, vecLeft_apply, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp),
              vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr v (by simp)
        rw [hL]
        change (vecLeft (vecAppend u v), vecRight (vecAppend u v)) ∈ R
        simpa using huv
      · ext j
        dsimp only [w₁, w₂, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega),
          vecAppend_apply_ge _ _ _ (by omega)]
        exact vec_congr v (by dsimp; omega)
    · rw [GLA.mem_eval_castHom]
      simp only [GLA.eval, LinRel.mem_id_iff]
      ext j
      dsimp only [w₂, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by omega)]
      exact vec_congr v (by simp)

/-- Shift a single wire by a constant `a : k` (`x ↦ x + a`). -/
def GAA.shift1 (a : k) : GAA k 1 1 :=
  .comp (GAA.tensor (.id 1) (.const a)) .wmult

theorem GAA.mem_eval_shift1 (a : k) {u v : Fin 1 → k} :
    (u, v) ∈ (GAA.shift1 a).eval ↔ v 0 = u 0 + a := by
  rw [GAA.shift1, mem_eval_comp]
  constructor
  · rintro ⟨w, hw, hv⟩
    rw [mem_eval_tensor (m₁ := 1) (m₂ := 0)] at hw
    obtain ⟨hL, hR⟩ := hw
    rw [mem_eval_id] at hL
    rw [mem_eval_const] at hR
    rw [mem_eval_wmult] at hv
    have hw0 : w 0 = u 0 := by simpa [vecLeft_apply] using (congrFun hL 0).symm
    have hw1 : w 1 = a := by simpa [vecRight_apply] using hR
    rw [hv, hw0, hw1]
  · intro hv
    refine ⟨vec2 (u 0) a, ?_, ?_⟩
    · rw [mem_eval_tensor (m₁ := 1) (m₂ := 0), mem_eval_id, mem_eval_const]
      exact ⟨by ext i; fin_cases i; rfl, rfl⟩
    · rw [mem_eval_wmult]
      simpa using hv

/-- Shift a bundle of `n` wires by a vector `c : Fin n → k` (`x ↦ x + c`). -/
def GAA.shiftVec : {n : ℕ} → (Fin n → k) → GAA k n n
  | 0, _ => .id 0
  | n + 1, c =>
    .tensor (shiftVec (fun i : Fin n ↦ c (Fin.castSucc i))) (GAA.shift1 (c (Fin.last n)))

theorem GAA.mem_eval_shiftVec {n : ℕ} (c : Fin n → k) {u v : Fin n → k} :
    (u, v) ∈ (GAA.shiftVec c).eval ↔ v = u + c := by
  induction n with
  | zero =>
    simp only [GAA.shiftVec, mem_eval_id]
    constructor <;> (intro _; ext i; exact Fin.elim0 i)
  | succ n ih =>
    simp only [GAA.shiftVec, mem_eval_tensor]
    rw [ih, GAA.mem_eval_shift1]
    constructor
    · rintro ⟨hL, hR⟩
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact hR
      · exact congrFun hL j
    · rintro rfl
      exact ⟨by ext j; rfl, rfl⟩

/-- Empty affine relation `⊥ : AffRel k m n` as a `GAA k m n` diagram. -/
def GAA.emptyDiag (m n : ℕ) : GAA k m n :=
  .comp (.tensor (GLA.bdeleteN m).toGAA (.comp .one .wcounit)) (GLA.bunitN n).toGAA

theorem GAA.eval_emptyDiag (m n : ℕ) : (GAA.emptyDiag (k := k) m n).eval = ⊥ := by
  ext ⟨u, v⟩
  rw [GAA.emptyDiag, mem_eval_comp]
  simp only [AffineSubspace.notMem_bot, iff_false, not_exists, not_and]
  intro w hw _
  rw [mem_eval_tensor (m₁ := m) (m₂ := 0) (n₁ := 0) (n₂ := 0)] at hw
  have hbot := hw.2
  rw [GAA.one_empty] at hbot
  simp only [AffineSubspace.notMem_bot] at hbot

/-- Fullness of `GAA`: every affine relation in `AffRel_k(m, n)` is the denotation of a `GAA_k`
diagram (`main.tex:251-256`). -/
theorem GAA.exists_eval_eq {m n : ℕ} (R : AffRel k m n) :
    ∃ d : GAA k m n, d.eval = R := by
  by_cases hne : (R : Set ((Fin m → k) × (Fin n → k))).Nonempty
  · obtain ⟨⟨u₀, v₀⟩, h₀⟩ := hne
    obtain ⟨dL, hdL⟩ := GLA.exists_eval_eq (R.direction)
    refine ⟨.comp (GAA.shiftVec (-u₀)) (.comp dL.toGAA (GAA.shiftVec v₀)), ?_⟩
    ext ⟨u, v⟩
    simp only [mem_eval_comp, GAA.mem_eval_shiftVec, GAA.eval_toGAA, hdL, LinRel.mem_toAffRel_iff]
    constructor
    · rintro ⟨u', rfl, v', hv', rfl⟩
      have hdir : (u + -u₀, v') ∈ R.direction := hv'
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir h₀
      simpa [vadd_eq_add, add_assoc, neg_add_cancel_right] using hmem
    · intro huv
      refine ⟨u + -u₀, rfl, v - v₀, ?_, by simp⟩
      have hsub := AffineSubspace.vsub_mem_direction huv h₀
      simpa [vsub_eq_sub, sub_eq_add_neg] using hsub
  · refine ⟨GAA.emptyDiag m n, ?_⟩
    rw [GAA.eval_emptyDiag]
    ext p
    simp only [AffineSubspace.notMem_bot, false_iff]
    intro hp
    exact hne ⟨p, hp⟩

end Fullness

end

end Papers.arxiv_2106_07763
