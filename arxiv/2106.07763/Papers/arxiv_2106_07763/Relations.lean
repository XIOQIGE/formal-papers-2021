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

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear and Affine Relations (`LinRel` and `AffRel`)

This module formalizes the semantic categories `LinRel_k` and `AffRel_k` from Section 2 of
Guillaume Boisseau and Paweł Sobociński, *String Diagrammatic Electrical Circuit Theory*
(`arXiv:2106.07763`, `main.tex:185-268`):

- `LinRel k m n`: linear subspaces of `k^m × k^n` (`Submodule k ((Fin m → k) × (Fin n → k))`),
  equipped with relational composition, monoidal product, symmetry, converse, color-swap duality
  (`LinRel.colorSwap`), and transpose (`LinRel.transpose`).
- `AffRel k m n`: affine subspaces of `k^m × k^n`
  (`AffineSubspace k ((Fin m → k) × (Fin n → k))`), including the empty relation `⊥`.
-/

namespace Papers.arxiv_2106_07763

public section

universe u

section VecHelpers

variable {α : Type u}

/-- Restrict a tuple of length `m + n` to its left block of length `m`. -/
@[expose] def vecLeft {m n : ℕ} (v : Fin (m + n) → α) : Fin m → α :=
  fun i ↦ v (Fin.castAdd n i)

/-- Restrict a tuple of length `m + n` to its right block of length `n`. -/
@[expose] def vecRight {m n : ℕ} (v : Fin (m + n) → α) : Fin n → α :=
  fun j ↦ v (Fin.natAdd m j)

/-- Concatenate a tuple of length `m` with a tuple of length `n`. -/
@[expose] def vecAppend {m n : ℕ} (u : Fin m → α) (v : Fin n → α) : Fin (m + n) → α :=
  Fin.append u v

theorem vecLeft_apply {m n : ℕ} (v : Fin (m + n) → α) (i : Fin m) :
    vecLeft v i = v (Fin.castAdd n i) := rfl

theorem vecRight_apply {m n : ℕ} (v : Fin (m + n) → α) (j : Fin n) :
    vecRight v j = v (Fin.natAdd m j) := rfl

theorem vecAppend_apply {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (i : Fin (m + n)) :
    vecAppend u v i = Fin.append u v i := rfl

@[simp]
theorem vecLeft_vecAppend {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    vecLeft (vecAppend u v) = u := by
  ext i
  exact Fin.append_left u v i

@[simp]
theorem vecRight_vecAppend {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    vecRight (vecAppend u v) = v := by
  ext j
  exact Fin.append_right u v j

@[simp]
theorem vecAppend_vecLeft_vecRight {m n : ℕ} (v : Fin (m + n) → α) :
    vecAppend (vecLeft v) (vecRight v) = v :=
  Fin.append_castAdd_natAdd

theorem vecAppend_eq_iff {m n : ℕ} {u₁ u₂ : Fin m → α} {v₁ v₂ : Fin n → α} :
    vecAppend u₁ v₁ = vecAppend u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg vecLeft h, by simpa using congrArg vecRight h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem vec_ext_append {m n : ℕ} {x y : Fin (m + n) → α}
    (hL : vecLeft x = vecLeft y) (hR : vecRight x = vecRight y) : x = y := by
  rw [← vecAppend_vecLeft_vecRight x, ← vecAppend_vecLeft_vecRight y, hL, hR]

theorem vecAppend_apply_lt {m n : ℕ} (u : Fin m → α) (v : Fin n → α)
    (i : Fin (m + n)) (h : i.1 < m) : vecAppend u v i = u ⟨i.1, h⟩ := by
  have hi : i = Fin.castAdd n ⟨i.1, h⟩ := Fin.ext rfl
  conv_lhs => rw [hi]
  exact Fin.append_left u v ⟨i.1, h⟩

theorem vecAppend_apply_ge {m n : ℕ} (u : Fin m → α) (v : Fin n → α)
    (i : Fin (m + n)) (h : m ≤ i.1) : vecAppend u v i = v ⟨i.1 - m, by omega⟩ := by
  have hi : i = Fin.natAdd m ⟨i.1 - m, by omega⟩ := Fin.ext (by simp; omega)
  conv_lhs => rw [hi]
  exact Fin.append_right u v ⟨i.1 - m, by omega⟩

theorem vec_congr {n : ℕ} (f : Fin n → α) {i j : Fin n} (h : i.1 = j.1) : f i = f j :=
  congrArg f (Fin.ext h)

/-- Cast a length-`n` tuple along an equality `h : n = m`. -/
@[expose] def vecCast {n m : ℕ} (h : n = m) (v : Fin n → α) : Fin m → α :=
  fun i ↦ v (Fin.cast h.symm i)

@[simp]
theorem vecCast_rfl {n : ℕ} (v : Fin n → α) : vecCast rfl v = v := rfl

@[simp]
theorem vecCast_vecCast {n m p : ℕ} (h₁ : n = m) (h₂ : m = p) (v : Fin n → α) :
    vecCast h₂ (vecCast h₁ v) = vecCast (h₁.trans h₂) v := by
  subst h₁; subst h₂; rfl

theorem vecCast_apply {n m : ℕ} (h : n = m) (v : Fin n → α) (i : Fin m) :
    vecCast h v i = v (Fin.cast h.symm i) := rfl

/-- Singleton tuple of length `1`. -/
@[expose] def vec1 (x : α) : Fin 1 → α := fun _ ↦ x

/-- Pair tuple of length `2`. -/
@[expose] def vec2 (x y : α) : Fin 2 → α := ![x, y]

theorem vec2_apply (x y : α) (i : Fin 2) : vec2 x y i = ![x, y] i := rfl

@[simp]
theorem vec1_apply (x : α) (i : Fin 1) : vec1 x i = x := rfl

@[simp]
theorem vec1_eq_iff {x y : α} : vec1 x = vec1 y ↔ x = y := by
  constructor
  · intro h; exact congrFun h 0
  · rintro rfl; rfl

@[simp]
theorem vec1_eta (v : Fin 1 → α) : vec1 (v 0) = v := by
  ext i
  fin_cases i
  rfl

@[simp]
theorem vec2_zero (x y : α) : vec2 x y 0 = x := rfl

@[simp]
theorem vec2_one (x y : α) : vec2 x y 1 = y := rfl

@[simp]
theorem vec2_eta (v : Fin 2 → α) : vec2 (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

theorem vec2_eq_iff {x₁ y₁ x₂ y₂ : α} : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem vecAppend_vec1 {x y : α} : vecAppend (vec1 x) (vec1 y) = vec2 x y := by
  ext i
  fin_cases i <;> rfl

theorem vecLeft_vec2 (x y : α) : vecLeft (m := 1) (n := 1) (vec2 x y) = vec1 x := by
  ext i
  fin_cases i
  rfl

theorem vecRight_vec2 (x y : α) : vecRight (m := 1) (n := 1) (vec2 x y) = vec1 y := by
  ext i
  fin_cases i
  rfl

@[simp]
theorem vecLeft_add [Add α] {m n : ℕ} (x y : Fin (m + n) → α) :
    vecLeft (x + y) = vecLeft x + vecLeft y := rfl

@[simp]
theorem vecRight_add [Add α] {m n : ℕ} (x y : Fin (m + n) → α) :
    vecRight (x + y) = vecRight x + vecRight y := rfl

@[simp]
theorem vecLeft_zero [Zero α] {m n : ℕ} :
    vecLeft (m := m) (n := n) (0 : Fin (m + n) → α) = 0 := rfl

@[simp]
theorem vecRight_zero [Zero α] {m n : ℕ} :
    vecRight (m := m) (n := n) (0 : Fin (m + n) → α) = 0 := rfl

@[simp]
theorem vecLeft_neg [Neg α] {m n : ℕ} (x : Fin (m + n) → α) :
    vecLeft (-x) = -vecLeft x := rfl

@[simp]
theorem vecRight_neg [Neg α] {m n : ℕ} (x : Fin (m + n) → α) :
    vecRight (-x) = -vecRight x := rfl

@[simp]
theorem vecLeft_sub [Sub α] {m n : ℕ} (x y : Fin (m + n) → α) :
    vecLeft (x - y) = vecLeft x - vecLeft y := rfl

@[simp]
theorem vecRight_sub [Sub α] {m n : ℕ} (x y : Fin (m + n) → α) :
    vecRight (x - y) = vecRight x - vecRight y := rfl

@[simp]
theorem vecLeft_smul {β : Type*} [SMul β α] {m n : ℕ} (c : β) (x : Fin (m + n) → α) :
    vecLeft (c • x) = c • vecLeft x := rfl

@[simp]
theorem vecRight_smul {β : Type*} [SMul β α] {m n : ℕ} (c : β) (x : Fin (m + n) → α) :
    vecRight (c • x) = c • vecRight x := rfl

@[simp]
theorem vecAppend_add [Add α] {m n : ℕ} (u₁ u₂ : Fin m → α) (v₁ v₂ : Fin n → α) :
    vecAppend (u₁ + u₂) (v₁ + v₂) = vecAppend u₁ v₁ + vecAppend u₂ v₂ := by
  apply vec_ext_append <;> simp

@[simp]
theorem vecAppend_sub [Sub α] {m n : ℕ} (u₁ u₂ : Fin m → α) (v₁ v₂ : Fin n → α) :
    vecAppend (u₁ - u₂) (v₁ - v₂) = vecAppend u₁ v₁ - vecAppend u₂ v₂ := by
  apply vec_ext_append <;> simp

@[simp]
theorem vecAppend_neg [Neg α] {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    vecAppend (-u) (-v) = -vecAppend u v := by
  apply vec_ext_append <;> simp

@[simp]
theorem vecAppend_zero [Zero α] {m n : ℕ} :
    vecAppend (0 : Fin m → α) (0 : Fin n → α) = 0 := by
  apply vec_ext_append <;> simp

@[simp]
theorem vecAppend_smul {β : Type*} [SMul β α] {m n : ℕ} (c : β)
    (u : Fin m → α) (v : Fin n → α) :
    vecAppend (c • u) (c • v) = c • vecAppend u v := by
  apply vec_ext_append <;> simp

/-- Standard dot product on `Fin n → k`. -/
def vecDot {k : Type u} [Semiring k] {n : ℕ} (u v : Fin n → k) : k :=
  ∑ i : Fin n, u i * v i

theorem vecDot_eq_sum {k : Type u} [Semiring k] {n : ℕ} (u v : Fin n → k) :
    vecDot u v = ∑ i : Fin n, u i * v i := by
  rw [vecDot]

theorem vecDot_comm {k : Type u} [CommSemiring k] {n : ℕ} (u v : Fin n → k) :
    vecDot u v = vecDot v u := by
  simp only [vecDot, mul_comm]

theorem vecDot_add_left {k : Type u} [Semiring k] {n : ℕ} (u₁ u₂ v : Fin n → k) :
    vecDot (u₁ + u₂) v = vecDot u₁ v + vecDot u₂ v := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem vecDot_add_right {k : Type u} [Semiring k] {n : ℕ} (u v₁ v₂ : Fin n → k) :
    vecDot u (v₁ + v₂) = vecDot u v₁ + vecDot u v₂ := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem vecDot_smul_left {k : Type u} [CommSemiring k] {n : ℕ} (c : k) (u v : Fin n → k) :
    vecDot (c • u) v = c * vecDot u v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem vecDot_smul_right {k : Type u} [CommSemiring k] {n : ℕ} (c : k) (u v : Fin n → k) :
    vecDot u (c • v) = c * vecDot u v := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

theorem vecDot_neg_left {k : Type u} [Ring k] {n : ℕ} (u v : Fin n → k) :
    vecDot (-u) v = -vecDot u v := by
  simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem vecDot_neg_right {k : Type u} [Ring k] {n : ℕ} (u v : Fin n → k) :
    vecDot u (-v) = -vecDot u v := by
  simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem vecDot_sub_left {k : Type u} [Ring k] {n : ℕ} (u₁ u₂ v : Fin n → k) :
    vecDot (u₁ - u₂) v = vecDot u₁ v - vecDot u₂ v := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem vecDot_sub_right {k : Type u} [Ring k] {n : ℕ} (u v₁ v₂ : Fin n → k) :
    vecDot u (v₁ - v₂) = vecDot u v₁ - vecDot u v₂ := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem vecDot_zero_left {k : Type u} [Semiring k] {n : ℕ} (v : Fin n → k) :
    vecDot (0 : Fin n → k) v = 0 := by
  simp [vecDot]

@[simp]
theorem vecDot_zero_right {k : Type u} [Semiring k] {n : ℕ} (u : Fin n → k) :
    vecDot u (0 : Fin n → k) = 0 := by
  simp [vecDot]

theorem vecDot_append {k : Type u} [Semiring k] {m n : ℕ}
    (u₁ v₁ : Fin m → k) (u₂ v₂ : Fin n → k) :
    vecDot (vecAppend u₁ u₂) (vecAppend v₁ v₂) = vecDot u₁ v₁ + vecDot u₂ v₂ := by
  simp only [vecDot, Fin.sum_univ_add, vecAppend, Fin.append_left, Fin.append_right]

theorem vecDot_split {k : Type u} [Semiring k] {m n : ℕ} (x y : Fin (m + n) → k) :
    vecDot x y = vecDot (vecLeft x) (vecLeft y) + vecDot (vecRight x) (vecRight y) := by
  conv_lhs => rw [← vecAppend_vecLeft_vecRight x, ← vecAppend_vecLeft_vecRight y]
  exact vecDot_append (vecLeft x) (vecLeft y) (vecRight x) (vecRight y)

/-- Express any linear functional on `Fin n → k` as a dot product against its basis values. -/
theorem linearFunctional_eq_vecDot {k : Type u} [Field k] {n : ℕ}
    (g : (Fin n → k) →ₗ[k] k) (x : Fin n → k) :
    g x = vecDot (fun i ↦ g (Pi.single i 1)) x := by
  classical
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : k) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, vecDot, mul_comm]

end VecHelpers

section LinearRelations

/-- Arrows `m → n` in the prop `LinRel_k` of linear relations over a field `k`:
linear subspaces of `k^m × k^n`. -/
abbrev LinRel (k : Type u) [Field k] (m n : ℕ) :=
  Submodule k ((Fin m → k) × (Fin n → k))

variable {k : Type u} [Field k]

namespace LinRel

/-- Identity linear relation `n → n`. -/
def id (n : ℕ) : LinRel k n n where
  carrier := {p | p.1 = p.2}
  add_mem' := by rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂; dsimp at h₁ h₂ ⊢; rw [h₁, h₂]
  zero_mem' := rfl
  smul_mem' := by rintro c ⟨a, b⟩ h; dsimp at h ⊢; rw [h]

@[simp]
theorem mem_id_iff {n : ℕ} {u v : Fin n → k} :
    (u, v) ∈ (LinRel.id (k := k) n) ↔ u = v :=
  Iff.rfl

/-- Relational composition `R ; S` of linear relations `R : m → n` and `S : n → p`. -/
def comp {m n p : ℕ} (R : LinRel k m n) (S : LinRel k n p) : LinRel k m p where
  carrier := {q | ∃ v : Fin n → k, (q.1, v) ∈ R ∧ (v, q.2) ∈ S}
  add_mem' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ⟨v₁, hR₁, hS₁⟩ ⟨v₂, hR₂, hS₂⟩
    exact ⟨v₁ + v₂, R.add_mem hR₁ hR₂, S.add_mem hS₁ hS₂⟩
  zero_mem' := ⟨0, R.zero_mem, S.zero_mem⟩
  smul_mem' := by
    rintro c ⟨u, w⟩ ⟨v, hR, hS⟩
    exact ⟨c • v, R.smul_mem c hR, S.smul_mem c hS⟩

theorem mem_comp_iff {m n p : ℕ} {R : LinRel k m n} {S : LinRel k n p}
    {u : Fin m → k} {w : Fin p → k} :
    (u, w) ∈ R.comp S ↔ ∃ v : Fin n → k, (u, v) ∈ R ∧ (v, w) ∈ S :=
  Iff.rfl

/-- Monoidal product `R ⊕ S` of linear relations. -/
def tensor {m₁ n₁ m₂ n₂ : ℕ} (R : LinRel k m₁ n₁) (S : LinRel k m₂ n₂) :
    LinRel k (m₁ + m₂) (n₁ + n₂) where
  carrier := {q | (vecLeft q.1, vecLeft q.2) ∈ R ∧ (vecRight q.1, vecRight q.2) ∈ S}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨hR₁, hS₁⟩ ⟨hR₂, hS₂⟩
    exact ⟨R.add_mem hR₁ hR₂, S.add_mem hS₁ hS₂⟩
  zero_mem' := ⟨R.zero_mem, S.zero_mem⟩
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨hR, hS⟩
    exact ⟨R.smul_mem c hR, S.smul_mem c hS⟩

theorem mem_tensor_iff {m₁ n₁ m₂ n₂ : ℕ} {R : LinRel k m₁ n₁} {S : LinRel k m₂ n₂}
    {u : Fin (m₁ + m₂) → k} {v : Fin (n₁ + n₂) → k} :
    (u, v) ∈ R.tensor S ↔ (vecLeft u, vecLeft v) ∈ R ∧ (vecRight u, vecRight v) ∈ S :=
  Iff.rfl

theorem mem_tensor_append_iff {m₁ n₁ m₂ n₂ : ℕ} {R : LinRel k m₁ n₁} {S : LinRel k m₂ n₂}
    {u₁ : Fin m₁ → k} {u₂ : Fin m₂ → k} {v₁ : Fin n₁ → k} {v₂ : Fin n₂ → k} :
    (vecAppend u₁ u₂, vecAppend v₁ v₂) ∈ R.tensor S ↔ (u₁, v₁) ∈ R ∧ (u₂, v₂) ∈ S := by
  simp [mem_tensor_iff]

/-- Symmetry (block swap) linear relation `m + n → n + m`. -/
def swap (m n : ℕ) : LinRel k (m + n) (n + m) where
  carrier := {q | vecLeft q.1 = vecRight q.2 ∧ vecRight q.1 = vecLeft q.2}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨hL₁, hR₁⟩ ⟨hL₂, hR₂⟩
    exact ⟨by simp [hL₁, hL₂], by simp [hR₁, hR₂]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨hL, hR⟩
    exact ⟨by simp [hL], by simp [hR]⟩

theorem mem_swap_iff {m n : ℕ} {u : Fin (m + n) → k} {v : Fin (n + m) → k} :
    (u, v) ∈ (LinRel.swap (k := k) m n) ↔ vecLeft u = vecRight v ∧ vecRight u = vecLeft v :=
  Iff.rfl

/-- Converse (opposite) relation `Rᵒᵖ : n → m`. -/
def conv {m n : ℕ} (R : LinRel k m n) : LinRel k n m where
  carrier := {q | (q.2, q.1) ∈ R}
  add_mem' := fun h₁ h₂ ↦ R.add_mem h₁ h₂
  zero_mem' := R.zero_mem
  smul_mem' := fun c _ h ↦ R.smul_mem c h

@[simp]
theorem mem_conv_iff {m n : ℕ} {R : LinRel k m n} {u : Fin n → k} {v : Fin m → k} :
    (u, v) ∈ R.conv ↔ (v, u) ∈ R :=
  Iff.rfl

@[simp]
theorem conv_conv {m n : ℕ} (R : LinRel k m n) : R.conv.conv = R := by
  ext ⟨u, v⟩; rfl

theorem comp_assoc {m n p q : ℕ} (R : LinRel k m n) (S : LinRel k n p) (T : LinRel k p q) :
    (R.comp S).comp T = R.comp (S.comp T) := by
  ext ⟨u, x⟩
  simp only [mem_comp_iff]
  constructor
  · rintro ⟨w, ⟨v, hR, hS⟩, hT⟩; exact ⟨v, hR, w, hS, hT⟩
  · rintro ⟨v, hR, w, hS, hT⟩; exact ⟨w, ⟨v, hR, hS⟩, hT⟩

@[simp]
theorem id_comp {m n : ℕ} (R : LinRel k m n) : (LinRel.id m).comp R = R := by
  ext ⟨u, v⟩
  simp only [mem_comp_iff, mem_id_iff]
  constructor
  · rintro ⟨w, rfl, h⟩; exact h
  · intro h; exact ⟨u, rfl, h⟩

@[simp]
theorem comp_id {m n : ℕ} (R : LinRel k m n) : R.comp (LinRel.id n) = R := by
  ext ⟨u, v⟩
  simp only [mem_comp_iff, mem_id_iff]
  constructor
  · rintro ⟨w, h, rfl⟩; exact h
  · intro h; exact ⟨v, h, rfl⟩

@[gcongr]
theorem comp_mono {m n p : ℕ} {R₁ R₂ : LinRel k m n} {S₁ S₂ : LinRel k n p}
    (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) : R₁.comp S₁ ≤ R₂.comp S₂ := by
  rintro ⟨u, w⟩ ⟨v, hvR, hvS⟩
  exact ⟨v, hR hvR, hS hvS⟩

@[gcongr]
theorem tensor_mono {m₁ n₁ m₂ n₂ : ℕ} {R₁ R₂ : LinRel k m₁ n₁} {S₁ S₂ : LinRel k m₂ n₂}
    (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) : R₁.tensor S₁ ≤ R₂.tensor S₂ := by
  rintro ⟨u, v⟩ ⟨hL, hR'⟩
  exact ⟨hR hL, hS hR'⟩

@[gcongr]
theorem conv_mono {m n : ℕ} {R₁ R₂ : LinRel k m n} (h : R₁ ≤ R₂) : R₁.conv ≤ R₂.conv :=
  fun _ hp ↦ h hp

theorem tensor_comp_tensor {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ}
    (R₁ : LinRel k m₁ n₁) (S₁ : LinRel k n₁ p₁)
    (R₂ : LinRel k m₂ n₂) (S₂ : LinRel k n₂ p₂) :
    (R₁.tensor R₂).comp (S₁.tensor S₂) = (R₁.comp S₁).tensor (R₂.comp S₂) := by
  ext ⟨u, w⟩
  simp only [mem_comp_iff, mem_tensor_iff]
  constructor
  · rintro ⟨v, ⟨hR₁, hR₂⟩, ⟨hS₁, hS₂⟩⟩
    exact ⟨⟨vecLeft v, hR₁, hS₁⟩, ⟨vecRight v, hR₂, hS₂⟩⟩
  · rintro ⟨⟨v₁, hR₁, hS₁⟩, ⟨v₂, hR₂, hS₂⟩⟩
    exact ⟨vecAppend v₁ v₂, ⟨by simpa, by simpa⟩, ⟨by simpa, by simpa⟩⟩

/-- Graph of a linear map as a linear relation. -/
def ofLinearMap {m n : ℕ} (f : (Fin m → k) →ₗ[k] (Fin n → k)) : LinRel k m n where
  carrier := {q | q.2 = f q.1}
  add_mem' := by rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂; dsimp at h₁ h₂ ⊢; rw [h₁, h₂, map_add]
  zero_mem' := by simp
  smul_mem' := by rintro c ⟨a, b⟩ h; dsimp at h ⊢; rw [h, map_smul]

@[simp]
theorem mem_ofLinearMap_iff {m n : ℕ} (f : (Fin m → k) →ₗ[k] (Fin n → k))
    {u : Fin m → k} {v : Fin n → k} :
    (u, v) ∈ ofLinearMap f ↔ v = f u :=
  Iff.rfl

/-- A linear relation is a function if it is single-valued and total. -/
abbrev IsFunction {m n : ℕ} (R : LinRel k m n) : Prop :=
  ∀ u : Fin m → k, ∃! v : Fin n → k, (u, v) ∈ R

theorem isFunction_iff_exists_linearMap {m n : ℕ} (R : LinRel k m n) :
    R.IsFunction ↔ ∃ f : (Fin m → k) →ₗ[k] (Fin n → k), R = ofLinearMap f := by
  constructor
  · intro hR
    classical
    choose f hf huniq using hR
    let g : (Fin m → k) →ₗ[k] (Fin n → k) :=
      { toFun := f
        map_add' := fun x y ↦ (huniq (x + y) (f x + f y) (R.add_mem (hf x) (hf y))).symm
        map_smul' := fun c x ↦ (huniq (c • x) (c • f x) (R.smul_mem c (hf x))).symm }
    refine ⟨g, ?_⟩
    ext ⟨u, v⟩
    simp only [mem_ofLinearMap_iff]
    exact ⟨fun h ↦ huniq u v h, fun h ↦ h ▸ hf u⟩
  · rintro ⟨f, rfl⟩ u
    exact ⟨f u, rfl, fun v hv ↦ hv⟩

/-- Color-swap orthogonal dual `R° : m → n` of a linear relation `R : m → n`:
`(u', v') ∈ R°` iff `⟨u', u⟩ = ⟨v', v⟩` for all `(u, v) ∈ R`. -/
def colorSwap {m n : ℕ} (R : LinRel k m n) : LinRel k m n where
  carrier := {q | ∀ p ∈ R, vecDot q.1 p.1 = vecDot q.2 p.2}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h₁ h₂ ⟨x, y⟩ hp
    dsimp at h₁ h₂ ⊢
    rw [vecDot_add_left, vecDot_add_left, h₁ _ hp, h₂ _ hp]
  zero_mem' := by
    intro p _
    simp
  smul_mem' := by
    rintro c ⟨u, v⟩ h ⟨x, y⟩ hp
    dsimp at h ⊢
    rw [vecDot_smul_left, vecDot_smul_left, h _ hp]

theorem mem_colorSwap_iff {m n : ℕ} {R : LinRel k m n} {u' : Fin m → k} {v' : Fin n → k} :
    (u', v') ∈ R.colorSwap ↔ ∀ u v, (u, v) ∈ R → vecDot u' u = vecDot v' v := by
  change (∀ p ∈ R, vecDot u' p.1 = vecDot v' p.2) ↔ _
  exact ⟨fun h u v hp ↦ h (u, v) hp, fun h ⟨u, v⟩ hp ↦ h u v hp⟩

/-- Transpose (color-swap + horizontal reflection) `Rᵀ : n → m` of `R : m → n`. -/
def transpose {m n : ℕ} (R : LinRel k m n) : LinRel k n m :=
  R.colorSwap.conv

theorem mem_transpose_iff {m n : ℕ} {R : LinRel k m n} {v' : Fin n → k} {u' : Fin m → k} :
    (v', u') ∈ R.transpose ↔ ∀ u v, (u, v) ∈ R → vecDot u' u = vecDot v' v := by
  rw [transpose, mem_conv_iff, mem_colorSwap_iff]

theorem colorSwap_colorSwap {m n : ℕ} (R : LinRel k m n) : R.colorSwap.colorSwap = R := by
  apply le_antisymm
  · rintro ⟨u, v⟩ huv
    by_contra hnot
    obtain ⟨g, hgR, hguv⟩ :=
      LinearMap.exists_extend_of_notMem (0 : R →ₗ[k] k) hnot (1 : k)
    let g₁ : (Fin m → k) →ₗ[k] k := g.comp (LinearMap.inl k (Fin m → k) (Fin n → k))
    let g₂ : (Fin n → k) →ₗ[k] k := g.comp (LinearMap.inr k (Fin m → k) (Fin n → k))
    let u' : Fin m → k := fun i ↦ g₁ (Pi.single i 1)
    let v' : Fin n → k := fun j ↦ -g₂ (Pi.single j 1)
    have hg_eq : ∀ x y, g (x, y) = vecDot u' x - vecDot v' y := by
      intro x y
      have hxy : (x, y) = LinearMap.inl k (Fin m → k) (Fin n → k) x +
          LinearMap.inr k (Fin m → k) (Fin n → k) y := by
        ext <;> simp
      rw [hxy, map_add]
      change g₁ x + g₂ y = vecDot u' x - vecDot v' y
      rw [linearFunctional_eq_vecDot g₁ x, linearFunctional_eq_vecDot g₂ y]
      have hv' : vecDot v' y = -vecDot (fun j ↦ g₂ (Pi.single j 1)) y := by
        change vecDot (-(fun j ↦ g₂ (Pi.single j 1))) y = _
        exact vecDot_neg_left _ _
      rw [hv', sub_neg_eq_add]
    have hmem : (u', v') ∈ R.colorSwap := by
      rw [mem_colorSwap_iff]
      intro x y hxy
      have h0 : g (x, y) = 0 := congrArg (fun f : R →ₗ[k] k ↦ f ⟨(x, y), hxy⟩) hgR
      rw [hg_eq] at h0
      exact sub_eq_zero.mp h0
    have heq := (mem_colorSwap_iff.mp huv) u' v' hmem
    rw [vecDot_comm u u', vecDot_comm v v'] at heq
    have h0 : g (u, v) = 0 := by rw [hg_eq, heq, sub_self]
    rw [hguv] at h0
    exact one_ne_zero h0
  · rintro ⟨u, v⟩ huv
    rw [mem_colorSwap_iff]
    intro u' v' h'
    rw [vecDot_comm u u', vecDot_comm v v']
    exact mem_colorSwap_iff.mp h' u v huv

@[simp]
theorem transpose_transpose {m n : ℕ} (R : LinRel k m n) : R.transpose.transpose = R := by
  ext ⟨u, v⟩
  have h : (u, v) ∈ R.transpose.transpose ↔ (u, v) ∈ R.colorSwap.colorSwap := by
    simp only [mem_transpose_iff, mem_colorSwap_iff]
    constructor
    · intro h' u' v' hu'
      exact (h' v' u' hu').symm
    · intro h' v' u' hu'
      exact (h' u' v' hu').symm
  rw [h, colorSwap_colorSwap]

theorem colorSwap_antitone {m n : ℕ} {R S : LinRel k m n} (h : R ≤ S) :
    S.colorSwap ≤ R.colorSwap := by
  rintro ⟨u', v'⟩ hS
  rw [mem_colorSwap_iff] at hS ⊢
  intro u v huv
  exact hS u v (h huv)

theorem transpose_antitone {m n : ℕ} {R S : LinRel k m n} (h : R ≤ S) :
    S.transpose ≤ R.transpose :=
  conv_mono (colorSwap_antitone h)

theorem transpose_le_transpose_iff {m n : ℕ} {R S : LinRel k m n} :
    R.transpose ≤ S.transpose ↔ S ≤ R := by
  constructor
  · intro h
    simpa [transpose_transpose] using transpose_antitone h
  · exact transpose_antitone

@[simp]
theorem transpose_id (n : ℕ) : (LinRel.id (k := k) n).transpose = LinRel.id n := by
  ext ⟨v', u'⟩
  rw [mem_transpose_iff, mem_id_iff]
  constructor
  · intro h
    ext i
    have hi := h (Pi.single i 1) (Pi.single i 1) rfl
    simp only [vecDot, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hi
    exact hi.symm
  · rintro rfl u v huv
    rw [mem_id_iff] at huv
    rw [huv]

@[simp]
theorem transpose_swap (m n : ℕ) : (LinRel.swap (k := k) m n).transpose = LinRel.swap n m := by
  ext ⟨v', u'⟩
  rw [mem_transpose_iff, mem_swap_iff]
  constructor
  · intro h
    constructor
    · ext j
      have hj := h (vecAppend 0 (Pi.single j 1)) (vecAppend (Pi.single j 1) 0)
        ⟨by simp, by simp⟩
      simp only [vecDot_split, vecLeft_vecAppend, vecRight_vecAppend, vecDot_zero_right,
        zero_add, add_zero] at hj
      simp only [vecDot, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hj
      exact hj.symm
    · ext i
      have hi := h (vecAppend (Pi.single i 1) 0) (vecAppend 0 (Pi.single i 1))
        ⟨by simp, by simp⟩
      simp only [vecDot_split, vecLeft_vecAppend, vecRight_vecAppend, vecDot_zero_right,
        zero_add, add_zero] at hi
      simp only [vecDot, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hi
      exact hi.symm
  · rintro ⟨hL, hR⟩ u v ⟨huL, huR⟩
    rw [vecDot_split u' u, vecDot_split v' v, huL, huR, hL, hR, add_comm]

theorem transpose_tensor {m₁ n₁ m₂ n₂ : ℕ} (R : LinRel k m₁ n₁) (S : LinRel k m₂ n₂) :
    (R.tensor S).transpose = R.transpose.tensor S.transpose := by
  ext ⟨v', u'⟩
  rw [mem_transpose_iff, mem_tensor_iff, mem_transpose_iff, mem_transpose_iff]
  constructor
  · intro h
    refine ⟨fun u₁ v₁ hR ↦ ?_, fun u₂ v₂ hS ↦ ?_⟩
    · have h1 := h (vecAppend u₁ 0) (vecAppend v₁ 0)
        (mem_tensor_append_iff.mpr ⟨hR, S.zero_mem⟩)
      simpa [vecDot_split, vecDot_zero_right] using h1
    · have h2 := h (vecAppend 0 u₂) (vecAppend 0 v₂)
        (mem_tensor_append_iff.mpr ⟨R.zero_mem, hS⟩)
      simpa [vecDot_split, vecDot_zero_right] using h2
  · rintro ⟨hR, hS⟩ u v huv
    rw [mem_tensor_iff] at huv
    rw [vecDot_split u' u, vecDot_split v' v, hR _ _ huv.1, hS _ _ huv.2]

theorem transpose_comp {m n p : ℕ} (R : LinRel k m n) (S : LinRel k n p) :
    (R.comp S).transpose = S.transpose.comp R.transpose := by
  ext ⟨w', u'⟩
  rw [mem_transpose_iff, mem_comp_iff]
  constructor
  · intro h
    let psi : (R × S) →ₗ[k] (Fin n → k) :=
      { toFun := fun x ↦ x.1.1.2 - x.2.1.1
        map_add' := fun x y ↦ by dsimp; abel
        map_smul' := fun c x ↦ by dsimp; rw [smul_sub] }
    let phi : (R × S) →ₗ[k] k :=
      { toFun := fun x ↦ vecDot w' x.2.1.2 - vecDot u' x.1.1.1
        map_add' := fun x y ↦ by
          dsimp
          rw [vecDot_add_right, vecDot_add_right]
          ring
        map_smul' := fun c x ↦ by
          dsimp
          rw [vecDot_smul_right, vecDot_smul_right]
          ring }
    have hker : LinearMap.ker psi ≤ LinearMap.ker phi := by
      rintro ⟨⟨⟨u, v₁⟩, hR⟩, ⟨⟨v₂, w⟩, hS⟩⟩ hx
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, psi, phi] at hx ⊢
      have hv : v₁ = v₂ := sub_eq_zero.mp hx
      subst hv
      have hRS : (u, w) ∈ R.comp S := ⟨v₁, hR, hS⟩
      rw [h u w hRS, sub_self]
    let phiQ : (LinearMap.range psi) →ₗ[k] k :=
      { toFun := fun y ↦ phi y.2.choose
        map_add' := fun y₁ y₂ ↦ by
          have hy : y₁.2.choose + y₂.2.choose - (y₁ + y₂).2.choose ∈ LinearMap.ker psi := by
            simp only [LinearMap.mem_ker, map_sub, map_add, y₁.2.choose_spec, y₂.2.choose_spec,
              (y₁ + y₂).2.choose_spec, Submodule.coe_add, sub_self]
          have h0 := hker hy
          simp only [LinearMap.mem_ker, map_sub, map_add] at h0
          exact (sub_eq_zero.mp h0).symm
        map_smul' := fun c y ↦ by
          have hy : c • y.2.choose - (c • y).2.choose ∈ LinearMap.ker psi := by
            simp only [LinearMap.mem_ker, map_sub, map_smul, y.2.choose_spec, (c • y).2.choose_spec,
              SetLike.val_smul, sub_self]
          have h0 := hker hy
          simp only [LinearMap.mem_ker, map_sub, map_smul] at h0
          exact (sub_eq_zero.mp h0).symm }
    obtain ⟨lam, hlam⟩ := LinearMap.exists_extend phiQ
    have hfactor : ∀ x : R × S, phi x = lam (psi x) := by
      intro x
      have hx : lam (psi x) = phiQ ⟨psi x, ⟨x, rfl⟩⟩ := by
        simpa using congrArg (fun f : LinearMap.range psi →ₗ[k] k ↦ f ⟨psi x, ⟨x, rfl⟩⟩) hlam
      rw [hx]
      dsimp [phiQ]
      have hdiff : x - (⟨psi x, ⟨x, rfl⟩⟩ : LinearMap.range psi).2.choose ∈ LinearMap.ker psi := by
        simp only [LinearMap.mem_ker, map_sub,
          (⟨psi x, ⟨x, rfl⟩⟩ : LinearMap.range psi).2.choose_spec, sub_self]
      have h0 := hker hdiff
      simp only [LinearMap.mem_ker, map_sub] at h0
      exact sub_eq_zero.mp h0
    let v' : Fin n → k := fun i ↦ -lam (Pi.single i 1)
    have hlam_eq : ∀ z, lam z = -vecDot v' z := by
      intro z
      rw [linearFunctional_eq_vecDot lam z]
      have : vecDot v' z = -vecDot (fun i ↦ lam (Pi.single i 1)) z := by
        change vecDot (-(fun i ↦ lam (Pi.single i 1))) z = _
        exact vecDot_neg_left _ _
      rw [this, neg_neg]
    refine ⟨v', ?_, ?_⟩
    · rw [mem_transpose_iff]
      intro v w hS
      have hx := hfactor (⟨(0, 0), R.zero_mem⟩, ⟨(v, w), hS⟩)
      simp only [phi, psi, LinearMap.coe_mk, AddHom.coe_mk, vecDot_zero_right, sub_zero,
        zero_sub, hlam_eq, vecDot_neg_right, neg_neg] at hx
      exact hx.symm
    · rw [mem_transpose_iff]
      intro u v hR
      have hx := hfactor (⟨(u, v), hR⟩, ⟨(0, 0), S.zero_mem⟩)
      simp only [phi, psi, LinearMap.coe_mk, AddHom.coe_mk, vecDot_zero_right, zero_sub,
        sub_zero, hlam_eq] at hx
      exact neg_inj.mp hx
  · rintro ⟨v', hS, hR⟩ u w ⟨v, hvR, hvS⟩
    rw [mem_transpose_iff] at hR hS
    exact (hR u v hvR).trans (hS v w hvS)

theorem transpose_ofLinearMap {m n : ℕ} (f : (Fin m → k) →ₗ[k] (Fin n → k)) :
    (ofLinearMap f).transpose =
      ofLinearMap
        { toFun := fun v' i ↦ vecDot v' (f (Pi.single i 1))
          map_add' := fun v₁ v₂ ↦ by ext i; exact vecDot_add_left _ _ _
          map_smul' := fun c v' ↦ by ext i; exact vecDot_smul_left _ _ _ } := by
  ext ⟨v', u'⟩
  rw [mem_transpose_iff, mem_ofLinearMap_iff]
  constructor
  · intro h
    ext i
    have hi := h (Pi.single i 1) (f (Pi.single i 1)) rfl
    simp only [vecDot, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hi
    exact hi
  · rintro rfl u v huv
    rw [mem_ofLinearMap_iff] at huv
    subst huv
    change vecDot (fun i ↦ vecDot v' (f (Pi.single i 1))) u = vecDot v' (f u)
    let g : (Fin m → k) →ₗ[k] k :=
      { toFun := fun x ↦ vecDot v' (f x)
        map_add' := fun x y ↦ by rw [map_add, vecDot_add_right]
        map_smul' := fun c x ↦ by rw [map_smul, vecDot_smul_right]; rfl }
    exact (linearFunctional_eq_vecDot g u).symm

theorem isFunction_transpose_iff {m n : ℕ} (R : LinRel k m n) :
    R.transpose.IsFunction ↔ R.IsFunction := by
  constructor
  · intro h
    rw [isFunction_iff_exists_linearMap] at h ⊢
    obtain ⟨f, hf⟩ := h
    have hR : R = (ofLinearMap f).transpose := by rw [← hf, transpose_transpose]
    rw [hR, transpose_ofLinearMap]
    exact ⟨_, rfl⟩
  · intro h
    rw [isFunction_iff_exists_linearMap] at h ⊢
    obtain ⟨f, rfl⟩ := h
    rw [transpose_ofLinearMap]
    exact ⟨_, rfl⟩

@[simp]
theorem conv_transpose {m n : ℕ} (R : LinRel k m n) : R.transpose.conv = R.colorSwap := by
  rw [transpose, conv_conv]

@[simp]
theorem colorSwap_id (n : ℕ) : (LinRel.id (k := k) n).colorSwap = LinRel.id n := by
  rw [← conv_transpose, transpose_id]
  ext ⟨u, v⟩
  simp [eq_comm]

theorem colorSwap_comp {m n p : ℕ} (R : LinRel k m n) (S : LinRel k n p) :
    (R.comp S).colorSwap = R.colorSwap.comp S.colorSwap := by
  rw [← conv_transpose, transpose_comp]
  ext ⟨u', w'⟩
  simp only [mem_conv_iff, mem_comp_iff, transpose]
  exact ⟨fun ⟨v', h₁, h₂⟩ ↦ ⟨v', h₂, h₁⟩, fun ⟨v', h₂, h₁⟩ ↦ ⟨v', h₁, h₂⟩⟩

theorem colorSwap_tensor {m₁ n₁ m₂ n₂ : ℕ} (R : LinRel k m₁ n₁) (S : LinRel k m₂ n₂) :
    (R.tensor S).colorSwap = R.colorSwap.tensor S.colorSwap := by
  rw [← conv_transpose, transpose_tensor]
  ext ⟨u', v'⟩
  simp [transpose, mem_tensor_iff]

@[simp]
theorem colorSwap_swap (m n : ℕ) : (LinRel.swap (k := k) m n).colorSwap = LinRel.swap m n := by
  rw [← conv_transpose, transpose_swap]
  ext ⟨u', v'⟩
  simp [mem_swap_iff, and_comm, eq_comm]

end LinRel

end LinearRelations

section AffineRelations

/-- Arrows `m → n` in the prop `AffRel_k` of affine relations over a field `k`:
affine subspaces of `k^m × k^n` (including the empty set `⊥`). -/
abbrev AffRel (k : Type u) [Field k] (m n : ℕ) :=
  AffineSubspace k ((Fin m → k) × (Fin n → k))

variable {k : Type u} [Field k]

/-- Coerce a linear relation into an affine relation. -/
def LinRel.toAffRel {m n : ℕ} (R : LinRel k m n) : AffRel k m n :=
  R.toAffineSubspace

@[simp]
theorem LinRel.mem_toAffRel_iff {m n : ℕ} {R : LinRel k m n} {u : Fin m → k} {v : Fin n → k} :
    (u, v) ∈ R.toAffRel ↔ (u, v) ∈ R :=
  Iff.rfl

theorem LinRel.toAffRel_le_iff {m n : ℕ} {R S : LinRel k m n} :
    R.toAffRel ≤ S.toAffRel ↔ R ≤ S :=
  Submodule.toAffineSubspace_le_toAffineSubspace

theorem LinRel.toAffRel_inj {m n : ℕ} {R S : LinRel k m n} :
    R.toAffRel = S.toAffRel ↔ R = S :=
  Submodule.toAffineSubspace_inj

namespace AffRel

/-- Identity affine relation `n → n`. -/
def id (n : ℕ) : AffRel k n n :=
  (LinRel.id (k := k) n).toAffRel

@[simp]
theorem mem_id_iff {n : ℕ} {u v : Fin n → k} :
    (u, v) ∈ (AffRel.id (k := k) n) ↔ u = v :=
  Iff.rfl

/-- Relational composition `R ; S` of affine relations `R : m → n` and `S : n → p`. -/
def comp {m n p : ℕ} (R : AffRel k m n) (S : AffRel k n p) : AffRel k m p where
  carrier := {q | ∃ v : Fin n → k, (q.1, v) ∈ R ∧ (v, q.2) ∈ S}
  smul_vsub_vadd_mem' := by
    rintro c ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ⟨u₃, w₃⟩ ⟨v₁, hR₁, hS₁⟩ ⟨v₂, hR₂, hS₂⟩ ⟨v₃, hR₃, hS₃⟩
    refine ⟨c • (v₁ - v₂) + v₃, ?_, ?_⟩
    · exact R.smul_vsub_vadd_mem c hR₁ hR₂ hR₃
    · exact S.smul_vsub_vadd_mem c hS₁ hS₂ hS₃

theorem mem_comp_iff {m n p : ℕ} {R : AffRel k m n} {S : AffRel k n p}
    {u : Fin m → k} {w : Fin p → k} :
    (u, w) ∈ AffRel.comp R S ↔ ∃ v : Fin n → k, (u, v) ∈ R ∧ (v, w) ∈ S :=
  Iff.rfl

/-- Monoidal product `R ⊕ S` of affine relations. -/
def tensor {m₁ n₁ m₂ n₂ : ℕ} (R : AffRel k m₁ n₁) (S : AffRel k m₂ n₂) :
    AffRel k (m₁ + m₂) (n₁ + n₂) where
  carrier := {q | (vecLeft q.1, vecLeft q.2) ∈ R ∧ (vecRight q.1, vecRight q.2) ∈ S}
  smul_vsub_vadd_mem' := by
    rintro c ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨u₃, v₃⟩ ⟨hR₁, hS₁⟩ ⟨hR₂, hS₂⟩ ⟨hR₃, hS₃⟩
    exact ⟨R.smul_vsub_vadd_mem c hR₁ hR₂ hR₃, S.smul_vsub_vadd_mem c hS₁ hS₂ hS₃⟩

theorem mem_tensor_iff {m₁ n₁ m₂ n₂ : ℕ} {R : AffRel k m₁ n₁} {S : AffRel k m₂ n₂}
    {u : Fin (m₁ + m₂) → k} {v : Fin (n₁ + n₂) → k} :
    (u, v) ∈ AffRel.tensor R S ↔ (vecLeft u, vecLeft v) ∈ R ∧ (vecRight u, vecRight v) ∈ S :=
  Iff.rfl

theorem mem_tensor_append_iff {m₁ n₁ m₂ n₂ : ℕ} {R : AffRel k m₁ n₁} {S : AffRel k m₂ n₂}
    {u₁ : Fin m₁ → k} {u₂ : Fin m₂ → k} {v₁ : Fin n₁ → k} {v₂ : Fin n₂ → k} :
    (vecAppend u₁ u₂, vecAppend v₁ v₂) ∈ AffRel.tensor R S ↔ (u₁, v₁) ∈ R ∧ (u₂, v₂) ∈ S := by
  simp [mem_tensor_iff]

/-- Symmetry (block swap) affine relation `m + n → n + m`. -/
def swap (m n : ℕ) : AffRel k (m + n) (n + m) :=
  (LinRel.swap (k := k) m n).toAffRel

theorem mem_swap_iff {m n : ℕ} {u : Fin (m + n) → k} {v : Fin (n + m) → k} :
    (u, v) ∈ (AffRel.swap (k := k) m n) ↔ vecLeft u = vecRight v ∧ vecRight u = vecLeft v :=
  Iff.rfl

/-- Converse (opposite) affine relation `Rᵒᵖ : n → m`. -/
def conv {m n : ℕ} (R : AffRel k m n) : AffRel k n m where
  carrier := {q | (q.2, q.1) ∈ R}
  smul_vsub_vadd_mem' := by
    rintro c ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨u₃, v₃⟩ h₁ h₂ h₃
    exact R.smul_vsub_vadd_mem c h₁ h₂ h₃

@[simp]
theorem mem_conv_iff {m n : ℕ} {R : AffRel k m n} {u : Fin n → k} {v : Fin m → k} :
    (u, v) ∈ AffRel.conv R ↔ (v, u) ∈ R :=
  Iff.rfl

/-- An affine relation is a function if it is single-valued and total. -/
abbrev IsFunction {m n : ℕ} (R : AffRel k m n) : Prop :=
  ∀ u : Fin m → k, ∃! v : Fin n → k, (u, v) ∈ R

theorem comp_assoc {m n p q : ℕ} (R : AffRel k m n) (S : AffRel k n p) (T : AffRel k p q) :
    AffRel.comp (AffRel.comp R S) T = AffRel.comp R (AffRel.comp S T) := by
  ext ⟨u, x⟩
  simp only [mem_comp_iff]
  constructor
  · rintro ⟨w, ⟨v, hR, hS⟩, hT⟩; exact ⟨v, hR, w, hS, hT⟩
  · rintro ⟨v, hR, w, hS, hT⟩; exact ⟨w, ⟨v, hR, hS⟩, hT⟩

@[simp]
theorem id_comp {m n : ℕ} (R : AffRel k m n) : AffRel.comp (AffRel.id m) R = R := by
  ext ⟨u, v⟩
  simp only [mem_comp_iff, mem_id_iff]
  constructor
  · rintro ⟨w, rfl, h⟩; exact h
  · intro h; exact ⟨u, rfl, h⟩

@[simp]
theorem comp_id {m n : ℕ} (R : AffRel k m n) : AffRel.comp R (AffRel.id n) = R := by
  ext ⟨u, v⟩
  simp only [mem_comp_iff, mem_id_iff]
  constructor
  · rintro ⟨w, h, rfl⟩; exact h
  · intro h; exact ⟨v, h, rfl⟩

@[simp]
theorem bot_comp {m n p : ℕ} (S : AffRel k n p) : AffRel.comp (⊥ : AffRel k m n) S = ⊥ := by
  ext ⟨u, w⟩
  simp [mem_comp_iff, AffineSubspace.notMem_bot]

@[simp]
theorem comp_bot {m n p : ℕ} (R : AffRel k m n) : AffRel.comp R (⊥ : AffRel k n p) = ⊥ := by
  ext ⟨u, w⟩
  simp [mem_comp_iff, AffineSubspace.notMem_bot]

@[simp]
theorem bot_tensor {m₁ n₁ m₂ n₂ : ℕ} (S : AffRel k m₂ n₂) :
    AffRel.tensor (⊥ : AffRel k m₁ n₁) S = ⊥ := by
  ext ⟨u, v⟩
  simp [mem_tensor_iff, AffineSubspace.notMem_bot]

@[simp]
theorem tensor_bot {m₁ n₁ m₂ n₂ : ℕ} (R : AffRel k m₁ n₁) :
    AffRel.tensor R (⊥ : AffRel k m₂ n₂) = ⊥ := by
  ext ⟨u, v⟩
  simp [mem_tensor_iff, AffineSubspace.notMem_bot]

@[gcongr]
theorem comp_mono {m n p : ℕ} {R₁ R₂ : AffRel k m n} {S₁ S₂ : AffRel k n p}
    (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) : AffRel.comp R₁ S₁ ≤ AffRel.comp R₂ S₂ := by
  rintro ⟨u, w⟩ ⟨v, hvR, hvS⟩
  exact ⟨v, hR hvR, hS hvS⟩

@[gcongr]
theorem tensor_mono {m₁ n₁ m₂ n₂ : ℕ} {R₁ R₂ : AffRel k m₁ n₁} {S₁ S₂ : AffRel k m₂ n₂}
    (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) : AffRel.tensor R₁ S₁ ≤ AffRel.tensor R₂ S₂ := by
  rintro ⟨u, v⟩ ⟨hL, hR'⟩
  exact ⟨hR hL, hS hR'⟩

theorem tensor_comp_tensor {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ}
    (R₁ : AffRel k m₁ n₁) (S₁ : AffRel k n₁ p₁)
    (R₂ : AffRel k m₂ n₂) (S₂ : AffRel k n₂ p₂) :
    AffRel.comp (AffRel.tensor R₁ R₂) (AffRel.tensor S₁ S₂) =
      AffRel.tensor (AffRel.comp R₁ S₁) (AffRel.comp R₂ S₂) := by
  ext ⟨u, w⟩
  simp only [mem_comp_iff, mem_tensor_iff]
  constructor
  · rintro ⟨v, ⟨hR₁, hR₂⟩, ⟨hS₁, hS₂⟩⟩
    exact ⟨⟨vecLeft v, hR₁, hS₁⟩, ⟨vecRight v, hR₂, hS₂⟩⟩
  · rintro ⟨⟨v₁, hR₁, hS₁⟩, ⟨v₂, hR₂, hS₂⟩⟩
    exact ⟨vecAppend v₁ v₂, ⟨by simpa, by simpa⟩, ⟨by simpa, by simpa⟩⟩

theorem id_eq_toAffRel (n : ℕ) : AffRel.id (k := k) n = (LinRel.id n).toAffRel := by
  rw [AffRel.id]

theorem swap_eq_toAffRel (m n : ℕ) : AffRel.swap (k := k) m n = (LinRel.swap m n).toAffRel := by
  rw [AffRel.swap]

theorem toAffRel_comp {m n p : ℕ} (R : LinRel k m n) (S : LinRel k n p) :
    (R.comp S).toAffRel = AffRel.comp R.toAffRel S.toAffRel := by
  ext ⟨u, w⟩; rfl

theorem toAffRel_tensor {m₁ n₁ m₂ n₂ : ℕ} (R : LinRel k m₁ n₁) (S : LinRel k m₂ n₂) :
    (R.tensor S).toAffRel = AffRel.tensor R.toAffRel S.toAffRel := by
  ext ⟨u, v⟩; rfl

theorem toAffRel_conv {m n : ℕ} (R : LinRel k m n) :
    R.conv.toAffRel = AffRel.conv R.toAffRel := by
  ext ⟨u, v⟩; rfl

theorem isFunction_toAffRel_iff {m n : ℕ} (R : LinRel k m n) :
    AffRel.IsFunction R.toAffRel ↔ R.IsFunction :=
  Iff.rfl

end AffRel

end AffineRelations

end

end Papers.arxiv_2106_07763
