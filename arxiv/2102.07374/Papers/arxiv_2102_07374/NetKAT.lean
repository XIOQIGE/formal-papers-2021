module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Long, "MatchKAT: An Algebraic
   Foundation For Match-Action", arXiv:2102.07374, https://arxiv.org/abs/2102.07374. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Function.Basic

/-!
# NetKAT Syntax, Packet-History Semantics, and Equational Soundness

This module formalizes Sections 4.1–4.2 (`main.tex:572-661`) of
Xiang Long, *MatchKAT: An Algebraic Foundation For Match-Action* (`arXiv:2102.07374`),
including Definition 7 (packet histories), NetKAT's Kleisli-composition semantics, all
Anderson et al. (2014) NetKAT axioms, full NetKAT soundness, the `dup`-free head-determination
property (`main.tex:762-774`), and Example 8 (`main.tex:653-660`).

## Main definitions

* `Papers.«arxiv-2102.07374».PacketHistory`, `Papers.«arxiv-2102.07374».hdSet`: Definition 7
  (`main.tex:614-621`).
* `Papers.«arxiv-2102.07374».NetKATTest`, `Papers.«arxiv-2102.07374».NetKAT`: typed syntax
  of NetKAT over `m` finite-domain fields `Val : Fin m → Type`.
* `Papers.«arxiv-2102.07374».evalNetKAT`: powerset-monad Kleisli semantics
  `⟦e⟧ : PacketHistory → Set (PacketHistory)`.
* `Papers.«arxiv-2102.07374».NetKATEquiv`: full NetKAT equational theory (KAT axioms + all
  packet algebra axioms including `dup` commutation).

## Main results

* `Papers.«arxiv-2102.07374».NetKATEquiv.sound`: soundness of full NetKAT equational theory.
* `Papers.«arxiv-2102.07374».evalNetKAT_dupFree_eq_iff_hdSet`: `dup`-free NetKAT semantics
  is completely determined by head packets (`main.tex:769-774`).
* `Papers.«arxiv-2102.07374».example_netkat_policy`: Example 8 (`main.tex:653-660`).
-/

public section

namespace Papers.arxiv_2102_07374

/-! ### Definition 7: Packet Histories (`main.tex:614-621`) -/

/-- A nonempty packet history `π :: tail` (Definition 7, `main.tex:614-621`), where `head`
is the current (most recent) packet and `tail` records previous snapshots created by `dup`. -/
@[ext] structure PacketHistory (Pk : Type*) where
  /-- Most recent (head) packet in the history. -/
  head : Pk
  /-- Previous packet snapshots in reverse chronological order. -/
  tail : List Pk
  deriving @[expose] DecidableEq

namespace PacketHistory

/-- Singleton packet history `π :: ⟨⟩` (`main.tex:616`). -/
@[expose] def singleton {Pk : Type*} (π : Pk) : PacketHistory Pk := ⟨π, []⟩

@[simp] theorem singleton_head {Pk : Type*} (π : Pk) : (singleton π).head = π := rfl
@[simp] theorem singleton_tail {Pk : Type*} (π : Pk) : (singleton π).tail = [] := rfl

/-- Prepend a duplicate copy of the head packet: `π :: h ↦ π :: π :: h` (`main.tex:642`). -/
@[expose] def dup {Pk : Type*} (h : PacketHistory Pk) : PacketHistory Pk :=
  ⟨h.head, h.head :: h.tail⟩

@[simp] theorem dup_head {Pk : Type*} (h : PacketHistory Pk) : h.dup.head = h.head := rfl
@[simp] theorem dup_tail {Pk : Type*} (h : PacketHistory Pk) :
    h.dup.tail = h.head :: h.tail := rfl

/-- Replace the head packet while preserving the historical tail. -/
@[expose] def mapHead {Pk : Type*} (f : Pk → Pk) (h : PacketHistory Pk) : PacketHistory Pk :=
  ⟨f h.head, h.tail⟩

@[simp] theorem mapHead_head {Pk : Type*} (f : Pk → Pk) (h : PacketHistory Pk) :
    (h.mapHead f).head = f h.head := rfl
@[simp] theorem mapHead_tail {Pk : Type*} (f : Pk → Pk) (h : PacketHistory Pk) :
    (h.mapHead f).tail = h.tail := rfl

end PacketHistory

/-- Lifting `hd` to sets of packet histories: `hd H = { hd h | h ∈ H }` (`main.tex:619-620`). -/
@[expose] def hdSet {Pk : Type*} (H : Set (PacketHistory Pk)) : Set Pk :=
  PacketHistory.head '' H

theorem mem_hdSet_iff {Pk : Type*} {H : Set (PacketHistory Pk)} {π : Pk} :
    π ∈ hdSet H ↔ ∃ h ∈ H, h.head = π := Iff.rfl

@[simp] theorem hdSet_empty {Pk : Type*} : hdSet (∅ : Set (PacketHistory Pk)) = ∅ :=
  Set.image_empty _

@[simp] theorem hdSet_singleton {Pk : Type*} (h : PacketHistory Pk) : hdSet {h} = {h.head} :=
  Set.image_singleton

@[simp] theorem hdSet_union {Pk : Type*} (H₁ H₂ : Set (PacketHistory Pk)) :
    hdSet (H₁ ∪ H₂) = hdSet H₁ ∪ hdSet H₂ := Set.image_union _ _ _

@[simp] theorem hdSet_iUnion {Pk : Type*} {ι : Sort*} (S : ι → Set (PacketHistory Pk)) :
    hdSet (⋃ i, S i) = ⋃ i, hdSet (S i) := Set.image_iUnion

/-! ### NetKAT Syntax (`main.tex:572-593`) -/

/-- NetKAT packet: assignment of a valid value `Val i` to each field `i : Fin m`. -/
abbrev NetKATPkt {m : ℕ} (Val : Fin m → Type) : Type := (i : Fin m) → Val i

/-- NetKAT predicate (test) syntax over fields `Fin m` with value types `Val`. -/
inductive NetKATTest {m : ℕ} (Val : Fin m → Type) where
  /-- False test `0`. -/
  | zero
  /-- True test `1`. -/
  | one
  /-- Field equality test `f_i = v`. -/
  | eq (i : Fin m) (v : Val i)
  /-- Disjunction `b₁ + b₂`. -/
  | add (b₁ b₂ : NetKATTest Val)
  /-- Conjunction `b₁ · b₂`. -/
  | mul (b₁ b₂ : NetKATTest Val)
  /-- Negation `b̄`. -/
  | compl (b : NetKATTest Val)

/-- NetKAT policy (term) syntax over fields `Fin m` with value types `Val`. -/
inductive NetKAT {m : ℕ} (Val : Fin m → Type) where
  /-- Primitive or compound predicate test `b`. -/
  | test (b : NetKATTest Val)
  /-- Field modification action `f_i ← v`. -/
  | assign (i : Fin m) (v : Val i)
  /-- History duplication action `dup`. -/
  | dup
  /-- Nondeterministic union `p + q`. -/
  | add (p q : NetKAT Val)
  /-- Sequential composition `p · q`. -/
  | mul (p q : NetKAT Val)
  /-- Kleene star iteration `p*`. -/
  | star (p : NetKAT Val)

namespace NetKAT

/-- Predicate asserting a NetKAT term belongs to the `dup`-free fragment. -/
@[expose] def IsDupFree {m : ℕ} {Val : Fin m → Type} : NetKAT Val → Prop
  | .test _ => True
  | .assign _ _ => True
  | .dup => False
  | .add p q => p.IsDupFree ∧ q.IsDupFree
  | .mul p q => p.IsDupFree ∧ q.IsDupFree
  | .star p => p.IsDupFree

/-- Finite disjunction of NetKAT tests. -/
@[expose] def testSumList {m : ℕ} {Val : Fin m → Type} : List (NetKATTest Val) → NetKATTest Val
  | [] => .zero
  | b :: bs => .add b (testSumList bs)

@[simp] theorem testSumList_nil {m : ℕ} {Val : Fin m → Type} :
    testSumList ([] : List (NetKATTest Val)) = .zero := rfl
@[simp] theorem testSumList_cons {m : ℕ} {Val : Fin m → Type}
    (b : NetKATTest Val) (bs : List (NetKATTest Val)) :
    testSumList (b :: bs) = .add b (testSumList bs) := rfl

/-- Finite sum of NetKAT terms. -/
@[expose] def sumList {m : ℕ} {Val : Fin m → Type} : List (NetKAT Val) → NetKAT Val
  | [] => .test .zero
  | p :: ps => .add p (sumList ps)

/-- Finite sequential product of NetKAT terms. -/
@[expose] def prodList {m : ℕ} {Val : Fin m → Type} : List (NetKAT Val) → NetKAT Val
  | [] => .test .one
  | p :: ps => .mul p (prodList ps)

end NetKAT

/-! ### NetKAT Kleisli Semantics (`main.tex:622-652`) -/

/-- Kleisli composition in the powerset monad (`(f >=> g) h = ⋃ h' ∈ f h, g h'`). -/
@[expose] def kleisliComp {α : Type*} (f g : α → Set α) (x : α) : Set α :=
  ⋃ y ∈ f x, g y

theorem mem_kleisliComp_iff {α : Type*} {f g : α → Set α} {x z : α} :
    z ∈ kleisliComp f g x ↔ ∃ y ∈ f x, z ∈ g y := by
  simp only [kleisliComp, Set.mem_iUnion, exists_prop]

/-- Iterated Kleisli composition `f^[k]`. -/
@[expose] def kleisliPow {α : Type*} (f : α → Set α) : ℕ → α → Set α
  | 0, x => {x}
  | k + 1, x => kleisliComp f (kleisliPow f k) x

@[simp] theorem kleisliPow_zero {α : Type*} (f : α → Set α) (x : α) :
    kleisliPow f 0 x = {x} := rfl
@[simp] theorem kleisliPow_succ {α : Type*} (f : α → Set α) (k : ℕ) (x : α) :
    kleisliPow f (k + 1) x = kleisliComp f (kleisliPow f k) x := rfl

/-- Evaluation of a NetKAT test on a single packet. -/
@[expose] def evalNetKATTest {m : ℕ} {Val : Fin m → Type} :
    NetKATTest Val → NetKATPkt Val → Prop
  | .zero, _ => False
  | .one, _ => True
  | .eq i v, π => π i = v
  | .add b₁ b₂, π => evalNetKATTest b₁ π ∨ evalNetKATTest b₂ π
  | .mul b₁ b₂, π => evalNetKATTest b₁ π ∧ evalNetKATTest b₂ π
  | .compl b, π => ¬ evalNetKATTest b π

@[simp] theorem evalNetKATTest_zero {m : ℕ} {Val : Fin m → Type} (π : NetKATPkt Val) :
    evalNetKATTest (.zero : NetKATTest Val) π ↔ False := Iff.rfl
@[simp] theorem evalNetKATTest_one {m : ℕ} {Val : Fin m → Type} (π : NetKATPkt Val) :
    evalNetKATTest (.one : NetKATTest Val) π ↔ True := Iff.rfl
@[simp] theorem evalNetKATTest_eq {m : ℕ} {Val : Fin m → Type}
    (i : Fin m) (v : Val i) (π : NetKATPkt Val) :
    evalNetKATTest (.eq i v) π ↔ π i = v := Iff.rfl
@[simp] theorem evalNetKATTest_add {m : ℕ} {Val : Fin m → Type}
    (b₁ b₂ : NetKATTest Val) (π : NetKATPkt Val) :
    evalNetKATTest (.add b₁ b₂) π ↔ evalNetKATTest b₁ π ∨ evalNetKATTest b₂ π := Iff.rfl
@[simp] theorem evalNetKATTest_mul {m : ℕ} {Val : Fin m → Type}
    (b₁ b₂ : NetKATTest Val) (π : NetKATPkt Val) :
    evalNetKATTest (.mul b₁ b₂) π ↔ evalNetKATTest b₁ π ∧ evalNetKATTest b₂ π := Iff.rfl
@[simp] theorem evalNetKATTest_compl {m : ℕ} {Val : Fin m → Type}
    (b : NetKATTest Val) (π : NetKATPkt Val) :
    evalNetKATTest (.compl b) π ↔ ¬ evalNetKATTest b π := Iff.rfl

/-- Packet-history semantics `⟦e⟧ : H → Set H` of NetKAT (`main.tex:622-652`). -/
@[expose] noncomputable def evalNetKAT {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)] :
    NetKAT Val → PacketHistory (NetKATPkt Val) → Set (PacketHistory (NetKATPkt Val))
  | .test b, h => { h' | h' = h ∧ evalNetKATTest b h.head }
  | .assign i v, h => {h.mapHead (fun π => Function.update π i v)}
  | .dup, h => {h.dup}
  | .add p q, h => evalNetKAT p h ∪ evalNetKAT q h
  | .mul p q, h => kleisliComp (evalNetKAT p) (evalNetKAT q) h
  | .star p, h => ⋃ k : ℕ, kleisliPow (evalNetKAT p) k h

@[simp] theorem evalNetKAT_test {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    (b : NetKATTest Val) (h : PacketHistory (NetKATPkt Val)) :
    evalNetKAT (.test b) h = { h' | h' = h ∧ evalNetKATTest b h.head } := rfl
@[simp] theorem evalNetKAT_assign {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    (i : Fin m) (v : Val i) (h : PacketHistory (NetKATPkt Val)) :
    evalNetKAT (.assign i v) h = {h.mapHead (fun π => Function.update π i v)} := rfl
@[simp] theorem evalNetKAT_dup {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    (h : PacketHistory (NetKATPkt Val)) :
    evalNetKAT (.dup : NetKAT Val) h = {h.dup} := rfl
@[simp] theorem evalNetKAT_add {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    (p q : NetKAT Val) (h : PacketHistory (NetKATPkt Val)) :
    evalNetKAT (.add p q) h = evalNetKAT p h ∪ evalNetKAT q h := rfl
@[simp] theorem evalNetKAT_mul {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    (p q : NetKAT Val) (h : PacketHistory (NetKATPkt Val)) :
    evalNetKAT (.mul p q) h = kleisliComp (evalNetKAT p) (evalNetKAT q) h := rfl
@[simp] theorem evalNetKAT_star {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    (p : NetKAT Val) (h : PacketHistory (NetKATPkt Val)) :
    evalNetKAT (.star p) h = ⋃ k : ℕ, kleisliPow (evalNetKAT p) k h := rfl

theorem kleisliComp_assoc {α : Type*} (f g k : α → Set α) :
    kleisliComp (kleisliComp f g) k = kleisliComp f (kleisliComp g k) := by
  funext x; ext z
  simp only [kleisliComp, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, ⟨w, hw, hy⟩, hz⟩; exact ⟨w, hw, y, hy, hz⟩
  · rintro ⟨w, hw, y, hy, hz⟩; exact ⟨y, ⟨w, hw, hy⟩, hz⟩

theorem kleisliPow_succ_right {α : Type*} (f : α → Set α) (k : ℕ) :
    kleisliPow f (k + 1) = kleisliComp (kleisliPow f k) f := by
  induction k with
  | zero =>
    funext x; ext z
    simp [kleisliPow, kleisliComp]
  | succ k ih =>
    change kleisliComp f (kleisliPow f (k + 1)) = kleisliComp (kleisliComp f (kleisliPow f k)) f
    rw [ih, kleisliComp_assoc]

/-- NetKAT semantics commutes with replacing the historical tail: only the head packet is ever
inspected, and the tail is strictly appended to (`main.tex:630-633, 750-753`). -/
theorem evalNetKAT_append_tail {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    (e : NetKAT Val) (π : NetKATPkt Val) (t : List (NetKATPkt Val)) :
    evalNetKAT e ⟨π, t⟩ =
      (fun h : PacketHistory (NetKATPkt Val) => ⟨h.head, h.tail ++ t⟩) ''
        evalNetKAT e (PacketHistory.singleton π) := by
  induction e generalizing π t with
  | test b =>
    ext h'
    simp only [evalNetKAT, PacketHistory.singleton, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨rfl, hb⟩
      exact ⟨⟨π, []⟩, ⟨rfl, hb⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, hb⟩, rfl⟩
      exact ⟨rfl, hb⟩
  | assign i v =>
    ext h'
    simp only [evalNetKAT, PacketHistory.singleton, PacketHistory.mapHead, Set.mem_singleton_iff,
      Set.mem_image]
    constructor
    · rintro rfl; exact ⟨⟨Function.update π i v, []⟩, rfl, rfl⟩
    · rintro ⟨_, rfl, rfl⟩; rfl
  | dup =>
    ext h'
    simp only [evalNetKAT, PacketHistory.singleton, PacketHistory.dup, Set.mem_singleton_iff,
      Set.mem_image]
    constructor
    · rintro rfl; exact ⟨⟨π, [π]⟩, rfl, rfl⟩
    · rintro ⟨_, rfl, rfl⟩; rfl
  | add p q ihp ihq =>
    change evalNetKAT p ⟨π, t⟩ ∪ evalNetKAT q ⟨π, t⟩ =
      (fun h : PacketHistory (NetKATPkt Val) => ⟨h.head, h.tail ++ t⟩) ''
        (evalNetKAT p (PacketHistory.singleton π) ∪ evalNetKAT q (PacketHistory.singleton π))
    rw [ihp π t, ihq π t, Set.image_union]
  | mul p q ihp ihq =>
    ext h'
    simp only [evalNetKAT, kleisliComp, Set.mem_iUnion, exists_prop, Set.mem_image]
    constructor
    · rintro ⟨h₁, hh₁, hh'⟩
      rw [ihp π t] at hh₁
      rcases hh₁ with ⟨h₀, hh₀, rfl⟩
      rw [ihq h₀.head (h₀.tail ++ t)] at hh'
      rcases hh' with ⟨h₂, hh₂, rfl⟩
      refine ⟨⟨h₂.head, h₂.tail ++ h₀.tail⟩, ⟨h₀, hh₀, ?_⟩, by simp [List.append_assoc]⟩
      rw [ihq h₀.head h₀.tail]
      exact ⟨h₂, hh₂, rfl⟩
    · rintro ⟨h₂, ⟨h₀, hh₀, hh₂⟩, rfl⟩
      rw [ihq h₀.head h₀.tail] at hh₂
      rcases hh₂ with ⟨h₃, hh₃, rfl⟩
      refine ⟨⟨h₀.head, h₀.tail ++ t⟩, ?_, ?_⟩
      · rw [ihp π t]; exact ⟨h₀, hh₀, rfl⟩
      · rw [ihq h₀.head (h₀.tail ++ t)]
        exact ⟨h₃, hh₃, by simp [List.append_assoc]⟩
  | star p ihp =>
    have hpow : ∀ k π t, kleisliPow (evalNetKAT p) k ⟨π, t⟩ =
        (fun h : PacketHistory (NetKATPkt Val) => ⟨h.head, h.tail ++ t⟩) ''
          kleisliPow (evalNetKAT p) k (PacketHistory.singleton π) := by
      intro k
      induction k with
      | zero =>
        intro π t; ext h'
        simp only [kleisliPow, PacketHistory.singleton, Set.mem_singleton_iff, Set.mem_image]
        constructor
        · rintro rfl; exact ⟨⟨π, []⟩, rfl, rfl⟩
        · rintro ⟨_, rfl, rfl⟩; rfl
      | succ k ihk =>
        intro π t; ext h'
        simp only [kleisliPow, kleisliComp, Set.mem_iUnion, exists_prop, Set.mem_image]
        constructor
        · rintro ⟨h₁, hh₁, hh'⟩
          rw [ihp π t] at hh₁
          rcases hh₁ with ⟨h₀, hh₀, rfl⟩
          rw [ihk h₀.head (h₀.tail ++ t)] at hh'
          rcases hh' with ⟨h₂, hh₂, rfl⟩
          refine ⟨⟨h₂.head, h₂.tail ++ h₀.tail⟩, ⟨h₀, hh₀, ?_⟩, by simp [List.append_assoc]⟩
          rw [ihk h₀.head h₀.tail]
          exact ⟨h₂, hh₂, rfl⟩
        · rintro ⟨h₂, ⟨h₀, hh₀, hh₂⟩, rfl⟩
          rw [ihk h₀.head h₀.tail] at hh₂
          rcases hh₂ with ⟨h₃, hh₃, rfl⟩
          refine ⟨⟨h₀.head, h₀.tail ++ t⟩, ?_, ?_⟩
          · rw [ihp π t]; exact ⟨h₀, hh₀, rfl⟩
          · rw [ihk h₀.head (h₀.tail ++ t)]
            exact ⟨h₃, hh₃, by simp [List.append_assoc]⟩
    ext h'
    simp only [evalNetKAT, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨k, hk⟩
      rw [hpow k π t] at hk
      rcases hk with ⟨h₀, hh₀, rfl⟩
      exact ⟨h₀, ⟨k, hh₀⟩, rfl⟩
    · rintro ⟨h₀, ⟨k, hh₀⟩, rfl⟩
      refine ⟨k, ?_⟩
      rw [hpow k π t]
      exact ⟨h₀, hh₀, rfl⟩

/-- Head packets produced by any NetKAT term depend only on the input's head packet. -/
theorem hdSet_evalNetKAT_eq_singleton {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    (e : NetKAT Val) (h : PacketHistory (NetKATPkt Val)) :
    hdSet (evalNetKAT e h) = hdSet (evalNetKAT e (PacketHistory.singleton h.head)) := by
  cases h with | mk π t =>
  rw [evalNetKAT_append_tail e π t]
  ext x
  simp [hdSet]

/-- Every output history of a `dup`-free NetKAT term preserves the input history's tail. -/
theorem evalNetKAT_dupFree_tail {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    {e : NetKAT Val} (hdf : e.IsDupFree) {h h' : PacketHistory (NetKATPkt Val)}
    (hh' : h' ∈ evalNetKAT e h) : h'.tail = h.tail := by
  induction e generalizing h h' with
  | test b =>
    rcases hh' with ⟨rfl, _⟩; rfl
  | assign i v =>
    simp only [evalNetKAT, Set.mem_singleton_iff] at hh'
    subst hh'; rfl
  | dup => exact hdf.elim
  | add p q ihp ihq =>
    rcases hh' with hp | hq
    · exact ihp hdf.1 hp
    · exact ihq hdf.2 hq
  | mul p q ihp ihq =>
    simp only [evalNetKAT, kleisliComp, Set.mem_iUnion, exists_prop] at hh'
    rcases hh' with ⟨h₁, hh₁, hh₂⟩
    exact (ihq hdf.2 hh₂).trans (ihp hdf.1 hh₁)
  | star p ihp =>
    simp only [evalNetKAT, Set.mem_iUnion] at hh'
    rcases hh' with ⟨k, hk⟩
    induction k generalizing h h' with
    | zero =>
      simp only [kleisliPow, Set.mem_singleton_iff] at hk
      subst hk; rfl
    | succ k ihk =>
      simp only [kleisliPow, kleisliComp, Set.mem_iUnion, exists_prop] at hk
      rcases hk with ⟨h₁, hh₁, hh₂⟩
      exact (ihk hh₂).trans (ihp hdf hh₁)

/-- For `dup`-free NetKAT terms, full packet-history semantic equality is equivalent to head-packet
equality (`main.tex:769-774`). -/
theorem evalNetKAT_dupFree_eq_iff_hdSet {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    {p q : NetKAT Val} (hp : p.IsDupFree) (hq : q.IsDupFree) :
    evalNetKAT p = evalNetKAT q ↔
      ∀ h, hdSet (evalNetKAT p h) = hdSet (evalNetKAT q h) := by
  constructor
  · intro heq h; rw [heq]
  · intro hhd
    funext h
    ext h'
    constructor
    · intro hh'
      have ht : h'.tail = h.tail := evalNetKAT_dupFree_tail hp hh'
      have hmem : h'.head ∈ hdSet (evalNetKAT q h) := by
        rw [← hhd h]; exact ⟨h', hh', rfl⟩
      rcases hmem with ⟨h'', hh'', hhead⟩
      have ht'' : h''.tail = h.tail := evalNetKAT_dupFree_tail hq hh''
      have heqh : h'' = h' := PacketHistory.ext hhead (ht''.trans ht.symm)
      exact heqh ▸ hh''
    · intro hh'
      have ht : h'.tail = h.tail := evalNetKAT_dupFree_tail hq hh'
      have hmem : h'.head ∈ hdSet (evalNetKAT p h) := by
        rw [hhd h]; exact ⟨h', hh', rfl⟩
      rcases hmem with ⟨h'', hh'', hhead⟩
      have ht'' : h''.tail = h.tail := evalNetKAT_dupFree_tail hp hh''
      have heqh : h'' = h' := PacketHistory.ext hhead (ht''.trans ht.symm)
      exact heqh ▸ hh''

/-! ### Full NetKAT Equational Theory (Anderson et al. 2014, Fig. 3) -/

/-- Boolean algebra equivalence on NetKAT tests. -/
inductive NetKATTestEquiv {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)] :
    NetKATTest Val → NetKATTest Val → Prop where
  | refl (b : NetKATTest Val) : NetKATTestEquiv b b
  | symm {b₁ b₂} : NetKATTestEquiv b₁ b₂ → NetKATTestEquiv b₂ b₁
  | trans {b₁ b₂ b₃} : NetKATTestEquiv b₁ b₂ → NetKATTestEquiv b₂ b₃ → NetKATTestEquiv b₁ b₃
  | add_congr {a₁ a₂ b₁ b₂} :
      NetKATTestEquiv a₁ a₂ → NetKATTestEquiv b₁ b₂ → NetKATTestEquiv (.add a₁ b₁) (.add a₂ b₂)
  | mul_congr {a₁ a₂ b₁ b₂} :
      NetKATTestEquiv a₁ a₂ → NetKATTestEquiv b₁ b₂ → NetKATTestEquiv (.mul a₁ b₁) (.mul a₂ b₂)
  | compl_congr {a b} : NetKATTestEquiv a b → NetKATTestEquiv (.compl a) (.compl b)
  | add_comm (a b) : NetKATTestEquiv (.add a b) (.add b a)
  | add_assoc (a b c) : NetKATTestEquiv (.add (.add a b) c) (.add a (.add b c))
  | add_zero (a) : NetKATTestEquiv (.add a .zero) a
  | add_idem (a) : NetKATTestEquiv (.add a a) a
  | mul_comm (a b) : NetKATTestEquiv (.mul a b) (.mul b a)
  | mul_assoc (a b c) : NetKATTestEquiv (.mul (.mul a b) c) (.mul a (.mul b c))
  | mul_one (a) : NetKATTestEquiv (.mul a .one) a
  | mul_idem (a) : NetKATTestEquiv (.mul a a) a
  | mul_add_distrib (a b c) : NetKATTestEquiv (.mul a (.add b c)) (.add (.mul a b) (.mul a c))
  | add_mul_distrib (a b c) : NetKATTestEquiv (.add a (.mul b c)) (.mul (.add a b) (.add a c))
  | add_absorb (a b) : NetKATTestEquiv (.add a (.mul a b)) a
  | mul_absorb (a b) : NetKATTestEquiv (.mul a (.add a b)) a
  | add_compl (a) : NetKATTestEquiv (.add a (.compl a)) .one
  | mul_compl (a) : NetKATTestEquiv (.mul a (.compl a)) .zero
  -- NetKAT test axioms `PA-CONTRA` and `PA-MATCH-ALL`
  | pa_contra (i : Fin m) {v v' : Val i} (hne : v ≠ v') :
      NetKATTestEquiv (.mul (.eq i v) (.eq i v')) .zero
  | pa_match_all (i : Fin m) (vals : List (Val i)) (hcov : ∀ v : Val i, v ∈ vals) :
      NetKATTestEquiv (NetKAT.testSumList (vals.map (.eq i))) .one

/-- Soundness of `NetKATTestEquiv`. -/
theorem NetKATTestEquiv.sound {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)]
    {a b : NetKATTest Val} (h : NetKATTestEquiv a b) :
    evalNetKATTest a = evalNetKATTest b := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => funext π; simp [evalNetKATTest, ih₁, ih₂]
  | mul_congr _ _ ih₁ ih₂ => funext π; simp [evalNetKATTest, ih₁, ih₂]
  | compl_congr _ ih => funext π; simp [evalNetKATTest, ih]
  | add_comm _ _ => funext π; exact propext or_comm
  | add_assoc _ _ _ => funext π; exact propext or_assoc
  | add_zero _ => funext π; simp [evalNetKATTest]
  | add_idem _ => funext π; simp [evalNetKATTest]
  | mul_comm _ _ => funext π; exact propext and_comm
  | mul_assoc _ _ _ => funext π; exact propext and_assoc
  | mul_one _ => funext π; simp [evalNetKATTest]
  | mul_idem _ => funext π; simp [evalNetKATTest]
  | mul_add_distrib _ _ _ => funext π; exact propext and_or_left
  | add_mul_distrib _ _ _ => funext π; exact propext or_and_left
  | add_absorb _ _ => funext π; exact propext (by simp only [evalNetKATTest]; tauto)
  | mul_absorb _ _ => funext π; exact propext (by simp only [evalNetKATTest]; tauto)
  | add_compl _ => funext π; exact propext (by simp [evalNetKATTest, em])
  | mul_compl _ => funext π; exact propext (by simp [evalNetKATTest])
  | pa_contra i hne =>
    funext π
    simp only [evalNetKATTest, eq_iff_iff, iff_false, not_and]
    intro h1 h2
    exact hne (h1.symm.trans h2)
  | pa_match_all i vals hcov =>
    funext π
    simp only [evalNetKATTest, eq_iff_iff, iff_true]
    have hmem : ∀ (l : List (Val i)),
        evalNetKATTest (NetKAT.testSumList (l.map (.eq i))) π ↔ π i ∈ l := by
      intro l
      induction l with
      | nil => simp
      | cons v vs ih => simp [ih]
    exact (hmem vals).mpr (hcov (π i))

/-- Full equational theory of NetKAT (Anderson et al. 2014, Fig. 3): KAT axioms plus all
packet algebra axioms including `dup` commutation. -/
inductive NetKATEquiv {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)] :
    NetKAT Val → NetKAT Val → Prop where
  | refl (p : NetKAT Val) : NetKATEquiv p p
  | symm {p q} : NetKATEquiv p q → NetKATEquiv q p
  | trans {p q r} : NetKATEquiv p q → NetKATEquiv q r → NetKATEquiv p r
  | add_congr {p p' q q'} :
      NetKATEquiv p p' → NetKATEquiv q q' → NetKATEquiv (.add p q) (.add p' q')
  | mul_congr {p p' q q'} :
      NetKATEquiv p p' → NetKATEquiv q q' → NetKATEquiv (.mul p q) (.mul p' q')
  | star_congr {p p'} : NetKATEquiv p p' → NetKATEquiv (.star p) (.star p')
  | test_equiv {a b} : NetKATTestEquiv a b → NetKATEquiv (.test a) (.test b)
  | test_add (a b) : NetKATEquiv (.test (.add a b)) (.add (.test a) (.test b))
  | test_mul (a b) : NetKATEquiv (.test (.mul a b)) (.mul (.test a) (.test b))
  | add_comm (p q) : NetKATEquiv (.add p q) (.add q p)
  | add_assoc (p q r) : NetKATEquiv (.add (.add p q) r) (.add p (.add q r))
  | add_zero (p) : NetKATEquiv (.add p (.test .zero)) p
  | add_idem (p) : NetKATEquiv (.add p p) p
  | mul_assoc (p q r) : NetKATEquiv (.mul (.mul p q) r) (.mul p (.mul q r))
  | one_mul (p) : NetKATEquiv (.mul (.test .one) p) p
  | mul_one (p) : NetKATEquiv (.mul p (.test .one)) p
  | zero_mul (p) : NetKATEquiv (.mul (.test .zero) p) (.test .zero)
  | mul_zero (p) : NetKATEquiv (.mul p (.test .zero)) (.test .zero)
  | mul_add_distrib (p q r) : NetKATEquiv (.mul p (.add q r)) (.add (.mul p q) (.mul p r))
  | add_mul_distrib (p q r) : NetKATEquiv (.mul (.add p q) r) (.add (.mul p r) (.mul q r))
  | star_unfold_left (p) :
      NetKATEquiv (.add (.add (.test .one) (.mul p (.star p))) (.star p)) (.star p)
  | star_unfold_right (p) :
      NetKATEquiv (.add (.add (.test .one) (.mul (.star p) p)) (.star p)) (.star p)
  | star_ind_left {p q r} :
      NetKATEquiv (.add (.add q (.mul p r)) r) r → NetKATEquiv (.add (.mul (.star p) q) r) r
  | star_ind_right {p q r} :
      NetKATEquiv (.add (.add q (.mul r p)) r) r → NetKATEquiv (.add (.mul q (.star p)) r) r
  -- Packet algebra axioms
  | pa_mod_mod_comm {i j : Fin m} (hne : i ≠ j) (v : Val i) (v' : Val j) :
      NetKATEquiv (.mul (.assign i v) (.assign j v')) (.mul (.assign j v') (.assign i v))
  | pa_mod_filter_comm {i j : Fin m} (hne : i ≠ j) (v : Val i) (v' : Val j) :
      NetKATEquiv (.mul (.assign i v) (.test (.eq j v'))) (.mul (.test (.eq j v')) (.assign i v))
  | pa_dup_filter_comm (i : Fin m) (v : Val i) :
      NetKATEquiv (.mul .dup (.test (.eq i v))) (.mul (.test (.eq i v)) .dup)
  | pa_mod_filter (i : Fin m) (v : Val i) :
      NetKATEquiv (.mul (.assign i v) (.test (.eq i v))) (.assign i v)
  | pa_filter_mod (i : Fin m) (v : Val i) :
      NetKATEquiv (.mul (.test (.eq i v)) (.assign i v)) (.test (.eq i v))
  | pa_mod_mod (i : Fin m) (v v' : Val i) :
      NetKATEquiv (.mul (.assign i v) (.assign i v')) (.assign i v')

/-- Full NetKAT soundness: every equation derivable in `NetKATEquiv` holds in the packet-history
semantics `evalNetKAT`. -/
theorem NetKATEquiv.sound {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)]
    [∀ i, DecidableEq (Val i)] {p q : NetKAT Val} (h : NetKATEquiv p q) :
    evalNetKAT p = evalNetKAT q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => funext h; simp [evalNetKAT, ih₁, ih₂]
  | mul_congr _ _ ih₁ ih₂ => funext h; simp [evalNetKAT, ih₁, ih₂]
  | star_congr _ ih => funext h; simp [evalNetKAT, ih]
  | test_equiv h =>
    funext hs; ext h'
    simp [evalNetKAT, NetKATTestEquiv.sound h]
  | test_add a b =>
    funext hs; ext h'
    simp only [evalNetKAT, evalNetKATTest, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  | test_mul a b =>
    funext hs; ext h'
    simp only [evalNetKAT, evalNetKATTest, kleisliComp, Set.mem_ofPred_eq, Set.mem_iUnion,
      exists_prop]
    constructor
    · rintro ⟨rfl, ha, hb⟩; exact ⟨h', ⟨rfl, ha⟩, ⟨rfl, hb⟩⟩
    · rintro ⟨_, ⟨rfl, ha⟩, ⟨rfl, hb⟩⟩; exact ⟨rfl, ha, hb⟩
  | add_comm _ _ => funext hs; exact Set.union_comm _ _
  | add_assoc _ _ _ => funext hs; exact Set.union_assoc _ _ _
  | add_zero _ => funext hs; ext h'; simp [evalNetKAT, evalNetKATTest]
  | add_idem _ => funext hs; exact Set.union_self _
  | mul_assoc _ _ _ => exact kleisliComp_assoc ..
  | one_mul _ => funext hs; ext h'; simp [evalNetKAT, evalNetKATTest, kleisliComp]
  | mul_one _ => funext hs; ext h'; simp [evalNetKAT, evalNetKATTest, kleisliComp]
  | zero_mul _ => funext hs; ext h'; simp [evalNetKAT, evalNetKATTest, kleisliComp]
  | mul_zero _ => funext hs; ext h'; simp [evalNetKAT, evalNetKATTest, kleisliComp]
  | mul_add_distrib _ _ _ =>
    funext hs; ext h'
    simp only [evalNetKAT, kleisliComp, Set.mem_iUnion, Set.mem_union, exists_prop]
    constructor
    · rintro ⟨y, hy, h1 | h2⟩
      · exact Or.inl ⟨y, hy, h1⟩
      · exact Or.inr ⟨y, hy, h2⟩
    · rintro (⟨y, hy, h1⟩ | ⟨y, hy, h2⟩)
      · exact ⟨y, hy, Or.inl h1⟩
      · exact ⟨y, hy, Or.inr h2⟩
  | add_mul_distrib _ _ _ =>
    funext hs; ext h'
    simp only [evalNetKAT, kleisliComp, Set.mem_iUnion, Set.mem_union, exists_prop]
    constructor
    · rintro ⟨y, h1 | h2, hy⟩
      · exact Or.inl ⟨y, h1, hy⟩
      · exact Or.inr ⟨y, h2, hy⟩
    · rintro (⟨y, h1, hy⟩ | ⟨y, h2, hy⟩)
      · exact ⟨y, Or.inl h1, hy⟩
      · exact ⟨y, Or.inr h2, hy⟩
  | star_unfold_left p =>
    funext hs; ext h'
    simp only [evalNetKAT, evalNetKATTest, kleisliComp, Set.mem_union, Set.mem_ofPred_eq,
      and_true, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ((rfl | ⟨y, hy, k, hk⟩) | ⟨k, hk⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨k + 1, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, hk⟩⟩⟩
      · exact ⟨k, hk⟩
    · exact Or.inr
  | star_unfold_right p =>
    funext hs; ext h'
    simp only [evalNetKAT, evalNetKATTest, kleisliComp, Set.mem_union, Set.mem_ofPred_eq,
      and_true, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ((rfl | ⟨y, ⟨k, hk⟩, hy⟩) | ⟨k, hk⟩)
      · exact ⟨0, rfl⟩
      · refine ⟨k + 1, ?_⟩
        rw [kleisliPow_succ_right]
        exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hk, hy⟩⟩
      · exact ⟨k, hk⟩
    · exact Or.inr
  | @star_ind_left p q r _ ih =>
    have hsub : ∀ hs, evalNetKAT q hs ∪ kleisliComp (evalNetKAT p) (evalNetKAT r) hs ⊆
        evalNetKAT r hs := by
      intro hs x hx
      have heq := congrFun ih hs
      simp only [evalNetKAT] at heq
      rw [← heq]
      exact Or.inl hx
    have hiter : ∀ k hs, kleisliComp (kleisliPow (evalNetKAT p) k) (evalNetKAT q) hs ⊆
        evalNetKAT r hs := by
      intro k
      induction k with
      | zero =>
        intro hs x hx
        simp only [kleisliComp, kleisliPow, Set.mem_iUnion, Set.mem_singleton_iff,
          exists_prop, exists_eq_left] at hx
        exact hsub hs (Or.inl hx)
      | succ k ihk =>
        intro hs x hx
        change x ∈ kleisliComp (kleisliComp (evalNetKAT p) (kleisliPow (evalNetKAT p) k))
          (evalNetKAT q) hs at hx
        rw [kleisliComp_assoc] at hx
        simp only [kleisliComp, Set.mem_iUnion, exists_prop] at hx
        rcases hx with ⟨y, hy, z, hz, hx'⟩
        have hmem : x ∈ kleisliComp (kleisliPow (evalNetKAT p) k) (evalNetKAT q) y :=
          Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, hx'⟩⟩
        exact hsub hs (Or.inr (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, ihk y hmem⟩⟩))
    funext hs; ext x
    simp only [evalNetKAT, kleisliComp, Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨y, ⟨k, hk⟩, hx⟩ | hx)
      · exact hiter k hs (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hk, hx⟩⟩)
      · exact hx
    · exact Or.inr
  | @star_ind_right p q r _ ih =>
    have hsub : ∀ hs, evalNetKAT q hs ∪ kleisliComp (evalNetKAT r) (evalNetKAT p) hs ⊆
        evalNetKAT r hs := by
      intro hs x hx
      have heq := congrFun ih hs
      simp only [evalNetKAT] at heq
      rw [← heq]
      exact Or.inl hx
    have hiter : ∀ k hs, kleisliComp (evalNetKAT q) (kleisliPow (evalNetKAT p) k) hs ⊆
        evalNetKAT r hs := by
      intro k
      induction k with
      | zero =>
        intro hs x hx
        simp only [kleisliComp, kleisliPow, Set.mem_iUnion, Set.mem_singleton_iff,
          exists_prop] at hx
        rcases hx with ⟨y, hy, rfl⟩
        exact hsub hs (Or.inl hy)
      | succ k ihk =>
        intro hs x hx
        rw [kleisliPow_succ_right, ← kleisliComp_assoc] at hx
        simp only [kleisliComp, Set.mem_iUnion, exists_prop] at hx
        rcases hx with ⟨y, ⟨z, hz, hy⟩, hx'⟩
        have hmem : y ∈ kleisliComp (evalNetKAT q) (kleisliPow (evalNetKAT p) k) hs :=
          Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, hy⟩⟩
        exact hsub hs (Or.inr (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨ihk hs hmem, hx'⟩⟩))
    funext hs; ext x
    simp only [evalNetKAT, kleisliComp, Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨y, hy, ⟨k, hk⟩⟩ | hx)
      · exact hiter k hs (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, hk⟩⟩)
      · exact hx
    · exact Or.inr
  | pa_mod_mod_comm hne v v' =>
    funext hs; ext h'
    simp only [evalNetKAT, kleisliComp, PacketHistory.mapHead, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop, exists_eq_left]
    rw [Function.update_comm hne]
  | pa_mod_filter_comm hne v v' =>
    funext hs; ext h'
    simp only [evalNetKAT, evalNetKATTest, kleisliComp, PacketHistory.mapHead, Set.mem_iUnion,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop, exists_eq_left,
      Function.update_of_ne hne.symm]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨hs, ⟨rfl, h⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, h⟩, rfl⟩; exact ⟨rfl, h⟩
  | pa_dup_filter_comm i v =>
    funext hs; ext h'
    simp only [evalNetKAT, evalNetKATTest, kleisliComp, PacketHistory.dup, Set.mem_iUnion,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop, exists_eq_left]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨hs, ⟨rfl, h⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, h⟩, rfl⟩; exact ⟨rfl, h⟩
  | pa_mod_filter i v =>
    funext hs; ext h'
    simp [evalNetKAT, evalNetKATTest, kleisliComp, PacketHistory.mapHead]
  | pa_filter_mod i v =>
    funext hs; ext h'
    simp only [evalNetKAT, evalNetKATTest, kleisliComp, PacketHistory.mapHead, Set.mem_iUnion,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨_, ⟨rfl, h⟩, rfl⟩
      refine ⟨?_, h⟩
      ext j
      · by_cases hji : j = i
        · subst hji; simp [h]
        · simp [Function.update_of_ne hji]
      · rfl
    · rintro ⟨rfl, h⟩
      refine ⟨h', ⟨rfl, h⟩, ?_⟩
      ext j
      · by_cases hji : j = i
        · subst hji; simp [h]
        · simp [Function.update_of_ne hji]
      · rfl
  | pa_mod_mod i v v' =>
    funext hs; ext h'
    simp [evalNetKAT, kleisliComp, PacketHistory.mapHead, Function.update_idem]

/-! ### Example 8 (`main.tex:653-660`) -/

/-- Example 8 (`main.tex:653-660`): 3-field NetKAT policy over `{pt, proto, ttl}` illustrating
`dup` snapshot creation (`pt = 1 · proto = 6 · dup · ttl ← 40 · pt ← 3`). -/
@[expose] def exampleNetKATPolicy :
    NetKAT (fun _ : Fin 3 => Fin 64) :=
  .mul (.mul (.mul (.mul (.test (.eq 0 1)) (.test (.eq 1 6))) .dup) (.assign 2 40)) (.assign 0 3)

theorem example_netkat_policy (π : NetKATPkt (fun _ : Fin 3 => Fin 64))
    (hpt : π 0 = 1) (hproto : π 1 = 6) :
    ∃ π' : NetKATPkt (fun _ : Fin 3 => Fin 64),
      ⟨π', [π]⟩ ∈ evalNetKAT exampleNetKATPolicy (PacketHistory.singleton π) ∧
      π' 0 = 3 ∧ π' 1 = 6 ∧ π' 2 = 40 := by
  let π' := Function.update (Function.update π 2 40) 0 3
  refine ⟨π', ?_, ?_, ?_, ?_⟩
  · simp [exampleNetKATPolicy, evalNetKAT, evalNetKATTest, kleisliComp, PacketHistory.singleton,
      PacketHistory.dup, PacketHistory.mapHead, hpt, hproto, π']
  · simp [π']
  · simp [π', hproto]
  · simp [π']

end Papers.arxiv_2102_07374
