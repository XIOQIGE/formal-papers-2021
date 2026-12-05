module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingxiang Wang, Cezary Kaliszyk, "JEFL:
   Joint Embedding of Formal Proof Libraries", arXiv:2107.10188,
   https://arxiv.org/abs/2107.10188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.List.Perm.Basic

/-!
# The `tt` Term Representation, Tree Traversals, and Pattern Abstraction

This module formalizes the `tt` term syntax (Section 2, Listing 2.3 and Figure 2), the
preorder/inorder/postorder tree traversals and leaf-dump serialization (Section 3.2, Figure 3,
and Table 1), and Gauthier's canonical pattern abstraction and induced constant pairs
(Section 5 and Figure 4) from Qingxiang Wang and Cezary Kaliszyk,
*JEFL: Joint Embedding of Formal Proof Libraries* (`arXiv:2107.10188`).

## Main definitions

* `TTTerm`: the three-constructor inductive syntax of `tt` terms (`id`, `comb`, `abs`).
* `TTToken`: stream tokens produced by tree-dump traversals.
* `TTTerm.preorder`, `TTTerm.inorder`, `TTTerm.postorder`, `TTTerm.leafDump`: tree and leaf
  serializations of `tt` terms.
* `PatternAtom`, `patternOf`, `constantsOf`, `instantiatePattern`, `MatchingTerms`,
  `inducedConstantPairs`: canonical abstraction of non-logical constants into slots and
  extraction of matching constant pairs from matching term pairs.

## Main results

* `TTTerm.preorder_perm_inorder`, `TTTerm.preorder_perm_postorder`: all three tree traversals
  emit the same multiset of tokens of length `t.size`.
* `TTTerm.filterMap_id_preorder`, `TTTerm.filterMap_id_inorder`, `TTTerm.filterMap_id_postorder`:
  restricting any tree-dump traversal to identifier tokens yields `t.leafDump`.
* `TTTerm.preorder_injective`, `TTTerm.postorder_injective`: preorder and postorder tree-dump
  traversals uniquely determine the `tt` term, whereas `TTTerm.not_inorder_injective` and
  `TTTerm.not_leafDump_injective` show that inorder and leaf-dump lose tree structure.
* `instantiatePattern_patternOf`: instantiating `patternOf isLogical t` with
  `constantsOf isLogical t` recovers `t` exactly.
* `matchingTerms_constants_length_eq`: matching terms have the same number of distinct
  non-logical constants.
* Concrete verifications of Figures 2, 3, and 4 from `main.tex`.
-/

public section

namespace Papers.arxiv_2107_10188

/-- The `tt` term representation (Section 2, Listing 2.3, `main.tex:216-219`):
an identifier (constant or variable), an application `comb`, or a typed abstraction `abs`. -/
public inductive TTTerm (α : Type*) where
  /-- An atomic identifier (constant or variable). -/
  | id (name : α)
  /-- Function application (`Comb` in Listing 2.3). -/
  | comb (fn arg : TTTerm α)
  /-- Typed lambda/quantifier abstraction (`Abs` in Listing 2.3). -/
  | abs (var : α) (ty body : TTTerm α)
  deriving DecidableEq, Repr

/-- Tokens emitted when traversing a `TTTerm` for Word2Vec training
(Section 3.2, Figure 3, `main.tex:371-450`). -/
public inductive TTToken (α : Type*) where
  /-- An identifier leaf token (`Id s`). -/
  | id (name : α)
  /-- An application node token (`Comb`). -/
  | comb
  /-- An abstraction node token (`Abs x`). -/
  | abs (var : α)
  deriving DecidableEq, Repr

namespace TTTerm

variable {α : Type*}

/-- Number of nodes in a `TTTerm`. -/
public def size : TTTerm α → ℕ
  | .id _ => 1
  | .comb f a => 1 + f.size + a.size
  | .abs _ ty body => 1 + ty.size + body.size

@[simp]
public theorem size_id (s : α) : (TTTerm.id s).size = 1 := by rfl

@[simp]
public theorem size_comb (f a : TTTerm α) : (TTTerm.comb f a).size = 1 + f.size + a.size := by rfl

@[simp]
public theorem size_abs (x : α) (ty body : TTTerm α) :
    (TTTerm.abs x ty body).size = 1 + ty.size + body.size := by rfl

/-- Every `TTTerm` has strictly positive node count. -/
public theorem size_pos (t : TTTerm α) : 0 < t.size := by
  cases t <;> simp only [size_id, size_comb, size_abs] <;> omega

/-- Preorder traversal of a `TTTerm` (Section 3.2, Figure 3, `main.tex:443`). -/
public def preorder : TTTerm α → List (TTToken α)
  | .id s => [.id s]
  | .comb f a => .comb :: (f.preorder ++ a.preorder)
  | .abs x ty body => .abs x :: (ty.preorder ++ body.preorder)

@[simp]
public theorem preorder_id (s : α) : (TTTerm.id s).preorder = [.id s] := by rfl

@[simp]
public theorem preorder_comb (f a : TTTerm α) :
    (TTTerm.comb f a).preorder = .comb :: (f.preorder ++ a.preorder) := by rfl

@[simp]
public theorem preorder_abs (x : α) (ty body : TTTerm α) :
    (TTTerm.abs x ty body).preorder = .abs x :: (ty.preorder ++ body.preorder) := by rfl

/-- Inorder traversal of a `TTTerm` (Section 3.2, Figure 3, `main.tex:444`). -/
public def inorder : TTTerm α → List (TTToken α)
  | .id s => [.id s]
  | .comb f a => f.inorder ++ [.comb] ++ a.inorder
  | .abs x ty body => ty.inorder ++ [.abs x] ++ body.inorder

@[simp]
public theorem inorder_id (s : α) : (TTTerm.id s).inorder = [.id s] := by rfl

@[simp]
public theorem inorder_comb (f a : TTTerm α) :
    (TTTerm.comb f a).inorder = f.inorder ++ [.comb] ++ a.inorder := by rfl

@[simp]
public theorem inorder_abs (x : α) (ty body : TTTerm α) :
    (TTTerm.abs x ty body).inorder = ty.inorder ++ [.abs x] ++ body.inorder := by rfl

/-- Postorder traversal of a `TTTerm` (Section 3.2, Figure 3, `main.tex:445`). -/
public def postorder : TTTerm α → List (TTToken α)
  | .id s => [.id s]
  | .comb f a => f.postorder ++ a.postorder ++ [.comb]
  | .abs x ty body => ty.postorder ++ body.postorder ++ [.abs x]

@[simp]
public theorem postorder_id (s : α) : (TTTerm.id s).postorder = [.id s] := by rfl

@[simp]
public theorem postorder_comb (f a : TTTerm α) :
    (TTTerm.comb f a).postorder = f.postorder ++ a.postorder ++ [.comb] := by rfl

@[simp]
public theorem postorder_abs (x : α) (ty body : TTTerm α) :
    (TTTerm.abs x ty body).postorder = ty.postorder ++ body.postorder ++ [.abs x] := by rfl

/-- Leaf-dump serialization extracting only identifier leaves in left-to-right order
(Section 3.2 and Table 1, `main.tex:356, 629`). -/
public def leafDump : TTTerm α → List α
  | .id s => [s]
  | .comb f a => f.leafDump ++ a.leafDump
  | .abs _ ty body => ty.leafDump ++ body.leafDump

@[simp]
public theorem leafDump_id (s : α) : (TTTerm.id s).leafDump = [s] := by rfl

@[simp]
public theorem leafDump_comb (f a : TTTerm α) :
    (TTTerm.comb f a).leafDump = f.leafDump ++ a.leafDump := by rfl

@[simp]
public theorem leafDump_abs (x : α) (ty body : TTTerm α) :
    (TTTerm.abs x ty body).leafDump = ty.leafDump ++ body.leafDump := by rfl

/-- Extract the identifier from an `.id` token, discarding structural tokens. -/
public def tokenId? : TTToken α → Option α
  | .id s => some s
  | .comb => none
  | .abs _ => none

@[simp]
public theorem tokenId?_id (s : α) : tokenId? (.id s) = some s := by rfl

@[simp]
public theorem tokenId?_comb : tokenId? (α := α) .comb = none := by rfl

@[simp]
public theorem tokenId?_abs (x : α) : tokenId? (.abs x) = none := by rfl

/-- Preorder traversal has length equal to `t.size`. -/
@[simp]
public theorem preorder_length (t : TTTerm α) : t.preorder.length = t.size := by
  induction t with
  | id s => simp
  | comb f a ihf iha => simp [ihf, iha]; omega
  | abs x ty b iht ihb => simp [iht, ihb]; omega

/-- Inorder traversal has length equal to `t.size`. -/
@[simp]
public theorem inorder_length (t : TTTerm α) : t.inorder.length = t.size := by
  induction t with
  | id s => simp
  | comb f a ihf iha => simp [ihf, iha]; omega
  | abs x ty b iht ihb => simp [iht, ihb]; omega

/-- Postorder traversal has length equal to `t.size`. -/
@[simp]
public theorem postorder_length (t : TTTerm α) : t.postorder.length = t.size := by
  induction t with
  | id s => simp
  | comb f a ihf iha => simp [ihf, iha]; omega
  | abs x ty b iht ihb => simp [iht, ihb]; omega

/-- Leaf-dump length never exceeds the full tree size. -/
public theorem leafDump_length_le_size (t : TTTerm α) : t.leafDump.length ≤ t.size := by
  induction t with
  | id s => simp
  | comb f a ihf iha => simp; omega
  | abs x ty b iht ihb => simp; omega

/-- Every `TTTerm` has at least one identifier leaf. -/
public theorem leafDump_length_pos (t : TTTerm α) : 0 < t.leafDump.length := by
  induction t with
  | id s => simp
  | comb f a ihf _ => simp; omega
  | abs x ty b iht _ => simp; omega

/-- Preorder and inorder traversals emit the exact same multiset of tokens. -/
public theorem preorder_perm_inorder (t : TTTerm α) : t.preorder.Perm t.inorder := by
  induction t with
  | id s => exact List.Perm.refl _
  | comb f a ihf iha =>
    simp only [preorder_comb, inorder_comb, List.append_assoc]
    have h1 : (TTToken.comb :: (f.preorder ++ a.preorder)).Perm
        (TTToken.comb :: (f.inorder ++ a.inorder)) :=
      List.Perm.cons .comb (ihf.append iha)
    have h2 : (TTToken.comb :: (f.inorder ++ a.inorder)).Perm
        (f.inorder ++ (TTToken.comb :: a.inorder)) := by
      simpa [List.append_assoc] using
        (List.perm_middle (a := TTToken.comb) (l₁ := f.inorder) (l₂ := a.inorder)).symm
    exact h1.trans h2
  | abs x ty b iht ihb =>
    simp only [preorder_abs, inorder_abs, List.append_assoc]
    have h1 : (TTToken.abs x :: (ty.preorder ++ b.preorder)).Perm
        (TTToken.abs x :: (ty.inorder ++ b.inorder)) :=
      List.Perm.cons (.abs x) (iht.append ihb)
    have h2 : (TTToken.abs x :: (ty.inorder ++ b.inorder)).Perm
        (ty.inorder ++ (TTToken.abs x :: b.inorder)) := by
      simpa [List.append_assoc] using
        (List.perm_middle (a := TTToken.abs x) (l₁ := ty.inorder) (l₂ := b.inorder)).symm
    exact h1.trans h2

/-- Preorder and postorder traversals emit the exact same multiset of tokens. -/
public theorem preorder_perm_postorder (t : TTTerm α) : t.preorder.Perm t.postorder := by
  induction t with
  | id s => exact List.Perm.refl _
  | comb f a ihf iha =>
    simp only [preorder_comb, postorder_comb]
    have h1 : (TTToken.comb :: (f.preorder ++ a.preorder)).Perm
        (TTToken.comb :: (f.postorder ++ a.postorder)) :=
      List.Perm.cons .comb (ihf.append iha)
    have h2 : (TTToken.comb :: (f.postorder ++ a.postorder)).Perm
        ((f.postorder ++ a.postorder) ++ [TTToken.comb]) := by
      simpa using (List.perm_append_singleton TTToken.comb (f.postorder ++ a.postorder)).symm
    exact h1.trans h2
  | abs x ty b iht ihb =>
    simp only [preorder_abs, postorder_abs]
    have h1 : (TTToken.abs x :: (ty.preorder ++ b.preorder)).Perm
        (TTToken.abs x :: (ty.postorder ++ b.postorder)) :=
      List.Perm.cons (.abs x) (iht.append ihb)
    have h2 : (TTToken.abs x :: (ty.postorder ++ b.postorder)).Perm
        ((ty.postorder ++ b.postorder) ++ [TTToken.abs x]) := by
      simpa using (List.perm_append_singleton (TTToken.abs x) (ty.postorder ++ b.postorder)).symm
    exact h1.trans h2

/-- Restricting the preorder tree-dump to identifier tokens recovers `leafDump`. -/
public theorem filterMap_id_preorder (t : TTTerm α) :
    t.preorder.filterMap tokenId? = t.leafDump := by
  induction t with
  | id s => simp
  | comb f a ihf iha => simp [List.filterMap_append, ihf, iha]
  | abs x ty b iht ihb => simp [List.filterMap_append, iht, ihb]

/-- Restricting the inorder tree-dump to identifier tokens recovers `leafDump`. -/
public theorem filterMap_id_inorder (t : TTTerm α) :
    t.inorder.filterMap tokenId? = t.leafDump := by
  induction t with
  | id s => simp
  | comb f a ihf iha => simp [List.filterMap_append, ihf, iha]
  | abs x ty b iht ihb => simp [List.filterMap_append, iht, ihb]

/-- Restricting the postorder tree-dump to identifier tokens recovers `leafDump`. -/
public theorem filterMap_id_postorder (t : TTTerm α) :
    t.postorder.filterMap tokenId? = t.leafDump := by
  induction t with
  | id s => simp
  | comb f a ihf iha => simp [List.filterMap_append, ihf, iha]
  | abs x ty b iht ihb => simp [List.filterMap_append, iht, ihb]

private lemma preorder_append_inj :
    ∀ {t₁ t₂ : TTTerm α} {r₁ r₂ : List (TTToken α)},
      t₁.preorder ++ r₁ = t₂.preorder ++ r₂ → t₁ = t₂ ∧ r₁ = r₂
  | .id a, .id b, r₁, r₂, h => by
    simp only [preorder_id, List.singleton_append, List.cons.injEq, TTToken.id.injEq] at h
    exact ⟨congrArg TTTerm.id h.1, h.2⟩
  | .id _, .comb _ _, _, _, h => by simp at h
  | .id _, .abs _ _ _, _, _, h => by simp at h
  | .comb _ _, .id _, _, _, h => by simp at h
  | .comb f₁ a₁, .comb f₂ a₂, r₁, r₂, h => by
    simp only [preorder_comb, List.cons_append, List.append_assoc, List.cons.injEq,
      true_and] at h
    obtain ⟨hf, hr⟩ := preorder_append_inj h
    obtain ⟨ha, hr'⟩ := preorder_append_inj hr
    exact ⟨by rw [hf, ha], hr'⟩
  | .comb _ _, .abs _ _ _, _, _, h => by simp at h
  | .abs _ _ _, .id _, _, _, h => by simp at h
  | .abs _ _ _, .comb _ _, _, _, h => by simp at h
  | .abs x₁ ty₁ b₁, .abs x₂ ty₂ b₂, r₁, r₂, h => by
    simp only [preorder_abs, List.cons_append, List.append_assoc, List.cons.injEq,
      TTToken.abs.injEq] at h
    obtain ⟨hty, hr⟩ := preorder_append_inj h.2
    obtain ⟨hb, hr'⟩ := preorder_append_inj hr
    exact ⟨by rw [h.1, hty, hb], hr'⟩

/-- Preorder traversal uniquely determines the `tt` term (Section 3.4, `main.tex:579`:
keeping structural tokens `Comb`, `Id`, `Abs` enables unambiguous tree reconstruction). -/
public theorem preorder_injective : Function.Injective (preorder (α := α)) := by
  intro t₁ t₂ h
  have h' : t₁.preorder ++ [] = t₂.preorder ++ [] := by simpa using h
  exact (preorder_append_inj h').1

private lemma postorder_reverse_append_inj :
    ∀ {t₁ t₂ : TTTerm α} {r₁ r₂ : List (TTToken α)},
      t₁.postorder.reverse ++ r₁ = t₂.postorder.reverse ++ r₂ → t₁ = t₂ ∧ r₁ = r₂
  | .id a, .id b, r₁, r₂, h => by
    simp only [postorder_id, List.reverse_singleton, List.singleton_append, List.cons.injEq,
      TTToken.id.injEq] at h
    exact ⟨congrArg TTTerm.id h.1, h.2⟩
  | .id _, .comb _ _, _, _, h => by simp [List.reverse_append] at h
  | .id _, .abs _ _ _, _, _, h => by simp [List.reverse_append] at h
  | .comb _ _, .id _, _, _, h => by simp [List.reverse_append] at h
  | .comb f₁ a₁, .comb f₂ a₂, r₁, r₂, h => by
    simp only [postorder_comb, List.reverse_append, List.reverse_singleton,
      List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨ha, hr⟩ := postorder_reverse_append_inj h
    obtain ⟨hf, hr'⟩ := postorder_reverse_append_inj hr
    exact ⟨by rw [hf, ha], hr'⟩
  | .comb _ _, .abs _ _ _, _, _, h => by simp [List.reverse_append] at h
  | .abs _ _ _, .id _, _, _, h => by simp [List.reverse_append] at h
  | .abs _ _ _, .comb _ _, _, _, h => by simp [List.reverse_append] at h
  | .abs x₁ ty₁ b₁, .abs x₂ ty₂ b₂, r₁, r₂, h => by
    simp only [postorder_abs, List.reverse_append, List.reverse_singleton,
      List.cons_append, List.append_assoc, List.cons.injEq, TTToken.abs.injEq] at h
    obtain ⟨hb, hr⟩ := postorder_reverse_append_inj h.2
    obtain ⟨hty, hr'⟩ := postorder_reverse_append_inj hr
    exact ⟨by rw [h.1, hty, hb], hr'⟩

/-- Postorder traversal also uniquely determines the `tt` term. -/
public theorem postorder_injective : Function.Injective (postorder (α := α)) := by
  intro t₁ t₂ h
  have h' : t₁.postorder.reverse ++ [] = t₂.postorder.reverse ++ [] := by
    simpa using congrArg List.reverse h
  exact (postorder_reverse_append_inj h').1

/-- Unlike preorder and postorder, inorder traversal is not injective on `TTTerm`. -/
public theorem not_inorder_injective : ¬ Function.Injective (inorder (α := String)) := by
  intro hinj
  let t₁ : TTTerm String := .comb (.comb (.id "a") (.id "b")) (.id "c")
  let t₂ : TTTerm String := .comb (.id "a") (.comb (.id "b") (.id "c"))
  have h : t₁.inorder = t₂.inorder := by decide
  have heq : t₁ = t₂ := hinj h
  exact absurd heq (by decide)

/-- Leaf-dump serialization is not injective on `TTTerm`, losing the tree structure
captured by tree-dump traversals (Table 1, `main.tex:629, 683-685`). -/
public theorem not_leafDump_injective : ¬ Function.Injective (leafDump (α := String)) := by
  intro hinj
  let t₁ : TTTerm String := .comb (.comb (.id "a") (.id "b")) (.id "c")
  let t₂ : TTTerm String := .comb (.id "a") (.comb (.id "b") (.id "c"))
  have h : t₁.leafDump = t₂.leafDump := by decide
  have heq : t₁ = t₂ := hinj h
  exact absurd heq (by decide)

end TTTerm

/-! ### Canonical Pattern Abstraction and Induced Constant Pairs (Section 5, Figure 4) -/

/-- An atom in the canonical pattern of a `TTTerm` (Section 5, `main.tex:708-711`, Figure 4):
either a fixed logical constant/bound variable or a canonical slot index replacing a
non-logical constant. -/
public inductive PatternAtom (α : Type*) where
  /-- A fixed symbol (logical constant or normalized bound variable). -/
  | fixed (name : α)
  /-- Canonical slot index `v_{idx + 1}` abstracting a non-logical constant. -/
  | slot (idx : ℕ)
  deriving DecidableEq, Repr

private def lookupOrInsert {α : Type*} [DecidableEq α] (env : List α) (c : α) :
    ℕ × List α :=
  if c ∈ env then
    (env.idxOf c, env)
  else
    (env.length, env ++ [c])

private def abstractAux {α : Type*} [DecidableEq α] (isLogical : α → Prop)
    [DecidablePred isLogical] (bound : List α) (env : List α) :
    TTTerm α → TTTerm (PatternAtom α) × List α
  | .id c =>
    if c ∈ bound ∨ isLogical c then
      (.id (.fixed c), env)
    else
      let res := lookupOrInsert env c
      (.id (.slot res.1), res.2)
  | .comb f a =>
    let res₁ := abstractAux isLogical bound env f
    let res₂ := abstractAux isLogical bound res₁.2 a
    (.comb res₁.1 res₂.1, res₂.2)
  | .abs x ty body =>
    let res₁ := abstractAux isLogical bound env ty
    let res₂ := abstractAux isLogical (x :: bound) res₁.2 body
    (.abs (.fixed x) res₁.1 res₂.1, res₂.2)

/-- The canonical pattern of a `TTTerm`, obtained by abstracting all non-logical free
constants in left-to-right first-occurrence order (Section 5, `main.tex:708-711`). -/
public def patternOf {α : Type*} [DecidableEq α] (isLogical : α → Prop)
    [DecidablePred isLogical] (t : TTTerm α) : TTTerm (PatternAtom α) :=
  (abstractAux isLogical [] [] t).1

/-- The canonical list of distinct non-logical free constants of a `TTTerm` in
first-occurrence order, matching the slots of `patternOf`. -/
public def constantsOf {α : Type*} [DecidableEq α] (isLogical : α → Prop)
    [DecidablePred isLogical] (t : TTTerm α) : List α :=
  (abstractAux isLogical [] [] t).2

/-- Instantiate a pattern by substituting `consts[i]` for each `PatternAtom.slot i`.
Returns `none` if any slot index is out of bounds or sits in binder position. -/
public def instantiatePattern {α : Type*} (consts : List α) :
    TTTerm (PatternAtom α) → Option (TTTerm α)
  | .id (.fixed c) => some (.id c)
  | .id (.slot i) => (consts[i]?).map TTTerm.id
  | .comb pf pa => do
    let f ← instantiatePattern consts pf
    let a ← instantiatePattern consts pa
    pure (.comb f a)
  | .abs (.fixed x) pty pbody => do
    let ty ← instantiatePattern consts pty
    let body ← instantiatePattern consts pbody
    pure (.abs x ty body)
  | .abs (.slot _) _ _ => none

/-- Upper bound `max { i + 1 | slot i occurs in p }` (or `0` if `p` has no slots). -/
public def patternSlotBound {α : Type*} : TTTerm (PatternAtom α) → ℕ
  | .id (.fixed _) => 0
  | .id (.slot i) => i + 1
  | .comb pf pa => max (patternSlotBound pf) (patternSlotBound pa)
  | .abs _ pty pbody => max (patternSlotBound pty) (patternSlotBound pbody)

/-- Two `tt` terms form a *matching pair of terms* iff they share the same canonical pattern
(Section 5, `main.tex:710`). -/
public def MatchingTerms {α : Type*} [DecidableEq α] (isLogical : α → Prop)
    [DecidablePred isLogical] (t₁ t₂ : TTTerm α) : Prop :=
  patternOf isLogical t₁ = patternOf isLogical t₂

public instance instDecidableMatchingTerms {α : Type*} [DecidableEq α]
    (isLogical : α → Prop) [DecidablePred isLogical] (t₁ t₂ : TTTerm α) :
    Decidable (MatchingTerms isLogical t₁ t₂) :=
  inferInstanceAs (Decidable (patternOf isLogical t₁ = patternOf isLogical t₂))

/-- The matching pairs of constants induced by corresponding slots of a matching pair of
terms `(t₁, t₂)` (Section 5, `main.tex:711`), or `[]` if `t₁` and `t₂` do not match. -/
public def inducedConstantPairs {α : Type*} [DecidableEq α] (isLogical : α → Prop)
    [DecidablePred isLogical] (t₁ t₂ : TTTerm α) : List (α × α) :=
  if patternOf isLogical t₁ = patternOf isLogical t₂ then
    (constantsOf isLogical t₁).zip (constantsOf isLogical t₂)
  else
    []

private lemma lookupOrInsert_prefix {α : Type*} [DecidableEq α] (env : List α) (c : α) :
    env <+: (lookupOrInsert env c).2 := by
  unfold lookupOrInsert
  split_ifs
  · exact List.prefix_rfl
  · exact List.prefix_append env [c]

private lemma lookupOrInsert_getElem? {α : Type*} [DecidableEq α] {env ext : List α} {c : α}
    (hpre : (lookupOrInsert env c).2 <+: ext) :
    ext[(lookupOrInsert env c).1]? = some c := by
  unfold lookupOrInsert at hpre ⊢
  split_ifs at hpre ⊢ with hmem
  · obtain ⟨rest, rfl⟩ := hpre
    have hlt : env.idxOf c < env.length := List.idxOf_lt_length_iff.mpr hmem
    dsimp only
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  · obtain ⟨rest, rfl⟩ := hpre
    have hlt : env.length < (env ++ [c]).length := by simp
    dsimp only
    rw [List.getElem?_append_left hlt]
    simp

private lemma lookupOrInsert_nodup {α : Type*} [DecidableEq α] {env : List α} {c : α}
    (hnd : env.Nodup) : (lookupOrInsert env c).2.Nodup := by
  unfold lookupOrInsert
  split_ifs with hmem
  · exact hnd
  · refine List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb; subst hab
    exact hmem ha

private lemma lookupOrInsert_slotBound {α : Type*} [DecidableEq α] (env : List α) (c : α) :
    max env.length ((lookupOrInsert env c).1 + 1) = (lookupOrInsert env c).2.length := by
  unfold lookupOrInsert
  split_ifs with hmem
  · have hlt : env.idxOf c < env.length := List.idxOf_lt_length_iff.mpr hmem
    dsimp only
    omega
  · simp

private lemma abstractAux_prefix {α : Type*} [DecidableEq α] (isLogical : α → Prop)
    [DecidablePred isLogical] (t : TTTerm α) :
    ∀ (bound env : List α), env <+: (abstractAux isLogical bound env t).2 := by
  induction t with
  | id c =>
    intro bound env
    simp only [abstractAux]
    split_ifs
    · exact List.prefix_rfl
    · exact lookupOrInsert_prefix env c
  | comb f a ihf iha =>
    intro bound env
    simp only [abstractAux]
    exact (ihf bound env).trans (iha bound (abstractAux isLogical bound env f).2)
  | abs x ty b iht ihb =>
    intro bound env
    simp only [abstractAux]
    exact (iht bound env).trans (ihb (x :: bound) (abstractAux isLogical bound env ty).2)

private lemma abstractAux_nodup {α : Type*} [DecidableEq α] (isLogical : α → Prop)
    [DecidablePred isLogical] (t : TTTerm α) :
    ∀ {bound env : List α}, env.Nodup → (abstractAux isLogical bound env t).2.Nodup := by
  induction t with
  | id c =>
    intro bound env hnd
    simp only [abstractAux]
    split_ifs
    · exact hnd
    · exact lookupOrInsert_nodup hnd
  | comb f a ihf iha =>
    intro bound env hnd
    simp only [abstractAux]
    exact iha (ihf hnd)
  | abs x ty b iht ihb =>
    intro bound env hnd
    simp only [abstractAux]
    exact ihb (iht hnd)

private lemma abstractAux_slotBound {α : Type*} [DecidableEq α] (isLogical : α → Prop)
    [DecidablePred isLogical] (t : TTTerm α) :
    ∀ (bound env : List α),
      max env.length (patternSlotBound (abstractAux isLogical bound env t).1) =
        (abstractAux isLogical bound env t).2.length := by
  induction t with
  | id c =>
    intro bound env
    simp only [abstractAux]
    split_ifs
    · simp [patternSlotBound]
    · simp only [patternSlotBound]
      exact lookupOrInsert_slotBound env c
  | comb f a ihf iha =>
    intro bound env
    simp only [abstractAux, patternSlotBound]
    rw [← Nat.max_assoc, ihf bound env, iha bound (abstractAux isLogical bound env f).2]
  | abs x ty b iht ihb =>
    intro bound env
    simp only [abstractAux, patternSlotBound]
    rw [← Nat.max_assoc, iht bound env, ihb (x :: bound) (abstractAux isLogical bound env ty).2]

private lemma instantiatePattern_abstractAux {α : Type*} [DecidableEq α]
    (isLogical : α → Prop) [DecidablePred isLogical] (t : TTTerm α) :
    ∀ {bound env ext : List α},
      (abstractAux isLogical bound env t).2 <+: ext →
        instantiatePattern ext (abstractAux isLogical bound env t).1 = some t := by
  induction t with
  | id c =>
    intro bound env ext hpre
    simp only [abstractAux] at hpre ⊢
    split_ifs at hpre ⊢ with hfix
    · rfl
    · simp only [instantiatePattern]
      rw [lookupOrInsert_getElem? hpre]
      rfl
  | comb f a ihf iha =>
    intro bound env ext hpre
    simp only [abstractAux] at hpre ⊢
    have hpre₁ : (abstractAux isLogical bound env f).2 <+: ext :=
      (abstractAux_prefix isLogical a bound (abstractAux isLogical bound env f).2).trans hpre
    simp only [instantiatePattern, ihf hpre₁, iha hpre]
    rfl
  | abs x ty b iht ihb =>
    intro bound env ext hpre
    simp only [abstractAux] at hpre ⊢
    have hpre₁ : (abstractAux isLogical bound env ty).2 <+: ext :=
      (abstractAux_prefix isLogical b (x :: bound)
        (abstractAux isLogical bound env ty).2).trans hpre
    simp only [instantiatePattern, iht hpre₁, ihb hpre]
    rfl

/-- The extracted list of non-logical constants contains no duplicates. -/
public theorem constantsOf_nodup {α : Type*} [DecidableEq α] (isLogical : α → Prop)
    [DecidablePred isLogical] (t : TTTerm α) : (constantsOf isLogical t).Nodup :=
  abstractAux_nodup isLogical t List.nodup_nil

/-- The number of distinct non-logical constants of `t` equals the slot bound of its pattern. -/
public theorem constantsOf_length_eq_patternSlotBound {α : Type*} [DecidableEq α]
    (isLogical : α → Prop) [DecidablePred isLogical] (t : TTTerm α) :
    (constantsOf isLogical t).length = patternSlotBound (patternOf isLogical t) := by
  have h := abstractAux_slotBound isLogical t [] []
  simpa [constantsOf, patternOf] using h.symm

/-- Instantiating the canonical pattern `patternOf isLogical t` with `constantsOf isLogical t`
recovers the original `tt` term `t` identically. -/
public theorem instantiatePattern_patternOf {α : Type*} [DecidableEq α]
    (isLogical : α → Prop) [DecidablePred isLogical] (t : TTTerm α) :
    instantiatePattern (constantsOf isLogical t) (patternOf isLogical t) = some t :=
  instantiatePattern_abstractAux isLogical t List.prefix_rfl

/-- Matching terms form an equivalence relation on `TTTerm α`. -/
public theorem matchingTerms_equivalence {α : Type*} [DecidableEq α] (isLogical : α → Prop)
    [DecidablePred isLogical] : Equivalence (MatchingTerms isLogical) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two matching terms abstract the exact same number of distinct non-logical constants. -/
public theorem matchingTerms_constants_length_eq {α : Type*} [DecidableEq α]
    (isLogical : α → Prop) [DecidablePred isLogical] {t₁ t₂ : TTTerm α}
    (h : MatchingTerms isLogical t₁ t₂) :
    (constantsOf isLogical t₁).length = (constantsOf isLogical t₂).length := by
  rw [constantsOf_length_eq_patternSlotBound, constantsOf_length_eq_patternSlotBound, h]

/-- If `(c₁, c₂)` is induced by `(t₁, t₂)`, then `c₁` occurs in `constantsOf t₁` and
`c₂` occurs in `constantsOf t₂`. -/
public theorem mem_constantsOf_of_mem_inducedConstantPairs {α : Type*} [DecidableEq α]
    (isLogical : α → Prop) [DecidablePred isLogical] {t₁ t₂ : TTTerm α} {c : α × α}
    (hc : c ∈ inducedConstantPairs isLogical t₁ t₂) :
    c.1 ∈ constantsOf isLogical t₁ ∧ c.2 ∈ constantsOf isLogical t₂ := by
  unfold inducedConstantPairs at hc
  split_ifs at hc with h
  · exact ⟨List.of_mem_zip hc |>.1, List.of_mem_zip hc |>.2⟩
  · cases hc

/-- For a matching pair of terms, the list of induced constant pairs has length equal to the
number of distinct non-logical constants in either term. -/
public theorem inducedConstantPairs_length_of_matching {α : Type*} [DecidableEq α]
    (isLogical : α → Prop) [DecidablePred isLogical] {t₁ t₂ : TTTerm α}
    (h : MatchingTerms isLogical t₁ t₂) :
    (inducedConstantPairs isLogical t₁ t₂).length = (constantsOf isLogical t₁).length := by
  have hlen := matchingTerms_constants_length_eq isLogical h
  have hpat : patternOf isLogical t₁ = patternOf isLogical t₂ := h
  simp [inducedConstantPairs, hpat, hlen]

private lemma nodup_zip_left {α β : Type*} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.Nodup → (l₁.zip l₂).Nodup
  | [], _, _ => List.nodup_nil
  | _ :: _, [], _ => List.nodup_nil
  | a :: l₁, b :: l₂, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.zip_cons_cons, List.nodup_cons]
    exact ⟨fun hmem ↦ hnd.1 (List.of_mem_zip hmem).1, nodup_zip_left hnd.2⟩

/-- Every induced constant pair list is duplicate-free. -/
public theorem inducedConstantPairs_nodup {α : Type*} [DecidableEq α]
    (isLogical : α → Prop) [DecidablePred isLogical] (t₁ t₂ : TTTerm α) :
    (inducedConstantPairs isLogical t₁ t₂).Nodup := by
  unfold inducedConstantPairs
  split_ifs
  · exact nodup_zip_left (constantsOf_nodup isLogical t₁)
  · exact List.nodup_nil

/-! ### Concrete Paper Examples (Figures 2, 3, and 4) -/

/-- Item 01 of Figure 2 (`fig:ttterm`, `main.tex:232-251`): typing judgement
`PRE : num > num`. -/
public def preDef01 : TTTerm String :=
  .comb (.id ":") (.comb (.id "PRE") (.comb (.id ">") (.comb (.id "num") (.id "num"))))

/-- Item 02 of Figure 2 (`fig:ttterm`, `main.tex:252-275`): `PRE (NUMERAL 0) = NUMERAL 0`. -/
public def preDef02 : TTTerm String :=
  .comb (.id "=")
    (.comb (.comb (.id "PRE") (.comb (.id "NUMERAL") (.id "0")))
      (.comb (.id "NUMERAL") (.id "0")))

/-- Item 03 of Figure 2 (`fig:ttterm`, `main.tex:276-303`):
`∀ n : num. PRE (SUC n) = n`. -/
public def preDef03 : TTTerm String :=
  .comb (.id "!")
    (.abs "n" (.id "num")
      (.comb (.id "=") (.comb (.comb (.id "PRE") (.comb (.id "SUC") (.id "n"))) (.id "n"))))

/-- The theorem `∀ x : num. x = x` used in Figure 3 (`fig:traverse`, `main.tex:371-450`). -/
public def reflTerm : TTTerm String :=
  .comb (.id "!") (.abs "x" (.id "num") (.comb (.id "=") (.comb (.id "x") (.id "x"))))

/-- Exact verification of the 9-token preorder sequence in Figure 3 (`main.tex:443`). -/
public theorem reflTerm_preorder :
    reflTerm.preorder =
      [.comb, .id "!", .abs "x", .id "num", .comb, .id "=", .comb, .id "x", .id "x"] := by
  decide

/-- Exact verification of the 9-token inorder sequence in Figure 3 (`main.tex:444`). -/
public theorem reflTerm_inorder :
    reflTerm.inorder =
      [.id "!", .comb, .id "num", .abs "x", .id "=", .comb, .id "x", .comb, .id "x"] := by
  decide

/-- Exact verification of the 9-token postorder sequence in Figure 3 (`main.tex:445`). -/
public theorem reflTerm_postorder :
    reflTerm.postorder =
      [.id "!", .id "num", .id "=", .id "x", .id "x", .comb, .comb, .abs "x", .comb] := by
  decide

/-- Logical constants (`!` and `=`) used in Figure 4 (`fig:patt`, `main.tex:805`). -/
public def isFig4Logical (s : String) : Prop := s = "!" ∨ s = "="

public instance instDecidableIsFig4Logical (s : String) : Decidable (isFig4Logical s) :=
  inferInstanceAs (Decidable (s = "!" ∨ s = "="))

/-- Term `T₁ : ∀ x : num. x + 0 = x` in Figure 4 (`fig:patt`, `main.tex:721-744, 801`). -/
public def fig4Term1 : TTTerm String :=
  .comb (.id "!")
    (.abs "x" (.id "num")
      (.comb (.id "=")
        (.comb (.comb (.id "+") (.comb (.id "x") (.id "0"))) (.id "x"))))

/-- Term `T₂ : ∀ x : real. x × 1 = x` in Figure 4 (`fig:patt`, `main.tex:770-793, 802`). -/
public def fig4Term2 : TTTerm String :=
  .comb (.id "!")
    (.abs "x" (.id "real")
      (.comb (.id "=")
        (.comb (.comb (.id "*") (.comb (.id "x") (.id "1"))) (.id "x"))))

/-- `fig4Term1` and `fig4Term2` share the exact same canonical pattern (Figure 4). -/
public theorem fig4_matchingTerms : MatchingTerms isFig4Logical fig4Term1 fig4Term2 := by
  decide

/-- `fig4Term1` has canonical non-logical constants `["num", "+", "0"]`. -/
public theorem fig4_constantsOf_term1 :
    constantsOf isFig4Logical fig4Term1 = ["num", "+", "0"] := by
  decide

/-- `fig4Term2` has canonical non-logical constants `["real", "*", "1"]`. -/
public theorem fig4_constantsOf_term2 :
    constantsOf isFig4Logical fig4Term2 = ["real", "*", "1"] := by
  decide

/-- Figure 4 induces the exact three matching pairs of constants:
`(num, real)`, `(+, *)`, and `(0, 1)` (`main.tex:794-805`). -/
public theorem fig4_inducedConstantPairs :
    inducedConstantPairs isFig4Logical fig4Term1 fig4Term2 =
      [("num", "real"), ("+", "*"), ("0", "1")] := by
  decide

end Papers.arxiv_2107_10188

end
