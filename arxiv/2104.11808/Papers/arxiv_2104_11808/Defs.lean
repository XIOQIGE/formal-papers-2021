module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Polymorphism
public import CslibFrontier.Logics.BooleanClone.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Minimal Taylor Algebras

Core universal-algebraic, relational, and clone-theoretic definitions for the formalization of
*Unifying the Three Algebraic Approaches to the CSP via Minimal Taylor Algebras*.

## Main definitions

* `Papers.arxiv_2104_11808.AlgSignature` and `Papers.arxiv_2104_11808.FinAlg`: purely
  functional positive-arity algebraic signatures and algebras.
* `Papers.arxiv_2104_11808.Clone`: positive-arity function clones on an arbitrary carrier,
  bridged to `Cslib.Logic.BooleanClone` on `Bool`.
* `Papers.arxiv_2104_11808.FinAlg.IsSubuniverse`, `IsSubpower`, `Congruence`, `quotient`,
  `restrict`, `prod`, `pow`, `Sg`: standard universal algebra constructions, reusing
  `Cslib.Logic.IsPolymorphism` for subpowers.
* `Papers.arxiv_2104_11808.PPDef`: primitive positive definability with parameters.
* `Papers.arxiv_2104_11808.FinAlg.IsTaylor`, `IsAbelian`, `IsAffineModule`, `Absorbs`,
  `IsCenter`, `IsTaylorCenter`, `IsProjective`, `IsStronglyProjective`, `IsEdge`,
  `IsMinimalEdge`, `IsMinimalTaylor`, `IsStableUnderEdge`, `HasFewSubpowers`: central paper
  notions from Sections 2–6 and Appendices A–D.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

public section

namespace Papers.arxiv_2104_11808

open Cslib.Logic

universe u u' v w

/-! ### Signatures and Algebras -/

/-- A purely functional algebraic signature with positive arities. -/
structure AlgSignature where
  /-- Index type of operation symbols. -/
  Sym : Type u
  /-- Arity of each operation symbol. -/
  arity : Sym → ℕ
  /-- Every operation symbol has positive arity. -/
  arity_pos : ∀ s, 0 < arity s

/-- Signature consisting of a single operation symbol of positive arity `n`. -/
@[expose] def AlgSignature.single (n : ℕ) (hn : 0 < n) : AlgSignature.{0} where
  Sym := Unit
  arity _ := n
  arity_pos _ := hn

/-- An algebra over signature `σ` on carrier `A`. -/
@[ext]
structure FinAlg (σ : AlgSignature.{u}) (A : Type v) where
  /-- Interpretation of each operation symbol. -/
  interp : ∀ s : σ.Sym, (Fin (σ.arity s) → A) → A

namespace FinAlg

/-- Build an algebra from a single positive-arity operation `f`. -/
@[expose] def ofOp {A : Type v} {n : ℕ} (hn : 0 < n) (f : (Fin n → A) → A) :
    FinAlg (AlgSignature.single n hn) A where
  interp _ := f

/-- An algebra is idempotent if every basic operation satisfies `f(a, ..., a) = a`. -/
@[expose] def IsIdempotent {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∀ s : σ.Sym, ∀ a : A, 𝒜.interp s (fun _ => a) = a

/-- An algebra is a projection algebra if every basic operation is a coordinate projection. -/
@[expose] def IsProjectionAlg {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∀ s : σ.Sym, ∃ i : Fin (σ.arity s), ∀ x : Fin (σ.arity s) → A, 𝒜.interp s x = x i

end FinAlg

/-! ### Clones and Term Operations -/

/-- A clone of positive-arity operations on a carrier `A`. -/
@[ext]
structure Clone (A : Type v) where
  /-- Operations of each arity. -/
  ops : (n : ℕ) → Set ((Fin n → A) → A)
  /-- Nullary operations are excluded. -/
  nullary : ops 0 = ∅
  /-- Every coordinate projection belongs to the clone. -/
  proj {n : ℕ} (i : Fin n) : (fun a => a i) ∈ ops n
  /-- Closure under superposition of positive-arity operations. -/
  comp {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {f : (Fin m → A) → A} {g : Fin m → (Fin n → A) → A}
    (hf : f ∈ ops m) (hg : ∀ i, g i ∈ ops n) :
    (fun a => f (fun i => g i a)) ∈ ops n

namespace Clone

instance {A : Type v} : PartialOrder (Clone A) where
  le C D := ∀ n, C.ops n ⊆ D.ops n
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ n _ hx := h₂ n (h₁ n hx)
  le_antisymm _ _ h₁ h₂ := Clone.ext (funext fun n => Set.Subset.antisymm (h₁ n) (h₂ n))

/-- Every operation in a clone has positive arity. -/
theorem arity_pos {A : Type v} (C : Clone A) {n : ℕ} {f : (Fin n → A) → A}
    (hf : f ∈ C.ops n) : 0 < n := by
  cases n with
  | zero => simp only [C.nullary, Set.mem_empty_iff_false] at hf
  | succ n => exact Nat.succ_pos n

/-- Variable identification, permutation, and dummy variable addition preserve clone membership. -/
theorem minor {A : Type v} (C : Clone A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {f : (Fin m → A) → A} (hf : f ∈ C.ops m) (p : Fin m → Fin n) :
    (fun a => f (a ∘ p)) ∈ C.ops n :=
  C.comp hm hn hf (fun i => C.proj (p i))

/-- Identifying all variables of an operation yields a unary operation in the clone. -/
theorem diagonal {A : Type v} (C : Clone A) {n : ℕ} (hn : 0 < n)
    {f : (Fin n → A) → A} (hf : f ∈ C.ops n) :
    (fun a : Fin 1 → A => f (fun _ => a 0)) ∈ C.ops 1 :=
  C.minor hn (by decide) hf (fun _ => 0)

/-- Transport a clone along an equivalence `e : A ≃ B`. -/
@[expose] def mapEquiv {A : Type v} {B : Type w} (e : A ≃ B) (C : Clone A) : Clone B where
  ops n := {f | (fun a => e.symm (f (fun i => e (a i)))) ∈ C.ops n}
  nullary := by
    ext f
    simp [C.nullary]
  proj i := by
    change (fun a => e.symm (e (a i))) ∈ C.ops _
    simpa using C.proj i
  comp {m n} hm hn {f} {g} hf hg := by
    change (fun a => e.symm (f (fun i => g i (fun j => e (a j))))) ∈ C.ops n
    have h := C.comp hm hn hf hg
    convert h using 1
    funext a
    simp

/-- Convert `Clone Bool` to `Cslib.Logic.BooleanClone`. -/
@[expose] def toBooleanClone (C : Clone Bool) : BooleanClone where
  operations := C.ops
  nullary := C.nullary
  projection := C.proj
  comp := C.comp

/-- Convert `Cslib.Logic.BooleanClone` to `Clone Bool`. -/
@[expose] def ofBooleanClone (C : BooleanClone) : Clone Bool where
  ops := C.operations
  nullary := C.nullary
  proj := C.projection
  comp := C.comp

/-- Equivalence between `Clone Bool` and `Cslib.Logic.BooleanClone`. -/
@[expose] def equivBooleanClone : Clone Bool ≃ BooleanClone where
  toFun := toBooleanClone
  invFun := ofBooleanClone
  left_inv _ := rfl
  right_inv _ := rfl

/-- Signature whose operation symbols are all operations belonging to `C`. -/
@[expose] def toSignature {A : Type v} (C : Clone A) : AlgSignature.{v} where
  Sym := Σ n : ℕ, {f : (Fin n → A) → A // f ∈ C.ops n}
  arity s := s.1
  arity_pos s := C.arity_pos s.2.2

/-- The algebra on `A` whose basic operations are all operations of `C`. -/
@[expose] def toFinAlg {A : Type v} (C : Clone A) : FinAlg C.toSignature A where
  interp s := s.2.1

/-- A clone is idempotent if every operation in it is idempotent. -/
@[expose] def IsIdempotentClone {A : Type v} (C : Clone A) : Prop :=
  ∀ n (f : (Fin n → A) → A), f ∈ C.ops n → ∀ a : A, f (fun _ => a) = a

/-- The clone of all positive-arity projections on `A`. -/
@[expose] def projClone (A : Type v) : Clone A where
  ops n := {f | ∃ i : Fin n, ∀ a, f a = a i}
  nullary := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro i
    exact Fin.elim0 i
  proj i := ⟨i, fun _ => rfl⟩
  comp _ _ := by
    rintro f g ⟨i, hf⟩ hg
    obtain ⟨j, hj⟩ := hg i
    exact ⟨j, fun a => by dsimp only; rw [hf, hj]⟩

/-- The clone of all positive-arity operations on `A`. -/
@[expose] def topClone (A : Type v) : Clone A where
  ops n := if n = 0 then ∅ else Set.univ
  nullary := by simp
  proj {n} i := by
    have hn : n ≠ 0 := (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2).ne'
    simp [hn]
  comp {m n} _ hn _ _ := by simp [hn.ne']

/-- The clone generated by a family of positive-arity operations. -/
@[expose] def generate {A : Type v} (F : (n : ℕ) → Set ((Fin n → A) → A))
    (hF0 : F 0 = ∅) : Clone A where
  ops n := {f | ∀ C : Clone A, (∀ k, F k ⊆ C.ops k) → f ∈ C.ops n}
  nullary := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hf
    have h0 := hf (topClone A) fun k g hg => by
      cases k with
      | zero => simp [hF0] at hg
      | succ k => simp [topClone]
    simp [topClone] at h0
  proj i := Set.mem_ofPred.mpr fun C _ => C.proj i
  comp := by
    intro _ _ hm hn _ _ hf hg
    exact Set.mem_ofPred.mpr fun C hC =>
      C.comp hm hn (Set.mem_ofPred.mp hf C hC) (fun i => Set.mem_ofPred.mp (hg i) C hC)

/-- Every generator belongs to the generated clone. -/
theorem subset_generate {A : Type v} (F : (n : ℕ) → Set ((Fin n → A) → A))
    (hF0 : F 0 = ∅) (n : ℕ) : F n ⊆ (generate F hF0).ops n := by
  intro f hf
  simp only [generate, Set.mem_ofPred_eq]
  intro C hC
  exact hC n hf

/-- Least-clone property of `Clone.generate`. -/
theorem generate_le_iff {A : Type v} {F : (n : ℕ) → Set ((Fin n → A) → A)}
    {hF0 : F 0 = ∅} {C : Clone A} :
    generate F hF0 ≤ C ↔ ∀ n, F n ⊆ C.ops n := by
  constructor
  · intro h n f hf
    exact h n (subset_generate F hF0 n hf)
  · intro h n f hf
    simp only [generate, Set.mem_ofPred_eq] at hf
    exact hf C h

end Clone

/-- Coordinate `i` is essential for `f` if varying coordinate `i` alone can change `f`. -/
@[expose] def IsEssentialCoord {A : Type v} {n : ℕ} (f : (Fin n → A) → A) (i : Fin n) : Prop :=
  ∃ a b : Fin n → A, (∀ j, j ≠ i → a j = b j) ∧ f a ≠ f b

namespace FinAlg

/-- Inductive characterization of `n`-ary term operations of an algebra `𝒜`. -/
inductive TermOp {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) :
    (n : ℕ) → ((Fin n → A) → A) → Prop
  | proj {n : ℕ} (i : Fin n) : TermOp 𝒜 n (fun a => a i)
  | comp (s : σ.Sym) {n : ℕ} (hn : 0 < n) {g : Fin (σ.arity s) → (Fin n → A) → A}
      (hg : ∀ i, TermOp 𝒜 n (g i)) :
      TermOp 𝒜 n (fun a => 𝒜.interp s (fun i => g i a))

/-- Term operations always have positive arity. -/
theorem TermOp.arity_pos {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {n : ℕ} {f : (Fin n → A) → A} (hf : 𝒜.TermOp n f) : 0 < n := by
  cases hf with
  | proj i => exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  | comp _ hn _ => exact hn

/-- Term operations are closed under superposition. -/
theorem TermOp.comp_termOp {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {m n : ℕ} (hn : 0 < n) {f : (Fin m → A) → A} {g : Fin m → (Fin n → A) → A}
    (hf : 𝒜.TermOp m f) (hg : ∀ i, 𝒜.TermOp n (g i)) :
    𝒜.TermOp n (fun a => f (fun i => g i a)) := by
  induction hf with
  | proj i => exact hg i
  | comp s _ _ ih => exact TermOp.comp s hn (fun i => ih i hg)

/-- The clone `Clo(𝒜)` of all term operations of `𝒜`. -/
@[expose] def clone {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Clone A where
  ops n := {f | 𝒜.TermOp n f}
  nullary := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hf
    exact Nat.lt_irrefl 0 hf.arity_pos
  proj i := Set.mem_ofPred.mpr (TermOp.proj i)
  comp := by
    intro _ _ _ hn _ _ hf hg
    exact Set.mem_ofPred.mpr
      (TermOp.comp_termOp hn (Set.mem_ofPred.mp hf) (fun i => Set.mem_ofPred.mp (hg i)))

/-- Membership in `𝒜.clone` is equivalent to `𝒜.TermOp`. -/
@[simp] theorem mem_clone_iff {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ 𝒜.clone.ops n ↔ 𝒜.TermOp n f := by
  simp only [clone, Set.mem_ofPred_eq]

/-- Every basic operation of `𝒜` belongs to `𝒜.clone`. -/
theorem interp_mem_clone {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (s : σ.Sym) :
    𝒜.interp s ∈ 𝒜.clone.ops (σ.arity s) :=
  mem_clone_iff.mpr (TermOp.comp s (σ.arity_pos s) (fun i => TermOp.proj i))

/-- Universal property of `𝒜.clone`. -/
theorem clone_le_iff {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A} {C : Clone A} :
    𝒜.clone ≤ C ↔ ∀ s : σ.Sym, 𝒜.interp s ∈ C.ops (σ.arity s) := by
  constructor
  · intro h s
    exact h (σ.arity s) (𝒜.interp_mem_clone s)
  · intro h n f hf
    have hft : 𝒜.TermOp n f := mem_clone_iff.mp hf
    induction hft with
    | proj i => exact C.proj i
    | comp s hn hg ih =>
      exact C.comp (σ.arity_pos s) hn (h s) (fun i => ih i (mem_clone_iff.mpr (hg i)))

/-- Every term operation of an idempotent algebra is idempotent. -/
theorem TermOp.idempotent {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) {n : ℕ} {f : (Fin n → A) → A} (hf : 𝒜.TermOp n f) (a : A) :
    f (fun _ => a) = a := by
  induction hf with
  | proj _ => rfl
  | comp s _ _ ih =>
    dsimp only
    simp_rw [ih]
    exact hid s a

/-- The clone of `C.toFinAlg` is `C` itself. -/
theorem toFinAlg_clone {A : Type v} (C : Clone A) : C.toFinAlg.clone = C := by
  apply le_antisymm
  · rw [clone_le_iff]
    intro s
    exact s.2.2
  · intro n f hf
    exact C.toFinAlg.interp_mem_clone ⟨n, ⟨f, hf⟩⟩

/-- Every basic operation is a projection iff the clone equals `projClone A`. -/
theorem isProjectionAlg_iff_clone_eq {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) :
    𝒜.IsProjectionAlg ↔ 𝒜.clone = Clone.projClone A := by
  constructor
  · intro h
    apply le_antisymm
    · rw [clone_le_iff]
      intro s
      exact Set.mem_ofPred.mpr (h s)
    · intro n f hf
      obtain ⟨i, hi⟩ := Set.mem_ofPred.mp hf
      have heq : f = fun a => a i := funext hi
      rw [heq]
      exact mem_clone_iff.mpr (TermOp.proj i)
  · intro h s
    have hm := 𝒜.interp_mem_clone s
    rw [h] at hm
    exact Set.mem_ofPred.mp hm

/-- `ℬ` is a reduct of `𝒜` if `Clo(ℬ) ⊆ Clo(𝒜)`. -/
@[expose] def IsReductOf {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    (ℬ : FinAlg σ' A) (𝒜 : FinAlg σ A) : Prop :=
  ℬ.clone ≤ 𝒜.clone

/-- `ℬ` is a proper reduct of `𝒜` if `Clo(ℬ) ⊂ Clo(𝒜)`. -/
@[expose] def IsProperReductOf {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    (ℬ : FinAlg σ' A) (𝒜 : FinAlg σ A) : Prop :=
  ℬ.clone < 𝒜.clone

/-- Two algebras on the same carrier are term-equivalent if they have the same clone. -/
@[expose] def TermEquiv {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    (𝒜 : FinAlg σ A) (ℬ : FinAlg σ' A) : Prop :=
  𝒜.clone = ℬ.clone

/-! ### Subuniverses, Products, Powers, Subpowers, Congruences, Quotients, Homomorphisms -/

/-- A subset `B ⊆ A` is a subuniverse of `𝒜` if it is closed under all basic operations. -/
@[expose] def IsSubuniverse {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) : Prop :=
  ∀ s : σ.Sym, ∀ x : Fin (σ.arity s) → A, (∀ i, x i ∈ B) → 𝒜.interp s x ∈ B

/-- Every term operation preserves every subuniverse. -/
theorem IsSubuniverse.termOp {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) {n : ℕ} {f : (Fin n → A) → A}
    (hf : 𝒜.TermOp n f) {x : Fin n → A} (hx : ∀ i, x i ∈ B) : f x ∈ B := by
  induction hf with
  | proj i => exact hx i
  | comp s _ _ ih => exact hB s _ (fun i => ih i hx)

/-- Arbitrary intersections of subuniverses are subuniverses. -/
theorem IsSubuniverse.iInter {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {ι : Sort*} {B : ι → Set A} (hB : ∀ i, 𝒜.IsSubuniverse (B i)) :
    𝒜.IsSubuniverse (⋂ i, B i) :=
  fun s x hx => Set.mem_iInter.mpr fun i => hB i s x fun j => Set.mem_iInter.mp (hx j) i

/-- Binary intersections of subuniverses are subuniverses. -/
theorem IsSubuniverse.inter {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B C : Set A} (hB : 𝒜.IsSubuniverse B) (hC : 𝒜.IsSubuniverse C) :
    𝒜.IsSubuniverse (B ∩ C) :=
  fun s x hx => ⟨hB s x (fun i => (hx i).1), hC s x (fun i => (hx i).2)⟩

/-- `Set.univ` is a subuniverse. -/
theorem isSubuniverse_univ {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) :
    𝒜.IsSubuniverse Set.univ :=
  fun _ _ _ => Set.mem_univ _

/-- `∅` is a subuniverse (every operation has positive arity). -/
theorem isSubuniverse_empty {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) :
    𝒜.IsSubuniverse ∅ :=
  fun s _ hx => (hx ⟨0, σ.arity_pos s⟩).elim

/-- In an idempotent algebra, every singleton is a subuniverse. -/
theorem isSubuniverse_singleton {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (a : A) : 𝒜.IsSubuniverse ({a} : Set A) := by
  intro s x hx
  have hxeq : x = fun _ => a := funext fun i => Set.mem_singleton_iff.mp (hx i)
  rw [hxeq, hid s a]
  exact Set.mem_singleton a

/-- Subuniverses depend only on the clone (antitone in the clone). -/
theorem IsSubuniverse.of_clone_le {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ' A} (hle : ℬ.clone ≤ 𝒜.clone) {B : Set A}
    (hB : 𝒜.IsSubuniverse B) : ℬ.IsSubuniverse B :=
  fun s _ hx => hB.termOp (mem_clone_iff.mp (hle _ (ℬ.interp_mem_clone s))) hx

/-- Restriction of `𝒜` to a subuniverse `B`. -/
@[expose] def restrict {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) (hB : 𝒜.IsSubuniverse B) : FinAlg σ B where
  interp s x := ⟨𝒜.interp s (fun i => (x i).1), hB s _ (fun i => (x i).2)⟩

/-- Restriction preserves idempotence. -/
theorem restrict_idempotent {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (B : Set A) (hB : 𝒜.IsSubuniverse B) :
    (𝒜.restrict B hB).IsIdempotent :=
  fun s a => Subtype.ext (hid s a.1)

/-- Direct product `𝒜 × ℬ` of two algebras of the same signature. -/
@[expose] def prod {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    (𝒜 : FinAlg σ A) (ℬ : FinAlg σ B) : FinAlg σ (A × B) where
  interp s x := (𝒜.interp s (fun i => (x i).1), ℬ.interp s (fun i => (x i).2))

/-- Direct product preserves idempotence. -/
theorem prod_idempotent {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (hA : 𝒜.IsIdempotent) (hB : ℬ.IsIdempotent) :
    (𝒜.prod ℬ).IsIdempotent :=
  fun s p => Prod.ext (hA s p.1) (hB s p.2)

/-- Direct power `𝒜^I` of an algebra `𝒜`. -/
@[expose] def pow {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (I : Type w) : FinAlg σ (I → A) where
  interp s x i := 𝒜.interp s (fun j => x j i)

/-- Direct power preserves idempotence. -/
theorem pow_idempotent {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (I : Type w) : (𝒜.pow I).IsIdempotent :=
  fun s x => funext fun i => hid s (x i)

/-- A relation `R ⊆ A^I` is a subpower (invariant relation) of `𝒜` iff every basic operation is a
polymorphism of `R` in the sense of `Cslib.Logic.IsPolymorphism`. -/
@[expose] def IsSubpower {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) {I : Type w} (R : Set (I → A)) : Prop :=
  ∀ s : σ.Sym, IsPolymorphism (𝒜.interp s) R

/-- `IsSubpower 𝒜 R` coincides with being a subuniverse of the direct power `𝒜.pow I`. -/
theorem isSubpower_iff_pow_isSubuniverse {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) {I : Type w} (R : Set (I → A)) :
    𝒜.IsSubpower R ↔ (𝒜.pow I).IsSubuniverse R :=
  Iff.rfl

/-- Every term operation of `𝒜` is a polymorphism of every subpower of `𝒜`. -/
theorem IsSubpower.isPolymorphism_termOp {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {I : Type w} {R : Set (I → A)} (hR : 𝒜.IsSubpower R) {n : ℕ} {f : (Fin n → A) → A}
    (hf : 𝒜.TermOp n f) : IsPolymorphism f R := by
  induction hf with
  | proj i => exact isPolymorphism_projection i R
  | comp s _ _ ih => exact (hR s).comp ih

/-- Subpowers depend only on the clone (antitone in the clone). -/
theorem IsSubpower.of_clone_le {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ' A} (hle : ℬ.clone ≤ 𝒜.clone)
    {I : Type w} {R : Set (I → A)} (hR : 𝒜.IsSubpower R) : ℬ.IsSubpower R :=
  fun s => hR.isPolymorphism_termOp (mem_clone_iff.mp (hle _ (ℬ.interp_mem_clone s)))

/-- A congruence on an algebra `𝒜`. -/
@[ext]
structure Congruence {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) where
  /-- The underlying equivalence relation. -/
  rel : A → A → Prop
  /-- Reflexivity, symmetry, and transitivity. -/
  iseqv : Equivalence rel
  /-- Compatibility with all basic operations. -/
  compat : ∀ s : σ.Sym, ∀ x y : Fin (σ.arity s) → A,
    (∀ i, rel (x i) (y i)) → rel (𝒜.interp s x) (𝒜.interp s y)

namespace Congruence

/-- View a congruence as a `Setoid`. -/
@[expose] def toSetoid {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) : Setoid A :=
  ⟨θ.rel, θ.iseqv⟩

instance {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A} :
    PartialOrder 𝒜.Congruence where
  le θ₁ θ₂ := ∀ a b, θ₁.rel a b → θ₂.rel a b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ a b h := h₂ a b (h₁ a b h)
  le_antisymm _ _ h₁ h₂ := Congruence.ext (funext₂ fun a b => propext ⟨h₁ a b, h₂ a b⟩)

/-- Equality congruence `⊥`. -/
@[expose] def bot {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : 𝒜.Congruence where
  rel := Eq
  iseqv := eq_equivalence
  compat s _ _ h := congrArg (𝒜.interp s) (funext h)

/-- Universal congruence `⊤`. -/
@[expose] def top {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : 𝒜.Congruence where
  rel _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  compat _ _ _ _ := trivial

/-- A congruence is proper if it is not the universal congruence `⊤`. -/
@[expose] def IsProper {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) : Prop :=
  θ ≠ top 𝒜

/-- A congruence is maximal if it is proper and no proper congruence strictly contains it. -/
@[expose] def IsMaximal {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) : Prop :=
  θ.IsProper ∧ ∀ η : 𝒜.Congruence, θ < η → η = top 𝒜

/-- The equivalence class (block) of `a` modulo `θ`. -/
@[expose] def block {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) (a : A) : Set A :=
  {b | θ.rel a b}

/-- Congruences are compatible with all term operations. -/
theorem compat_termOp {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) {n : ℕ} {f : (Fin n → A) → A} (hf : 𝒜.TermOp n f)
    {x y : Fin n → A} (hxy : ∀ i, θ.rel (x i) (y i)) : θ.rel (f x) (f y) := by
  induction hf with
  | proj i => exact hxy i
  | comp s _ _ ih => exact θ.compat s _ _ (fun i => ih i hxy)

/-- In an idempotent algebra, every congruence block is a subuniverse. -/
theorem block_isSubuniverse {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (θ : 𝒜.Congruence) (a : A) :
    𝒜.IsSubuniverse (θ.block a) := by
  intro s x hx
  have h := θ.compat s (fun _ => a) x hx
  rw [hid s a] at h
  exact h

/-- A congruence is a subuniverse of `𝒜 × 𝒜`. -/
theorem pair_isSubuniverse {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) : (𝒜.prod 𝒜).IsSubuniverse {p : A × A | θ.rel p.1 p.2} :=
  fun s x hx => θ.compat s (fun i => (x i).1) (fun i => (x i).2) hx

end Congruence

/-- Quotient algebra `𝒜 / θ`. -/
@[expose] noncomputable def quotient {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (θ : 𝒜.Congruence) : FinAlg σ (Quotient θ.toSetoid) where
  interp s x :=
    Quotient.mk θ.toSetoid (𝒜.interp s (fun i => Quotient.out (x i)))

/-- Projection `Quotient.mk` commutes with basic operations. -/
theorem quotient_interp_mk {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (θ : 𝒜.Congruence) (s : σ.Sym) (x : Fin (σ.arity s) → A) :
    (𝒜.quotient θ).interp s (fun i => Quotient.mk θ.toSetoid (x i)) =
      Quotient.mk θ.toSetoid (𝒜.interp s x) :=
  Quotient.sound (θ.compat s _ x fun i =>
    Quotient.exact (Quotient.out_eq (Quotient.mk θ.toSetoid (x i))))

/-- Quotient preserves idempotence. -/
theorem quotient_idempotent {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (θ : 𝒜.Congruence) : (𝒜.quotient θ).IsIdempotent := by
  intro s q
  induction q using Quotient.ind with
  | _ a =>
    rw [quotient_interp_mk, hid s a]

/-- An algebra is simple if it has at least two elements and only `⊥` and `⊤` as congruences. -/
@[expose] def IsSimple {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  Nontrivial A ∧ ∀ θ : 𝒜.Congruence, θ = Congruence.bot 𝒜 ∨ θ = Congruence.top 𝒜

/-- A homomorphism between algebras of the same signature. -/
@[ext]
structure Hom {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    (𝒜 : FinAlg σ A) (ℬ : FinAlg σ B) where
  /-- Underlying function. -/
  toFun : A → B
  /-- Preservation of all basic operations. -/
  map_interp : ∀ s : σ.Sym, ∀ x : Fin (σ.arity s) → A,
    toFun (𝒜.interp s x) = ℬ.interp s (fun i => toFun (x i))

/-- Homomorphisms preserve all term operations. -/
theorem Hom.map_termOp {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (φ : 𝒜.Hom ℬ) :
    ∀ {n : ℕ} {f : (Fin n → A) → A}, 𝒜.TermOp n f →
      ∃ g : (Fin n → B) → B, ℬ.TermOp n g ∧ ∀ x, φ.toFun (f x) = g (fun i => φ.toFun (x i)) := by
  intro n f hf
  induction hf with
  | proj i => exact ⟨fun b => b i, TermOp.proj i, fun _ => rfl⟩
  | comp s hn _ ih =>
    choose g hg hcomm using ih
    refine ⟨fun b => ℬ.interp s (fun i => g i b), TermOp.comp s hn hg, fun x => ?_⟩
    rw [φ.map_interp]
    congr 1
    funext i
    exact hcomm i x

/-- Quotient map as a homomorphism `𝒜 → 𝒜 / θ`. -/
@[expose] noncomputable def quotientHom {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (θ : 𝒜.Congruence) : 𝒜.Hom (𝒜.quotient θ) where
  toFun := Quotient.mk θ.toSetoid
  map_interp s x := (quotient_interp_mk 𝒜 θ s x).symm

/-- Kernel congruence of a homomorphism. -/
@[expose] def Hom.ker {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (φ : 𝒜.Hom ℬ) : 𝒜.Congruence where
  rel a b := φ.toFun a = φ.toFun b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  compat s x y h := by rw [φ.map_interp, φ.map_interp]; congr 1; funext i; exact h i

/-- An isomorphism between algebras of the same signature. -/
@[ext]
structure Iso {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    (𝒜 : FinAlg σ A) (ℬ : FinAlg σ B) where
  /-- Underlying bijection. -/
  toEquiv : A ≃ B
  /-- Preservation of all basic operations. -/
  map_interp : ∀ s : σ.Sym, ∀ x : Fin (σ.arity s) → A,
    toEquiv (𝒜.interp s x) = ℬ.interp s (fun i => toEquiv (x i))

/-- Subuniverse `Sg_𝒜(X)` generated by `X ⊆ A`. -/
@[expose] def Sg {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (X : Set A) : Set A :=
  ⋂ (B : Set A) (_ : 𝒜.IsSubuniverse B) (_ : X ⊆ B), B

/-- `X` is contained in `Sg_𝒜(X)`. -/
theorem subset_sg {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (X : Set A) :
    X ⊆ 𝒜.Sg X :=
  fun _ hx => Set.mem_iInter.mpr fun _ => Set.mem_iInter.mpr fun _ =>
    Set.mem_iInter.mpr fun hX => hX hx

/-- `Sg_𝒜(X)` is a subuniverse of `𝒜`. -/
theorem sg_isSubuniverse {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (X : Set A) :
    𝒜.IsSubuniverse (𝒜.Sg X) :=
  IsSubuniverse.iInter fun _ => IsSubuniverse.iInter fun hB => IsSubuniverse.iInter fun _ => hB

/-- `Sg_𝒜(X)` is the least subuniverse containing `X`. -/
theorem sg_min {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A} {X B : Set A}
    (hB : 𝒜.IsSubuniverse B) (hXB : X ⊆ B) : 𝒜.Sg X ⊆ B :=
  fun _ hx => ((Set.mem_iInter.mp hx B |> Set.mem_iInter.mp) hB |> Set.mem_iInter.mp) hXB

/-- Monotonicity of `Sg`. -/
theorem sg_mono {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A} {X Y : Set A}
    (hXY : X ⊆ Y) : 𝒜.Sg X ⊆ 𝒜.Sg Y :=
  sg_min (𝒜.sg_isSubuniverse Y) (hXY.trans (𝒜.subset_sg Y))

/-- Subuniverse `Sg_𝒜(a, b)` generated by two elements. -/
@[expose] def sgPair {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) : Set A :=
  𝒜.Sg {a, b}

/-- First generator belongs to `sgPair a b`. -/
theorem left_mem_sgPair {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) :
    a ∈ 𝒜.sgPair a b :=
  𝒜.subset_sg {a, b} (Set.mem_insert a {b})

/-- Second generator belongs to `sgPair a b`. -/
theorem right_mem_sgPair {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) :
    b ∈ 𝒜.sgPair a b :=
  𝒜.subset_sg {a, b} (Set.mem_insert_of_mem a (Set.mem_singleton b))

/-- Term-operation characterization of `Sg_𝒜(X)` for finite nonempty generating tuples. -/
theorem mem_sg_range_iff {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A)
    {k : ℕ} (hk : 0 < k) (g : Fin k → A) (a : A) :
    a ∈ 𝒜.Sg (Set.range g) ↔ ∃ f : (Fin k → A) → A, 𝒜.TermOp k f ∧ f g = a := by
  constructor
  · intro ha
    let S : Set A := {b | ∃ f : (Fin k → A) → A, 𝒜.TermOp k f ∧ f g = b}
    have hS_sub : 𝒜.IsSubuniverse S := by
      intro s x hx
      choose f hf hfx using hx
      refine ⟨fun u => 𝒜.interp s (fun i => f i u), TermOp.comp s hk hf, ?_⟩
      dsimp only
      congr 1
      funext i
      exact hfx i
    have hrange : Set.range g ⊆ S := by
      rintro _ ⟨i, rfl⟩
      exact ⟨fun u => u i, TermOp.proj i, rfl⟩
    exact 𝒜.sg_min hS_sub hrange ha
  · rintro ⟨f, hf, rfl⟩
    exact (𝒜.sg_isSubuniverse _).termOp hf (fun i => 𝒜.subset_sg _ ⟨i, rfl⟩)

end FinAlg

/-! ### Relations and Primitive Positive Definability -/

/-- A subset or relation is proper if it is not the whole universe. -/
@[expose] def IsProper {α : Type*} (R : Set α) : Prop :=
  R ≠ Set.univ

/-- A subset or relation is nontrivial if it is nonempty and proper. -/
@[expose] def IsNontrivial {α : Type*} (R : Set α) : Prop :=
  R.Nonempty ∧ R ≠ Set.univ

/-- Projection of a relation `R ⊆ A^I` along a coordinate map `p : J → I`. -/
@[expose] def relProj {A : Type v} {I J : Type*} (p : J → I) (R : Set (I → A)) : Set (J → A) :=
  {x | ∃ y ∈ R, y ∘ p = x}

/-- A relation `R ⊆ A^I` is subdirect if every unary projection is surjective onto `A`. -/
@[expose] def IsSubdirect {A : Type v} {I : Type*} (R : Set (I → A)) : Prop :=
  ∀ i : I, ∀ a : A, ∃ x ∈ R, x i = a

/-- A relation `R ⊆ A^I` is redundant if some binary projection `proj_{i, j}(R)` (`i ≠ j`)
is the graph of a bijection `A ≃ A`. -/
@[expose] def IsRedundant {A : Type v} {I : Type*} (R : Set (I → A)) : Prop :=
  ∃ i j : I, i ≠ j ∧ ∃ e : A ≃ A, ∀ a b : A, (∃ x ∈ R, x i = a ∧ x j = b) ↔ b = e a

/-- A relation `R ⊆ A^I` is irredundant if it is not redundant. -/
@[expose] def IsIrredundant {A : Type v} {I : Type*} (R : Set (I → A)) : Prop :=
  ¬ IsRedundant R

/-- Inverse binary relation `-R = R⁻¹`. -/
@[expose] def relInv {A : Type v} {B : Type w} (R : Set (A × B)) : Set (B × A) :=
  {p | (p.2, p.1) ∈ R}

/-- Relational composition `R + S`. -/
@[expose] def relComp {A : Type u} {B : Type v} {C : Type w}
    (R : Set (A × B)) (S : Set (B × C)) : Set (A × C) :=
  {p | ∃ b : B, (p.1, b) ∈ R ∧ (b, p.2) ∈ S}

/-- Relational difference `R - S = R + (-S)`. -/
@[expose] def relSub {A : Type u} {B : Type v} {C : Type w}
    (R : Set (A × B)) (S : Set (C × B)) : Set (A × C) :=
  relComp R (relInv S)

/-- Image `B + S` of a unary set `B` under a binary relation `S`. -/
@[expose] def setImage {A : Type v} {B : Type w} (X : Set A) (S : Set (A × B)) : Set B :=
  {c | ∃ b ∈ X, (b, c) ∈ S}

/-- `k + 1`-fold relational composition of a binary relation on `A`. -/
@[expose] def relIterComp {A : Type v} (R : Set (A × A)) : ℕ → Set (A × A)
  | 0 => R
  | k + 1 => relComp (relIterComp R k) R

/-- A binary relation `R ⊆ A × B` is subdirect if both projections are surjective. -/
@[expose] def IsSubdirect₂ {A : Type v} {B : Type w} (R : Set (A × B)) : Prop :=
  (∀ a : A, ∃ b : B, (a, b) ∈ R) ∧ (∀ b : B, ∃ a : A, (a, b) ∈ R)

/-- A binary relation `R ⊆ A × B` is linked if some finite iteration of `R - R` equals
`(proj₁ R)²`. -/
@[expose] def IsLinked {A : Type v} {B : Type w} (R : Set (A × B)) : Prop :=
  ∃ k : ℕ, relIterComp (relSub R R) k = (Prod.fst '' R) ×ˢ (Prod.fst '' R)

/-- Left center `{a ∈ A | a + R = B}` of a binary relation `R ⊆ A × B`. -/
@[expose] def leftCenter {A : Type v} {B : Type w} (R : Set (A × B)) : Set A :=
  {a | ∀ b : B, (a, b) ∈ R}

/-- Right center `{b ∈ B | R + b = A}` of a binary relation `R ⊆ A × B`. -/
@[expose] def rightCenter {A : Type v} {B : Type w} (R : Set (A × B)) : Set B :=
  {b | ∀ a : A, (a, b) ∈ R}

/-- A binary relation is left central if its left center is nonempty. -/
@[expose] def IsLeftCentral {A : Type v} {B : Type w} (R : Set (A × B)) : Prop :=
  (leftCenter R).Nonempty

/-- A binary relation is right central if its right center is nonempty. -/
@[expose] def IsRightCentral {A : Type v} {B : Type w} (R : Set (A × B)) : Prop :=
  (rightCenter R).Nonempty

/-- A binary relation is central if it is both left central and right central. -/
@[expose] def IsCentral {A : Type v} {B : Type w} (R : Set (A × B)) : Prop :=
  IsLeftCentral R ∧ IsRightCentral R

/-- Convert a binary relation on `A × A` to a relation on `Fin 2 → A`. -/
@[expose] def binToRel2 {A : Type v} (R : Set (A × A)) : Set (Fin 2 → A) :=
  {x | (x 0, x 1) ∈ R}

/-- Convert a relation on `Fin 2 → A` to a binary relation on `A × A`. -/
@[expose] def rel2ToBin {A : Type v} (R : Set (Fin 2 → A)) : Set (A × A) :=
  {p | ![p.1, p.2] ∈ R}

/-- Round-trip `rel2ToBin (binToRel2 R) = R`. -/
@[simp] theorem rel2ToBin_binToRel2 {A : Type v} (R : Set (A × A)) :
    rel2ToBin (binToRel2 R) = R := rfl

/-- Round-trip `binToRel2 (rel2ToBin R) = R`. -/
@[simp] theorem binToRel2_rel2ToBin {A : Type v} (R : Set (Fin 2 → A)) :
    binToRel2 (rel2ToBin R) = R := by
  ext x
  simp only [binToRel2, rel2ToBin, Set.mem_ofPred_eq]
  have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  rw [hx]

/-- A binary subuniverse of `𝒜 × 𝒜` corresponds to a binary subpower `Set (Fin 2 → A)`. -/
theorem isSubpower_binToRel2_iff {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (R : Set (A × A)) :
    𝒜.IsSubpower (binToRel2 R) ↔ (𝒜.prod 𝒜).IsSubuniverse R := by
  constructor
  · intro hR s x hx
    exact hR s (fun j => ![(x j).1, (x j).2]) (fun j => hx j)
  · intro hR s a ha
    exact hR s (fun j => (a j 0, a j 1)) (fun j => ha j)

/-- A family of finitary relations on `A`. -/
abbrev RelFamily (A : Type v) := Set (Σ k : ℕ, Set (Fin k → A))

/-- Primitive positive definability with parameters (constants) from a family `ℱ` of relations. -/
inductive PPDef {A : Type v} (ℱ : RelFamily A) : (n : ℕ) → Set (Fin n → A) → Prop
  | basic {n : ℕ} {R : Set (Fin n → A)} : ⟨n, R⟩ ∈ ℱ → PPDef ℱ n R
  | univ {n : ℕ} : PPDef ℱ n Set.univ
  | eq {n : ℕ} (i j : Fin n) : PPDef ℱ n {x | x i = x j}
  | const {n : ℕ} (i : Fin n) (a : A) : PPDef ℱ n {x | x i = a}
  | inter {n : ℕ} {R S : Set (Fin n → A)} : PPDef ℱ n R → PPDef ℱ n S → PPDef ℱ n (R ∩ S)
  | subst {m n : ℕ} {R : Set (Fin m → A)} (p : Fin m → Fin n) :
      PPDef ℱ m R → PPDef ℱ n {x | x ∘ p ∈ R}
  | project {m n : ℕ} {R : Set (Fin m → A)} (p : Fin n → Fin m) :
      PPDef ℱ m R → PPDef ℱ n (relProj p R)

/-- Transitivity of pp-definability. -/
theorem PPDef.trans {A : Type v} {ℱ 𝒢 : RelFamily A}
    (hℱ𝒢 : ∀ p ∈ 𝒢, PPDef ℱ p.1 p.2) {n : ℕ} {R : Set (Fin n → A)}
    (hR : PPDef 𝒢 n R) : PPDef ℱ n R := by
  induction hR with
  | basic h => exact hℱ𝒢 _ h
  | univ => exact PPDef.univ
  | eq i j => exact PPDef.eq i j
  | const i a => exact PPDef.const i a
  | inter _ _ ih₁ ih₂ => exact PPDef.inter ih₁ ih₂
  | subst p _ ih => exact PPDef.subst p ih
  | project p _ ih => exact PPDef.project p ih

/-- Monotonicity of pp-definability in the base family. -/
theorem PPDef.mono {A : Type v} {ℱ 𝒢 : RelFamily A} (h : ℱ ⊆ 𝒢)
    {n : ℕ} {R : Set (Fin n → A)} (hR : PPDef ℱ n R) : PPDef 𝒢 n R :=
  hR.trans (fun _ hp => PPDef.basic (h hp))

/-- Every pp-definable relation from subpowers of an idempotent algebra is a subpower. -/
theorem PPDef.isSubpower {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) {ℱ : RelFamily A}
    (hℱ : ∀ p ∈ ℱ, 𝒜.IsSubpower p.2) {n : ℕ} {R : Set (Fin n → A)}
    (hR : PPDef ℱ n R) : 𝒜.IsSubpower R := by
  induction hR with
  | basic h => exact hℱ _ h
  | univ => exact fun _ _ _ => Set.mem_univ _
  | eq i j =>
    intro s a ha
    change 𝒜.interp s (fun k => a k i) = 𝒜.interp s (fun k => a k j)
    congr 1
    funext k
    exact ha k
  | const i c =>
    intro s a ha
    change 𝒜.interp s (fun k => a k i) = c
    have heq : (fun k => a k i) = fun _ => c := funext ha
    rw [heq, hid s c]
  | inter _ _ ih₁ ih₂ =>
    intro s a ha
    exact ⟨ih₁ s a (fun j => (ha j).1), ih₂ s a (fun j => (ha j).2)⟩
  | subst p _ ih => exact fun s => (ih s).substitute p
  | project p _ ih => exact fun s => (ih s).project p

/-- Two families of relations are inter-pp-definable if each pp-defines every member of the
other. -/
@[expose] def InterPPDef {A : Type v} (ℱ 𝒢 : RelFamily A) : Prop :=
  (∀ p ∈ 𝒢, PPDef ℱ p.1 p.2) ∧ (∀ p ∈ ℱ, PPDef 𝒢 p.1 p.2)

/-! ### Special Operations and Compositions -/

/-- Cyclic shift `i ↦ (i + 1) mod n` on `Fin n`. -/
@[expose] def cycShift {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- An `n`-ary operation `f` is cyclic if `f(x₁, ..., xₙ) = f(x₂, ..., xₙ, x₁)`. -/
@[expose] def IsCyclic {A : Type v} {n : ℕ} (f : (Fin n → A) → A) : Prop :=
  ∀ x : Fin n → A, f x = f (fun i => x (cycShift i))

/-- A binary operation is a semilattice operation if it is idempotent, commutative, and
associative. -/
@[expose] def IsSemilatticeOp {A : Type v} (f : (Fin 2 → A) → A) : Prop :=
  (∀ x, f ![x, x] = x) ∧
  (∀ x y, f ![x, y] = f ![y, x]) ∧
  (∀ x y z, f ![f ![x, y], z] = f ![x, f ![y, z]])

/-- A ternary operation `m` is a majority operation if `m(x,x,y) = m(x,y,x) = m(y,x,x) = x`. -/
@[expose] def IsMajorityOp {A : Type v} (m : (Fin 3 → A) → A) : Prop :=
  ∀ x y : A, m ![x, x, y] = x ∧ m ![x, y, x] = x ∧ m ![y, x, x] = x

/-- A ternary operation `p` is a Mal'cev operation if `p(y,x,x) = y` and `p(x,x,y) = y`. -/
@[expose] def IsMalcevOp {A : Type v} (p : (Fin 3 → A) → A) : Prop :=
  ∀ x y : A, p ![y, x, x] = y ∧ p ![x, x, y] = y

/-- An `n`-ary operation `w` is a weak near-unanimity (WNU) operation if it is idempotent and
all evaluations with one `y` and `n - 1` copies of `x` agree. -/
@[expose] def IsWNU {A : Type v} {n : ℕ} (w : (Fin n → A) → A) : Prop :=
  (∀ x : A, w (fun _ => x) = x) ∧
  (∀ x y : A, ∀ i j : Fin n,
    w (Function.update (fun _ => x) i y) = w (Function.update (fun _ => x) j y))

/-- An `n`-ary operation `f` (`n ≥ 3`) is a near-unanimity operation if `f(x,...,y,...,x) = x`. -/
@[expose] def IsNearUnanimity {A : Type v} {n : ℕ} (f : (Fin n → A) → A) : Prop :=
  3 ≤ n ∧ ∀ x y : A, ∀ i : Fin n, f (Function.update (fun _ => x) i y) = x

/-- A 4-ary operation `e` is a 3-edge operation if `e(y,y,x,x) = e(y,x,y,x) = e(x,x,x,y) = x`. -/
@[expose] def IsThreeEdgeOp {A : Type v} (e : (Fin 4 → A) → A) : Prop :=
  ∀ x y : A, e ![y, y, x, x] = x ∧ e ![y, x, y, x] = x ∧ e ![x, x, x, y] = x

/-- An `n`-ary operation `t` is transitive if fixing any single coordinate to any value `b` can
still achieve any output `c`. -/
@[expose] def IsTransitiveOp {A : Type v} {n : ℕ} (t : (Fin n → A) → A) : Prop :=
  ∀ b c : A, ∀ i : Fin n, ∃ a : Fin n → A, a i = b ∧ t a = c

/-- A binary operation `f` is commutative if `f(x, y) = f(y, x)`. -/
@[expose] def IsBinaryCommutative {A : Type v} (f : (Fin 2 → A) → A) : Prop :=
  ∀ x y : A, f ![x, y] = f ![y, x]

/-- Star composition `t * s` of a `p`-ary operation `t` and a `q`-ary operation `s`:
`t(s(x₀, x_p, ..., x_{(q-1)p}), ..., s(x_{p-1}, ..., x_{qp-1}))`. -/
@[expose] def starComp {A : Type v} {p q : ℕ}
    (t : (Fin p → A) → A) (s : (Fin q → A) → A) : (Fin (p * q) → A) → A :=
  fun x => t (fun i => s (fun j =>
    x ⟨j.1 * p + i.1, by
      calc j.1 * p + i.1 < j.1 * p + p := Nat.add_lt_add_left i.2 _
        _ = (j.1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ q * p := Nat.mul_le_mul_right p j.2
        _ = p * q := Nat.mul_comm q p⟩))

/-- Cyclic composition of two `p`-ary operations `t` and `s`:
`t(s(x₀,...,x_{p-1}), s(x₁,...,x₀), ..., s(x_{p-1},...,x_{p-2}))`. -/
@[expose] def cyclicComp {A : Type v} {p : ℕ}
    (t s : (Fin p → A) → A) : (Fin p → A) → A :=
  fun x => t (fun i => s (fun j =>
    x ⟨(i.1 + j.1) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩))

/-! ### Taylor, Abelian, Affine Module, and Polynomially Complete Algebras -/

namespace FinAlg

/-- Definition 3.1: `𝒜` is a Taylor algebra if no quotient of a subpower of `𝒜` is a two-element
projection algebra. -/
@[expose] def IsTaylor {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → A)) (hS : (𝒜.pow (Fin n)).IsSubuniverse S)
    (θ : ((𝒜.pow (Fin n)).restrict S hS).Congruence),
    ¬ (Nonempty (Quotient θ.toSetoid ≃ Bool) ∧
       (((𝒜.pow (Fin n)).restrict S hS).quotient θ).IsProjectionAlg)

/-- Definition 3.3: `𝒜` is abelian if the diagonal `Δ_A` is a congruence block of `𝒜 × 𝒜`. -/
@[expose] def IsAbelian {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∃ θ : (𝒜.prod 𝒜).Congruence,
    (∀ a b : A, θ.rel (a, a) (b, b)) ∧ (∀ a b c : A, θ.rel (a, b) (c, c) → a = b)

/-- The clone of idempotent affine combinations `∑ rᵢ • xᵢ` (`∑ rᵢ = 1`) of an `R`-module `A`. -/
@[expose] def affineModuleClone (R : Type v) [Ring R] (A : Type v) [AddCommGroup A] [Module R A] :
    Clone A where
  ops n :=
    if n = 0 then ∅
    else {f | ∃ r : Fin n → R, (∑ i, r i) = 1 ∧ ∀ x, f x = ∑ i, r i • x i}
  nullary := by simp
  proj {n} i := by
    classical
    have hn : n ≠ 0 := (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2).ne'
    simp only [hn, ↓reduceIte, Set.mem_ofPred_eq]
    refine ⟨fun j => if j = i then 1 else 0, by simp, fun x => ?_⟩
    simp
  comp {m n} hm hn f g hf hg := by
    simp only [hm.ne', hn.ne', ↓reduceIte, Set.mem_ofPred_eq] at hf hg ⊢
    obtain ⟨r, hr, hfeq⟩ := hf
    choose c hc hgeq using hg
    refine ⟨fun j => ∑ i, r i * c i j, ?_, fun x => ?_⟩
    · rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hc, mul_one, hr]
    · have hsmul_sum : ∀ (a : R) (g : Fin n → A),
          a • ∑ j : Fin n, g j = ∑ j : Fin n, a • g j := by
        intro a g
        classical
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert j s hj ih => rw [Finset.sum_insert hj, smul_add, ih, Finset.sum_insert hj]
      have hsum_smul : ∀ (f : Fin m → R) (v : A),
          (∑ i : Fin m, f i) • v = ∑ i : Fin m, f i • v := by
        intro f v
        classical
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => simp
        | insert i s hi ih => rw [Finset.sum_insert hi, add_smul, ih, Finset.sum_insert hi]
      simp_rw [hfeq, hgeq, hsmul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul]

/-- An algebra is an affine module if its clone equals the clone of idempotent term operations of
a module over a unital ring. -/
@[expose] def IsAffineModule {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∃ (_ : AddCommGroup A) (R : Type v) (_ : Ring R) (_ : Module R A),
    𝒜.clone = affineModuleClone R A

/-- An algebra is an affine Mal'cev algebra if its clone is generated by `x - y + z` for some
abelian group structure on `A`. -/
@[expose] def IsAffineMalcev {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∃ (_ : AddCommGroup A),
    𝒜.clone = (FinAlg.ofOp (n := 3) (by decide) (fun x : Fin 3 → A => x 0 - x 1 + x 2)).clone

/-- `𝒜` is polynomially complete if every positive-arity operation on `A` belongs to the clone
generated by `𝒜` together with all unary constant operations. -/
@[expose] def IsPolynomiallyComplete {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (f : (Fin n → A) → A),
    ∃ (m : ℕ) (t : (Fin (n + m) → A) → A) (c : Fin m → A),
      t ∈ 𝒜.clone.ops (n + m) ∧ ∀ x : Fin n → A, f x = t (Fin.append x c)

/-! ### Absorption, Centers, and Projective Subuniverses -/

/-- `t` witnesses that `B` absorbs `𝒜`: `t ∈ Clo_n(𝒜)` and `t(a) ∈ B` whenever at most one
coordinate of `a` lies outside `B`. -/
@[expose] def AbsorbsBy {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) {n : ℕ} (t : (Fin n → A) → A) : Prop :=
  t ∈ 𝒜.clone.ops n ∧ ∀ a : Fin n → A, (∀ i j : Fin n, i ≠ j → a i ∈ B ∨ a j ∈ B) → t a ∈ B

/-- Definition 3.5 (set version): `B` is an `n`-absorbing set of `𝒜`. -/
@[expose] def IsAbsorbingSet {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (n : ℕ) (B : Set A) : Prop :=
  ∃ t : (Fin n → A) → A, 𝒜.AbsorbsBy B t

/-- `B` is an absorbing set of `𝒜` (of some arity). -/
@[expose] def IsAbsorbingSetAny {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) : Prop :=
  ∃ n : ℕ, 𝒜.IsAbsorbingSet n B

/-- Definition 3.5 (`B ◁_n 𝒜`): `B` is an `n`-absorbing subuniverse of `𝒜`. -/
@[expose] def Absorbs {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (n : ℕ) (B : Set A) : Prop :=
  𝒜.IsSubuniverse B ∧ 𝒜.IsAbsorbingSet n B

/-- Definition 3.5 (`B ◁ 𝒜`): `B` is an absorbing subuniverse of `𝒜`. -/
@[expose] def AbsorbsAny {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) : Prop :=
  𝒜.IsSubuniverse B ∧ 𝒜.IsAbsorbingSetAny B

/-- Definition 3.6: `B` is a center of `𝒜` if there exists a finite nonempty idempotent algebra
`𝒞` of the same signature with no nontrivial 2-absorbing subuniverse and a subdirect subuniverse
`R ≤_sd 𝒜 × 𝒞` whose left center is `B`. -/
@[expose] def IsCenter {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) : Prop :=
  ∃ (C : Type v) (_ : Fintype C) (_ : Nonempty C) (𝒞 : FinAlg σ C) (R : Set (A × C)),
    𝒞.IsIdempotent ∧
    (∀ D : Set C, 𝒞.Absorbs 2 D → ¬ IsNontrivial D) ∧
    (𝒜.prod 𝒞).IsSubuniverse R ∧
    IsSubdirect₂ R ∧
    B = leftCenter R

/-- Definition 3.6: `B` is a Taylor center of `𝒜` if the witnessing algebra `𝒞` can be chosen
to be Taylor. -/
@[expose] def IsTaylorCenter {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) : Prop :=
  ∃ (C : Type v) (_ : Fintype C) (_ : Nonempty C) (𝒞 : FinAlg σ C) (R : Set (A × C)),
    𝒞.IsIdempotent ∧
    𝒞.IsTaylor ∧
    (∀ D : Set C, 𝒞.Absorbs 2 D → ¬ IsNontrivial D) ∧
    (𝒜.prod 𝒞).IsSubuniverse R ∧
    IsSubdirect₂ R ∧
    B = leftCenter R

/-- Definition 3.7: `B` is a projective subuniverse of `𝒜`. -/
@[expose] def IsProjective {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) : Prop :=
  ∀ n : ℕ, ∀ f : (Fin n → A) → A, f ∈ 𝒜.clone.ops n →
    ∃ i : Fin n, ∀ a : Fin n → A, a i ∈ B → f a ∈ B

/-- Definition 5.6: `B` is a strongly projective subuniverse of `𝒜`. -/
@[expose] def IsStronglyProjective {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) : Prop :=
  ∀ n : ℕ, ∀ f : (Fin n → A) → A, f ∈ 𝒜.clone.ops n →
    ∀ i : Fin n, IsEssentialCoord f i → ∀ a : Fin n → A, a i ∈ B → f a ∈ B

/-! ### Edges and Minimal Edges -/

/-- The subalgebra `Sg_𝒜(a, b)` of `𝒜` generated by `a` and `b`. -/
@[expose] def sgPairAlg {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) :
    FinAlg σ (𝒜.sgPair a b) :=
  𝒜.restrict (𝒜.sgPair a b) (𝒜.sg_isSubuniverse {a, b})

/-- Quotient class of `a` inside `Sg_𝒜(a, b) / θ`. -/
@[expose] def sgPairLeft {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A)
    (θ : (𝒜.sgPairAlg a b).Congruence) : Quotient θ.toSetoid :=
  Quotient.mk θ.toSetoid ⟨a, 𝒜.left_mem_sgPair a b⟩

/-- Quotient class of `b` inside `Sg_𝒜(a, b) / θ`. -/
@[expose] def sgPairRight {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A)
    (θ : (𝒜.sgPairAlg a b).Congruence) : Quotient θ.toSetoid :=
  Quotient.mk θ.toSetoid ⟨b, 𝒜.right_mem_sgPair a b⟩

/-- Definition 3.9 (semilattice edge witness): `θ` is a proper congruence on `Sg_𝒜(a, b)` and
some `f ∈ Clo₂(𝒜)` acts as join semilattice on `{a/θ, b/θ}` with top `b/θ`. -/
@[expose] def IsSemilatticeEdgeWitness {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence) : Prop :=
  θ.IsProper ∧ ∃ f : (Fin 2 → A) → A,
    ∃ hf : f ∈ 𝒜.clone.ops 2,
      θ.rel ⟨f ![a, a], (𝒜.sg_isSubuniverse _).termOp (mem_clone_iff.mp hf) (fun i => by
        fin_cases i <;> exact 𝒜.left_mem_sgPair a b)⟩ ⟨a, 𝒜.left_mem_sgPair a b⟩ ∧
      θ.rel ⟨f ![a, b], (𝒜.sg_isSubuniverse _).termOp (mem_clone_iff.mp hf) (fun i => by
        fin_cases i
        · exact 𝒜.left_mem_sgPair a b
        · exact 𝒜.right_mem_sgPair a b)⟩
        ⟨b, 𝒜.right_mem_sgPair a b⟩ ∧
      θ.rel ⟨f ![b, a], (𝒜.sg_isSubuniverse _).termOp (mem_clone_iff.mp hf) (fun i => by
        fin_cases i
        · exact 𝒜.right_mem_sgPair a b
        · exact 𝒜.left_mem_sgPair a b)⟩
        ⟨b, 𝒜.right_mem_sgPair a b⟩ ∧
      θ.rel ⟨f ![b, b], (𝒜.sg_isSubuniverse _).termOp (mem_clone_iff.mp hf) (fun i => by
        fin_cases i <;> exact 𝒜.right_mem_sgPair a b)⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩

/-- Definition 3.9 (majority edge witness): `θ` is a proper congruence on `Sg_𝒜(a, b)` and some
`m ∈ Clo₃(𝒜)` acts as a majority operation on `{a/θ, b/θ}`. -/
@[expose] def IsMajorityEdgeWitness {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence) : Prop :=
  θ.IsProper ∧ ∃ m : (Fin 3 → A) → A,
    ∃ hm : m ∈ 𝒜.clone.ops 3,
      ∀ x y : 𝒜.sgPair a b,
        (x.1 = a ∨ x.1 = b) → (y.1 = a ∨ y.1 = b) →
          θ.rel ⟨m ![x.1, x.1, y.1], (𝒜.sg_isSubuniverse _).termOp (mem_clone_iff.mp hm)
            (fun i => by fin_cases i <;> first | exact x.2 | exact y.2)⟩ x ∧
          θ.rel ⟨m ![x.1, y.1, x.1], (𝒜.sg_isSubuniverse _).termOp (mem_clone_iff.mp hm)
            (fun i => by fin_cases i <;> first | exact x.2 | exact y.2)⟩ x ∧
          θ.rel ⟨m ![y.1, x.1, x.1], (𝒜.sg_isSubuniverse _).termOp (mem_clone_iff.mp hm)
            (fun i => by fin_cases i <;> first | exact x.2 | exact y.2)⟩ x

/-- Definition 3.9 (abelian edge witness): `θ` is a proper congruence on `Sg_𝒜(a, b)` such that
`Sg_𝒜(a, b) / θ` is abelian. -/
@[expose] def IsAbelianEdgeWitness {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence) : Prop :=
  θ.IsProper ∧ ((𝒜.sgPairAlg a b).quotient θ).IsAbelian

/-- Section 6 (`ℤ/2`-edge witness): an abelian edge witness whose quotient `Sg_𝒜(a, b) / θ` is
term-equivalent via a bijection to the affine Mal'cev algebra on `ZMod 2`. -/
@[expose] def IsZ2EdgeWitness {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence) : Prop :=
  𝒜.IsAbelianEdgeWitness a b θ ∧
  ∃ e : Quotient θ.toSetoid ≃ ZMod 2,
    ((𝒜.sgPairAlg a b).quotient θ).clone.mapEquiv e =
      (FinAlg.ofOp (n := 3) (by decide) (fun x : Fin 3 → ZMod 2 => x 0 - x 1 + x 2)).clone

/-- `θ` witnesses that `(a, b)` is an edge (semilattice, majority, or abelian). -/
@[expose] def IsEdgeWitness {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence) : Prop :=
  𝒜.IsSemilatticeEdgeWitness a b θ ∨
  𝒜.IsMajorityEdgeWitness a b θ ∨
  𝒜.IsAbelianEdgeWitness a b θ

/-- `(a, b)` is a semilattice edge of `𝒜`. -/
@[expose] def IsSemilatticeEdge {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) :
    Prop :=
  ∃ θ, 𝒜.IsSemilatticeEdgeWitness a b θ

/-- `(a, b)` is a majority edge of `𝒜`. -/
@[expose] def IsMajorityEdge {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) :
    Prop :=
  ∃ θ, 𝒜.IsMajorityEdgeWitness a b θ

/-- `(a, b)` is an abelian edge of `𝒜`. -/
@[expose] def IsAbelianEdge {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) :
    Prop :=
  ∃ θ, 𝒜.IsAbelianEdgeWitness a b θ

/-- `(a, b)` is a `ℤ/2`-edge of `𝒜`. -/
@[expose] def IsZ2Edge {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) : Prop :=
  ∃ θ, 𝒜.IsZ2EdgeWitness a b θ

/-- `(a, b)` is an edge of `𝒜`. -/
@[expose] def IsEdge {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) : Prop :=
  ∃ θ, 𝒜.IsEdgeWitness a b θ

/-- Minimality condition for a witnessing congruence `θ` on `Sg_𝒜(a, b)`. -/
@[expose] def IsMinimalWitness {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence) : Prop :=
  θ.IsMaximal ∧
  ∀ a' b' : 𝒜.sgPair a b,
    θ.rel ⟨a, 𝒜.left_mem_sgPair a b⟩ a' →
    θ.rel ⟨b, 𝒜.right_mem_sgPair a b⟩ b' →
    𝒜.sgPair a'.1 b'.1 = 𝒜.sgPair a b

/-- `(a, b)` is a minimal edge of `𝒜`. -/
@[expose] def IsMinimalEdge {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) :
    Prop :=
  ∃ θ, 𝒜.IsEdgeWitness a b θ ∧ 𝒜.IsMinimalWitness a b θ

/-- `(a, b)` is a minimal semilattice edge of `𝒜`. -/
@[expose] def IsMinimalSemilatticeEdge {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (a b : A) : Prop :=
  ∃ θ, 𝒜.IsSemilatticeEdgeWitness a b θ ∧ 𝒜.IsMinimalWitness a b θ

/-- `(a, b)` is a minimal majority edge of `𝒜`. -/
@[expose] def IsMinimalMajorityEdge {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (a b : A) : Prop :=
  ∃ θ, 𝒜.IsMajorityEdgeWitness a b θ ∧ 𝒜.IsMinimalWitness a b θ

/-- `(a, b)` is a minimal abelian edge of `𝒜`. -/
@[expose] def IsMinimalAbelianEdge {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (a b : A) : Prop :=
  ∃ θ, 𝒜.IsAbelianEdgeWitness a b θ ∧ 𝒜.IsMinimalWitness a b θ

/-! ### Strongly Functional Relations and `μ_𝒜` -/

/-- Definition 4.6: `R ⊆ A³` is strongly functional if all binary projections equal `A²` and any
two coordinates uniquely determine the third. -/
@[expose] def IsStronglyFunctional {A : Type v} (R : Set (Fin 3 → A)) : Prop :=
  (∀ i j : Fin 3, i ≠ j → ∀ a b : A, ∃ x ∈ R, x i = a ∧ x j = b) ∧
  (∀ x ∈ R, ∀ y ∈ R, ∀ i j : Fin 3, i ≠ j → x i = y i → x j = y j → x = y)

/-- Definition 4.9: the connected-by-subuniverses equivalence `μ_𝒜`, the smallest equivalence
relation containing all `(a, b)` with `Sg_𝒜(a, b) ≠ A`. -/
@[expose] def connBySubuniv {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) :
    A → A → Prop :=
  Relation.EqvGen (fun a b => 𝒜.sgPair a b ≠ Set.univ)

/-! ### Minimal Taylor Algebras, Stability, `~_B`, `s`-edges, and Few Subpowers -/

/-- Definition 5.1: `𝒜` is a minimal Taylor algebra if `𝒜` is Taylor and no proper subclone of
`Clo(𝒜)` is Taylor. -/
@[expose] def IsMinimalTaylor {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  𝒜.IsTaylor ∧ ∀ C : Clone A, C < 𝒜.clone → ¬ C.toFinAlg.IsTaylor

/-- Stability of `B` with respect to an edge `(b, a)` witnessed by `θ`. -/
@[expose] def IsStableUnderWitness {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) (b a : A) (θ : (𝒜.sgPairAlg b a).Congruence) : Prop :=
  (∃ x : 𝒜.sgPair b a, θ.rel ⟨b, 𝒜.left_mem_sgPair b a⟩ x ∧ x.1 ∈ B) →
  ∀ y : 𝒜.sgPair b a, ∃ z : 𝒜.sgPair b a, θ.rel y z ∧ z.1 ∈ B

/-- Definition 5.17: `B` is stable under an edge `(b, a)`. -/
@[expose] def IsStableUnderEdge {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) (b a : A) : Prop :=
  ∀ θ, 𝒜.IsEdgeWitness b a θ → 𝒜.IsStableUnderWitness B b a θ

/-- `B` is stable under all edges of `𝒜`. -/
@[expose] def IsStableUnderAllEdges {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) : Prop :=
  ∀ b a : A, 𝒜.IsStableUnderEdge B b a

/-- `B` is stable under all semilattice and abelian edges of `𝒜`. -/
@[expose] def IsStableUnderSemilatticeAndAbelianEdges {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) : Prop :=
  ∀ b a : A, ∀ θ,
    (𝒜.IsSemilatticeEdgeWitness b a θ ∨ 𝒜.IsAbelianEdgeWitness b a θ) →
    𝒜.IsStableUnderWitness B b a θ

/-- A Boolean operation `g` is monotone (`false ≤ true`). -/
@[expose] def IsMonotoneBool {n : ℕ} (g : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → g x = true → g y = true

/-- A Boolean operation `g` is self-dual (`g(¬x) = ¬g(x)`). -/
@[expose] def IsSelfDualBool {n : ℕ} (g : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, g (fun i => !(x i)) = !(g x)

/-- The ternary majority operation on `Bool`. -/
@[expose] def majBoolOp (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

/-- Definition C.4: `f ~_B g` holds if `g(χ_B(a)) = true` implies `f(a) ∈ B`. -/
@[expose] def SimB {A : Type v} (B : Set A) {n : ℕ}
    (f : (Fin n → A) → A) (g : (Fin n → Bool) → Bool) : Prop :=
  ∀ (a : Fin n → A) (x : Fin n → Bool),
    (∀ i, x i = true ↔ a i ∈ B) → g x = true → f a ∈ B

/-- Definition C.11: an `s`-edge is a minimal semilattice edge. -/
@[expose] def IsSEdge {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) : Prop :=
  𝒜.IsMinimalSemilatticeEdge a b

/-- Definition C.11: an `s`-walk is a path in the directed graph of `s`-edges. -/
@[expose] def IsSWalk {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) : Prop :=
  Relation.ReflTransGen (𝒜.IsSEdge) a b

/-- Definition C.11: `B` is `s`-closed if no `s`-edge leaves `B`. -/
@[expose] def IsSClosed {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (B : Set A) : Prop :=
  ∀ b ∈ B, ∀ a : A, 𝒜.IsSEdge b a → a ∈ B

/-- Section 6: `𝒜` has few subpowers if the number of subpowers of `𝒜^n` grows at most
`2^(c * (n + 1)^c)` for some constant `c`. -/
@[expose] def HasFewSubpowers {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ,
    Nat.card {R : Set (Fin n → A) // 𝒜.IsSubpower R} ≤ 2 ^ (c * (n + 1) ^ c)

/-! ### Semantic Projection and Membership API Lemmas -/

/-- Value of a basic operation in a restricted subalgebra. -/
theorem restrict_interp_val {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) (hB : 𝒜.IsSubuniverse B)
    (s : σ.Sym) (x : Fin (σ.arity s) → B) :
    ((𝒜.restrict B hB).interp s x).1 = 𝒜.interp s (fun i => (x i).1) := rfl

/-- First projection of a basic operation in a direct product. -/
theorem prod_interp_fst {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    (𝒜 : FinAlg σ A) (ℬ : FinAlg σ B) (s : σ.Sym) (x : Fin (σ.arity s) → A × B) :
    ((𝒜.prod ℬ).interp s x).1 = 𝒜.interp s (fun i => (x i).1) := rfl

/-- Second projection of a basic operation in a direct product. -/
theorem prod_interp_snd {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    (𝒜 : FinAlg σ A) (ℬ : FinAlg σ B) (s : σ.Sym) (x : Fin (σ.arity s) → A × B) :
    ((𝒜.prod ℬ).interp s x).2 = ℬ.interp s (fun i => (x i).2) := rfl

/-- Coordinate evaluation of a basic operation in a direct power. -/
theorem pow_interp_apply {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (I : Type w) (s : σ.Sym) (x : Fin (σ.arity s) → I → A) (i : I) :
    (𝒜.pow I).interp s x i = 𝒜.interp s (fun j => x j i) := rfl

/-- Action of the canonical quotient homomorphism `quotientHom`. -/
theorem quotientHom_apply {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (θ : 𝒜.Congruence) (a : A) :
    (𝒜.quotientHom θ).toFun a = Quotient.mk θ.toSetoid a := rfl

/-- Symmetry of two-generator subuniverses `Sg_𝒜(a, b) = Sg_𝒜(b, a)`. -/
theorem sgPair_comm {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) :
    𝒜.sgPair a b = 𝒜.sgPair b a := by
  simp only [sgPair, Set.pair_comm]

/-- `sgPair a b` is the subuniverse generated by `{a, b}`. -/
theorem sgPair_eq_sg {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (a b : A) :
    𝒜.sgPair a b = 𝒜.Sg {a, b} := rfl

/-- Nullary operations of `affineModuleClone` are empty. -/
theorem not_mem_affineModuleClone_zero (R : Type v) [Ring R] (A : Type v) [AddCommGroup A]
    [Module R A] (f : (Fin 0 → A) → A) :
    f ∉ (affineModuleClone R A).ops 0 := by
  simp [affineModuleClone]

/-- Membership characterization for positive-arity operations in `affineModuleClone`. -/
theorem mem_affineModuleClone_iff (R : Type v) [Ring R] (A : Type v) [AddCommGroup A]
    [Module R A] {n : ℕ} (hn : n ≠ 0) {f : (Fin n → A) → A} :
    f ∈ (affineModuleClone R A).ops n ↔
      ∃ r : Fin n → R, (∑ i, r i) = 1 ∧ ∀ x, f x = ∑ i, r i • x i := by
  simp [affineModuleClone, hn]

/-- Formula for the ternary Boolean majority operation `majBoolOp`. -/
theorem majBoolOp_eq (x : Fin 3 → Bool) :
    majBoolOp x = ((x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) := rfl

end FinAlg

/-- Membership characterization for a clone transported along an equivalence. -/
theorem Clone.mem_mapEquiv_iff {A : Type v} {B : Type w} (C : Clone A) (e : A ≃ B)
    {n : ℕ} {f : (Fin n → B) → B} :
    f ∈ (C.mapEquiv e).ops n ↔ (fun a => e.symm (f (fun i => e (a i)))) ∈ C.ops n := Iff.rfl

/-- Membership characterization for `relProj`. -/
theorem mem_relProj_iff {A : Type v} {I J : Type*} (p : J → I) (R : Set (I → A)) (x : J → A) :
    x ∈ relProj p R ↔ ∃ y ∈ R, y ∘ p = x := Iff.rfl

/-- Membership characterization for `relInv`. -/
theorem mem_relInv_iff {A : Type v} {B : Type w} (R : Set (A × B)) (p : B × A) :
    p ∈ relInv R ↔ (p.2, p.1) ∈ R := Iff.rfl

/-- Membership characterization for `relComp`. -/
theorem mem_relComp_iff {A : Type u} {B : Type v} {C : Type w}
    (R : Set (A × B)) (S : Set (B × C)) (p : A × C) :
    p ∈ relComp R S ↔ ∃ b : B, (p.1, b) ∈ R ∧ (b, p.2) ∈ S := Iff.rfl

/-- Membership characterization for `setImage`. -/
theorem mem_setImage_iff {A : Type v} {B : Type w} (X : Set A) (S : Set (A × B)) (c : B) :
    c ∈ setImage X S ↔ ∃ b ∈ X, (b, c) ∈ S := Iff.rfl

/-- Zero-step iterated relational composition is the relation itself. -/
theorem relIterComp_zero_eq {A : Type v} (R : Set (A × A)) :
    relIterComp R 0 = R := rfl

/-- Successor step of iterated relational composition. -/
theorem relIterComp_succ_eq {A : Type v} (R : Set (A × A)) (k : ℕ) :
    relIterComp R (k + 1) = relComp (relIterComp R k) R := rfl

/-- Membership characterization for `leftCenter`. -/
theorem mem_leftCenter_iff {A : Type v} {B : Type w} (R : Set (A × B)) (a : A) :
    a ∈ leftCenter R ↔ ∀ b : B, (a, b) ∈ R := Iff.rfl

/-- Membership characterization for `binToRel2`. -/
theorem mem_binToRel2_iff {A : Type v} (R : Set (A × A)) (x : Fin 2 → A) :
    x ∈ binToRel2 R ↔ (x 0, x 1) ∈ R := Iff.rfl

/-- Membership characterization for `rel2ToBin`. -/
theorem mem_rel2ToBin_iff {A : Type v} (R : Set (Fin 2 → A)) (p : A × A) :
    p ∈ rel2ToBin R ↔ ![p.1, p.2] ∈ R := Iff.rfl

/-- Underlying natural-number value of `cycShift i`. -/
theorem cycShift_val {n : ℕ} (i : Fin n) : (cycShift i).1 = (i.1 + 1) % n := rfl

/-- Evaluation of star composition `starComp t s`. -/
theorem starComp_eq {A : Type v} {p q : ℕ}
    (t : (Fin p → A) → A) (s : (Fin q → A) → A) (x : Fin (p * q) → A) :
    starComp t s x = t (fun i => s (fun j =>
      x ⟨j.1 * p + i.1, by
        calc j.1 * p + i.1 < j.1 * p + p := Nat.add_lt_add_left i.2 _
          _ = (j.1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ q * p := Nat.mul_le_mul_right p j.2
          _ = p * q := Nat.mul_comm q p⟩)) := rfl

/-- Evaluation of cyclic composition `cyclicComp t s`. -/
theorem cyclicComp_eq {A : Type v} {p : ℕ} (t s : (Fin p → A) → A) (x : Fin p → A) :
    cyclicComp t s x = t (fun i => s (fun j =>
      x ⟨(i.1 + j.1) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)) := rfl

end Papers.arxiv_2104_11808
