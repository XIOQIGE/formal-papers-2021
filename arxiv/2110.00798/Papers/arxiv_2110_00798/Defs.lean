module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "A Framework for
   Intuitionistic Grammar Logics", arXiv:2110.00798, https://arxiv.org/abs/2110.00798
   (2021). Original paper copyright (c) 2021 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Empty

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.BooleanAlgebra

/-!
# Polarized Alphabets, Intuitionistic Grammar Formulas, and Extension Schemas

Section 2 syntactic foundations for Tim S. Lyon, *A Framework for Intuitionistic Grammar Logics*
(`arXiv:2110.00798`, `body-1.tex`):

- Involutive converse operators (`Converse`) and partitioned countable alphabets
  $\Sigma = \Sigma^+ \sqcup \Sigma^-$ (`IsPolarizedAlphabet`), together with canonical sum
  realizations (`I ⊕ I`), bijection $\Sigma^+ \simeq \Sigma^-$ (`IsPolarizedAlphabet.fwdEquivBwd`),
  classification isomorphism $\Sigma \simeq \Sigma^+ \oplus \Sigma^+$, and concrete alphabets
  (`EwaldAlphabet`, `NatAlphabet`).
- Intuitionistic multi-modal grammar formulas $\mathcal{L}(\Sigma)$ (`GrammarFormula`) over an
  arbitrary alphabet $\alpha$ and propositional atom carrier $P$, derived connectives (`neg`, `top`,
  `biimp`), iterated modal prefixes (`diaSeq`, `boxSeq`), finite conjunction/disjunction lists and
  finset folds (`conjList`, `disjList`, `conjFinset`, `disjFinset`), variable renaming and
  simultaneous substitution (`map`, `bind`), and propositional formula lifting (`liftInt`,
  `ofIntFormula`).
- Extension axiom schemas (`GrammarAxiom`): seriality $\mathrm{D}_x$ and intuitionistic path
  axioms $\mathrm{IPA}$, along with their concrete instances $\mathrm{T}_x$, $\mathrm{4}_x$,
  $\mathrm{B}_x$, and $\mathrm{5}_x$.

## Main declarations

- `Converse`, `Converse.convEquiv`, `Converse.instSumSelf`, `IsPolarizedAlphabet`,
  `IsPolarizedAlphabet.fwdEquivBwd`, `IsPolarizedAlphabet.equivSum`, `IsPolarizedAlphabet.sumSelf`,
  `EwaldAlphabet`, `NatAlphabet`.
- `GrammarFormula`, `GrammarFormula.neg`, `GrammarFormula.top`, `GrammarFormula.biimp`,
  `GrammarFormula.diaSeq`, `GrammarFormula.boxSeq`, `GrammarFormula.conjList`,
  `GrammarFormula.disjList`, `GrammarFormula.conjFinset`, `GrammarFormula.disjFinset`,
  `GrammarFormula.map`, `GrammarFormula.bind`, `GrammarFormula.liftInt`,
  `GrammarFormula.ofIntFormula`.
- `GrammarAxiom`, `GrammarAxiom.T`, `GrammarAxiom.four`, `GrammarAxiom.B`, `GrammarAxiom.five`,
  `GrammarAxiom.formula`.

## Source correspondence

- `body-1.tex` (lines 10–21): `Converse`, `IsPolarizedAlphabet`,
  `GrammarFormula`, `GrammarFormula.neg`, `GrammarFormula.biimp`.
- `body-1.tex` (lines 129–144): `GrammarAxiom`,
  `GrammarAxiom.T`, `GrammarAxiom.four`, `GrammarAxiom.B`, `GrammarAxiom.five`,
  `GrammarAxiom.formula`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2110_00798

/-! ### Involutive Converse and Polarized Alphabets -/

/-- A character type equipped with an involutive converse operation `conv`, modeling
$\overline{\cdot}$ with $\overline{\overline{x}} = x$. -/
class Converse (α : Type u) where
  /-- The converse character $\overline{x}$ of a character $x$. -/
  conv : α → α
  /-- Applying the converse operation twice returns the original character. -/
  conv_conv : ∀ x : α, conv (conv x) = x

attribute [scoped simp, scoped grind =] Converse.conv_conv

namespace Converse

section Basic
variable {α : Type u} [Converse α]

/-- The converse operation is injective. -/
theorem conv_injective : Function.Injective (conv (α := α)) :=
  fun _ _ h ↦ by simpa using congrArg conv h

/-- Cancellation of `Converse.conv` on equalities. -/
@[simp, grind =] theorem conv_inj {x y : α} : conv x = conv y ↔ x = y :=
  conv_injective.eq_iff

/-- The converse operation is surjective. -/
theorem conv_surjective : Function.Surjective (conv (α := α)) :=
  fun y ↦ ⟨conv y, conv_conv y⟩

end Basic

/-- The converse operation as an equivalence `α ≃ α`. -/
def convEquiv (α : Type u) [Converse α] : α ≃ α where
  toFun := conv
  invFun := conv
  left_inv := conv_conv
  right_inv := conv_conv

section Equiv
variable {α : Type u} [Converse α]

/-- Forward application of `Converse.convEquiv`. -/
@[simp, grind =] lemma convEquiv_apply (x : α) : convEquiv α x = conv x := rfl

/-- Symmetric application of `Converse.convEquiv`. -/
@[simp, grind =] lemma convEquiv_symm_apply (x : α) : (convEquiv α).symm x = conv x := rfl

end Equiv

/-- Canonical converse operation on a symmetric sum `I ⊕ I` swapping `Sum.inl` and `Sum.inr`. -/
instance instSumSelf (I : Type u) : Converse (I ⊕ I) where
  conv := Sum.swap
  conv_conv := Sum.swap_swap

/-- Evaluation of `Converse.conv` on `Sum.inl a : I ⊕ I`. -/
@[simp, grind =] lemma conv_inl {I : Type u} (a : I) :
    conv (Sum.inl a : I ⊕ I) = Sum.inr a := rfl

/-- Evaluation of `Converse.conv` on `Sum.inr a : I ⊕ I`. -/
@[simp, grind =] lemma conv_inr {I : Type u} (a : I) :
    conv (Sum.inr a : I ⊕ I) = Sum.inl a := rfl

/-- Converse involution on `Bool` given by Boolean negation. -/
instance instBool : Converse Bool where
  conv := (!·)
  conv_conv := Bool.not_not

/-- Evaluation of `Converse.conv` on `b : Bool`. -/
@[simp, grind =] lemma conv_bool (b : Bool) : conv b = !b := rfl

end Converse

/-- Polarized countable alphabet $\Sigma = \Sigma^+ \sqcup \Sigma^-$ partitioned into disjoint
forward (`fwd`) and backward (`bwd`) parts swapped by `Converse.conv`. -/
class IsPolarizedAlphabet (α : Type u) [Converse α] (fwd bwd : Set α) : Prop where
  /-- The alphabet is nonempty. -/
  nonempty : Nonempty α
  /-- The alphabet is countable. -/
  countable : Countable α
  /-- The forward and backward parts are disjoint. -/
  disjoint : Disjoint fwd bwd
  /-- Every character belongs to either the forward or backward part. -/
  union_eq : fwd ∪ bwd = Set.univ
  /-- A character lies in `fwd` if and only if its converse lies in `bwd`. -/
  mem_fwd_iff_conv_mem_bwd : ∀ x : α, x ∈ fwd ↔ Converse.conv x ∈ bwd

namespace IsPolarizedAlphabet

section Basic
variable {α : Type u} [Converse α]

/-- Every character lies in `fwd` or in `bwd`. -/
theorem mem_fwd_or_mem_bwd (fwd bwd : Set α) [IsPolarizedAlphabet α fwd bwd] (x : α) :
    x ∈ fwd ∨ x ∈ bwd := by
  have hx : x ∈ fwd ∪ bwd := union_eq (α := α) (fwd := fwd) (bwd := bwd) ▸ Set.mem_univ x
  exact hx

/-- A character lies in `bwd` if and only if its converse lies in `fwd`. -/
theorem mem_bwd_iff_conv_mem_fwd (fwd bwd : Set α) [IsPolarizedAlphabet α fwd bwd] (x : α) :
    x ∈ bwd ↔ Converse.conv x ∈ fwd := by
  rw [mem_fwd_iff_conv_mem_bwd (fwd := fwd) (bwd := bwd), Converse.conv_conv]

/-- A character does not equal its own converse in any polarized alphabet. -/
theorem conv_ne (fwd bwd : Set α) [IsPolarizedAlphabet α fwd bwd] (x : α) :
    Converse.conv x ≠ x := by
  intro h
  rcases mem_fwd_or_mem_bwd fwd bwd x with hx | hx
  · have hb : x ∈ bwd := h ▸ (mem_fwd_iff_conv_mem_bwd (fwd := fwd) (bwd := bwd) x).mp hx
    exact Set.disjoint_left.mp (disjoint (α := α) (fwd := fwd) (bwd := bwd)) hx hb
  · have hf : x ∈ fwd := h ▸ (mem_bwd_iff_conv_mem_fwd fwd bwd x).mp hx
    exact Set.disjoint_left.mp (disjoint (α := α) (fwd := fwd) (bwd := bwd)) hf hx

end Basic

/-- Bijection between the forward part `fwd` and the backward part `bwd` induced by
`Converse.conv`. -/
def fwdEquivBwd (α : Type u) [Converse α] (fwd bwd : Set α)
    [IsPolarizedAlphabet α fwd bwd] : fwd ≃ bwd where
  toFun x := ⟨Converse.conv x.1, (mem_fwd_iff_conv_mem_bwd (fwd := fwd) x.1).mp x.2⟩
  invFun y := ⟨Converse.conv y.1, (mem_bwd_iff_conv_mem_fwd fwd bwd y.1).mp y.2⟩
  left_inv x := Subtype.ext (Converse.conv_conv x.1)
  right_inv y := Subtype.ext (Converse.conv_conv y.1)

/-- Canonical decomposition `α ≃ fwd ⊕ fwd` of any polarized alphabet, matching
`Converse.conv` with `Sum.swap`. -/
noncomputable def equivSum (α : Type u) [Converse α] (fwd bwd : Set α)
    [IsPolarizedAlphabet α fwd bwd] : α ≃ fwd ⊕ fwd where
  toFun x := by
    classical
    exact if hx : x ∈ fwd then .inl ⟨x, hx⟩
      else .inr ⟨Converse.conv x, (mem_bwd_iff_conv_mem_fwd fwd bwd x).mp
        ((mem_fwd_or_mem_bwd fwd bwd x).resolve_left hx)⟩
  invFun
    | .inl x => x.1
    | .inr x => Converse.conv x.1
  left_inv x := by
    classical
    by_cases hx : x ∈ fwd
    · simp [hx]
    · simp [hx]
  right_inv s := by
    classical
    rcases s with x | x
    · simp [x.2]
    · have hnot : Converse.conv x.1 ∉ fwd := fun h ↦
        Set.disjoint_left.mp (disjoint (α := α) (fwd := fwd) (bwd := bwd)) h
          ((mem_fwd_iff_conv_mem_bwd (fwd := fwd) x.1).mp x.2)
      simp [hnot]

/-- `IsPolarizedAlphabet.equivSum` intertwines `Converse.conv` with `Sum.swap`. -/
theorem equivSum_conv (α : Type u) [Converse α] (fwd bwd : Set α)
    [IsPolarizedAlphabet α fwd bwd] (x : α) :
    equivSum α fwd bwd (Converse.conv x) = Sum.swap (equivSum α fwd bwd x) := by
  classical
  by_cases hx : x ∈ fwd
  · have hnot : Converse.conv x ∉ fwd := fun h ↦
      Set.disjoint_left.mp (disjoint (α := α) (fwd := fwd) (bwd := bwd)) h
        ((mem_fwd_iff_conv_mem_bwd (fwd := fwd) x).mp hx)
    simp [equivSum, hx, hnot]
  · have hconv : Converse.conv x ∈ fwd :=
      (mem_bwd_iff_conv_mem_fwd fwd bwd x).mp ((mem_fwd_or_mem_bwd fwd bwd x).resolve_left hx)
    simp [equivSum, hx, hconv]

/-- Every nonempty countable forward character type `I` induces a polarized alphabet on `I ⊕ I`
with forward part `Set.range Sum.inl` and backward part `Set.range Sum.inr`. -/
instance sumSelf (I : Type u) [Nonempty I] [Countable I] :
    IsPolarizedAlphabet (I ⊕ I) (Set.range Sum.inl) (Set.range Sum.inr) where
  nonempty := ⟨Sum.inl (Classical.arbitrary I)⟩
  countable := inferInstance
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
    cases hab
  union_eq := by
    ext (a | a)
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ⟨a, rfl⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr ⟨a, rfl⟩⟩
  mem_fwd_iff_conv_mem_bwd := by
    rintro (a | a)
    · simp
    · simp

end IsPolarizedAlphabet

/-- Two-character polarized alphabet (`Unit ⊕ Unit`) for intuitionistic tense logic
$\mathrm{IK_t}$ with one forward modality and one backward modality. -/
abbrev EwaldAlphabet : Type := Unit ⊕ Unit

/-- Concrete countable polarized alphabet (`ℕ ⊕ ℕ`) with denumerably many forward and backward
characters. -/
abbrev NatAlphabet : Type := ℕ ⊕ ℕ

/-- Concrete `IsPolarizedAlphabet` instantiation for `EwaldAlphabet`. -/
instance instIsPolarizedEwaldAlphabet :
    IsPolarizedAlphabet EwaldAlphabet (Set.range Sum.inl) (Set.range Sum.inr) :=
  IsPolarizedAlphabet.sumSelf Unit

/-- Concrete `IsPolarizedAlphabet` instantiation for `NatAlphabet`. -/
instance instIsPolarizedNatAlphabet :
    IsPolarizedAlphabet NatAlphabet (Set.range Sum.inl) (Set.range Sum.inr) :=
  IsPolarizedAlphabet.sumSelf ℕ

/-! ### Intuitionistic Grammar Formula Syntax -/

/-- Formulas of intuitionistic grammar logic $\mathcal{L}(\Sigma)$ over character alphabet
`α : Type u` and propositional atom type `P : Type v`. -/
inductive GrammarFormula (α : Type u) (P : Type v) : Type (max u v) where
  /-- Propositional atom `p : P`. -/
  | var (p : P) : GrammarFormula α P
  /-- Falsum $\bot$. -/
  | bot : GrammarFormula α P
  /-- Disjunction $A \lor B$. -/
  | or (φ ψ : GrammarFormula α P) : GrammarFormula α P
  /-- Conjunction $A \land B$. -/
  | and (φ ψ : GrammarFormula α P) : GrammarFormula α P
  /-- Intuitionistic implication $A \supset B$. -/
  | imp (φ ψ : GrammarFormula α P) : GrammarFormula α P
  /-- Diamond modality $\langle x \rangle A$ indexed by `x : α`. -/
  | dia (x : α) (φ : GrammarFormula α P) : GrammarFormula α P
  /-- Box modality $[x] A$ indexed by `x : α`. -/
  | box (x : α) (φ : GrammarFormula α P) : GrammarFormula α P
  deriving DecidableEq

namespace GrammarFormula

section Connectives
variable {α : Type u} {P : Type v}

/-- Derived intuitionistic negation ${\sim} A := A \supset \bot$. -/
def neg (φ : GrammarFormula α P) : GrammarFormula α P := imp φ bot

/-- Definitional unfolding of `GrammarFormula.neg`. -/
@[grind =] lemma neg_def (φ : GrammarFormula α P) : φ.neg = imp φ bot := rfl

/-- Derived verum $\top := \bot \supset \bot$. -/
def top : GrammarFormula α P := imp bot bot

/-- Definitional unfolding of `GrammarFormula.top`. -/
@[grind =] lemma top_def : (top : GrammarFormula α P) = imp bot bot := rfl

/-- Derived intuitionistic bi-implication $A \supset\subset B := (A \supset B) \land (B \supset A)$.
-/
def biimp (φ ψ : GrammarFormula α P) : GrammarFormula α P := and (imp φ ψ) (imp ψ φ)

/-- Definitional unfolding of `GrammarFormula.biimp`. -/
@[grind =] lemma biimp_def (φ ψ : GrammarFormula α P) :
    φ.biimp ψ = and (imp φ ψ) (imp ψ φ) := rfl

/-- Default formula `bot` inhabiting `GrammarFormula α P`. -/
instance instInhabited : Inhabited (GrammarFormula α P) := ⟨bot⟩

/-- Falsum `bot` and verum `top` are syntactically distinct. -/
theorem bot_ne_top : (bot : GrammarFormula α P) ≠ top := nofun

/-- Every formula type `GrammarFormula α P` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial (GrammarFormula α P) := ⟨⟨bot, top, bot_ne_top⟩⟩

/-- Iterated diamond prefix $\langle x_1 \rangle \cdots \langle x_n \rangle A$ for a character
list `xs : List α`. -/
def diaSeq : List α → GrammarFormula α P → GrammarFormula α P
  | [], φ => φ
  | x :: xs, φ => dia x (diaSeq xs φ)

/-- Empty diamond prefix acts as the identity. -/
@[simp, grind =] lemma diaSeq_nil (φ : GrammarFormula α P) : diaSeq [] φ = φ := rfl

/-- Cons step of `GrammarFormula.diaSeq`. -/
@[simp, grind =] lemma diaSeq_cons (x : α) (xs : List α) (φ : GrammarFormula α P) :
    diaSeq (x :: xs) φ = dia x (diaSeq xs φ) := rfl

/-- Appending character lists composes `GrammarFormula.diaSeq`. -/
@[simp, grind =] theorem diaSeq_append (xs ys : List α) (φ : GrammarFormula α P) :
    diaSeq (xs ++ ys) φ = diaSeq xs (diaSeq ys φ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Iterated box prefix $[x_1] \cdots [x_n] A$ for a character list `xs : List α`. -/
def boxSeq : List α → GrammarFormula α P → GrammarFormula α P
  | [], φ => φ
  | x :: xs, φ => box x (boxSeq xs φ)

/-- Empty box prefix acts as the identity. -/
@[simp, grind =] lemma boxSeq_nil (φ : GrammarFormula α P) : boxSeq [] φ = φ := rfl

/-- Cons step of `GrammarFormula.boxSeq`. -/
@[simp, grind =] lemma boxSeq_cons (x : α) (xs : List α) (φ : GrammarFormula α P) :
    boxSeq (x :: xs) φ = box x (boxSeq xs φ) := rfl

/-- Appending character lists composes `GrammarFormula.boxSeq`. -/
@[simp, grind =] theorem boxSeq_append (xs ys : List α) (φ : GrammarFormula α P) :
    boxSeq (xs ++ ys) φ = boxSeq xs (boxSeq ys φ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Finite conjunction $\bigwedge L$ of a list of formulas (`[]` maps to `top`). -/
def conjList : List (GrammarFormula α P) → GrammarFormula α P
  | [] => top
  | [φ] => φ
  | φ :: ψ :: rest => and φ (conjList (ψ :: rest))

/-- Empty list conjunction equals `top`. -/
@[simp, grind =] lemma conjList_nil : conjList ([] : List (GrammarFormula α P)) = top := rfl

/-- Singleton list conjunction equals its unique formula. -/
@[simp, grind =] lemma conjList_singleton (φ : GrammarFormula α P) : conjList [φ] = φ := rfl

/-- Two-or-more-element list conjunction unfolds to `and`. -/
@[simp, grind =] lemma conjList_cons_cons (φ ψ : GrammarFormula α P)
    (rest : List (GrammarFormula α P)) :
    conjList (φ :: ψ :: rest) = and φ (conjList (ψ :: rest)) := rfl

/-- Finite disjunction $\bigvee L$ of a list of formulas (`[]` maps to `bot`). -/
def disjList : List (GrammarFormula α P) → GrammarFormula α P
  | [] => bot
  | [φ] => φ
  | φ :: ψ :: rest => or φ (disjList (ψ :: rest))

/-- Empty list disjunction equals `bot`. -/
@[simp, grind =] lemma disjList_nil : disjList ([] : List (GrammarFormula α P)) = bot := rfl

/-- Singleton list disjunction equals its unique formula. -/
@[simp, grind =] lemma disjList_singleton (φ : GrammarFormula α P) : disjList [φ] = φ := rfl

/-- Two-or-more-element list disjunction unfolds to `or`. -/
@[simp, grind =] lemma disjList_cons_cons (φ ψ : GrammarFormula α P)
    (rest : List (GrammarFormula α P)) :
    disjList (φ :: ψ :: rest) = or φ (disjList (ψ :: rest)) := rfl

/-- Finite conjunction $\bigwedge s$ of a `Finset` of formulas via `Finset.toList`. -/
noncomputable def conjFinset (s : Finset (GrammarFormula α P)) : GrammarFormula α P :=
  conjList s.toList

/-- Definitional unfolding of `GrammarFormula.conjFinset`. -/
lemma conjFinset_def (s : Finset (GrammarFormula α P)) :
    conjFinset s = conjList s.toList := rfl

/-- Finite conjunction of the empty finset equals `top`. -/
@[simp, grind =] theorem conjFinset_empty :
    conjFinset (∅ : Finset (GrammarFormula α P)) = top := by
  simp [conjFinset_def]

/-- Finite disjunction $\bigvee s$ of a `Finset` of formulas via `Finset.toList`. -/
noncomputable def disjFinset (s : Finset (GrammarFormula α P)) : GrammarFormula α P :=
  disjList s.toList

/-- Definitional unfolding of `GrammarFormula.disjFinset`. -/
lemma disjFinset_def (s : Finset (GrammarFormula α P)) :
    disjFinset s = disjList s.toList := rfl

/-- Finite disjunction of the empty finset equals `bot`. -/
@[simp, grind =] theorem disjFinset_empty :
    disjFinset (∅ : Finset (GrammarFormula α P)) = bot := by
  simp [disjFinset_def]

end Connectives

/-! ### Variable Renaming, Simultaneous Substitution, and Propositional Lifting -/

section Substitution
variable {α : Type u} {P : Type v} {Q : Type w} {R : Type*}

/-- Functorial renaming of propositional atoms along `f : P → Q`. -/
def map (f : P → Q) : GrammarFormula α P → GrammarFormula α Q
  | var p => var (f p)
  | bot => bot
  | or φ ψ => or (map f φ) (map f ψ)
  | and φ ψ => and (map f φ) (map f ψ)
  | imp φ ψ => imp (map f φ) (map f ψ)
  | dia x φ => dia x (map f φ)
  | box x φ => box x (map f φ)

/-- Variable renaming on `var p`. -/
@[simp, grind =] lemma map_var (f : P → Q) (p : P) :
    (var p : GrammarFormula α P).map f = var (f p) := rfl

/-- Variable renaming fixes `bot`. -/
@[simp, grind =] lemma map_bot (f : P → Q) : (bot : GrammarFormula α P).map f = bot := rfl

/-- Variable renaming commutes with `or`. -/
@[simp, grind =] lemma map_or (f : P → Q) (φ ψ : GrammarFormula α P) :
    (or φ ψ).map f = or (φ.map f) (ψ.map f) := rfl

/-- Variable renaming commutes with `and`. -/
@[simp, grind =] lemma map_and (f : P → Q) (φ ψ : GrammarFormula α P) :
    (and φ ψ).map f = and (φ.map f) (ψ.map f) := rfl

/-- Variable renaming commutes with `imp`. -/
@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : GrammarFormula α P) :
    (imp φ ψ).map f = imp (φ.map f) (ψ.map f) := rfl

/-- Variable renaming commutes with `dia`. -/
@[simp, grind =] lemma map_dia (f : P → Q) (x : α) (φ : GrammarFormula α P) :
    (dia x φ).map f = dia x (φ.map f) := rfl

/-- Variable renaming commutes with `box`. -/
@[simp, grind =] lemma map_box (f : P → Q) (x : α) (φ : GrammarFormula α P) :
    (box x φ).map f = box x (φ.map f) := rfl

/-- Variable renaming fixes `top`. -/
@[simp, grind =] lemma map_top (f : P → Q) : (top : GrammarFormula α P).map f = top := rfl

/-- Variable renaming commutes with `neg`. -/
@[simp, grind =] lemma map_neg (f : P → Q) (φ : GrammarFormula α P) :
    φ.neg.map f = (φ.map f).neg := rfl

/-- Variable renaming commutes with `biimp`. -/
@[simp, grind =] lemma map_biimp (f : P → Q) (φ ψ : GrammarFormula α P) :
    (φ.biimp ψ).map f = (φ.map f).biimp (ψ.map f) := rfl

/-- Variable renaming along `id` is the identity map. -/
@[simp, grind =] theorem map_id (φ : GrammarFormula α P) : φ.map id = φ := by
  induction φ <;> simp [*]

/-- Variable renaming commutes with function composition. -/
@[simp, grind =] theorem map_comp (g : Q → R) (f : P → Q) (φ : GrammarFormula α P) :
    φ.map (g ∘ f) = (φ.map f).map g := by
  induction φ <;> simp [*]

/-- Simultaneous uniform substitution along `σ : P → GrammarFormula α Q`. -/
def bind (σ : P → GrammarFormula α Q) : GrammarFormula α P → GrammarFormula α Q
  | var p => σ p
  | bot => bot
  | or φ ψ => or (bind σ φ) (bind σ ψ)
  | and φ ψ => and (bind σ φ) (bind σ ψ)
  | imp φ ψ => imp (bind σ φ) (bind σ ψ)
  | dia x φ => dia x (bind σ φ)
  | box x φ => box x (bind σ φ)

/-- Simultaneous substitution on `var p`. -/
@[simp, grind =] lemma bind_var (σ : P → GrammarFormula α Q) (p : P) :
    (var p : GrammarFormula α P).bind σ = σ p := rfl

/-- Simultaneous substitution fixes `bot`. -/
@[simp, grind =] lemma bind_bot (σ : P → GrammarFormula α Q) :
    (bot : GrammarFormula α P).bind σ = bot := rfl

/-- Simultaneous substitution commutes with `or`. -/
@[simp, grind =] lemma bind_or (σ : P → GrammarFormula α Q) (φ ψ : GrammarFormula α P) :
    (or φ ψ).bind σ = or (φ.bind σ) (ψ.bind σ) := rfl

/-- Simultaneous substitution commutes with `and`. -/
@[simp, grind =] lemma bind_and (σ : P → GrammarFormula α Q) (φ ψ : GrammarFormula α P) :
    (and φ ψ).bind σ = and (φ.bind σ) (ψ.bind σ) := rfl

/-- Simultaneous substitution commutes with `imp`. -/
@[simp, grind =] lemma bind_imp (σ : P → GrammarFormula α Q) (φ ψ : GrammarFormula α P) :
    (imp φ ψ).bind σ = imp (φ.bind σ) (ψ.bind σ) := rfl

/-- Simultaneous substitution commutes with `dia`. -/
@[simp, grind =] lemma bind_dia (σ : P → GrammarFormula α Q) (x : α) (φ : GrammarFormula α P) :
    (dia x φ).bind σ = dia x (φ.bind σ) := rfl

/-- Simultaneous substitution commutes with `box`. -/
@[simp, grind =] lemma bind_box (σ : P → GrammarFormula α Q) (x : α) (φ : GrammarFormula α P) :
    (box x φ).bind σ = box x (φ.bind σ) := rfl

/-- Simultaneous substitution fixes `top`. -/
@[simp, grind =] lemma bind_top (σ : P → GrammarFormula α Q) :
    (top : GrammarFormula α P).bind σ = top := rfl

/-- Simultaneous substitution commutes with `neg`. -/
@[simp, grind =] lemma bind_neg (σ : P → GrammarFormula α Q) (φ : GrammarFormula α P) :
    φ.neg.bind σ = (φ.bind σ).neg := rfl

/-- Simultaneous substitution commutes with `biimp`. -/
@[simp, grind =] lemma bind_biimp (σ : P → GrammarFormula α Q) (φ ψ : GrammarFormula α P) :
    (φ.biimp ψ).bind σ = (φ.bind σ).biimp (ψ.bind σ) := rfl

/-- Simultaneous substitution commutes with `diaSeq`. -/
@[simp, grind =] theorem bind_diaSeq (σ : P → GrammarFormula α Q) (xs : List α)
    (φ : GrammarFormula α P) :
    (diaSeq xs φ).bind σ = diaSeq xs (φ.bind σ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Simultaneous substitution commutes with `boxSeq`. -/
@[simp, grind =] theorem bind_boxSeq (σ : P → GrammarFormula α Q) (xs : List α)
    (φ : GrammarFormula α P) :
    (boxSeq xs φ).bind σ = boxSeq xs (φ.bind σ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Substituting each variable by itself is the identity map. -/
@[simp, grind =] theorem bind_var_left (φ : GrammarFormula α P) : φ.bind var = φ := by
  induction φ <;> simp [*]

/-- Associativity of simultaneous substitution. -/
@[simp, grind =] theorem bind_bind (σ : P → GrammarFormula α Q) (τ : Q → GrammarFormula α R)
    (φ : GrammarFormula α P) :
    (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by
  induction φ <;> simp [*]

/-- Variable renaming coincides with substituting renamed variables. -/
theorem map_eq_bind (f : P → Q) (φ : GrammarFormula α P) :
    φ.map f = φ.bind (var ∘ f) := by
  induction φ <;> simp [*]

/-- Lifting an intuitionistic propositional formula `θ : IntFormula Q` into `GrammarFormula α P`
along an interpretation `σ : Q → GrammarFormula α P` of its propositional atoms. -/
def liftInt (σ : Q → GrammarFormula α P) : IntFormula Q → GrammarFormula α P
  | .var q => σ q
  | .bot => bot
  | .and θ₁ θ₂ => and (liftInt σ θ₁) (liftInt σ θ₂)
  | .or θ₁ θ₂ => or (liftInt σ θ₁) (liftInt σ θ₂)
  | .imp θ₁ θ₂ => imp (liftInt σ θ₁) (liftInt σ θ₂)

/-- Lifting an atomic `IntFormula` variable evaluates via `σ`. -/
@[simp, grind =] lemma liftInt_var (σ : Q → GrammarFormula α P) (q : Q) :
    liftInt σ (.var q) = σ q := rfl

/-- Lifting `IntFormula.bot` produces `GrammarFormula.bot`. -/
@[simp, grind =] lemma liftInt_bot (σ : Q → GrammarFormula α P) :
    liftInt σ (.bot : IntFormula Q) = bot := rfl

/-- Lifting commutes with conjunction. -/
@[simp, grind =] lemma liftInt_and (σ : Q → GrammarFormula α P) (θ₁ θ₂ : IntFormula Q) :
    liftInt σ (θ₁.and θ₂) = and (liftInt σ θ₁) (liftInt σ θ₂) := rfl

/-- Lifting commutes with disjunction. -/
@[simp, grind =] lemma liftInt_or (σ : Q → GrammarFormula α P) (θ₁ θ₂ : IntFormula Q) :
    liftInt σ (θ₁.or θ₂) = or (liftInt σ θ₁) (liftInt σ θ₂) := rfl

/-- Lifting commutes with implication. -/
@[simp, grind =] lemma liftInt_imp (σ : Q → GrammarFormula α P) (θ₁ θ₂ : IntFormula Q) :
    liftInt σ (θ₁.imp θ₂) = imp (liftInt σ θ₁) (liftInt σ θ₂) := rfl

/-- Lifting sends `IntFormula.top` to `GrammarFormula.top`. -/
@[simp, grind =] lemma liftInt_top (σ : Q → GrammarFormula α P) :
    liftInt σ (IntFormula.top : IntFormula Q) = top := rfl

/-- Lifting commutes with negation. -/
@[simp, grind =] lemma liftInt_neg (σ : Q → GrammarFormula α P) (θ : IntFormula Q) :
    liftInt σ θ.neg = (liftInt σ θ).neg := rfl

/-- Lifting commutes with bi-implication. -/
@[simp, grind =] lemma liftInt_biimp (σ : Q → GrammarFormula α P) (θ₁ θ₂ : IntFormula Q) :
    liftInt σ (θ₁.biimp θ₂) = (liftInt σ θ₁).biimp (liftInt σ θ₂) := rfl

/-- Substitution on a lifted propositional formula commutes with `liftInt`. -/
@[simp, grind =] theorem bind_liftInt (τ : P → GrammarFormula α R)
    (σ : Q → GrammarFormula α P) (θ : IntFormula Q) :
    (liftInt σ θ).bind τ = liftInt (fun q ↦ (σ q).bind τ) θ := by
  induction θ <;> simp [*]

/-- Renaming an `IntFormula` before lifting shifts `σ` by composition. -/
@[simp, grind =] theorem liftInt_map (σ : R → GrammarFormula α P) (f : Q → R)
    (θ : IntFormula Q) :
    liftInt σ (θ.map f) = liftInt (σ ∘ f) θ := by
  induction θ <;> simp [*]

/-- Canonical embedding `IntFormula (GrammarFormula α P) → GrammarFormula α P`. -/
abbrev ofIntFormula : IntFormula (GrammarFormula α P) → GrammarFormula α P := liftInt id

end Substitution

end GrammarFormula

/-! ### Extension Axiom Schemas: Seriality and Intuitionistic Path Axioms -/

/-- Extension axiom schemas over alphabet `α`: seriality axioms $\mathrm{D}_x$ and intuitionistic
path axioms $\mathrm{IPA}$ indexed by `xs : List α` and target `x : α`. -/
inductive GrammarAxiom (α : Type u) : Type u where
  /-- Seriality axiom schema $\mathrm{D}_x : [x] A \supset \langle x \rangle A$. -/
  | serial (x : α) : GrammarAxiom α
  /-- Intuitionistic path axiom schema $\mathrm{IPA}(x_1, \dots, x_n; x)$. -/
  | ipa (xs : List α) (x : α) : GrammarAxiom α
  deriving DecidableEq

namespace GrammarAxiom

section Schemas
variable {α : Type u} {P : Type v}

/-- Reflexivity axiom schema $\mathrm{T}_x := \mathrm{IPA}([]; x)$. -/
def T (x : α) : GrammarAxiom α := ipa [] x

/-- Transitivity axiom schema $\mathrm{4}_x := \mathrm{IPA}([x, x]; x)$. -/
def four (x : α) : GrammarAxiom α := ipa [x, x] x

/-- Symmetry axiom schema $\mathrm{B}_x := \mathrm{IPA}([\overline{x}]; x)$. -/
def B [Converse α] (x : α) : GrammarAxiom α := ipa [Converse.conv x] x

/-- Euclidean axiom schema $\mathrm{5}_x := \mathrm{IPA}([\overline{x}, x]; x)$. -/
def five [Converse α] (x : α) : GrammarAxiom α := ipa [Converse.conv x, x] x

/-- Concrete formula instance of an extension axiom schema `ax : GrammarAxiom α` at formula
`φ : GrammarFormula α P`. -/
def formula : GrammarAxiom α → GrammarFormula α P → GrammarFormula α P
  | serial x, φ => (GrammarFormula.box x φ).imp (GrammarFormula.dia x φ)
  | ipa xs x, φ =>
      ((GrammarFormula.diaSeq xs φ).imp (GrammarFormula.dia x φ)).and
        ((GrammarFormula.box x φ).imp (GrammarFormula.boxSeq xs φ))

/-- Formula instance of $\mathrm{D}_x$ is $[x]\varphi \supset \langle x \rangle \varphi$. -/
@[simp, grind =] lemma formula_serial (x : α) (φ : GrammarFormula α P) :
    (serial x).formula φ = (GrammarFormula.box x φ).imp (GrammarFormula.dia x φ) := rfl

/-- Formula instance of $\mathrm{IPA}(xs; x)$ is
$(\langle xs \rangle \varphi \supset \langle x \rangle \varphi) \land
([x]\varphi \supset [xs]\varphi)$. -/
@[simp, grind =] lemma formula_ipa (xs : List α) (x : α) (φ : GrammarFormula α P) :
    (ipa xs x).formula φ =
      ((GrammarFormula.diaSeq xs φ).imp (GrammarFormula.dia x φ)).and
        ((GrammarFormula.box x φ).imp (GrammarFormula.boxSeq xs φ)) := rfl

/-- Formula instance of $\mathrm{T}_x$ is $(\varphi \supset \langle x \rangle \varphi) \land
([x]\varphi \supset \varphi)$. -/
@[simp, grind =] lemma formula_T (x : α) (φ : GrammarFormula α P) :
    (T x).formula φ = (φ.imp (GrammarFormula.dia x φ)).and ((GrammarFormula.box x φ).imp φ) := rfl

/-- Formula instance of $\mathrm{4}_x$ is $(\langle x \rangle \langle x \rangle \varphi \supset
\langle x \rangle \varphi) \land ([x]\varphi \supset [x][x]\varphi)$. -/
@[simp, grind =] lemma formula_four (x : α) (φ : GrammarFormula α P) :
    (four x).formula φ =
      ((GrammarFormula.dia x (GrammarFormula.dia x φ)).imp (GrammarFormula.dia x φ)).and
        ((GrammarFormula.box x φ).imp (GrammarFormula.box x (GrammarFormula.box x φ))) := rfl

/-- Formula instance of $\mathrm{B}_x$ is $(\langle \overline{x} \rangle \varphi \supset
\langle x \rangle \varphi) \land ([x]\varphi \supset [\overline{x}]\varphi)$. -/
@[simp, grind =] lemma formula_B [Converse α] (x : α) (φ : GrammarFormula α P) :
    (B x).formula φ =
      ((GrammarFormula.dia (Converse.conv x) φ).imp (GrammarFormula.dia x φ)).and
        ((GrammarFormula.box x φ).imp (GrammarFormula.box (Converse.conv x) φ)) := rfl

/-- Formula instance of $\mathrm{5}_x$ is $(\langle \overline{x} \rangle \langle x \rangle \varphi
\supset \langle x \rangle \varphi) \land ([x]\varphi \supset [\overline{x}][x]\varphi)$. -/
@[simp, grind =] lemma formula_five [Converse α] (x : α) (φ : GrammarFormula α P) :
    (five x).formula φ =
      ((GrammarFormula.dia (Converse.conv x) (GrammarFormula.dia x φ)).imp
        (GrammarFormula.dia x φ)).and
        ((GrammarFormula.box x φ).imp
          (GrammarFormula.box (Converse.conv x) (GrammarFormula.box x φ))) := rfl

/-- Simultaneous substitution commutes with `GrammarAxiom.formula`. -/
@[simp, grind =] theorem bind_formula {Q : Type w} (σ : P → GrammarFormula α Q)
    (ax : GrammarAxiom α) (φ : GrammarFormula α P) :
    (ax.formula φ).bind σ = ax.formula (φ.bind σ) := by
  cases ax <;> simp

end Schemas

end GrammarAxiom

end Papers.arxiv_2110_00798
