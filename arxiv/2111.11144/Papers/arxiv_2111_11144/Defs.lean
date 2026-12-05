module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan van Hulst, "A Complete Axiom System
   for 1-Free Kleene Star Expressions under Bisimilarity: An Elementary Proof",
   arXiv:2111.11144, https://arxiv.org/abs/2111.11144. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Logic.Relation

/-!
# Core Definitions for 1-Free Kleene Star Expressions under Bisimilarity

This module defines the syntax, operational semantics, bisimilarity, axiom system, star-nesting
depth, and multi-step reduction relations for 1-free binary Kleene star expressions, following
Sections 2–6 of Allan van Hulst, *A Complete Axiom System for 1-Free Kleene Star Expressions
under Bisimilarity: An Elementary Proof* (`arXiv:2111.11144`).

Bisimilarity is defined directly via the canonical labelled transition system framework
`Cslib.LTS` and `Cslib.LTS.HomBisimilarity`, using a termination tick label `none : Option A`
on `Value.term` (so that termination is observed identically to condition (1) of Section 2).

## Main definitions

- `Term`: 1-free binary Kleene star process terms over an arbitrary action type `A`.
- `Value`: states `T ∪ {√}` consisting of either termination (`term`) or an embedded term (`emb`).
- `Step`: operational semantics transition relation `u -(a)-> v` on `Value A`.
- `processLTS`: the canonical `Cslib.LTS (Value A) (Option A)` encoding `Step` and termination.
- `Bisim`: bisimilarity on `Value A`, defined as `Cslib.LTS.HomBisimilarity (processLTS A)`.
- `Ax`: the Grabmayer–Fokkink axiom system (`B1`–`B7`, `BKS1`, `BKS2`, `RSP`) closed under
  equivalence and congruence.
- `starDepth`: star-nesting depth `d(p)` of a process term.
- `MultiStep`, `PlusStep`: zero-or-more and one-or-more action transition closures on `Term A`.
- `Teq`: termination-or-axiomatically-equal relation on `Value A`.
- `multV`: right multiplication `V × T → V` lifting sequential composition to `Value A`.
-/

public section

namespace Papers.arxiv_2111_11144

universe u

/-- 1-free process terms with deadlock `0`, atomic actions `a ∈ A`, non-deterministic choice `+`,
sequential composition `·`, and binary Kleene star `p * q` (Section 2). -/
inductive Term (A : Type u) : Type u where
  /-- Deadlock process `0` exhibiting no transitions. -/
  | zero : Term A
  /-- Atomic action `a ∈ A` performing `a` and terminating. -/
  | act (a : A) : Term A
  /-- Non-deterministic choice `p + q`. -/
  | plus (p q : Term A) : Term A
  /-- Sequential composition `p · q`. -/
  | mult (p q : Term A) : Term A
  /-- Binary Kleene star `p * q` (zero or more iterations of `p`, optionally followed by `q`). -/
  | star (p q : Term A) : Term A
  deriving DecidableEq

/-- Process states `V = T ∪ {√}` consisting of successful termination `term` or an embedded
process term `emb p` (Section 2). -/
inductive Value (A : Type u) : Type u where
  /-- Successful termination symbol `√`. -/
  | term : Value A
  /-- Embedding of a process term `p ∈ T` into `V`. -/
  | emb (p : Term A) : Value A
  deriving DecidableEq

/-- Operational semantics transition relation `⟶ ⊆ V × A × V` for 1-free binary Kleene star
expressions (Section 2). -/
inductive Step {A : Type u} : Value A → A → Value A → Prop where
  /-- Atomic action step `a -(a)-> √`. -/
  | act (a : A) : Step (.emb (.act a)) a .term
  /-- Left branch of choice: `p -(a)-> v` implies `p + q -(a)-> v`. -/
  | plus_left {p q : Term A} {a : A} {v : Value A} :
      Step (.emb p) a v → Step (.emb (.plus p q)) a v
  /-- Right branch of choice: `q -(a)-> v` implies `p + q -(a)-> v`. -/
  | plus_right {p q : Term A} {a : A} {v : Value A} :
      Step (.emb q) a v → Step (.emb (.plus p q)) a v
  /-- Sequential composition continuing in the left operand:
  `p -(a)-> p'` implies `p · q -(a)-> p' · q`. -/
  | mult_left {p q p' : Term A} {a : A} :
      Step (.emb p) a (.emb p') → Step (.emb (.mult p q)) a (.emb (.mult p' q))
  /-- Sequential composition upon left termination:
  `p -(a)-> √` implies `p · q -(a)-> q`. -/
  | mult_term {p q : Term A} {a : A} :
      Step (.emb p) a .term → Step (.emb (.mult p q)) a (.emb q)
  /-- Binary star continuing inside an iteration:
  `p -(a)-> p'` implies `p * q -(a)-> p' · (p * q)`. -/
  | star_left {p q p' : Term A} {a : A} :
      Step (.emb p) a (.emb p') → Step (.emb (.star p q)) a (.emb (.mult p' (.star p q)))
  /-- Binary star finishing one iteration:
  `p -(a)-> √` implies `p * q -(a)-> p * q`. -/
  | star_term {p q : Term A} {a : A} :
      Step (.emb p) a .term → Step (.emb (.star p q)) a (.emb (.star p q))
  /-- Binary star exiting to the right operand:
  `q -(a)-> v` implies `p * q -(a)-> v`. -/
  | star_right {p q : Term A} {a : A} {v : Value A} :
      Step (.emb q) a v → Step (.emb (.star p q)) a v

/-- Right multiplication `mult : V × T → V` lifting sequential composition to `Value A`
(Section 6): `mult √ q = emb q` and `mult (emb p) q = emb (p · q)`. -/
@[expose] def multV {A : Type u} : Value A → Term A → Value A
  | .term, q => .emb q
  | .emb p, q => .emb (.mult p q)

/-- Underlying term of `multV u q`, returning `q` for `u = √` and `p · q` for `u = emb p`. -/
@[expose] def multTerm {A : Type u} : Value A → Term A → Term A
  | .term, q => q
  | .emb p, q => .mult p q

/-- `multV u q` is always an embedded term `emb (multTerm u q)`. -/
@[simp]
theorem multV_eq_emb {A : Type u} (u : Value A) (q : Term A) :
    multV u q = .emb (multTerm u q) := by
  cases u <;> rfl

/-! ### Step Inversion Lemmas -/

section StepAPI

variable {A : Type u} {p q : Term A} {a b : A} {u v : Value A}

/-- Termination `√` has no outgoing transitions. -/
@[simp]
theorem not_step_term : ¬ Step (.term : Value A) a v := by
  intro h
  cases h

/-- Deadlock `0` has no outgoing transitions. -/
@[simp]
theorem not_step_zero : ¬ Step (.emb (.zero : Term A)) a v := by
  intro h
  cases h

/-- Transitions from an atomic action `act b`. -/
theorem step_act_iff : Step (.emb (.act b)) a v ↔ a = b ∧ v = .term := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .act a

/-- Transitions from a choice `p + q`. -/
theorem step_plus_iff :
    Step (.emb (.plus p q)) a v ↔ Step (.emb p) a v ∨ Step (.emb q) a v := by
  constructor
  · intro h
    cases h with
    | plus_left hp => exact .inl hp
    | plus_right hq => exact .inr hq
  · rintro (hp | hq)
    · exact .plus_left hp
    · exact .plus_right hq

/-- Transitions from a sequential composition `p · q`. -/
theorem step_mult_iff :
    Step (.emb (.mult p q)) a v ↔
      (∃ p', Step (.emb p) a (.emb p') ∧ v = .emb (.mult p' q)) ∨
      (Step (.emb p) a .term ∧ v = .emb q) := by
  constructor
  · intro h
    cases h with
    | mult_left hp => exact .inl ⟨_, hp, rfl⟩
    | mult_term hp => exact .inr ⟨hp, rfl⟩
  · rintro (⟨p', hp, rfl⟩ | ⟨hp, rfl⟩)
    · exact .mult_left hp
    · exact .mult_term hp

/-- Compact transition characterization for `p · q` using `multV`. -/
theorem step_mult_iff_multV :
    Step (.emb (.mult p q)) a v ↔ ∃ u, Step (.emb p) a u ∧ v = multV u q := by
  rw [step_mult_iff]
  constructor
  · rintro (⟨p', hp, rfl⟩ | ⟨hp, rfl⟩)
    · exact ⟨.emb p', hp, rfl⟩
    · exact ⟨.term, hp, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    cases u with
    | term => exact .inr ⟨hu, rfl⟩
    | emb p' => exact .inl ⟨p', hu, rfl⟩

/-- Sequential composition never transitions directly to `√`. -/
@[simp]
theorem not_step_mult_term : ¬ Step (.emb (.mult p q)) a .term := by
  intro h
  cases h

/-- Transitions from a binary Kleene star `p * q`. -/
theorem step_star_iff :
    Step (.emb (.star p q)) a v ↔
      (∃ p', Step (.emb p) a (.emb p') ∧ v = .emb (.mult p' (.star p q))) ∨
      (Step (.emb p) a .term ∧ v = .emb (.star p q)) ∨
      Step (.emb q) a v := by
  constructor
  · intro h
    cases h with
    | star_left hp => exact .inl ⟨_, hp, rfl⟩
    | star_term hp => exact .inr (.inl ⟨hp, rfl⟩)
    | star_right hq => exact .inr (.inr hq)
  · rintro (⟨p', hp, rfl⟩ | ⟨hp, rfl⟩ | hq)
    · exact .star_left hp
    · exact .star_term hp
    · exact .star_right hq

/-- Compact transition characterization for `p * q` using `multV`. -/
theorem step_star_iff_multV :
    Step (.emb (.star p q)) a v ↔
      (∃ u, Step (.emb p) a u ∧ v = multV u (.star p q)) ∨ Step (.emb q) a v := by
  rw [step_star_iff]
  constructor
  · rintro (⟨p', hp, rfl⟩ | ⟨hp, rfl⟩ | hq)
    · exact .inl ⟨.emb p', hp, rfl⟩
    · exact .inl ⟨.term, hp, rfl⟩
    · exact .inr hq
  · rintro (⟨u, hu, rfl⟩ | hq)
    · cases u with
      | term => exact .inr (.inl ⟨hu, rfl⟩)
      | emb p' => exact .inl ⟨p', hu, rfl⟩
    · exact .inr (.inr hq)

/-- Every `multV` image of a transition of `p` is a transition of `p · q`. -/
theorem step_mult_of_step (h : Step (.emb p) a u) :
    Step (.emb (.mult p q)) a (multV u q) :=
  step_mult_iff_multV.mpr ⟨u, h, rfl⟩

end StepAPI

/-! ### Labelled Transition System and Bisimilarity (via `Cslib.LTS`) -/

/-- Canonical `Cslib.LTS` for 1-free Kleene star expressions over `A`:
labels `some a` encode `Step u a v`, while `none` encodes a self-loop on `Value.term` so that
bisimilarity in `processLTS A` matches termination equivalence (`x = √ ↔ y = √`) exactly. -/
def processLTS (A : Type u) : Cslib.LTS (Value A) (Option A) where
  Tr u l v :=
    match l with
    | some a => Step u a v
    | none => u = .term ∧ v = .term

/-- Transition on `processLTS A` with an action label `some a`. -/
@[simp]
theorem processLTS_tr_some {A : Type u} {u v : Value A} {a : A} :
    (processLTS A).Tr u (some a) v ↔ Step u a v :=
  Iff.rfl

/-- Transition on `processLTS A` with the termination tick label `none`. -/
@[simp]
theorem processLTS_tr_none {A : Type u} {u v : Value A} :
    (processLTS A).Tr u none v ↔ u = .term ∧ v = .term :=
  Iff.rfl

/-- Bisimulation relation on `Value A` following Section 2 conditions (1)–(3). -/
def IsBisimulation {A : Type u} (R : Value A → Value A → Prop) : Prop :=
  ∀ x y, R x y →
    (x = .term ↔ y = .term) ∧
    (∀ a x', Step x a x' → ∃ y', Step y a y' ∧ R x' y') ∧
    (∀ a y', Step y a y' → ∃ x', Step x a x' ∧ R x' y')

/-- Bisimilarity `u ↔_b v` on `Value A`, defined directly via `Cslib.LTS.HomBisimilarity`. -/
def Bisim {A : Type u} (u v : Value A) : Prop :=
  Cslib.LTS.HomBisimilarity (processLTS A) u v

/-- A relation satisfies the Section 2 bisimulation conditions iff it is a homogeneous
`Cslib.LTS.IsBisimulation` for `processLTS A`. -/
theorem isBisimulation_iff_lts {A : Type u} {R : Value A → Value A → Prop} :
    IsBisimulation R ↔ Cslib.LTS.IsHomBisimulation (processLTS A) R := by
  constructor
  · intro hR x y hxy l
    obtain ⟨hterm, hfwd, hbwd⟩ := hR x y hxy
    cases l with
    | none =>
      constructor
      · rintro x' ⟨rfl, rfl⟩
        exact ⟨.term, ⟨hterm.mp rfl, rfl⟩, by simpa [hterm.mp rfl] using hxy⟩
      · rintro y' ⟨rfl, rfl⟩
        exact ⟨.term, ⟨hterm.mpr rfl, rfl⟩, by simpa [hterm.mpr rfl] using hxy⟩
    | some a =>
      exact ⟨hfwd a, hbwd a⟩
  · intro hR x y hxy
    refine ⟨?_, fun a => (hR hxy (some a)).1, fun a => (hR hxy (some a)).2⟩
    constructor
    · intro hx
      subst hx
      obtain ⟨y', ⟨hy, _⟩, _⟩ := (hR hxy none).1 .term ⟨rfl, rfl⟩
      exact hy
    · intro hy
      subst hy
      obtain ⟨x', ⟨hx, _⟩, _⟩ := (hR hxy none).2 .term ⟨rfl, rfl⟩
      exact hx

/-- Exact 1:1 characterization of `Bisim` matching Section 2 (conditions 1–3). -/
theorem bisim_iff {A : Type u} {u v : Value A} :
    Bisim u v ↔ ∃ R : Value A → Value A → Prop, R u v ∧ IsBisimulation R := by
  constructor
  · rintro ⟨R, hRuv, hR⟩
    exact ⟨R, hRuv, isBisimulation_iff_lts.mpr hR⟩
  · rintro ⟨R, hRuv, hR⟩
    exact ⟨R, hRuv, isBisimulation_iff_lts.mp hR⟩

section BisimAPI

variable {A : Type u}

/-- Bisimilarity is reflexive. -/
@[refl]
theorem Bisim.refl (u : Value A) : Bisim u u :=
  Cslib.LTS.HomBisimilarity.refl u

/-- Bisimilarity is symmetric. -/
@[symm]
theorem Bisim.symm {u v : Value A} (h : Bisim u v) : Bisim v u :=
  Cslib.LTS.Bisimilarity.symm h

/-- Bisimilarity is transitive. -/
theorem Bisim.trans {u v w : Value A} (h₁ : Bisim u v) (h₂ : Bisim v w) : Bisim u w :=
  Cslib.LTS.Bisimilarity.trans h₁ h₂

/-- `calc` transitivity support for `Bisim`. -/
instance instTransBisim : Trans (Bisim (A := A)) (Bisim (A := A)) (Bisim (A := A)) where
  trans := Bisim.trans

/-- Construct `IsBisimulation R` from the three Section 2 conditions. -/
theorem IsBisimulation.mk {A : Type u} {R : Value A → Value A → Prop}
    (h : ∀ x y, R x y →
      (x = .term ↔ y = .term) ∧
      (∀ a x', Step x a x' → ∃ y', Step y a y' ∧ R x' y') ∧
      (∀ a y', Step y a y' → ∃ x', Step x a x' ∧ R x' y')) :
    IsBisimulation R :=
  h

/-- Construct a bisimilarity proof from a Section 2 bisimulation relation. -/
theorem Bisim.of_rel {R : Value A → Value A → Prop} {u v : Value A}
    (huv : R u v) (hR : IsBisimulation R) : Bisim u v :=
  bisim_iff.mpr ⟨R, huv, hR⟩

/-- Bisimilar values agree on termination (`u = √ ↔ v = √`). -/
theorem Bisim.term_iff {u v : Value A} (h : Bisim u v) : u = .term ↔ v = .term := by
  obtain ⟨R, huv, hR⟩ := bisim_iff.mp h
  exact (hR u v huv).1

/-- A state bisimilar to an embedded term is itself an embedded term. -/
theorem Bisim.eq_emb_of_emb_left {p : Term A} {v : Value A} (h : Bisim (.emb p) v) :
    ∃ q : Term A, v = .emb q := by
  cases v with
  | term =>
    have hc : Value.emb p = .term := h.term_iff.mpr rfl
    cases hc
  | emb q => exact ⟨q, rfl⟩

/-- A state bisimilar on the left to an embedded term is itself an embedded term. -/
theorem Bisim.eq_emb_of_emb_right {u : Value A} {q : Term A} (h : Bisim u (.emb q)) :
    ∃ p : Term A, u = .emb p :=
  h.symm.eq_emb_of_emb_left

/-- Forward simulation step for `Bisim`. -/
theorem Bisim.follow_fst {u v u' : Value A} {a : A}
    (h : Bisim u v) (hs : Step u a u') : ∃ v', Step v a v' ∧ Bisim u' v' :=
  Cslib.LTS.Bisimilarity.follow_fst h (processLTS_tr_some.mpr hs)

/-- Backward simulation step for `Bisim`. -/
theorem Bisim.follow_snd {u v v' : Value A} {a : A}
    (h : Bisim u v) (hs : Step v a v') : ∃ u', Step u a u' ∧ Bisim u' v' :=
  Cslib.LTS.Bisimilarity.follow_snd h (processLTS_tr_some.mpr hs)

/-- Construct a bisimilarity proof from a relation `R` whose steps land in `R ∪ Bisim`. -/
theorem Bisim.of_rel_up_to {R : Value A → Value A → Prop} {u v : Value A}
    (huv : R u v)
    (hR : ∀ x y, R x y →
      (x = .term ↔ y = .term) ∧
      (∀ a x', Step x a x' → ∃ y', Step y a y' ∧ (R x' y' ∨ Bisim x' y')) ∧
      (∀ a y', Step y a y' → ∃ x', Step x a x' ∧ (R x' y' ∨ Bisim x' y'))) :
    Bisim u v := by
  refine Bisim.of_rel (R := fun x y ↦ R x y ∨ Bisim x y) (.inl huv) (IsBisimulation.mk ?_)
  intro x y hxy
  rcases hxy with hr | hb
  · exact hR x y hr
  · refine ⟨Bisim.term_iff hb, ?_, ?_⟩
    · intro a x' hx'
      obtain ⟨y', hy', hbis⟩ := Bisim.follow_fst hb hx'
      exact ⟨y', hy', .inr hbis⟩
    · intro a y' hy'
      obtain ⟨x', hx', hbis⟩ := Bisim.follow_snd hb hy'
      exact ⟨x', hx', .inr hbis⟩

/-- `Bisim` itself is a Section 2 bisimulation. -/
theorem bisim_isBisimulation : IsBisimulation (Bisim (A := A)) :=
  isBisimulation_iff_lts.mpr (Cslib.LTS.Bisimilarity.isBisimulation (processLTS A) (processLTS A))

end BisimAPI

/-! ### Axiom System `Ax` (Section 2 & Section 7) -/

/-- Axiomatic equality `p = q` for 1-free binary Kleene star expressions, generated by
`B1`–`B7`, `BKS1`, `BKS2`, `RSP`, equivalence rules, and congruence rules (Sections 2 and 7). -/
inductive Ax {A : Type u} : Term A → Term A → Prop where
  /-- Reflexivity `x = x`. -/
  | refl (x : Term A) : Ax x x
  /-- Symmetry `x = y → y = x`. -/
  | symm {x y : Term A} : Ax x y → Ax y x
  /-- Transitivity `x = y → y = z → x = z`. -/
  | trans {x y z : Term A} : Ax x y → Ax y z → Ax x z
  /-- Congruence for `+`. -/
  | comp_plus {w x y z : Term A} : Ax w y → Ax x z → Ax (.plus w x) (.plus y z)
  /-- Congruence for `·`. -/
  | comp_mult {w x y z : Term A} : Ax w y → Ax x z → Ax (.mult w x) (.mult y z)
  /-- Congruence for binary Kleene star `*`. -/
  | comp_star {w x y z : Term A} : Ax w y → Ax x z → Ax (.star w x) (.star y z)
  /-- `(B1)`: commutativity of `+`, `x + y = y + x`. -/
  | B1 (x y : Term A) : Ax (.plus x y) (.plus y x)
  /-- `(B2)`: associativity of `+`, `(x + y) + z = x + (y + z)`. -/
  | B2 (x y z : Term A) : Ax (.plus (.plus x y) z) (.plus x (.plus y z))
  /-- `(B3)`: idempotence of `+`, `x + x = x`. -/
  | B3 (x : Term A) : Ax (.plus x x) x
  /-- `(B4)`: right distributivity, `(x + y) · z = x · z + y · z`. -/
  | B4 (x y z : Term A) : Ax (.mult (.plus x y) z) (.plus (.mult x z) (.mult y z))
  /-- `(B5)`: associativity of `·`, `(x · y) · z = x · (y · z)`. -/
  | B5 (x y z : Term A) : Ax (.mult (.mult x y) z) (.mult x (.mult y z))
  /-- `(B6)`: right identity of `0` for `+`, `x + 0 = x`. -/
  | B6 (x : Term A) : Ax (.plus x .zero) x
  /-- `(B7)`: left annihilation of `0` for `·`, `0 · x = 0`. -/
  | B7 (x : Term A) : Ax (.mult .zero x) .zero
  /-- `(BKS1)`: unfolding of binary Kleene star, `x · (x * y) + y = x * y`. -/
  | BKS1 (x y : Term A) : Ax (.plus (.mult x (.star x y)) y) (.star x y)
  /-- `(BKS2)`: right distribution into binary Kleene star, `(x * y) · z = x * (y · z)`. -/
  | BKS2 (x y z : Term A) : Ax (.mult (.star x y) z) (.star x (.mult y z))
  /-- `(RSP)`: recursive specification principle, `x = y · x + z → x = y * z`. -/
  | RSP {x y z : Term A} : Ax x (.plus (.mult y x) z) → Ax x (.star y z)

section AxAPI

variable {A : Type u}

/-- `calc` transitivity support for `Ax`. -/
instance instTransAx : Trans (Ax (A := A)) (Ax (A := A)) (Ax (A := A)) where
  trans := Ax.trans

/-- `Ax` is an equivalence relation on `Term A`. -/
theorem ax_equivalence : Equivalence (Ax (A := A)) where
  refl := Ax.refl
  symm := Ax.symm
  trans := Ax.trans

/-- Left identity of `0` for `+`: `0 + x = x`. -/
theorem ax_zero_plus (x : Term A) : Ax (.plus .zero x) x :=
  (Ax.B1 .zero x).trans (Ax.B6 x)

/-- Left congruence for `+`. -/
theorem ax_plus_left {x y : Term A} (z : Term A) (h : Ax x y) : Ax (.plus x z) (.plus y z) :=
  Ax.comp_plus h (Ax.refl z)

/-- Right congruence for `+`. -/
theorem ax_plus_right (x : Term A) {y z : Term A} (h : Ax y z) : Ax (.plus x y) (.plus x z) :=
  Ax.comp_plus (Ax.refl x) h

/-- Left congruence for `·`. -/
theorem ax_mult_left {x y : Term A} (z : Term A) (h : Ax x y) : Ax (.mult x z) (.mult y z) :=
  Ax.comp_mult h (Ax.refl z)

/-- Right congruence for `·`. -/
theorem ax_mult_right (x : Term A) {y z : Term A} (h : Ax y z) : Ax (.mult x y) (.mult x z) :=
  Ax.comp_mult (Ax.refl x) h

/-- Four-way interchange for `+`: `(w + x) + (y + z) = (w + y) + (x + z)`. -/
theorem ax_plus_interchange (w x y z : Term A) :
    Ax (.plus (.plus w x) (.plus y z)) (.plus (.plus w y) (.plus x z)) :=
  (Ax.B2 w x (.plus y z)).trans <|
    (ax_plus_right w (Ax.symm (Ax.B2 x y z))).trans <|
      (ax_plus_right w (ax_plus_left z (Ax.B1 x y))).trans <|
        (ax_plus_right w (Ax.B2 y x z)).trans (Ax.symm (Ax.B2 w y (.plus x z)))

/-- Absorbing a repeated summand at the right: `(x + y) + y = x + y`. -/
theorem ax_plus_absorb_right (x y : Term A) : Ax (.plus (.plus x y) y) (.plus x y) :=
  (Ax.B2 x y y).trans (ax_plus_right x (Ax.B3 y))

/-- Unfolding `(x * y) · z = x · ((x * y) · z) + y · z`. -/
theorem ax_star_mult_unfold (x y z : Term A) :
    Ax (.mult (.star x y) z) (.plus (.mult x (.mult (.star x y) z)) (.mult y z)) :=
  (ax_mult_left z (Ax.symm (Ax.BKS1 x y))).trans <|
    (Ax.B4 (.mult x (.star x y)) y z).trans (ax_plus_left (.mult y z) (Ax.B5 x (.star x y) z))

/-- `(x * 0) · y = x * 0` for all `x, y ∈ T`. -/
theorem ax_star_zero_mult (x y : Term A) : Ax (.mult (.star x .zero) y) (.star x .zero) :=
  (Ax.BKS2 x .zero y).trans (Ax.comp_star (Ax.refl x) (Ax.B7 y))

/-- Denesting `(x * y) * 0 = (x + y) * 0`. -/
theorem ax_star_star_zero (x y : Term A) :
    Ax (.star (.star x y) .zero) (.star (.plus x y) .zero) := by
  apply Ax.symm
  apply Ax.RSP
  have h1 : Ax (.star (.plus x y) .zero)
      (.plus (.mult x (.star (.plus x y) .zero)) (.mult y (.star (.plus x y) .zero))) :=
    (Ax.symm (Ax.BKS1 (.plus x y) .zero)).trans <|
      (Ax.B6 _).trans (Ax.B4 x y (.star (.plus x y) .zero))
  have h2 : Ax (.star (.plus x y) .zero) (.star x (.mult y (.star (.plus x y) .zero))) :=
    Ax.RSP h1
  exact h2.trans ((Ax.symm (Ax.BKS2 x y _)).trans (Ax.symm (Ax.B6 _)))

end AxAPI

/-! ### Termination-or-Axiomatically-Equal (`Teq`, Section 4) -/

/-- The relation `teq(u, v)` on `V`: true for `(√, √)`, equal to `Ax p q` for `(emb p, emb q)`,
and false otherwise (Section 4). -/
@[expose] def Teq {A : Type u} : Value A → Value A → Prop
  | .term, .term => True
  | .emb p, .emb q => Ax p q
  | _, _ => False

section TeqAPI

variable {A : Type u}

/-- `Teq` is reflexive. -/
@[refl]
theorem Teq.refl : ∀ u : Value A, Teq u u
  | .term => trivial
  | .emb p => Ax.refl p

/-- `Teq` is symmetric. -/
@[symm]
theorem Teq.symm {u v : Value A} : Teq u v → Teq v u := by
  cases u <;> cases v
  · intro _; trivial
  · intro h; exact h
  · intro h; exact h
  · exact Ax.symm

/-- `Teq` is transitive. -/
theorem Teq.trans {u v w : Value A} : Teq u v → Teq v w → Teq u w := by
  cases u <;> cases v <;> cases w <;> intro h₁ h₂
  · trivial
  · exact h₂
  · exact False.elim h₁
  · exact False.elim h₁
  · exact False.elim h₁
  · exact False.elim h₁
  · exact False.elim h₂
  · exact Ax.trans h₁ h₂

end TeqAPI

/-! ### Star-Nesting Depth `d` (Section 5) -/

/-- Star-nesting depth `d(p)` of a process term (Section 5):
`d(0) = d(a) = 0`, `d(p₁ + p₂) = d(p₁ · p₂) = max(d(p₁), d(p₂))`,
`d(p₁ * p₂) = max(1 + d(p₁), d(p₂))`. -/
@[expose] def starDepth {A : Type u} : Term A → ℕ
  | .zero => 0
  | .act _ => 0
  | .plus p₁ p₂ => max (starDepth p₁) (starDepth p₂)
  | .mult p₁ p₂ => max (starDepth p₁) (starDepth p₂)
  | .star p₁ p₂ => max (1 + starDepth p₁) (starDepth p₂)

/-- `starDepth 0 = 0`. -/
@[simp]
theorem starDepth_zero {A : Type u} : starDepth (.zero : Term A) = 0 := rfl

/-- `starDepth (act a) = 0`. -/
@[simp]
theorem starDepth_act {A : Type u} (a : A) : starDepth (.act a) = 0 := rfl

/-- `starDepth (p₁ + p₂) = max (starDepth p₁) (starDepth p₂)`. -/
@[simp]
theorem starDepth_plus {A : Type u} (p₁ p₂ : Term A) :
    starDepth (.plus p₁ p₂) = max (starDepth p₁) (starDepth p₂) := rfl

/-- `starDepth (p₁ · p₂) = max (starDepth p₁) (starDepth p₂)`. -/
@[simp]
theorem starDepth_mult {A : Type u} (p₁ p₂ : Term A) :
    starDepth (.mult p₁ p₂) = max (starDepth p₁) (starDepth p₂) := rfl

/-- `starDepth (p₁ * p₂) = max (1 + starDepth p₁) (starDepth p₂)`. -/
@[simp]
theorem starDepth_star {A : Type u} (p₁ p₂ : Term A) :
    starDepth (.star p₁ p₂) = max (1 + starDepth p₁) (starDepth p₂) := rfl

/-- Star-nesting depth is non-increasing along a single transition `p -(a)-> q`. -/
theorem starDepth_le_of_step {A : Type u} {p q : Term A} {a : A}
    (h : Step (.emb p) a (.emb q)) : starDepth q ≤ starDepth p := by
  induction p generalizing q with
  | zero => cases h
  | act _ => cases h
  | plus p₁ p₂ ih₁ ih₂ =>
    cases h with
    | plus_left h₁ => exact le_trans (ih₁ h₁) (le_max_left _ _)
    | plus_right h₂ => exact le_trans (ih₂ h₂) (le_max_right _ _)
  | mult p₁ p₂ ih₁ _ =>
    cases h with
    | mult_left h₁ =>
      exact max_le (le_trans (ih₁ h₁) (le_max_left _ _)) (le_max_right _ _)
    | mult_term _ => exact le_max_right _ _
  | star p₁ p₂ ih₁ ih₂ =>
    cases h with
    | star_left h₁ =>
      have h1 : starDepth _ ≤ starDepth p₁ := ih₁ h₁
      have h2 : starDepth _ ≤ starDepth (.star p₁ p₂) :=
        le_trans h1 (le_trans (Nat.le_add_left _ 1) (le_max_left _ _))
      exact max_le h2 (le_refl _)
    | star_term _ => exact le_refl _
    | star_right h₂ => exact le_trans (ih₂ h₂) (le_max_right _ _)

/-! ### Multi-Step Reduction Relations `⟶*` and `⟶+` (Section 5) -/

/-- One-step unlabeled reduction `p ⟶ q` on `Term A` (existence of an action `a` with
`emb p -(a)-> emb q`). -/
@[expose] def TermStep {A : Type u} (p q : Term A) : Prop :=
  ∃ a : A, Step (.emb p) a (.emb q)

/-- Zero-or-more step reduction `p ⟶* q` on `Term A` (Section 5). -/
abbrev MultiStep {A : Type u} : Term A → Term A → Prop :=
  Relation.ReflTransGen TermStep

/-- One-or-more step reduction `p ⟶+ q` on `Term A` (Section 5). -/
abbrev PlusStep {A : Type u} : Term A → Term A → Prop :=
  Relation.TransGen TermStep

section ReductionAPI

variable {A : Type u}

/-- Combining `p ⟶* q` with a single step `q -(a)-> r` yields `p ⟶+ r`. -/
theorem MultiStep.to_plusStep_of_step {p q r : Term A} {a : A}
    (h : MultiStep p q) (hs : Step (.emb q) a (.emb r)) : PlusStep p r :=
  Relation.TransGen.trans_right h (.single ⟨a, hs⟩)

/-- Star-nesting depth is non-increasing under `MultiStep`. -/
theorem starDepth_le_of_multiStep {p q : Term A} (h : MultiStep p q) :
    starDepth q ≤ starDepth p := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih =>
    obtain ⟨_, hs⟩ := hstep
    exact le_trans (starDepth_le_of_step hs) ih

/-- Star-nesting depth is non-increasing under `PlusStep`. -/
theorem starDepth_le_of_plusStep {p q : Term A} (h : PlusStep p q) :
    starDepth q ≤ starDepth p :=
  starDepth_le_of_multiStep h.to_reflTransGen

/-- Deadlock `0` has no `PlusStep` reducts. -/
@[simp]
theorem not_plusStep_zero {t : Term A} : ¬ PlusStep (.zero : Term A) t := by
  intro h
  cases h using Relation.TransGen.head_induction_on with
  | single hs =>
    obtain ⟨_, hs⟩ := hs
    cases hs
  | head hs _ _ =>
    obtain ⟨_, hs⟩ := hs
    cases hs

/-- An atomic action `act a` has no `PlusStep` reducts in `Term A`. -/
@[simp]
theorem not_plusStep_act {a : A} {t : Term A} : ¬ PlusStep (.act a) t := by
  intro h
  cases h using Relation.TransGen.head_induction_on with
  | single hs =>
    obtain ⟨_, hs⟩ := hs
    cases hs
  | head hs _ _ =>
    obtain ⟨_, hs⟩ := hs
    cases hs

/-- Characterization of `PlusStep` from a choice `p₁ + p₂`. -/
theorem plusStep_plus_iff {p₁ p₂ t : Term A} :
    PlusStep (.plus p₁ p₂) t ↔ PlusStep p₁ t ∨ PlusStep p₂ t := by
  constructor
  · intro h
    cases h using Relation.TransGen.head_induction_on with
    | single hs =>
      obtain ⟨a, hs⟩ := hs
      cases hs with
      | plus_left h₁ => exact .inl (.single ⟨a, h₁⟩)
      | plus_right h₂ => exact .inr (.single ⟨a, h₂⟩)
    | head hs hrest _ =>
      obtain ⟨a, hs⟩ := hs
      cases hs with
      | plus_left h₁ => exact .inl (.head ⟨a, h₁⟩ hrest)
      | plus_right h₂ => exact .inr (.head ⟨a, h₂⟩ hrest)
  · rintro (h | h)
    · cases h using Relation.TransGen.head_induction_on with
      | single hs =>
        obtain ⟨a, hs⟩ := hs
        exact .single ⟨a, .plus_left hs⟩
      | head hs hrest _ =>
        obtain ⟨a, hs⟩ := hs
        exact .head ⟨a, .plus_left hs⟩ hrest
    · cases h using Relation.TransGen.head_induction_on with
      | single hs =>
        obtain ⟨a, hs⟩ := hs
        exact .single ⟨a, .plus_right hs⟩
      | head hs hrest _ =>
        obtain ⟨a, hs⟩ := hs
        exact .head ⟨a, .plus_right hs⟩ hrest

/-- Characterization of `PlusStep` from `act a · q`: either `t = q` or `q ⟶+ t`. -/
theorem plusStep_act_mult_iff {a : A} {q t : Term A} :
    PlusStep (.mult (.act a) q) t ↔ t = q ∨ PlusStep q t := by
  constructor
  · intro h
    cases h using Relation.TransGen.head_induction_on with
    | single hs =>
      obtain ⟨b, hs⟩ := hs
      cases hs with
      | mult_left h₁ => cases h₁
      | mult_term h₁ => cases h₁; exact .inl rfl
    | head hs hrest _ =>
      obtain ⟨b, hs⟩ := hs
      cases hs with
      | mult_left h₁ => cases h₁
      | mult_term h₁ => cases h₁; exact .inr hrest
  · rintro (rfl | hq)
    · exact .single ⟨a, .mult_term (.act a)⟩
    · exact .head ⟨a, .mult_term (.act a)⟩ hq

/-- Every `PlusStep` reduct of `p₁ · p₂` has the form `u · p₂` (with `p₁ ⟶+ u`),
equals `p₂`, or is a `PlusStep` reduct of `p₂`. -/
theorem plusStep_mult_cases {p₁ p₂ t : Term A} (h : PlusStep (.mult p₁ p₂) t) :
    (∃ u, PlusStep p₁ u ∧ t = .mult u p₂) ∨ t = p₂ ∨ PlusStep p₂ t := by
  induction h with
  | single hs =>
    obtain ⟨a, hs⟩ := hs
    cases hs with
    | mult_left h₁ => exact .inl ⟨_, .single ⟨a, h₁⟩, rfl⟩
    | mult_term _ => exact .inr (.inl rfl)
  | tail _ hstep ih =>
    obtain ⟨a, hs⟩ := hstep
    rcases ih with ⟨u, hu, rfl⟩ | rfl | h₂
    · cases hs with
      | mult_left h₁ => exact .inl ⟨_, .tail hu ⟨a, h₁⟩, rfl⟩
      | mult_term _ => exact .inr (.inl rfl)
    · exact .inr (.inr (.single ⟨a, hs⟩))
    · exact .inr (.inr (.tail h₂ ⟨a, hs⟩))

/-- Every `PlusStep` reduct of `p₁ * p₂` is either `p₁ * p₂`, `u · (p₁ * p₂)` (with `p₁ ⟶+ u`),
or a `PlusStep` reduct of `p₂`. -/
theorem plusStep_star_cases {p₁ p₂ t : Term A} (h : PlusStep (.star p₁ p₂) t) :
    t = .star p₁ p₂ ∨ (∃ u, PlusStep p₁ u ∧ t = .mult u (.star p₁ p₂)) ∨ PlusStep p₂ t := by
  induction h with
  | single hs =>
    obtain ⟨a, hs⟩ := hs
    cases hs with
    | star_left h₁ => exact .inr (.inl ⟨_, .single ⟨a, h₁⟩, rfl⟩)
    | star_term _ => exact .inl rfl
    | star_right h₂ => exact .inr (.inr (.single ⟨a, h₂⟩))
  | tail _ hstep ih =>
    obtain ⟨a, hs⟩ := hstep
    rcases ih with rfl | ⟨u, hu, rfl⟩ | h₂
    · cases hs with
      | star_left h₁ => exact .inr (.inl ⟨_, .single ⟨a, h₁⟩, rfl⟩)
      | star_term _ => exact .inl rfl
      | star_right h₂ => exact .inr (.inr (.single ⟨a, h₂⟩))
    · cases hs with
      | mult_left h₁ => exact .inr (.inl ⟨_, .tail hu ⟨a, h₁⟩, rfl⟩)
      | mult_term _ => exact .inl rfl
    · exact .inr (.inr (.tail h₂ ⟨a, hs⟩))

end ReductionAPI

end Papers.arxiv_2111_11144

end
