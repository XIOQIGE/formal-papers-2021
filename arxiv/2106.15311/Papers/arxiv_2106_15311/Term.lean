module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Erkens, Jan Friso Groote, "A Set
   Automaton to Locate All Pattern Matches in a Term", arXiv:2106.15311v1,
   https://arxiv.org/abs/2106.15311v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2106_15311.Position

/-!
# Terms, Patterns, Subterms, and Pattern Matching

This module formalizes signatures, open and closed terms, linear patterns, term domains, subterm
extraction, subpatterns, and pattern matching on Mathlib's `FirstOrder.Language.Term`, following
Section 2 (Preliminaries) of Rick Erkens and Jan Friso Groote, *"A Set Automaton to Locate All
Pattern Matches in a Term"* (`arXiv:2106.15311v1`).

## Main definitions

- `Papers.arxiv_2106_15311.FunSym`: function symbols `Σ n, L.Functions n` with arity `f.1`.
- `Papers.arxiv_2106_15311.OpenTerm`: terms over `L` with single wildcard variable `ω`
  (`L.Term PUnit`).
- `Papers.arxiv_2106_15311.ClosedTerm`: closed terms over `L` (`L.Term PEmpty`).
- `Papers.arxiv_2106_15311.Pattern`: non-variable open terms (`t ≠ ω`).
- `Papers.arxiv_2106_15311.termDomain`: the finite set `𝒟(t)` of valid positions in a term.
- `Papers.arxiv_2106_15311.subterm?`: partial subterm lookup `t[p]`.
- `Papers.arxiv_2106_15311.Pattern.MatchesAt`: pattern matching predicate "`ℓ` matches `t` at
  position `p`".
- `Papers.arxiv_2106_15311.Pattern.subpatterns`: the finite set `sub(ℓ)` of non-wildcard
  subterms of `ℓ`.

## Main results

- `Papers.arxiv_2106_15311.mem_termDomain_iff_isSome`: `p ∈ 𝒟(t) ↔ (t[p]).isSome`.
- `Papers.arxiv_2106_15311.subterm?_append`: `t[p.q] = (t[p]).bind (·[q])`.
- `Papers.arxiv_2106_15311.termDomain_prefix_closed`: `p ∈ 𝒟(t) → p ≤ q → q ∈ 𝒟(t)`.
- `Papers.arxiv_2106_15311.Pattern.eq_ofHeadWildcards_iff`: characterization of flat patterns
  `f(ω, ..., ω)`.
-/

public section

namespace Papers.arxiv_2106_15311

universe u v

/-- A function symbol in the first-order signature `L`, bundled with its arity `n`. -/
abbrev FunSym (L : FirstOrder.Language.{u, v}) : Type u :=
  Σ n : ℕ, L.Functions n

/-- The arity `#f` of a function symbol `f`. -/
@[expose]
def FunSym.arity {L : FirstOrder.Language.{u, v}} (f : FunSym L) : ℕ := f.1

/-- Open terms `𝕋(𝔽)` over signature `L` with the single wildcard variable `ω`. -/
abbrev OpenTerm (L : FirstOrder.Language.{u, v}) : Type u :=
  L.Term PUnit.{1}

/-- Closed terms `𝕋_C(𝔽)` over signature `L` (no variables). -/
abbrev ClosedTerm (L : FirstOrder.Language.{u, v}) : Type u :=
  L.Term PEmpty.{1}

/-- The wildcard variable `ω`. -/
@[expose]
def omega {L : FirstOrder.Language.{u, v}} : OpenTerm L :=
  FirstOrder.Language.Term.var PUnit.unit

/-- Embeds a closed term into an open term. -/
@[expose]
def ClosedTerm.toOpen {L : FirstOrder.Language.{u, v}} (t : ClosedTerm L) : OpenTerm L :=
  t.relabel PEmpty.elim

/-- The finite set `𝒟(t)` of positions in a term `t`. -/
@[expose]
def termDomain {L : FirstOrder.Language.{u, v}} {α : Type*} :
    L.Term α → Finset Position
  | .var _ => {Position.root}
  | .func _ ts =>
      insert Position.root
        (Finset.univ.biUnion fun i ↦
          (termDomain (ts i)).image fun p ↦
            (Position.singleton ⟨i.val + 1, Nat.succ_pos _⟩).append p)

/-- The subterm `t[p]` of `t` at position `p`, returning `none` if `p ∉ 𝒟(t)`. -/
@[expose]
def subterm? {L : FirstOrder.Language.{u, v}} {α : Type*} :
    L.Term α → Position → Option (L.Term α)
  | t, ⟨[]⟩ => some t
  | .var _, ⟨_ :: _⟩ => none
  | .func (l := l) _ ts, ⟨i :: rest⟩ =>
      if h : i.val - 1 < l then
        subterm? (ts ⟨i.val - 1, h⟩) ⟨rest⟩
      else
        none

/-- The head function symbol of a term, returning `none` on variables. -/
@[expose]
def termHead? {L : FirstOrder.Language.{u, v}} {α : Type*} :
    L.Term α → Option (FunSym L)
  | .var _ => none
  | .func f _ => some ⟨_, f⟩

/-- The head function symbol `hd(t)` of a closed term `t`. -/
@[expose]
def ClosedTerm.head {L : FirstOrder.Language.{u, v}} : ClosedTerm L → FunSym L
  | .var e => e.elim
  | .func f _ => ⟨_, f⟩

/-- The head function symbol `hd(t[p])` of a closed term `t` at position `p`, or `none` if
`p ∉ 𝒟(t)`. -/
@[expose]
def ClosedTerm.headAt? {L : FirstOrder.Language.{u, v}} (t : ClosedTerm L) (p : Position) :
    Option (FunSym L) :=
  (subterm? t p).map ClosedTerm.head

/-- A pattern over signature `L` is a non-variable open term (`t ∈ 𝕋(𝔽) \ {ω}`). -/
@[ext]
structure Pattern (L : FirstOrder.Language.{u, v}) : Type u where
  /-- The underlying open term. -/
  term : OpenTerm L
  /-- A pattern is not the wildcard variable `ω`. -/
  ne_omega : term ≠ omega

instance Pattern.instDecidableEq {L : FirstOrder.Language.{u, v}}
    [∀ n, DecidableEq (L.Functions n)] : DecidableEq (Pattern L) := fun a b ↦
  decidable_of_iff (a.term = b.term) ⟨fun h ↦ Pattern.ext h, fun h ↦ congrArg Pattern.term h⟩

instance FunSym.instDecidableEq {L : FirstOrder.Language.{u, v}}
    [∀ n, DecidableEq (L.Functions n)] : DecidableEq (FunSym L) :=
  inferInstanceAs (DecidableEq (Σ n, L.Functions n))

section TermLemmas

variable {L : FirstOrder.Language.{u, v}} {α : Type*}

theorem termDomain_var (a : α) : termDomain (L := L) (.var a) = {Position.root} := rfl

theorem termDomain_omega : termDomain (L := L) omega = {Position.root} := rfl

theorem termDomain_func {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term α) :
    termDomain (L := L) (.func f ts) =
      insert Position.root
        (Finset.univ.biUnion fun i ↦
          (termDomain (ts i)).image fun p ↦
            (Position.singleton ⟨i.val + 1, Nat.succ_pos _⟩).append p) := rfl

@[simp]
theorem root_mem_termDomain (t : L.Term α) : Position.root ∈ termDomain t := by
  cases t <;> simp [termDomain]

@[simp]
theorem subterm?_root (t : L.Term α) : subterm? t Position.root = some t := by
  cases t <;> rfl

private theorem subterm?_var_cons (a : α) (i : ℕ+) (rest : List ℕ+) :
    subterm? (L := L) (.var a) ⟨i :: rest⟩ = none := rfl

private theorem subterm?_func_cons {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term α)
    (i : ℕ+) (rest : List ℕ+) :
    subterm? (.func f ts) ⟨i :: rest⟩ =
      if h : i.val - 1 < l then subterm? (ts ⟨i.val - 1, h⟩) ⟨rest⟩ else none := rfl

theorem subterm?_func_singleton {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term α) (i : ℕ+) :
    subterm? (.func f ts) (Position.singleton i) =
      if h : i.val - 1 < l then some (ts ⟨i.val - 1, h⟩) else none := by
  change (if h : i.val - 1 < l then subterm? (ts ⟨i.val - 1, h⟩) Position.root else none) = _
  split_ifs <;> simp

theorem subterm?_append (t : L.Term α) (p q : Position) :
    subterm? t (p.append q) = (subterm? t p).bind fun u ↦ subterm? u q := by
  rcases p with ⟨ps⟩
  induction ps generalizing t with
  | nil =>
    have h1 : (⟨[]⟩ : Position).append q = q := Position.root_append q
    have h2 : subterm? t ⟨[]⟩ = some t := subterm?_root t
    rw [h1, h2]
    rfl
  | cons i rest ih =>
    cases t with
    | var a =>
      change subterm? (L := L) (.var a) ⟨i :: (rest ++ q.toList)⟩ = none
      rfl
    | func f ts =>
      rename_i l
      change subterm? (.func f ts) ⟨i :: (rest ++ q.toList)⟩ = _
      rw [subterm?_func_cons, subterm?_func_cons]
      split_ifs with h
      · exact ih (ts ⟨i.val - 1, h⟩)
      · rfl

theorem mem_termDomain_iff_isSome (t : L.Term α) (p : Position) :
    p ∈ termDomain t ↔ (subterm? t p).isSome := by
  induction t generalizing p with
  | var a =>
    rcases p with ⟨ps⟩
    cases ps with
    | nil =>
      change Position.root ∈ termDomain (L := L) (.var a) ↔ _
      simp [termDomain, subterm?]
    | cons i rest =>
      simp only [termDomain, subterm?, Finset.mem_singleton, Option.isSome_none,
        Bool.false_eq_true, iff_false]
      intro h
      have hlist := congrArg Position.toList h
      simp at hlist
  | func f ts ih =>
    rename_i l
    rcases p with ⟨ps⟩
    cases ps with
    | nil =>
      change Position.root ∈ termDomain (L := L) (.func f ts) ↔ _
      simp [termDomain, subterm?]
    | cons i rest =>
      simp only [termDomain, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_image, true_and, subterm?_func_cons]
      have hne_root : (⟨i :: rest⟩ : Position) ≠ Position.root := by
        intro h
        have := congrArg Position.toList h
        simp at this
      simp only [hne_root, false_or]
      constructor
      · rintro ⟨j, q, hq, heq⟩
        have hlist : (⟨j.val + 1, Nat.succ_pos _⟩ : ℕ+) :: q.toList = i :: rest :=
          congrArg Position.toList heq
        have hhead : (⟨j.val + 1, Nat.succ_pos _⟩ : ℕ+) = i := List.cons.inj hlist |>.1
        have htail : q.toList = rest := List.cons.inj hlist |>.2
        have hival : i.val = j.val + 1 := congrArg PNat.val hhead.symm
        have hi : i.val - 1 < l := by omega
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        have hidx : (⟨i.val - 1, hi⟩ : Fin l) = j := Fin.ext (by change i.val - 1 = j.val; omega)
        rw [hidx]
        have hqeq : (⟨rest⟩ : Position) = q := Position.ext htail.symm
        rw [hqeq]
        exact (ih j q).mp hq
      · intro hsome
        split_ifs at hsome with hi
        · refine ⟨⟨i.val - 1, hi⟩, ⟨rest⟩, (ih ⟨i.val - 1, hi⟩ ⟨rest⟩).mpr hsome, ?_⟩
          apply Position.ext
          change (⟨i.val - 1 + 1, Nat.succ_pos _⟩ : ℕ+) :: rest = i :: rest
          congr 1
          apply PNat.eq
          have hpos : 0 < i.val := i.pos
          change i.val - 1 + 1 = i.val
          omega
        · simp at hsome

theorem termDomain_prefix_closed {t : L.Term α} {p q : Position}
    (hp : p ∈ termDomain t) (hle : p ≤ q) : q ∈ termDomain t := by
  rcases hle with ⟨r, rfl⟩
  rw [mem_termDomain_iff_isSome] at hp ⊢
  rw [subterm?_append] at hp
  cases hq : subterm? t q with
  | none => simp [hq] at hp
  | some u => simp

theorem exists_subterm?_of_mem_termDomain {t : L.Term α} {p : Position} (hp : p ∈ termDomain t) :
    ∃ u, subterm? t p = some u := by
  rw [mem_termDomain_iff_isSome] at hp
  exact Option.isSome_iff_exists.mp hp

theorem mem_termDomain_of_subterm?_eq_some {t : L.Term α} {p : Position} {u : L.Term α}
    (h : subterm? t p = some u) : p ∈ termDomain t := by
  rw [mem_termDomain_iff_isSome, h]
  rfl

theorem subterm?_append_singleton_of_func {t : L.Term α} {p : Position} {l : ℕ}
    {f : L.Functions l} {ts : Fin l → L.Term α}
    (hp : subterm? t p = some (.func f ts)) (i : ℕ+) :
    subterm? t (p.append (Position.singleton i)) =
      if h : i.val - 1 < l then some (ts ⟨i.val - 1, h⟩) else none := by
  rw [subterm?_append, hp]
  exact subterm?_func_singleton f ts i

theorem mem_termDomain_append_singleton_iff {t : L.Term α} {p : Position} {l : ℕ}
    {f : L.Functions l} {ts : Fin l → L.Term α}
    (hp : subterm? t p = some (.func f ts)) (i : ℕ+) :
    p.append (Position.singleton i) ∈ termDomain t ↔ i.val ≤ l := by
  rw [mem_termDomain_iff_isSome, subterm?_append_singleton_of_func hp]
  have hpos : 0 < i.val := i.pos
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    omega
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    omega

theorem closedTerm_headAt?_eq_some_iff {t : ClosedTerm L} {p : Position} {f : FunSym L} :
    ClosedTerm.headAt? t p = some f ↔
      ∃ ts : Fin f.1 → ClosedTerm L, subterm? t p = some (.func f.2 ts) := by
  simp only [ClosedTerm.headAt?]
  constructor
  · intro h
    cases hsub : subterm? t p with
    | none => simp [hsub] at h
    | some u =>
      simp only [hsub, Option.map_some, Option.some.injEq] at h
      cases u with
      | var e => exact e.elim
      | func g ts =>
        cases h
        exact ⟨ts, rfl⟩
  · rintro ⟨ts, hsub⟩
    simp [hsub, ClosedTerm.head]

theorem closedTerm_head_eq_of_subterm? {t : ClosedTerm L} {p : Position} {u : ClosedTerm L}
    (h : subterm? t p = some u) : ClosedTerm.headAt? t p = some (ClosedTerm.head u) := by
  simp [ClosedTerm.headAt?, h]

theorem termHead?_eq_some_of_ne_omega {u : OpenTerm L} (hu : u ≠ omega) :
    ∃ (l : ℕ) (f : L.Functions l) (ts : Fin l → OpenTerm L),
      u = .func f ts ∧ termHead? u = some ⟨l, f⟩ := by
  cases u with
  | var x =>
    cases x
    exact absurd rfl hu
  | func f ts =>
    exact ⟨_, f, ts, rfl, rfl⟩

end TermLemmas

namespace Pattern

variable {L : FirstOrder.Language.{u, v}}

/-- The head function symbol `hd(ℓ)` of a pattern `ℓ`. -/
@[expose]
def head (ℓ : Pattern L) : FunSym L :=
  match h : ℓ.term with
  | .var x => by
    cases x
    exact absurd h ℓ.ne_omega
  | .func f _ => ⟨_, f⟩

/-- The flat pattern `f(ω, ..., ω)` with head symbol `f` and wildcard arguments. -/
@[expose]
def ofHeadWildcards (f : FunSym L) : Pattern L :=
  ⟨.func f.2 (fun _ ↦ omega), by intro h; cases h⟩

/-- The domain `𝒟(ℓ)` of a pattern `ℓ`. -/
@[expose]
def domain (ℓ : Pattern L) : Finset Position :=
  termDomain ℓ.term

/-- Subterm lookup `ℓ[p]` on a pattern `ℓ`. -/
@[expose]
def subterm? (ℓ : Pattern L) (p : Position) : Option (OpenTerm L) :=
  Papers.arxiv_2106_15311.subterm? ℓ.term p

/-- The set `sub(ℓ)` of non-wildcard subpatterns of `ℓ`. -/
def subpatterns [∀ n, DecidableEq (L.Functions n)] (ℓ : Pattern L) : Finset (Pattern L) :=
  ℓ.domain.attach.biUnion fun ⟨p, _⟩ ↦
    match ℓ.subterm? p with
    | none => ∅
    | some u => if hu : u = omega then ∅ else {⟨u, hu⟩}

/-- Pattern `ℓ` matches closed term `t` at position `p` iff for every non-wildcard position `p'`
of `ℓ`, `p.p' ∈ 𝒟(t)` and `hd(t[p.p']) = hd(ℓ[p'])` (Section 2, Preliminaries). -/
def MatchesAt (ℓ : Pattern L) (t : ClosedTerm L) (p : Position) : Prop :=
  ∀ p' ∈ ℓ.domain, ∀ u : OpenTerm L, ℓ.subterm? p' = some u → u ≠ omega →
    ClosedTerm.headAt? t (p.append p') = termHead? u

theorem matchesAt_iff {ℓ : Pattern L} {t : ClosedTerm L} {p : Position} :
    ℓ.MatchesAt t p ↔
      ∀ p' ∈ ℓ.domain, ∀ u : OpenTerm L, ℓ.subterm? p' = some u → u ≠ omega →
        ClosedTerm.headAt? t (p.append p') = termHead? u :=
  Iff.rfl

theorem termHead?_eq_some_head (ℓ : Pattern L) : termHead? ℓ.term = some ℓ.head := by
  rcases ℓ with ⟨t, ht⟩
  cases t with
  | var x =>
    cases x
    exact absurd rfl ht
  | func f ts =>
    rfl

theorem exists_func_eq (ℓ : Pattern L) :
    ∃ ts : Fin ℓ.head.1 → OpenTerm L, ℓ.term = .func ℓ.head.2 ts := by
  rcases ℓ with ⟨t, ht⟩
  cases t with
  | var x =>
    cases x
    exact absurd rfl ht
  | func f ts =>
    exact ⟨ts, rfl⟩

@[simp]
theorem head_ofHeadWildcards (f : FunSym L) : (ofHeadWildcards f).head = f := by
  rcases f with ⟨l, f⟩
  rfl

@[simp]
theorem root_mem_domain (ℓ : Pattern L) : Position.root ∈ ℓ.domain :=
  root_mem_termDomain ℓ.term

@[simp]
theorem subterm?_root (ℓ : Pattern L) : ℓ.subterm? Position.root = some ℓ.term :=
  Papers.arxiv_2106_15311.subterm?_root ℓ.term

theorem mem_subpatterns_iff [∀ n, DecidableEq (L.Functions n)] {ℓ ℓ' : Pattern L} :
    ℓ' ∈ ℓ.subpatterns ↔ ∃ p ∈ ℓ.domain, ℓ.subterm? p = some ℓ'.term := by
  simp only [subpatterns, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨p, hp, hmem⟩
    cases hsub : ℓ.subterm? p with
    | none => simp [hsub] at hmem
    | some u =>
      simp only [hsub] at hmem
      split_ifs at hmem with hu
      · simp at hmem
      · simp only [Finset.mem_singleton] at hmem
        subst hmem
        exact ⟨p, hp, hsub⟩
  · rintro ⟨p, hp, hsub⟩
    refine ⟨p, hp, ?_⟩
    simp only [hsub, dite_eq_right_of_eq_false (eq_false ℓ'.ne_omega), Finset.mem_singleton]

theorem self_mem_subpatterns [∀ n, DecidableEq (L.Functions n)] (ℓ : Pattern L) :
    ℓ ∈ ℓ.subpatterns := by
  rw [mem_subpatterns_iff]
  exact ⟨Position.root, root_mem_domain ℓ, subterm?_root ℓ⟩

theorem eq_ofHeadWildcards_iff {ℓ : Pattern L} {f : FunSym L} :
    ℓ = ofHeadWildcards f ↔
      ℓ.head = f ∧ ∀ i : ℕ+, i.val ≤ f.arity → ℓ.subterm? (Position.singleton i) = some omega := by
  constructor
  · rintro rfl
    refine ⟨head_ofHeadWildcards f, fun i hi ↦ ?_⟩
    rcases f with ⟨l, f⟩
    change Papers.arxiv_2106_15311.subterm? (.func f fun _ ↦ omega) (Position.singleton i) =
      some omega
    rw [subterm?_func_singleton]
    have hlt : i.val - 1 < l := by
      have hpos : 0 < i.val := i.pos
      have : i.val ≤ l := hi
      omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
  · rintro ⟨hhead, hchildren⟩
    rcases ℓ with ⟨t, ht⟩
    cases t with
    | var x =>
      cases x
      exact absurd rfl ht
    | func g ts =>
      rename_i m
      rcases f with ⟨l, f⟩
      have hheq : (⟨m, g⟩ : FunSym L) = ⟨l, f⟩ := hhead
      cases hheq
      apply Pattern.ext
      change FirstOrder.Language.Term.func g ts = .func g (fun _ ↦ omega)
      congr 1
      funext j
      let jPos : ℕ+ := ⟨j.val + 1, Nat.succ_pos _⟩
      have hj : jPos.val ≤ FunSym.arity (⟨m, g⟩ : FunSym L) := by
        change j.val + 1 ≤ m
        omega
      have hc := hchildren jPos hj
      change Papers.arxiv_2106_15311.subterm? (.func g ts) (Position.singleton jPos) =
        some omega at hc
      rw [subterm?_func_singleton] at hc
      have hlt : jPos.val - 1 < m := by
        change j.val + 1 - 1 < m
        omega
      rw [dite_eq_left_of_eq_true (eq_true hlt)] at hc
      have hfin : (⟨jPos.val - 1, hlt⟩ : Fin m) = j := by
        apply Fin.ext
        change j.val + 1 - 1 = j.val
        omega
      rw [hfin] at hc
      exact Option.some.inj hc

theorem subterm?_ofHeadWildcards_eq_root {f : FunSym L} {p : Position} {u : OpenTerm L}
    (hsub : (ofHeadWildcards f).subterm? p = some u) (hne : u ≠ omega) :
    p = Position.root := by
  rcases p with ⟨ps⟩
  cases ps with
  | nil => rfl
  | cons i rest =>
    exfalso
    rcases f with ⟨l, f⟩
    change Papers.arxiv_2106_15311.subterm? (.func f fun _ ↦ omega) ⟨i :: rest⟩ = some u at hsub
    rw [subterm?_func_cons] at hsub
    split_ifs at hsub with hi
    · cases rest with
      | nil =>
        change some omega = some u at hsub
        exact hne (Option.some.inj hsub).symm
      | cons j rest' =>
        change none = some u at hsub
        cases hsub

theorem matchesAt_mem_domain {ℓ : Pattern L} {t : ClosedTerm L} {p : Position}
    (h : ℓ.MatchesAt t p) : p ∈ termDomain t := by
  have hroot := h Position.root (root_mem_domain ℓ) ℓ.term (subterm?_root ℓ) ℓ.ne_omega
  rw [Position.append_root, termHead?_eq_some_head] at hroot
  rcases closedTerm_headAt?_eq_some_iff.mp hroot with ⟨ts, hsub⟩
  exact mem_termDomain_of_subterm?_eq_some hsub

theorem matchesAt_headAt? {ℓ : Pattern L} {t : ClosedTerm L} {p : Position}
    (h : ℓ.MatchesAt t p) : ClosedTerm.headAt? t p = some ℓ.head := by
  have hroot := h Position.root (root_mem_domain ℓ) ℓ.term (subterm?_root ℓ) ℓ.ne_omega
  rwa [Position.append_root, termHead?_eq_some_head] at hroot

end Pattern

/-- The pointwise union `𝒟(𝓛) = ⋃_{ℓ ∈ 𝓛} 𝒟(ℓ)` of pattern domains. -/
def domainSet {L : FirstOrder.Language.{u, v}} (patSet : Finset (Pattern L)) : Finset Position :=
  patSet.biUnion Pattern.domain

/-- The pointwise union `sub(𝓛) = ⋃_{ℓ ∈ 𝓛} sub(ℓ)` of subpatterns. -/
def subpatternSet {L : FirstOrder.Language.{u, v}} [∀ n, DecidableEq (L.Functions n)]
    (patSet : Finset (Pattern L)) : Finset (Pattern L) :=
  patSet.biUnion Pattern.subpatterns

/-- The largest arity `N` of any function symbol in a finite signature `L`. -/
def maxArity (L : FirstOrder.Language.{u, v}) [Fintype (FunSym L)] : ℕ :=
  (@Finset.univ (FunSym L) _).sup FunSym.arity

/-- The maximal depth `d` of any pattern in `patSet`. -/
@[expose]
def maxPatternDepth {L : FirstOrder.Language.{u, v}} (patSet : Finset (Pattern L)) : ℕ :=
  (domainSet patSet).sup Position.length

theorem mem_domainSet_iff {L : FirstOrder.Language.{u, v}} {patSet : Finset (Pattern L)}
    {p : Position} : p ∈ domainSet patSet ↔ ∃ ℓ ∈ patSet, p ∈ ℓ.domain :=
  Finset.mem_biUnion

theorem mem_subpatternSet_iff {L : FirstOrder.Language.{u, v}}
    [∀ n, DecidableEq (L.Functions n)] {patSet : Finset (Pattern L)} {ℓ' : Pattern L} :
    ℓ' ∈ subpatternSet patSet ↔ ∃ ℓ ∈ patSet, ℓ' ∈ ℓ.subpatterns :=
  Finset.mem_biUnion

theorem root_mem_domainSet {L : FirstOrder.Language.{u, v}} {patSet : Finset (Pattern L)}
    (hL : patSet.Nonempty) : Position.root ∈ domainSet patSet := by
  rcases hL with ⟨ℓ, hℓ⟩
  exact mem_domainSet_iff.mpr ⟨ℓ, hℓ, Pattern.root_mem_domain ℓ⟩

theorem arity_le_maxArity {L : FirstOrder.Language.{u, v}} [Fintype (FunSym L)] (f : FunSym L) :
    f.arity ≤ maxArity L :=
  Finset.le_sup (f := FunSym.arity) (Finset.mem_univ f)

theorem maxArity_le_iff {L : FirstOrder.Language.{u, v}} [Fintype (FunSym L)] {k : ℕ} :
    maxArity L ≤ k ↔ ∀ f : FunSym L, f.arity ≤ k := by
  simp [maxArity]

theorem length_le_maxPatternDepth {L : FirstOrder.Language.{u, v}} {patSet : Finset (Pattern L)}
    {p : Position} (hp : p ∈ domainSet patSet) : p.length ≤ maxPatternDepth patSet :=
  Finset.le_sup (f := Position.length) hp

theorem maxPatternDepth_le_iff {L : FirstOrder.Language.{u, v}}
    {patSet : Finset (Pattern L)} {k : ℕ} :
    maxPatternDepth patSet ≤ k ↔ ∀ p ∈ domainSet patSet, p.length ≤ k := by
  simp [maxPatternDepth]

end Papers.arxiv_2106_15311
