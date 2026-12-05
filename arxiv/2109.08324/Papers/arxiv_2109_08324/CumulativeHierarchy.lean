module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.Preliminaries
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# The Cumulative Hierarchy and Balanced Parenthesis Encodings

This module formalizes the finite cumulative hierarchy $V_0 = \emptyset$,
$V_{n+1} = \mathcal{P}(V_n)$, well-parenthesized encodings $\mathrm{enc}(X)$,
and the finite languages $L_n = \bigcup_{X \in V_{n+1}} \mathrm{enc}(X)$ from Section 4 of
Miikka Vilander, *Games for Succinctness of Regular Expressions* (`arXiv:2109.08324v1`), proving
that $L_n$ is finite and $|L_n| \ge \mathrm{twr}(n)$.

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `Paren`: the two-letter parenthesis alphabet `{lparen, rparen}`.
- `CumulativeSet`: the cumulative hierarchy $V_n$ (`CumulativeSet 0 = Empty`,
  `CumulativeSet (n + 1) = Finset (CumulativeSet n)`).
- `card_cumulativeSet_succ`: $|V_{n+1}| = \mathrm{twr}(n)$.
- `CumulativeSet.enc`: well-parenthesized encodings $\mathrm{enc}(X)$ of $X \in V_{n+1}$.
- `CumulativeSet.lang`: the language $L_n = \bigcup_{X \in V_{n+1}} \mathrm{enc}(X)$.
- `IsBalanced`, `IsPrimeBalanced`, `primeBalanced_flatten_inj`: unique balanced-parenthesis
  parsing.
- `CumulativeSet.enc_disjoint`, `CumulativeSet.finite_lang`,
  `CumulativeSet.tower_le_ncard_lang`: finiteness of $L_n$ and $|L_n| \ge \mathrm{twr}(n)$.

## Source correspondence

Corresponds to Section 4 of `regame.tex` (lines 337–352, 389).
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability

/-- The two-letter parenthesis alphabet `Σ = {(, )}` used in Section 4. -/
inductive Paren : Type
  | lparen : Paren
  | rparen : Paren
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Paren where
  elems := {.lparen, .rparen}
  complete x := by cases x <;> simp

/-- The finite cumulative hierarchy `V_0 = ∅`, `V_{n+1} = Finset (V_n)`. -/
def CumulativeSet : ℕ → Type
  | 0 => Empty
  | n + 1 => Finset (CumulativeSet n)

/-- Decidable equality on `CumulativeSet n` by recursion on `n`. -/
@[instance_reducible]
def instDecidableEqCumulativeSet : ∀ n : ℕ, DecidableEq (CumulativeSet n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | n + 1 =>
    let _ := instDecidableEqCumulativeSet n
    inferInstanceAs (DecidableEq (Finset (CumulativeSet n)))

attribute [local instance] instDecidableEqCumulativeSet

/-- `Fintype` structure on `CumulativeSet n` by recursion on `n`. -/
@[instance_reducible]
def instFintypeCumulativeSet : ∀ n : ℕ, Fintype (CumulativeSet n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n + 1 =>
    let _ := instFintypeCumulativeSet n
    inferInstanceAs (Fintype (Finset (CumulativeSet n)))

attribute [local instance] instFintypeCumulativeSet

/-- Membership relation `x ∈ X` between `x : CumulativeSet n` and `X : CumulativeSet (n + 1)`. -/
def CumulativeSet.mem {n : ℕ} (x : CumulativeSet n) (X : CumulativeSet (n + 1)) : Prop :=
  @Membership.mem (CumulativeSet n) (Finset (CumulativeSet n)) _ X x

/-- Cardinality of `V_{n+1}`: `|V_{n+1}| = tower n`. -/
theorem card_cumulativeSet_succ (n : ℕ) :
    Fintype.card (CumulativeSet (n + 1)) = tower n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hcard : Fintype.card (CumulativeSet (n + 2)) =
        2 ^ Fintype.card (CumulativeSet (n + 1)) := by
      unfold CumulativeSet
      exact Fintype.card_finset
    rw [hcard, ih, tower_succ]

/-- Well-parenthesized encodings `enc(X)` of a set `X : CumulativeSet (n + 1)`:
`enc(∅) = {()}` and `enc(X) = {(e₁ ⋯ eₘ) | eᵢ ∈ enc(xᵢ), xs a nodup enumeration of X}`. -/
def CumulativeSet.enc : ∀ {n : ℕ}, CumulativeSet (n + 1) → Language Paren
  | 0, _ => {[Paren.lparen, Paren.rparen]}
  | n + 1, X =>
    {w | ∃ (xs : List (CumulativeSet (n + 1))) (es : List (List Paren)),
      xs.Nodup ∧ (∀ x, x ∈ xs ↔ CumulativeSet.mem x X) ∧
      List.Forall₂ (fun x e => e ∈ CumulativeSet.enc x) xs es ∧
      w = [Paren.lparen] ++ es.flatten ++ [Paren.rparen]}

lemma CumulativeSet.enc_zero (X : CumulativeSet 1) :
    CumulativeSet.enc X = {[Paren.lparen, Paren.rparen]} := rfl

lemma CumulativeSet.enc_succ {n : ℕ} (X : CumulativeSet (n + 2)) :
    CumulativeSet.enc X =
      {w | ∃ (xs : List (CumulativeSet (n + 1))) (es : List (List Paren)),
        xs.Nodup ∧ (∀ x, x ∈ xs ↔ CumulativeSet.mem x X) ∧
        List.Forall₂ (fun x e => e ∈ CumulativeSet.enc x) xs es ∧
        w = [Paren.lparen] ++ es.flatten ++ [Paren.rparen]} := rfl

/-- The Section 4 language `L_n = ⋃_{X ∈ V_{n+1}} enc(X)` over `Paren`. -/
def CumulativeSet.lang (n : ℕ) : Language Paren :=
  {w | ∃ X : CumulativeSet (n + 1), w ∈ CumulativeSet.enc X}

lemma mem_cumulativeSet_lang_iff {n : ℕ} {w : List Paren} :
    w ∈ CumulativeSet.lang n ↔ ∃ X : CumulativeSet (n + 1), w ∈ CumulativeSet.enc X := Iff.rfl

/-! ### Balanced and prime-balanced parenthesis words -/

/-- A word over `Paren` is balanced if it has equal numbers of `(` and `)`, and every prefix has at
least as many `(` as `)`. -/
def IsBalanced (w : List Paren) : Prop :=
  w.count Paren.lparen = w.count Paren.rparen ∧
    ∀ p : List Paren, p <+: w → p.count Paren.rparen ≤ p.count Paren.lparen

/-- A word over `Paren` is prime-balanced (an outer matched pair enclosing a balanced interior) if
`w = [lparen] ++ u ++ [rparen]` for some balanced word `u`. -/
def IsPrimeBalanced (w : List Paren) : Prop :=
  ∃ u : List Paren, w = [Paren.lparen] ++ u ++ [Paren.rparen] ∧ IsBalanced u

lemma isBalanced_nil : IsBalanced [] := by
  refine ⟨rfl, fun p hp => ?_⟩
  rcases List.prefix_nil.mp hp with rfl
  simp

private lemma prefix_append_cases {α : Type*} {p u v : List α} (hp : p <+: u ++ v) :
    p <+: u ∨ ∃ q : List α, q <+: v ∧ p = u ++ q := by
  rcases hp with ⟨t, ht⟩
  rcases List.append_eq_append_iff.mp ht with ⟨r, hr1, _⟩ | ⟨r, hr1, hr2⟩
  · exact Or.inl ⟨r, hr1.symm⟩
  · exact Or.inr ⟨r, ⟨t, hr2.symm⟩, hr1⟩

lemma isBalanced_append {u v : List Paren} (hu : IsBalanced u) (hv : IsBalanced v) :
    IsBalanced (u ++ v) := by
  refine ⟨?_, fun p hp => ?_⟩
  · simp only [List.count_append, hu.1, hv.1]
  · rcases prefix_append_cases hp with hpu | ⟨q, hqv, rfl⟩
    · exact hu.2 p hpu
    · have hq := hv.2 q hqv
      have hu1 := hu.1
      simp only [List.count_append]
      omega

lemma isBalanced_flatten {es : List (List Paren)} (h : ∀ e ∈ es, IsBalanced e) :
    IsBalanced es.flatten := by
  induction es with
  | nil => exact isBalanced_nil
  | cons e es ih =>
    simp only [List.flatten_cons]
    exact isBalanced_append (h e List.mem_cons_self)
      (ih fun e' he' => h e' (List.mem_cons_of_mem _ he'))

private lemma proper_prefix_append_singleton {α : Type*} {q u : List α} {a : α}
    (hq : q <+: u ++ [a]) (hlen : q.length < (u ++ [a]).length) : q <+: u := by
  rcases hq with ⟨t, ht⟩
  cases t with
  | nil =>
    rw [List.append_nil] at ht
    rw [ht] at hlen
    omega
  | cons t0 ts =>
    have hlen_eq : q.length + (t0 :: ts).length = u.length + 1 := by
      have := congrArg List.length ht
      simpa [List.length_append] using this
    have hq_le : q.length ≤ u.length := by simp at hlen_eq; omega
    rcases List.append_eq_append_iff.mp ht with ⟨r, hr1, _⟩ | ⟨r, hr1, _⟩
    · exact ⟨r, hr1.symm⟩
    · have := congrArg List.length hr1
      simp only [List.length_append] at this
      have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr0
      exact ⟨[], by simpa using hr1⟩

private lemma count_lparen_singleton_lparen :
    ([Paren.lparen]).count Paren.lparen = 1 := rfl

private lemma count_rparen_singleton_lparen :
    ([Paren.lparen]).count Paren.rparen = 0 := rfl

private lemma count_lparen_singleton_rparen :
    ([Paren.rparen]).count Paren.lparen = 0 := rfl

private lemma count_rparen_singleton_rparen :
    ([Paren.rparen]).count Paren.rparen = 1 := rfl

lemma IsPrimeBalanced.isBalanced {w : List Paren} (hw : IsPrimeBalanced w) : IsBalanced w := by
  rcases hw with ⟨u, rfl, hu⟩
  have hu1 := hu.1
  refine ⟨?_, fun p hp => ?_⟩
  · simp only [List.count_append, count_lparen_singleton_lparen, count_rparen_singleton_lparen,
      count_lparen_singleton_rparen, count_rparen_singleton_rparen]
    omega
  · cases p with
    | nil => simp
    | cons x q =>
      rcases hp with ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, hqt⟩
      have hq_pref : q <+: u ++ [Paren.rparen] := ⟨t, hqt⟩
      by_cases hlen : q.length < (u ++ [Paren.rparen]).length
      · have hqu : q <+: u := proper_prefix_append_singleton hq_pref hlen
        have hcnt := hu.2 q hqu
        simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq]
        omega
      · have hq_eq : q = u ++ [Paren.rparen] := by
          apply List.IsPrefix.eq_of_length hq_pref
          have := hq_pref.length_le
          omega
        rw [hq_eq]
        simp only [List.count_cons, List.count_append, List.count_nil,
          beq_iff_eq, ↓reduceIte, reduceCtorEq]
        omega

lemma IsPrimeBalanced.eq_of_isPrefix {e₁ e₂ : List Paren}
    (h₁ : IsPrimeBalanced e₁) (h₂ : IsPrimeBalanced e₂) (hp : e₁ <+: e₂) : e₁ = e₂ := by
  by_cases hlen : e₁.length = e₂.length
  · exact hp.eq_of_length hlen
  · exfalso
    have hlt : e₁.length < e₂.length := Nat.lt_of_le_of_ne hp.length_le hlen
    rcases h₁ with ⟨u₁, rfl, hu₁⟩
    rcases h₂ with ⟨u₂, rfl, hu₂⟩
    have hu1 := hu₁.1
    rcases hp with ⟨t, ht⟩
    simp only [List.cons_append, List.cons.injEq, true_and] at ht
    have hpref : u₁ ++ [Paren.rparen] <+: u₂ ++ [Paren.rparen] := ⟨t, ht⟩
    have hlt' : (u₁ ++ [Paren.rparen]).length < (u₂ ++ [Paren.rparen]).length := by
      simp only [List.length_append, List.length_singleton] at hlt ⊢; omega
    have hsub : u₁ ++ [Paren.rparen] <+: u₂ := proper_prefix_append_singleton hpref hlt'
    have hcnt := hu₂.2 (u₁ ++ [Paren.rparen]) hsub
    simp only [List.count_append, count_lparen_singleton_rparen,
      count_rparen_singleton_rparen] at hcnt
    omega

/-- Unique concatenation parsing for lists of prime-balanced words: if two lists of
prime-balanced words flatten to the same word, the lists are identical. -/
theorem primeBalanced_flatten_inj :
    ∀ {es₁ es₂ : List (List Paren)},
      (∀ e ∈ es₁, IsPrimeBalanced e) →
      (∀ e ∈ es₂, IsPrimeBalanced e) →
      es₁.flatten = es₂.flatten →
      es₁ = es₂
  | [], [], _, _, _ => rfl
  | [], e₂ :: ts₂, _, h₂, hflat => by
    exfalso
    rcases h₂ e₂ List.mem_cons_self with ⟨u₂, rfl, _⟩
    have := congrArg List.length hflat
    simp at this
  | e₁ :: ts₁, [], h₁, _, hflat => by
    exfalso
    rcases h₁ e₁ List.mem_cons_self with ⟨u₁, rfl, _⟩
    have := congrArg List.length hflat
    simp at this
  | e₁ :: ts₁, e₂ :: ts₂, h₁, h₂, hflat => by
    simp only [List.flatten_cons] at hflat
    have hp₁ : IsPrimeBalanced e₁ := h₁ e₁ List.mem_cons_self
    have hp₂ : IsPrimeBalanced e₂ := h₂ e₂ List.mem_cons_self
    have heq_head : e₁ = e₂ := by
      rcases List.append_eq_append_iff.mp hflat with ⟨r, hr1, _⟩ | ⟨r, hr1, _⟩
      · exact hp₁.eq_of_isPrefix hp₂ ⟨r, hr1.symm⟩
      · exact (hp₂.eq_of_isPrefix hp₁ ⟨r, hr1.symm⟩).symm
    subst heq_head
    have htail_flat : ts₁.flatten = ts₂.flatten := List.append_cancel_left hflat
    congr 1
    exact primeBalanced_flatten_inj
      (fun e he => h₁ e (List.mem_cons_of_mem _ he))
      (fun e he => h₂ e (List.mem_cons_of_mem _ he))
      htail_flat

/-! ### Nonemptiness, disjointness, finiteness, and tower lower bound for $L_n$ -/

private theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop}
    {xs : List α} {es : List β} (hrel : List.Forall₂ R xs es) :
    ∀ e ∈ es, ∃ x, R x e := by
  induction hrel with
  | nil => intro e he; cases he
  | cons hx _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨_, hx⟩
    · exact ih e he'

/-- Every word in `CumulativeSet.enc X` is prime-balanced. -/
theorem CumulativeSet.enc_isPrimeBalanced :
    ∀ {n : ℕ} {X : CumulativeSet (n + 1)} {w : List Paren},
      w ∈ CumulativeSet.enc X → IsPrimeBalanced w
  | 0, _, w, hw => by
    rw [CumulativeSet.enc_zero] at hw
    exact ⟨[], hw, isBalanced_nil⟩
  | n + 1, _, w, hw => by
    rw [CumulativeSet.enc_succ] at hw
    rcases hw with ⟨xs, es, _, _, hrel, rfl⟩
    refine ⟨es.flatten, rfl, isBalanced_flatten fun e he => ?_⟩
    rcases forall₂_mem_right hrel e he with ⟨x, hx⟩
    exact (CumulativeSet.enc_isPrimeBalanced hx).isBalanced

/-- Every set `X : CumulativeSet (n + 1)` has at least one encoding in `enc(X)`. -/
theorem CumulativeSet.enc_nonempty :
    ∀ {n : ℕ} (X : CumulativeSet (n + 1)),
      Set.Nonempty (CumulativeSet.enc X : Set (List Paren))
  | 0, _ => ⟨[Paren.lparen, Paren.rparen], by rw [CumulativeSet.enc_zero]; rfl⟩
  | n + 1, X => by
    classical
    let X' : Finset (CumulativeSet (n + 1)) := X
    let xs : List (CumulativeSet (n + 1)) := X'.toList
    let es : List (List Paren) := xs.map fun x => (CumulativeSet.enc_nonempty x).choose
    refine ⟨[Paren.lparen] ++ es.flatten ++ [Paren.rparen], ?_⟩
    rw [CumulativeSet.enc_succ]
    refine ⟨xs, es, X'.nodup_toList, fun x => Finset.mem_toList, ?_, rfl⟩
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun x _ => (CumulativeSet.enc_nonempty x).choose_spec

private theorem forall₂_left_eq_of_inj {α β : Type*} {R : α → β → Prop}
    (hinj : ∀ (x y : α) (e : β), R x e → R y e → x = y)
    {xs₁ xs₂ : List α} {es : List β}
    (h₁ : List.Forall₂ R xs₁ es) (h₂ : List.Forall₂ R xs₂ es) : xs₁ = xs₂ := by
  induction h₁ generalizing xs₂ with
  | nil => cases h₂; rfl
  | cons hx₁ _ ih =>
    cases h₂ with
    | cons hx₂ ht₂ => rw [hinj _ _ _ hx₁ hx₂, ih ht₂]

/-- Encodings of distinct sets in `V_{n+1}` are disjoint (`w ∈ enc(X) ∧ w ∈ enc(Y) → X = Y`). -/
theorem CumulativeSet.enc_disjoint :
    ∀ {n : ℕ} {X Y : CumulativeSet (n + 1)} {w : List Paren},
      w ∈ CumulativeSet.enc X → w ∈ CumulativeSet.enc Y → X = Y
  | 0, X, Y, _, _, _ => by
    let X' : Finset Empty := X
    let Y' : Finset Empty := Y
    suffices X' = Y' from this
    ext x
    exact Empty.elim x
  | n + 1, X, Y, w, hwX, hwY => by
    rw [CumulativeSet.enc_succ] at hwX hwY
    rcases hwX with ⟨xs₁, es₁, _, hmem₁, hrel₁, rfl⟩
    rcases hwY with ⟨xs₂, es₂, _, hmem₂, hrel₂, hw_eq⟩
    have hflat : es₁.flatten = es₂.flatten := by
      have h1 := List.append_cancel_right hw_eq
      exact List.append_cancel_left h1
    have hes_eq : es₁ = es₂ := by
      refine primeBalanced_flatten_inj (fun e he => ?_) (fun e he => ?_) hflat
      · rcases forall₂_mem_right hrel₁ e he with ⟨x, hx⟩
        exact CumulativeSet.enc_isPrimeBalanced hx
      · rcases forall₂_mem_right hrel₂ e he with ⟨x, hx⟩
        exact CumulativeSet.enc_isPrimeBalanced hx
    subst hes_eq
    have hxs_eq : xs₁ = xs₂ :=
      forall₂_left_eq_of_inj (R := fun x e => e ∈ CumulativeSet.enc x) (es := es₁)
        (fun _ _ _ hx hy => CumulativeSet.enc_disjoint hx hy) hrel₁ hrel₂
    subst hxs_eq
    let X' : Finset (CumulativeSet (n + 1)) := X
    let Y' : Finset (CumulativeSet (n + 1)) := Y
    suffices X' = Y' from this
    ext x
    change CumulativeSet.mem x X ↔ CumulativeSet.mem x Y
    rw [← hmem₁, hmem₂]

private theorem finite_forall₂_list {α β : Type*} (R : α → β → Prop)
    (hfin : ∀ a, Set.Finite {b | R a b}) :
    ∀ xs : List α, Set.Finite {es : List β | List.Forall₂ R xs es}
  | [] => by
    have heq : {es : List β | List.Forall₂ R [] es} = {[]} := by
      ext es; simp
    rw [heq]; exact Set.finite_singleton []
  | x :: xs => by
    have heq : {es : List β | List.Forall₂ R (x :: xs) es} =
        (fun p : β × List β => p.1 :: p.2) ''
          (({b | R x b} : Set β) ×ˢ ({es | List.Forall₂ R xs es} : Set (List β))) := by
      ext es
      cases es with
      | nil => simp
      | cons e es' => simp
    rw [heq]
    exact Set.Finite.image _ (Set.Finite.prod (hfin x) (finite_forall₂_list R hfin xs))

/-- Every encoding set `CumulativeSet.enc X` is finite. -/
theorem CumulativeSet.finite_enc :
    ∀ {n : ℕ} (X : CumulativeSet (n + 1)),
      Set.Finite (CumulativeSet.enc X : Set (List Paren))
  | 0, _ => Set.finite_singleton _
  | n + 1, X => by
    classical
    let Sxs : Set (List (CumulativeSet (n + 1))) :=
      {xs | xs.Nodup ∧ ∀ x, x ∈ xs ↔ CumulativeSet.mem x X}
    have hSxs_fin : Sxs.Finite := by
      have hsub : Sxs ⊆ {xs : List (CumulativeSet (n + 1)) | xs.Nodup ∧ xs.length ≤
          Fintype.card (CumulativeSet (n + 1))} := by
        rintro xs ⟨hnodup, _⟩
        exact ⟨hnodup, hnodup.length_le_card⟩
      refine Set.Finite.subset ?_ hsub
      have hfin_len : ∀ m : ℕ,
          Set.Finite {xs : List (CumulativeSet (n + 1)) | xs.length = m} := by
        intro m
        induction m with
        | zero =>
          have : {xs : List (CumulativeSet (n + 1)) | xs.length = 0} = {[]} := by
            ext xs; simp
          rw [this]; exact Set.finite_singleton []
        | succ m ih =>
          have : {xs : List (CumulativeSet (n + 1)) | xs.length = m + 1} =
              (fun p : CumulativeSet (n + 1) × List (CumulativeSet (n + 1)) => p.1 :: p.2) ''
                ((Set.univ : Set (CumulativeSet (n + 1))) ×ˢ
                  ({xs | xs.length = m} : Set (List (CumulativeSet (n + 1))))) := by
            ext xs
            cases xs with
            | nil => simp
            | cons a as => simp
          rw [this]
          exact Set.Finite.image _ (Set.Finite.prod Set.finite_univ ih)
      have hunion : {xs : List (CumulativeSet (n + 1)) | xs.Nodup ∧ xs.length ≤
          Fintype.card (CumulativeSet (n + 1))} ⊆
          ⋃ m ∈ Finset.range (Fintype.card (CumulativeSet (n + 1)) + 1),
            {xs | xs.length = m} := by
        rintro xs ⟨_, hlen⟩
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
        exact ⟨xs.length, Nat.lt_succ_of_le hlen, rfl⟩
      exact Set.Finite.subset
        (Set.Finite.biUnion (Finset.finite_toSet _) (fun m _ => hfin_len m)) hunion
    have heq : (CumulativeSet.enc X : Set (List Paren)) =
        ⋃ xs ∈ Sxs, (fun es : List (List Paren) =>
          [Paren.lparen] ++ es.flatten ++ [Paren.rparen]) ''
          {es : List (List Paren) | List.Forall₂ (fun x e => e ∈ CumulativeSet.enc x) xs es} := by
      ext w
      rw [CumulativeSet.enc_succ]
      constructor
      · rintro ⟨xs, es, hnd, hmem, hrel, rfl⟩
        exact Set.mem_iUnion.mpr ⟨xs, Set.mem_iUnion.mpr ⟨⟨hnd, hmem⟩, ⟨es, hrel, rfl⟩⟩⟩
      · intro hw
        rcases Set.mem_iUnion.mp hw with ⟨xs, hw'⟩
        rcases Set.mem_iUnion.mp hw' with ⟨⟨hnd, hmem⟩, ⟨es, hrel, rfl⟩⟩
        exact ⟨xs, es, hnd, hmem, hrel, rfl⟩
    rw [heq]
    exact Set.Finite.biUnion hSxs_fin fun xs _ =>
      Set.Finite.image _ (finite_forall₂_list _ (fun x => CumulativeSet.finite_enc x) xs)

/-- The Section 4 language `L_n = ⋃_{X ∈ V_{n+1}} enc(X)` is finite for every `n : ℕ`. -/
theorem CumulativeSet.finite_lang (n : ℕ) :
    Set.Finite (CumulativeSet.lang n : Set (List Paren)) := by
  have heq : (CumulativeSet.lang n : Set (List Paren)) =
      ⋃ X : CumulativeSet (n + 1), (CumulativeSet.enc X : Set (List Paren)) := by
    ext w
    exact Set.mem_iUnion.symm
  rw [heq]
  exact Set.finite_iUnion fun X => CumulativeSet.finite_enc X

/-- Cardinality lower bound from Section 4 (`regame.tex` line 389):
for every `n : ℕ`, `|L_n| ≥ twr(n)`. -/
theorem CumulativeSet.tower_le_ncard_lang (n : ℕ) :
    tower n ≤ Set.ncard (CumulativeSet.lang n : Set (List Paren)) := by
  classical
  let f : CumulativeSet (n + 1) → List Paren := fun X => (CumulativeSet.enc_nonempty X).choose
  have hinj : Function.Injective f := fun X Y hXY =>
    CumulativeSet.enc_disjoint (CumulativeSet.enc_nonempty X).choose_spec
      (by
        change f X ∈ CumulativeSet.enc Y
        rw [hXY]
        exact (CumulativeSet.enc_nonempty Y).choose_spec)
  have hsub : Set.range f ⊆ (CumulativeSet.lang n : Set (List Paren)) := by
    rintro w ⟨X, rfl⟩
    exact ⟨X, (CumulativeSet.enc_nonempty X).choose_spec⟩
  calc tower n
      = Fintype.card (CumulativeSet (n + 1)) := (card_cumulativeSet_succ n).symm
    _ = Nat.card (CumulativeSet (n + 1)) := Nat.card_eq_fintype_card.symm
    _ = Set.ncard (Set.range f) := (Set.ncard_range_of_injective hinj).symm
    _ ≤ Set.ncard (CumulativeSet.lang n : Set (List Paren)) :=
        Set.ncard_le_ncard hsub (CumulativeSet.finite_lang n)

end Papers.arxiv_2109_08324
