module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Romano, "On the complexity of SAT",
   arXiv:2111.06967, https://arxiv.org/abs/2111.06967. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.SetNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Interval.Finset.Nat

/-!
# Boolean Expression Syntax and Satisfiability

This module formalizes Section 1 (`on_the_complexity_of_sat.tex:37-105`, `arXiv:2111.06967`):
the 8-symbol alphabet `Σ = {x, 0, 1, ∧, ∨, ¬, (, )}`, binary-indexed Boolean variables `x_k`
(`k ≥ 1`), Boolean expressions over `Σ` with precedence `¬ > ∧ > ∨`, expression length, the
bounded-length expression sets `BoolExp_≤(n)`, truth assignments, evaluation, satisfiability,
and the language `SAT ⊆ Σ*`.

## Main definitions

* `Papers.arxiv_2111_06967.SatSymbol`: the 8-symbol alphabet `Σ`.
* `Papers.arxiv_2111_06967.varWord`, `Papers.arxiv_2111_06967.IsBoolVar`: binary-encoded
  Boolean variables `x_k` for `k ≥ 1`.
* `Papers.arxiv_2111_06967.IsBoolExprStr`: the inductive string language of Boolean expressions.
* `Papers.arxiv_2111_06967.StratExpr`, `Papers.arxiv_2111_06967.BoolExpr`: precedence-stratified
  Boolean expression ASTs (`¬ > ∧ > ∨`) with injective rendering `StratExpr.toWord`.
* `Papers.arxiv_2111_06967.boolExpLe`, `Papers.arxiv_2111_06967.wordsOfLength`: bounded-length
  expression sets and fixed-length words `Σ^k`.
* `Papers.arxiv_2111_06967.Satisfies`, `Papers.arxiv_2111_06967.IsSatisfiable`,
  `Papers.arxiv_2111_06967.SAT`: truth evaluation, satisfiability, and the language `SAT ⊆ Σ*`.

## Main results

* `Papers.arxiv_2111_06967.card_satSymbol`: `Fintype.card SatSymbol = 8`.
* `Papers.arxiv_2111_06967.isBoolVar_iff_exists_varWord`,
  `Papers.arxiv_2111_06967.varWord_injective`: exact characterization of binary-indexed
  Boolean variables.
* `Papers.arxiv_2111_06967.StratExpr.toWord_injective`,
  `Papers.arxiv_2111_06967.isBoolExprStr_iff_mem_range_toWord`: unique parseability and exact
  equivalence between the inductive string grammar and precedence-stratified ASTs.
* `Papers.arxiv_2111_06967.prop_bool_exp_subset`: Proposition `prop:bool_exp_subset`
  (`on_the_complexity_of_sat.tex:191-197`), `BoolExp_≤(n) ⊆ ⋃ k ≤ n, Σ^k`.
-/

public section

namespace Papers.arxiv_2111_06967

/-! ### Alphabet and Boolean Variables (Definitions 1.1–1.2) -/

/-- The eight input symbols of the SAT alphabet `Σ = {x, 0, 1, ∧, ∨, ¬, (, )}`
(Definition 1.1, `on_the_complexity_of_sat.tex:39-57`). -/
inductive SatSymbol : Type
  /-- Variable prefix symbol `x`. -/
  | x
  /-- Binary digit `0`. -/
  | zero
  /-- Binary digit `1`. -/
  | one
  /-- Conjunction operator `∧`. -/
  | and
  /-- Disjunction operator `∨`. -/
  | or
  /-- Negation operator `¬`. -/
  | not
  /-- Left parenthesis `(`. -/
  | lparen
  /-- Right parenthesis `)`. -/
  | rparen
deriving DecidableEq, Repr, Inhabited

instance : Fintype SatSymbol where
  elems := {.x, .zero, .one, .and, .or, .not, .lparen, .rparen}
  complete s := by cases s <;> decide

/-- The alphabet `Σ` contains exactly 8 symbols (`on_the_complexity_of_sat.tex:219`). -/
theorem card_satSymbol : Fintype.card SatSymbol = 8 := by rfl

/-- Binary digits (most-significant bit first) of a natural number over `{0, 1}`, returning `[]`
for `0` (Definition 1.2, `on_the_complexity_of_sat.tex:59-63`). -/
def binaryDigits (k : ℕ) : List SatSymbol :=
  if k = 0 then []
  else if k = 1 then [.one]
  else binaryDigits (k / 2) ++ [if k % 2 = 0 then .zero else .one]
termination_by k

/-- `binaryDigits 0` is empty. -/
@[simp]
theorem binaryDigits_zero : binaryDigits 0 = [] := by
  rw [binaryDigits]
  rfl

/-- `binaryDigits 1` is `[.one]`. -/
@[simp]
theorem binaryDigits_one : binaryDigits 1 = [.one] := by
  rw [binaryDigits]
  rfl

/-- Unfolding equation for `binaryDigits` at `k ≥ 2`. -/
theorem binaryDigits_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    binaryDigits k = binaryDigits (k / 2) ++ [if k % 2 = 0 then .zero else .one] := by
  rw [binaryDigits]
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp [h0, h1]

/-- Every positive integer has a binary representation starting with `1`. -/
theorem binaryDigits_head?_of_pos {k : ℕ} (hk : 0 < k) :
    (binaryDigits k).head? = some .one := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk2
    · simp
    · rw [binaryDigits_of_two_le hk2]
      have hdiv_pos : 0 < k / 2 := Nat.div_pos hk2 (by omega)
      have hhead := ih (k / 2) (Nat.div_lt_self hk (by omega)) hdiv_pos
      cases hbd : binaryDigits (k / 2) with
      | nil => rw [hbd] at hhead; simp at hhead
      | cons a l => rw [hbd] at hhead; simpa using hhead

/-- Every symbol of `binaryDigits k` is `0` or `1`. -/
theorem mem_binaryDigits_zero_or_one (k : ℕ) :
    ∀ c ∈ binaryDigits k, c = .zero ∨ c = .one := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h1 : k = 1
      · subst h1; simp
      · have hk2 : 2 ≤ k := by omega
        rw [binaryDigits_of_two_le hk2]
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact ih (k / 2) (Nat.div_lt_self (by omega) (by omega)) c hc
        · simp only [List.mem_singleton] at hc
          split_ifs at hc <;> simp [hc]

/-- Decode a list of binary symbols (`0`/`1`) from most-significant bit to natural number. -/
def ofBinaryDigits (w : List SatSymbol) : ℕ :=
  w.foldl (fun acc c ↦ 2 * acc + if c = .one then 1 else 0) 0

/-- Decoding a list with one appended symbol shifts left and adds the new bit. -/
theorem ofBinaryDigits_append_singleton (w : List SatSymbol) (c : SatSymbol) :
    ofBinaryDigits (w ++ [c]) = 2 * ofBinaryDigits w + if c = .one then 1 else 0 := by
  simp [ofBinaryDigits]

/-- Decoding `binaryDigits k` recovers `k`. -/
@[simp]
theorem ofBinaryDigits_binaryDigits (k : ℕ) : ofBinaryDigits (binaryDigits k) = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h0 : k = 0
    · subst h0; simp [ofBinaryDigits]
    · by_cases h1 : k = 1
      · subst h1; simp [ofBinaryDigits]
      · have hk2 : 2 ≤ k := by omega
        rw [binaryDigits_of_two_le hk2, ofBinaryDigits_append_singleton,
          ih (k / 2) (Nat.div_lt_self (by omega) (by omega))]
        by_cases hmod : k % 2 = 0
        · simp only [hmod, ↓reduceIte, reduceCtorEq, add_zero]
          omega
        · simp only [hmod, ↓reduceIte]
          omega

/-- Any binary word over `{0, 1}` starting with `1` decodes to a positive integer whose
`binaryDigits` is that word. -/
theorem binaryDigits_ofBinaryDigits {w : List SatSymbol}
    (hhead : w.head? = some .one) (hbits : ∀ c ∈ w, c = .zero ∨ c = .one) :
    0 < ofBinaryDigits w ∧ binaryDigits (ofBinaryDigits w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp at hhead
  | append_singleton u c ih =>
    cases u with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨Nat.one_pos, by simp [ofBinaryDigits]⟩
    | cons a l =>
      have hu_head : (a :: l).head? = some .one := by simpa using hhead
      have hu_bits : ∀ d ∈ a :: l, d = .zero ∨ d = .one :=
        fun d hd ↦ hbits d (List.mem_append_left _ hd)
      obtain ⟨hpos, hdig⟩ := ih hu_head hu_bits
      have hc : c = .zero ∨ c = .one := hbits c (by simp)
      rw [ofBinaryDigits_append_singleton]
      have hge2 : 2 ≤ 2 * ofBinaryDigits (a :: l) + if c = .one then 1 else 0 := by omega
      refine ⟨by omega, ?_⟩
      rw [binaryDigits_of_two_le hge2]
      rcases hc with rfl | rfl
      · simp [hdig]
      · have hdiv : (2 * ofBinaryDigits (a :: l) + 1) / 2 = ofBinaryDigits (a :: l) := by omega
        have hmod : (2 * ofBinaryDigits (a :: l) + 1) % 2 = 1 := by omega
        simp [hdiv, hmod, hdig]

/-- The string representation `xw` of the `k`-th Boolean variable (`k ≥ 1`), where `w` is the
binary representation of `k` starting with `1`
(Definition 1.2, `on_the_complexity_of_sat.tex:59-63`). -/
def varWord (k : ℕ) : List SatSymbol :=
  .x :: binaryDigits k

/-- Predicate characterizing Boolean variable strings `xw` with `w ∈ 1{0, 1}*`
(Definition 1.2, `on_the_complexity_of_sat.tex:59-63`). -/
def IsBoolVar (s : List SatSymbol) : Prop :=
  ∃ w : List SatSymbol, w.head? = some .one ∧ (∀ c ∈ w, c = .zero ∨ c = .one) ∧ s = .x :: w

/-- A string is a Boolean variable iff it is `varWord k` for some positive index `k`. -/
theorem isBoolVar_iff_exists_varWord {s : List SatSymbol} :
    IsBoolVar s ↔ ∃ k : ℕ, 0 < k ∧ s = varWord k := by
  constructor
  · rintro ⟨w, hhead, hbits, rfl⟩
    obtain ⟨hpos, hdig⟩ := binaryDigits_ofBinaryDigits hhead hbits
    exact ⟨ofBinaryDigits w, hpos, by simp [varWord, hdig]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨binaryDigits k, binaryDigits_head?_of_pos hk, mem_binaryDigits_zero_or_one k, rfl⟩

/-- Distinct positive variable indices produce distinct variable strings. -/
theorem varWord_injective {k₁ k₂ : ℕ} (h : varWord k₁ = varWord k₂) : k₁ = k₂ := by
  have hdig : binaryDigits k₁ = binaryDigits k₂ := List.cons.inj h |>.2
  calc k₁ = ofBinaryDigits (binaryDigits k₁) := (ofBinaryDigits_binaryDigits k₁).symm
    _ = ofBinaryDigits (binaryDigits k₂) := by rw [hdig]
    _ = k₂ := ofBinaryDigits_binaryDigits k₂

/-- The string representation of `x_1` is `x1`. -/
@[simp]
theorem varWord_one : varWord 1 = [.x, .one] := by
  simp [varWord]

/-- The string representation of `x_1` has length 2. -/
theorem length_varWord_one : (varWord 1).length = 2 := by
  simp [varWord_one]

/-- Every positive variable string has length at least 2. -/
theorem two_le_length_varWord {k : ℕ} (hk : 0 < k) : 2 ≤ (varWord k).length := by
  have hhead := binaryDigits_head?_of_pos hk
  cases hbd : binaryDigits k with
  | nil => rw [hbd] at hhead; simp at hhead
  | cons a l => simp [varWord, hbd]

/-- Every variable `x_k` with `k ≥ 2` has string length at least 3. -/
theorem three_le_length_varWord {k : ℕ} (hk : 2 ≤ k) : 3 ≤ (varWord k).length := by
  have hdiv_pos : 0 < k / 2 := Nat.div_pos hk (by omega)
  have hhead := binaryDigits_head?_of_pos hdiv_pos
  rw [varWord, binaryDigits_of_two_le hk]
  cases hbd : binaryDigits (k / 2) with
  | nil => rw [hbd] at hhead; simp at hhead
  | cons a l => simp

/-! ### Boolean Expressions and Precedence Grammar (Definitions 1.3–1.5) -/

/-- Inductive string language of Boolean expressions over `Σ`
(Definition 1.3, `on_the_complexity_of_sat.tex:65-77`). -/
inductive IsBoolExprStr : List SatSymbol → Prop
  /-- Every Boolean variable is a Boolean expression. -/
  | var {s : List SatSymbol} (h : IsBoolVar s) : IsBoolExprStr s
  /-- Parenthesization `(A)`. -/
  | paren {a : List SatSymbol} (ha : IsBoolExprStr a) :
      IsBoolExprStr (.lparen :: a ++ [.rparen])
  /-- Logical negation `¬A`. -/
  | not {a : List SatSymbol} (ha : IsBoolExprStr a) : IsBoolExprStr (.not :: a)
  /-- Logical conjunction `A ∧ B`. -/
  | and {a b : List SatSymbol} (ha : IsBoolExprStr a) (hb : IsBoolExprStr b) :
      IsBoolExprStr (a ++ .and :: b)
  /-- Logical disjunction `A ∨ B`. -/
  | or {a b : List SatSymbol} (ha : IsBoolExprStr a) (hb : IsBoolExprStr b) :
      IsBoolExprStr (a ++ .or :: b)

/-- Syntactic precedence levels encoding `¬ > ∧ > ∨`
(Definition 1.1, `on_the_complexity_of_sat.tex:53`). -/
inductive Precedence : Type
  /-- Atomic expressions: Boolean variables and parenthesized expressions. -/
  | atom
  /-- Unary negation expressions (highest precedence). -/
  | neg
  /-- Conjunction terms (middle precedence). -/
  | term
  /-- Top-level disjunction expressions (lowest precedence). -/
  | expr
deriving DecidableEq, Repr

/-- Precedence-stratified Boolean expression ASTs respecting `¬ > ∧ > ∨`, with right-associative
`∧` and `∨` chains so every expression string parses uniquely
(Definitions 1.1–1.3, `on_the_complexity_of_sat.tex:39-77`). -/
inductive StratExpr : Precedence → Type
  /-- A Boolean variable `x_k` with positive index `k ≥ 1`. -/
  | var (k : ℕ) (hk : 0 < k) : StratExpr .atom
  /-- A parenthesized Boolean expression `(E)`. -/
  | paren (e : StratExpr .expr) : StratExpr .atom
  /-- Embedding of an atom as a negation-level expression. -/
  | ofAtom (a : StratExpr .atom) : StratExpr .neg
  /-- Logical negation `¬U`. -/
  | not (u : StratExpr .neg) : StratExpr .neg
  /-- Embedding of a negation-level expression as a conjunction term. -/
  | ofNeg (u : StratExpr .neg) : StratExpr .term
  /-- Logical conjunction `U ∧ T`. -/
  | and (u : StratExpr .neg) (t : StratExpr .term) : StratExpr .term
  /-- Embedding of a conjunction term as a top-level expression. -/
  | ofTerm (t : StratExpr .term) : StratExpr .expr
  /-- Logical disjunction `T ∨ E`. -/
  | or (t : StratExpr .term) (e : StratExpr .expr) : StratExpr .expr
deriving DecidableEq

/-- Top-level Boolean expressions (Definitions 1.1–1.3). -/
abbrev BoolExpr : Type := StratExpr .expr

namespace StratExpr

/-- Render a stratified Boolean expression to its concrete string in `Σ*`. -/
def toWord : {p : Precedence} → StratExpr p → List SatSymbol
  | _, .var k _ => varWord k
  | _, .paren e => .lparen :: e.toWord ++ [.rparen]
  | _, .ofAtom a => a.toWord
  | _, .not u => .not :: u.toWord
  | _, .ofNeg u => u.toWord
  | _, .and u t => u.toWord ++ .and :: t.toWord
  | _, .ofTerm t => t.toWord
  | _, .or t e => t.toWord ++ .or :: e.toWord

/-- Length of a Boolean expression, i.e., the number of symbol positions in its string
(Definition 1.4, `on_the_complexity_of_sat.tex:79-82`). -/
def length {p : Precedence} (e : StratExpr p) : ℕ :=
  e.toWord.length

/-- The length of an expression equals the length of its rendered word. -/
theorem length_eq_toWord_length {p : Precedence} (e : StratExpr p) :
    e.length = e.toWord.length := by rfl

@[simp] theorem toWord_var (k : ℕ) (hk : 0 < k) :
    (StratExpr.var k hk).toWord = varWord k := by rfl
@[simp] theorem toWord_paren (e : BoolExpr) :
    (StratExpr.paren e).toWord = .lparen :: e.toWord ++ [.rparen] := by rfl
@[simp] theorem toWord_ofAtom (a : StratExpr .atom) :
    (StratExpr.ofAtom a).toWord = a.toWord := by rfl
@[simp] theorem toWord_not (u : StratExpr .neg) :
    (StratExpr.not u).toWord = .not :: u.toWord := by rfl
@[simp] theorem toWord_ofNeg (u : StratExpr .neg) :
    (StratExpr.ofNeg u).toWord = u.toWord := by rfl
@[simp] theorem toWord_and (u : StratExpr .neg) (t : StratExpr .term) :
    (StratExpr.and u t).toWord = u.toWord ++ .and :: t.toWord := by rfl
@[simp] theorem toWord_ofTerm (t : StratExpr .term) :
    (StratExpr.ofTerm t).toWord = t.toWord := by rfl
@[simp] theorem toWord_or (t : StratExpr .term) (e : BoolExpr) :
    (StratExpr.or t e).toWord = t.toWord ++ .or :: e.toWord := by rfl

@[simp] theorem length_var (k : ℕ) (hk : 0 < k) :
    (StratExpr.var k hk).length = (varWord k).length := by rfl
@[simp] theorem length_paren (e : BoolExpr) :
    (StratExpr.paren e).length = e.length + 2 := by
  simp [length]
@[simp] theorem length_ofAtom (a : StratExpr .atom) :
    (StratExpr.ofAtom a).length = a.length := by rfl
@[simp] theorem length_not (u : StratExpr .neg) :
    (StratExpr.not u).length = u.length + 1 := by simp [length]
@[simp] theorem length_ofNeg (u : StratExpr .neg) :
    (StratExpr.ofNeg u).length = u.length := by rfl
@[simp] theorem length_and (u : StratExpr .neg) (t : StratExpr .term) :
    (StratExpr.and u t).length = u.length + 1 + t.length := by
  simp [length]
  omega
@[simp] theorem length_ofTerm (t : StratExpr .term) :
    (StratExpr.ofTerm t).length = t.length := by rfl
@[simp] theorem length_or (t : StratExpr .term) (e : BoolExpr) :
    (StratExpr.or t e).length = t.length + 1 + e.length := by
  simp [length]
  omega

/-- Construct the Boolean variable expression `x_k` (`k ≥ 1`) at top-level precedence. -/
def mkVar (k : ℕ) (hk : 0 < k) : BoolExpr :=
  .ofTerm (.ofNeg (.ofAtom (.var k hk)))

/-- Rendering of `mkVar k hk` is `varWord k`. -/
@[simp]
theorem toWord_mkVar (k : ℕ) (hk : 0 < k) : (mkVar k hk).toWord = varWord k := by rfl

/-- Evaluate a stratified Boolean expression under a truth assignment `T : ℕ → Bool`
(Definition 1.6, `on_the_complexity_of_sat.tex:94-96`). -/
def eval : {p : Precedence} → StratExpr p → (ℕ → Bool) → Bool
  | _, .var k _, T => T k
  | _, .paren e, T => e.eval T
  | _, .ofAtom a, T => a.eval T
  | _, .not u, T => !(u.eval T)
  | _, .ofNeg u, T => u.eval T
  | _, .and u t, T => u.eval T && t.eval T
  | _, .ofTerm t, T => t.eval T
  | _, .or t e, T => t.eval T || e.eval T

@[simp] theorem eval_var (k : ℕ) (hk : 0 < k) (T : ℕ → Bool) :
    (StratExpr.var k hk).eval T = T k := by rfl
@[simp] theorem eval_paren (e : BoolExpr) (T : ℕ → Bool) :
    (StratExpr.paren e).eval T = e.eval T := by rfl
@[simp] theorem eval_ofAtom (a : StratExpr .atom) (T : ℕ → Bool) :
    (StratExpr.ofAtom a).eval T = a.eval T := by rfl
@[simp] theorem eval_not (u : StratExpr .neg) (T : ℕ → Bool) :
    (StratExpr.not u).eval T = !(u.eval T) := by rfl
@[simp] theorem eval_ofNeg (u : StratExpr .neg) (T : ℕ → Bool) :
    (StratExpr.ofNeg u).eval T = u.eval T := by rfl
@[simp] theorem eval_and (u : StratExpr .neg) (t : StratExpr .term) (T : ℕ → Bool) :
    (StratExpr.and u t).eval T = (u.eval T && t.eval T) := by rfl
@[simp] theorem eval_ofTerm (t : StratExpr .term) (T : ℕ → Bool) :
    (StratExpr.ofTerm t).eval T = t.eval T := by rfl
@[simp] theorem eval_or (t : StratExpr .term) (e : BoolExpr) (T : ℕ → Bool) :
    (StratExpr.or t e).eval T = (t.eval T || e.eval T) := by rfl
@[simp] theorem eval_mkVar (k : ℕ) (hk : 0 < k) (T : ℕ → Bool) :
    (mkVar k hk).eval T = T k := by rfl

/-- The finite set of variable indices occurring in a Boolean expression. -/
def vars : {p : Precedence} → StratExpr p → Finset ℕ
  | _, .var k _ => {k}
  | _, .paren e => e.vars
  | _, .ofAtom a => a.vars
  | _, .not u => u.vars
  | _, .ofNeg u => u.vars
  | _, .and u t => u.vars ∪ t.vars
  | _, .ofTerm t => t.vars
  | _, .or t e => t.vars ∪ e.vars

@[simp] theorem vars_var (k : ℕ) (hk : 0 < k) : (StratExpr.var k hk).vars = {k} := by rfl
@[simp] theorem vars_paren (e : BoolExpr) : (StratExpr.paren e).vars = e.vars := by rfl
@[simp] theorem vars_ofAtom (a : StratExpr .atom) : (StratExpr.ofAtom a).vars = a.vars := by rfl
@[simp] theorem vars_not (u : StratExpr .neg) : (StratExpr.not u).vars = u.vars := by rfl
@[simp] theorem vars_ofNeg (u : StratExpr .neg) : (StratExpr.ofNeg u).vars = u.vars := by rfl
@[simp] theorem vars_and (u : StratExpr .neg) (t : StratExpr .term) :
    (StratExpr.and u t).vars = u.vars ∪ t.vars := by rfl
@[simp] theorem vars_ofTerm (t : StratExpr .term) : (StratExpr.ofTerm t).vars = t.vars := by rfl
@[simp] theorem vars_or (t : StratExpr .term) (e : BoolExpr) :
    (StratExpr.or t e).vars = t.vars ∪ e.vars := by rfl
@[simp] theorem vars_mkVar (k : ℕ) (hk : 0 < k) : (mkVar k hk).vars = {k} := by rfl

/-- Every Boolean expression contains at least one variable. -/
theorem vars_nonempty : ∀ {p : Precedence} (e : StratExpr p), e.vars.Nonempty
  | _, .var k _ => ⟨k, by simp⟩
  | _, .paren e => e.vars_nonempty
  | _, .ofAtom a => a.vars_nonempty
  | _, .not u => u.vars_nonempty
  | _, .ofNeg u => u.vars_nonempty
  | _, .and u _ => u.vars_nonempty.mono Finset.subset_union_left
  | _, .ofTerm t => t.vars_nonempty
  | _, .or t _ => t.vars_nonempty.mono Finset.subset_union_left

/-- Every variable index occurring in a Boolean expression is positive. -/
theorem pos_of_mem_vars : ∀ {p : Precedence} (e : StratExpr p) {k : ℕ}, k ∈ e.vars → 0 < k
  | _, .var _ hk, _, h => by
      simp only [vars_var, Finset.mem_singleton] at h
      exact h ▸ hk
  | _, .paren e, _, h => e.pos_of_mem_vars h
  | _, .ofAtom a, _, h => a.pos_of_mem_vars h
  | _, .not u, _, h => u.pos_of_mem_vars h
  | _, .ofNeg u, _, h => u.pos_of_mem_vars h
  | _, .and u t, _, h => by
      rcases Finset.mem_union.mp h with hu | ht
      · exact u.pos_of_mem_vars hu
      · exact t.pos_of_mem_vars ht
  | _, .ofTerm t, _, h => t.pos_of_mem_vars h
  | _, .or t e, _, h => by
      rcases Finset.mem_union.mp h with ht | he
      · exact t.pos_of_mem_vars ht
      · exact e.pos_of_mem_vars he

/-- Two truth assignments that agree on every variable in `e.vars` give the same value on `e`. -/
theorem eval_congr : ∀ {p : Precedence} (e : StratExpr p) {T₁ T₂ : ℕ → Bool},
    (∀ k ∈ e.vars, T₁ k = T₂ k) → e.eval T₁ = e.eval T₂
  | _, .var k _, _, _, h => h k (by simp)
  | _, .paren e, _, _, h => e.eval_congr h
  | _, .ofAtom a, _, _, h => a.eval_congr h
  | _, .not u, _, _, h => congrArg (!·) (u.eval_congr h)
  | _, .ofNeg u, _, _, h => u.eval_congr h
  | _, .and u t, _, _, h => by
      simp only [eval_and]
      rw [u.eval_congr (fun k hk ↦ h k (Finset.mem_union_left _ hk)),
        t.eval_congr (fun k hk ↦ h k (Finset.mem_union_right _ hk))]
  | _, .ofTerm t, _, _, h => t.eval_congr h
  | _, .or t e, _, _, h => by
      simp only [eval_or]
      rw [t.eval_congr (fun k hk ↦ h k (Finset.mem_union_left _ hk)),
        e.eval_congr (fun k hk ↦ h k (Finset.mem_union_right _ hk))]

/-- Maximum variable index occurring in a Boolean expression. -/
def maxVar {p : Precedence} (e : StratExpr p) : ℕ :=
  e.vars.max' e.vars_nonempty

/-- The maximum variable index of an expression occurs in its variable set. -/
theorem maxVar_mem_vars {p : Precedence} (e : StratExpr p) : e.maxVar ∈ e.vars :=
  Finset.max'_mem _ _

/-- The maximum variable index of any Boolean expression is positive. -/
theorem maxVar_pos {p : Precedence} (e : StratExpr p) : 0 < e.maxVar :=
  e.pos_of_mem_vars e.maxVar_mem_vars

/-- Every variable occurring in `e` has index at most `e.maxVar`. -/
theorem le_maxVar_of_mem_vars {p : Precedence} (e : StratExpr p) {k : ℕ} (hk : k ∈ e.vars) :
    k ≤ e.maxVar :=
  Finset.le_max' _ _ hk

/-- `e.maxVar ≤ n` iff every variable index occurring in `e` is at most `n`. -/
theorem maxVar_le_iff {p : Precedence} (e : StratExpr p) {n : ℕ} :
    e.maxVar ≤ n ↔ ∀ k ∈ e.vars, k ≤ n :=
  Finset.max'_le_iff _ _

/-- Number of distinct variables occurring in a Boolean expression. -/
def numVars {p : Precedence} (e : StratExpr p) : ℕ :=
  e.vars.card

/-- If every variable index in `e` is at most `n`, then `e` contains at most `n` distinct
variables. -/
theorem numVars_le_of_maxVar_le {p : Precedence} (e : StratExpr p) {n : ℕ}
    (h : e.maxVar ≤ n) : e.numVars ≤ n := by
  have hsub : e.vars ⊆ Finset.Icc 1 n := by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨e.pos_of_mem_vars hk, (e.maxVar_le_iff.mp h) k hk⟩
  calc e.numVars = e.vars.card := rfl
    _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
    _ = n := by simp

/-! ### Unique Parsing and Equivalence with `IsBoolExprStr` -/

private def takeBits : List SatSymbol → List SatSymbol × List SatSymbol
  | .zero :: rest =>
      let p := takeBits rest
      (.zero :: p.1, p.2)
  | .one :: rest =>
      let p := takeBits rest
      (.one :: p.1, p.2)
  | rest => ([], rest)

private theorem takeBits_append {w rest : List SatSymbol}
    (hw : ∀ c ∈ w, c = .zero ∨ c = .one)
    (h0 : rest.head? ≠ some .zero) (h1 : rest.head? ≠ some .one) :
    takeBits (w ++ rest) = (w, rest) := by
  induction w with
  | nil =>
    cases rest with
    | nil => rfl
    | cons a l =>
      cases a <;> simp [takeBits] at h0 h1 ⊢
  | cons a l ih =>
    have ha := hw a (by simp)
    have hl : ∀ c ∈ l, c = .zero ∨ c = .one := fun c hc ↦ hw c (by simp [hc])
    rcases ha with rfl | rfl
    · simp [takeBits, ih hl]
    · simp [takeBits, ih hl]

private def astDepth : {p : Precedence} → StratExpr p → ℕ
  | _, .var _ _ => 1
  | _, .paren e => e.astDepth + 1
  | _, .ofAtom a => a.astDepth + 1
  | _, .not u => u.astDepth + 1
  | _, .ofNeg u => u.astDepth + 1
  | _, .and u t => max u.astDepth t.astDepth + 1
  | _, .ofTerm t => t.astDepth + 1
  | _, .or t e => max t.astDepth e.astDepth + 1

private def parse : ℕ → (p : Precedence) → List SatSymbol → Option (StratExpr p × List SatSymbol)
  | 0, _, _ => none
  | fuel + 1, .atom, s =>
    match s with
    | .x :: .one :: rest =>
      let p := takeBits rest
      let k := ofBinaryDigits (.one :: p.1)
      if hk : 0 < k then some (.var k hk, p.2) else none
    | .lparen :: rest =>
      match parse fuel .expr rest with
      | some (e, .rparen :: rem) => some (.paren e, rem)
      | _ => none
    | _ => none
  | fuel + 1, .neg, s =>
    match s with
    | .not :: rest =>
      match parse fuel .neg rest with
      | some (u, rem) => some (.not u, rem)
      | none => none
    | _ =>
      match parse fuel .atom s with
      | some (a, rem) => some (.ofAtom a, rem)
      | none => none
  | fuel + 1, .term, s =>
    match parse fuel .neg s with
    | some (u, .and :: rest) =>
      match parse fuel .term rest with
      | some (t, rem) => some (.and u t, rem)
      | none => none
    | some (u, rem) => some (.ofNeg u, rem)
    | none => none
  | fuel + 1, .expr, s =>
    match parse fuel .term s with
    | some (t, .or :: rest) =>
      match parse fuel .expr rest with
      | some (e, rem) => some (.or t e, rem)
      | none => none
    | some (t, rem) => some (.ofTerm t, rem)
    | none => none

private def restOk : Precedence → List SatSymbol → Prop
  | .atom, rest => rest.head? ≠ some .zero ∧ rest.head? ≠ some .one
  | .neg, rest => rest.head? ≠ some .zero ∧ rest.head? ≠ some .one
  | .term, rest =>
      rest.head? ≠ some .zero ∧ rest.head? ≠ some .one ∧ rest.head? ≠ some .and
  | .expr, rest =>
      rest.head? ≠ some .zero ∧ rest.head? ≠ some .one ∧
      rest.head? ≠ some .and ∧ rest.head? ≠ some .or

private theorem head?_toWord_atom_ne_not (a : StratExpr .atom) :
    a.toWord.head? ≠ some .not := by
  cases a with
  | var k hk => simp [toWord, varWord]
  | paren e => simp [toWord]

private theorem parse_toWord_append :
    ∀ {p : Precedence} (e : StratExpr p) (fuel : ℕ) (rest : List SatSymbol),
      e.astDepth ≤ fuel → restOk p rest →
      parse fuel p (e.toWord ++ rest) = some (e, rest)
  | _, .var k hk, fuel, rest, hfuel, hrest => by
    cases fuel with
    | zero => simp [astDepth] at hfuel
    | succ f =>
      have hhead := binaryDigits_head?_of_pos hk
      have hbits := mem_binaryDigits_zero_or_one k
      cases hbd : binaryDigits k with
      | nil => rw [hbd] at hhead; simp at hhead
      | cons b bs =>
        rw [hbd] at hhead hbits
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hbs : ∀ c ∈ bs, c = .zero ∨ c = .one := fun c hc ↦ hbits c (by simp [hc])
        have htb := takeBits_append hbs hrest.1 hrest.2
        have hof : ofBinaryDigits (.one :: bs) = k := by
          rw [← hbd, ofBinaryDigits_binaryDigits]
        simp only [toWord, varWord, hbd, List.cons_append, parse, htb, hof, hk, ↓reduceDIte]
  | _, .paren e, fuel, rest, hfuel, _ => by
    cases fuel with
    | zero => simp [astDepth] at hfuel
    | succ f =>
      have ih := parse_toWord_append e f (.rparen :: rest)
        (by simp [astDepth] at hfuel; omega) (by simp [restOk])
      simp only [toWord, List.cons_append, List.append_assoc, List.nil_append, parse, ih]
  | _, .ofAtom a, fuel, rest, hfuel, hrest => by
    cases fuel with
    | zero => simp [astDepth] at hfuel
    | succ f =>
      have ih := parse_toWord_append a f rest (by simp [astDepth] at hfuel; omega) hrest
      have hne := head?_toWord_atom_ne_not a
      cases hw : a.toWord with
      | nil =>
        cases a <;> simp [toWord, varWord] at hw
      | cons c cs =>
        rw [hw, List.cons_append] at ih
        rw [hw] at hne
        have hc : c ≠ .not := by simpa using hne
        cases c with
        | not => exact (hc rfl).elim
        | x | zero | one | and | or | lparen | rparen =>
          simp only [toWord, hw, List.cons_append, parse, ih]
  | _, .not u, fuel, rest, hfuel, hrest => by
    cases fuel with
    | zero => simp [astDepth] at hfuel
    | succ f =>
      have ih := parse_toWord_append u f rest (by simp [astDepth] at hfuel; omega) hrest
      simp only [toWord, List.cons_append, parse, ih]
  | _, .ofNeg u, fuel, rest, hfuel, hrest => by
    cases fuel with
    | zero => simp [astDepth] at hfuel
    | succ f =>
      have ih := parse_toWord_append u f rest (by simp [astDepth] at hfuel; omega)
        ⟨hrest.1, hrest.2.1⟩
      simp only [toWord, parse, ih]
      cases rest with
      | nil => rfl
      | cons c cs =>
        have hc : c ≠ .and := by simpa using hrest.2.2
        cases c with
        | and => exact (hc rfl).elim
        | x | zero | one | or | not | lparen | rparen => rfl
  | _, .and u t, fuel, rest, hfuel, hrest => by
    cases fuel with
    | zero => simp [astDepth] at hfuel
    | succ f =>
      have ihu := parse_toWord_append u f (.and :: (t.toWord ++ rest))
        (by simp [astDepth] at hfuel; omega) (by simp [restOk])
      have iht := parse_toWord_append t f rest
        (by simp [astDepth] at hfuel; omega) hrest
      simp only [toWord, List.append_assoc, List.cons_append, parse, ihu, iht]
  | _, .ofTerm t, fuel, rest, hfuel, hrest => by
    cases fuel with
    | zero => simp [astDepth] at hfuel
    | succ f =>
      have ih := parse_toWord_append t f rest (by simp [astDepth] at hfuel; omega)
        ⟨hrest.1, hrest.2.1, hrest.2.2.1⟩
      simp only [toWord, parse, ih]
      cases rest with
      | nil => rfl
      | cons c cs =>
        have hc : c ≠ .or := by simpa using hrest.2.2.2
        cases c with
        | or => exact (hc rfl).elim
        | x | zero | one | and | not | lparen | rparen => rfl
  | _, .or t e, fuel, rest, hfuel, hrest => by
    cases fuel with
    | zero => simp [astDepth] at hfuel
    | succ f =>
      have iht := parse_toWord_append t f (.or :: (e.toWord ++ rest))
        (by simp [astDepth] at hfuel; omega) (by simp [restOk])
      have ihe := parse_toWord_append e f rest
        (by simp [astDepth] at hfuel; omega) hrest
      simp only [toWord, List.append_assoc, List.cons_append, parse, iht, ihe]

/-- String rendering `StratExpr.toWord` is injective: every valid Boolean expression string parses
to a unique precedence-stratified AST. -/
theorem toWord_injective {p : Precedence} : Function.Injective (toWord (p := p)) := by
  intro e₁ e₂ h
  let fuel := max e₁.astDepth e₂.astDepth
  have h₁ := parse_toWord_append e₁ fuel [] (le_max_left _ _) (by cases p <;> simp [restOk])
  have h₂ := parse_toWord_append e₂ fuel [] (le_max_right _ _) (by cases p <;> simp [restOk])
  rw [List.append_nil] at h₁ h₂
  rw [h, h₂] at h₁
  exact (Prod.mk.inj (Option.some.inj h₁)).1.symm

/-- Every stratified Boolean expression renders to a string in `IsBoolExprStr`. -/
theorem isBoolExprStr_toWord : ∀ {p : Precedence} (e : StratExpr p), IsBoolExprStr e.toWord
  | _, .var k hk => .var (isBoolVar_iff_exists_varWord.mpr ⟨k, hk, rfl⟩)
  | _, .paren e => .paren e.isBoolExprStr_toWord
  | _, .ofAtom a => a.isBoolExprStr_toWord
  | _, .not u => .not u.isBoolExprStr_toWord
  | _, .ofNeg u => u.isBoolExprStr_toWord
  | _, .and u t => .and u.isBoolExprStr_toWord t.isBoolExprStr_toWord
  | _, .ofTerm t => t.isBoolExprStr_toWord
  | _, .or t e => .or t.isBoolExprStr_toWord e.isBoolExprStr_toWord

private def prependNotTerm : StratExpr .term → StratExpr .term
  | .ofNeg u => .ofNeg (.not u)
  | .and u t => .and (.not u) t

private theorem toWord_prependNotTerm (t : StratExpr .term) :
    t.prependNotTerm.toWord = .not :: t.toWord := by
  cases t <;> rfl

/-- Prepend a leading `¬` symbol to a top-level expression while preserving string rendering under
precedence `¬ > ∧ > ∨`. -/
def prependNot : BoolExpr → BoolExpr
  | .ofTerm t => .ofTerm t.prependNotTerm
  | .or t e => .or t.prependNotTerm e

/-- Rendering `e.prependNot` prepends `.not` to `e.toWord`. -/
@[simp]
theorem toWord_prependNot (e : BoolExpr) : e.prependNot.toWord = .not :: e.toWord := by
  cases e <;> simp [prependNot, toWord_prependNotTerm]

private def termAppendAnd : StratExpr .term → StratExpr .term → StratExpr .term
  | .ofNeg u, t₂ => .and u t₂
  | .and u t₁, t₂ => .and u (t₁.termAppendAnd t₂)

private theorem toWord_termAppendAnd :
    ∀ (t₁ t₂ : StratExpr .term),
      (t₁.termAppendAnd t₂).toWord = t₁.toWord ++ .and :: t₂.toWord
  | .ofNeg u, t₂ => by simp [termAppendAnd]
  | .and u t₁, t₂ => by
      simp [termAppendAnd, toWord_termAppendAnd t₁ t₂, List.append_assoc]

private def termAppendAndExpr (t₁ : StratExpr .term) : BoolExpr → BoolExpr
  | .ofTerm t₂ => .ofTerm (t₁.termAppendAnd t₂)
  | .or t₂ e₂ => .or (t₁.termAppendAnd t₂) e₂

private theorem toWord_termAppendAndExpr (t₁ : StratExpr .term) (e₂ : BoolExpr) :
    (t₁.termAppendAndExpr e₂).toWord = t₁.toWord ++ .and :: e₂.toWord := by
  cases e₂ <;> simp [termAppendAndExpr, toWord_termAppendAnd, List.append_assoc]

/-- Concatenate two Boolean expressions with an intervening `∧`, reassociating according to
precedence `¬ > ∧ > ∨`. -/
def appendAnd : BoolExpr → BoolExpr → BoolExpr
  | .ofTerm t₁, e₂ => t₁.termAppendAndExpr e₂
  | .or t₁ e₁, e₂ => .or t₁ (e₁.appendAnd e₂)

/-- Rendering `e₁.appendAnd e₂` equals `e₁.toWord ++ .and :: e₂.toWord`. -/
@[simp]
theorem toWord_appendAnd :
    ∀ (e₁ e₂ : BoolExpr), (e₁.appendAnd e₂).toWord = e₁.toWord ++ .and :: e₂.toWord
  | .ofTerm t₁, e₂ => by simpa [appendAnd] using toWord_termAppendAndExpr t₁ e₂
  | .or t₁ e₁, e₂ => by simp [appendAnd, toWord_appendAnd e₁ e₂, List.append_assoc]

/-- Disjoin two Boolean expressions `e₁` and `e₂` as `e₁ ∨ e₂`, maintaining right-associativity. -/
def appendOr : BoolExpr → BoolExpr → BoolExpr
  | .ofTerm t₁, e₂ => .or t₁ e₂
  | .or t₁ e₁, e₂ => .or t₁ (e₁.appendOr e₂)

/-- Rendering `e₁.appendOr e₂` equals `e₁.toWord ++ .or :: e₂.toWord`. -/
@[simp]
theorem toWord_appendOr :
    ∀ (e₁ e₂ : BoolExpr), (e₁.appendOr e₂).toWord = e₁.toWord ++ .or :: e₂.toWord
  | .ofTerm t₁, e₂ => by simp [appendOr]
  | .or t₁ e₁, e₂ => by simp [appendOr, toWord_appendOr e₁ e₂, List.append_assoc]

/-- Evaluation of `e₁.appendOr e₂` is the disjunction of `e₁.eval` and `e₂.eval`. -/
@[simp]
theorem eval_appendOr :
    ∀ (e₁ e₂ : BoolExpr) (T : ℕ → Bool),
      (e₁.appendOr e₂).eval T = (e₁.eval T || e₂.eval T)
  | .ofTerm t₁, e₂, T => by simp [appendOr]
  | .or t₁ e₁, e₂, T => by simp [appendOr, eval_appendOr e₁ e₂ T, Bool.or_assoc]

/-- Variables of `e₁.appendOr e₂` are the union of `e₁.vars` and `e₂.vars`. -/
@[simp]
theorem vars_appendOr :
    ∀ (e₁ e₂ : BoolExpr), (e₁.appendOr e₂).vars = e₁.vars ∪ e₂.vars
  | .ofTerm t₁, e₂ => by simp [appendOr]
  | .or t₁ e₁, e₂ => by simp [appendOr, vars_appendOr e₁ e₂, Finset.union_assoc]

/-- Every Boolean expression has equal counts of left and right parentheses. -/
theorem count_lparen_eq_rparen :
    ∀ {p : Precedence} (e : StratExpr p),
      e.toWord.count .lparen = e.toWord.count .rparen
  | _, .var k _ => by
    have hbits := mem_binaryDigits_zero_or_one k
    have h1 : (binaryDigits k).count .lparen = 0 :=
      List.count_eq_zero.mpr fun h ↦ by rcases hbits _ h with h | h <;> cases h
    have h2 : (binaryDigits k).count .rparen = 0 :=
      List.count_eq_zero.mpr fun h ↦ by rcases hbits _ h with h | h <;> cases h
    simp [toWord, varWord, h1, h2]
  | _, .paren e => by
    simp [toWord, List.count_append, e.count_lparen_eq_rparen]
  | _, .ofAtom a => a.count_lparen_eq_rparen
  | _, .not u => by simp [toWord, u.count_lparen_eq_rparen]
  | _, .ofNeg u => u.count_lparen_eq_rparen
  | _, .and u t => by
    simp [toWord, List.count_append, u.count_lparen_eq_rparen, t.count_lparen_eq_rparen]
  | _, .ofTerm t => t.count_lparen_eq_rparen
  | _, .or t e => by
    simp [toWord, List.count_append, t.count_lparen_eq_rparen, e.count_lparen_eq_rparen]

end StratExpr

/-- A string in `Σ*` belongs to `IsBoolExprStr` iff it is the rendering of a precedence-stratified
`BoolExpr`. -/
theorem isBoolExprStr_iff_mem_range_toWord {s : List SatSymbol} :
    IsBoolExprStr s ↔ s ∈ Set.range (StratExpr.toWord (p := .expr)) := by
  constructor
  · intro h
    induction h with
    | var hv =>
      obtain ⟨k, hk, rfl⟩ := isBoolVar_iff_exists_varWord.mp hv
      exact ⟨StratExpr.mkVar k hk, rfl⟩
    | paren _ ih =>
      obtain ⟨e, rfl⟩ := ih
      exact ⟨.ofTerm (.ofNeg (.ofAtom (.paren e))), rfl⟩
    | not _ ih =>
      obtain ⟨e, rfl⟩ := ih
      exact ⟨e.prependNot, e.toWord_prependNot⟩
    | and _ _ iha ihb =>
      obtain ⟨ea, rfl⟩ := iha
      obtain ⟨eb, rfl⟩ := ihb
      exact ⟨ea.appendAnd eb, ea.toWord_appendAnd eb⟩
    | or _ _ iha ihb =>
      obtain ⟨ea, rfl⟩ := iha
      obtain ⟨eb, rfl⟩ := ihb
      exact ⟨ea.appendOr eb, ea.toWord_appendOr eb⟩
  · rintro ⟨e, rfl⟩
    exact e.isBoolExprStr_toWord

/-- Appending an unmatched `(` to any Boolean expression yields a string that is not a Boolean
expression. -/
theorem not_isBoolExprStr_append_lparen (e : BoolExpr) :
    ¬ IsBoolExprStr (e.toWord ++ [.lparen]) := by
  intro h
  obtain ⟨e', he'⟩ := isBoolExprStr_iff_mem_range_toWord.mp h
  have hbal := e'.count_lparen_eq_rparen
  rw [he'] at hbal
  simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
    reduceCtorEq, beq_iff_eq, e.count_lparen_eq_rparen] at hbal
  omega

/-! ### Bounded-Length Expressions, Satisfiability, and SAT (Definitions 1.5–1.8, Prop. 1) -/

/-- The set `Σ^k` of strings over `Σ` of exact length `k`. -/
def wordsOfLength (k : ℕ) : Set (List SatSymbol) :=
  {w | w.length = k}

/-- Membership characterization of `wordsOfLength`. -/
theorem mem_wordsOfLength {k : ℕ} {w : List SatSymbol} :
    w ∈ wordsOfLength k ↔ w.length = k := by rfl

/-- The set `BoolExp_≤(n)` of Boolean expressions of length at most `n`
(Definition 1.5 `def:bool_exp_leq_n`, `on_the_complexity_of_sat.tex:84-92`). -/
def boolExpLe (n : ℕ) : Set (List SatSymbol) :=
  {w | IsBoolExprStr w ∧ w.length ≤ n}

/-- Membership characterization of `boolExpLe`. -/
theorem mem_boolExpLe {n : ℕ} {w : List SatSymbol} :
    w ∈ boolExpLe n ↔ IsBoolExprStr w ∧ w.length ≤ n := by rfl

/-- **Proposition 1** (`prop:bool_exp_subset`, `on_the_complexity_of_sat.tex:191-197`):
for every `n`, `BoolExp_≤(n) ⊆ ⋃_{k=0}^n Σ^k`. -/
theorem prop_bool_exp_subset (n : ℕ) :
    boolExpLe n ⊆ ⋃ k ≤ n, wordsOfLength k := by
  intro w hw
  exact Set.mem_iUnion₂.mpr ⟨w.length, hw.2, mem_wordsOfLength.mpr rfl⟩

/-- Ground-witness instantiation of `prop_bool_exp_subset`: `x1` belongs to `boolExpLe 2` and
hence to `⋃ k ≤ 2, wordsOfLength k`. -/
theorem prop_bool_exp_subset_witness :
    (StratExpr.mkVar 1 Nat.one_pos).toWord ∈ ⋃ k ≤ 2, wordsOfLength k :=
  prop_bool_exp_subset 2 ⟨(StratExpr.mkVar 1 Nat.one_pos).isBoolExprStr_toWord, by simp⟩

/-- A truth assignment `T` satisfies a Boolean expression `e` when `e.eval T = true`
(Definition 1.7, `on_the_complexity_of_sat.tex:98-101`). -/
def Satisfies (T : ℕ → Bool) (e : BoolExpr) : Prop :=
  e.eval T = true

/-- Characterization of `Satisfies`. -/
theorem satisfies_iff (T : ℕ → Bool) (e : BoolExpr) : Satisfies T e ↔ e.eval T = true := by rfl

/-- A Boolean expression `e` is satisfiable if some truth assignment satisfies it
(Definition 1.7, `on_the_complexity_of_sat.tex:98-101`). -/
def IsSatisfiable (e : BoolExpr) : Prop :=
  ∃ T : ℕ → Bool, Satisfies T e

/-- Characterization of `IsSatisfiable`. -/
theorem isSatisfiable_iff (e : BoolExpr) : IsSatisfiable e ↔ ∃ T : ℕ → Bool, Satisfies T e := by rfl

/-- The language `SAT ⊆ Σ*` consisting of all and only satisfiable Boolean expressions
(Definition 1.8, `on_the_complexity_of_sat.tex:103-105`). -/
def SAT : Set (List SatSymbol) :=
  {w | ∃ e : BoolExpr, e.toWord = w ∧ IsSatisfiable e}

/-- Membership in `SAT` for the rendered word of a `BoolExpr` coincides with `IsSatisfiable`. -/
theorem toWord_mem_SAT_iff (e : BoolExpr) : e.toWord ∈ SAT ↔ IsSatisfiable e := by
  constructor
  · rintro ⟨e', he', hsat⟩
    rwa [← StratExpr.toWord_injective he']
  · intro hsat
    exact ⟨e, rfl, hsat⟩

/-- Every string in `SAT` is a valid Boolean expression. -/
theorem isBoolExprStr_of_mem_SAT {w : List SatSymbol} (hw : w ∈ SAT) : IsBoolExprStr w := by
  obtain ⟨e, rfl, _⟩ := hw
  exact e.isBoolExprStr_toWord

/-- Appending `(` to any Boolean expression produces a string outside `SAT`. -/
theorem append_lparen_not_mem_SAT (e : BoolExpr) : e.toWord ++ [.lparen] ∉ SAT :=
  fun h ↦ not_isBoolExprStr_append_lparen e (isBoolExprStr_of_mem_SAT h)

/-- Appending `∨x1` to any Boolean expression produces a satisfiable Boolean expression in `SAT`. -/
theorem append_or_x1_mem_SAT (e : BoolExpr) : e.toWord ++ [.or, .x, .one] ∈ SAT := by
  refine ⟨e.appendOr (StratExpr.mkVar 1 Nat.one_pos), ?_, ?_⟩
  · simp [StratExpr.toWord_appendOr]
  · refine ⟨fun _ ↦ true, ?_⟩
    simp [Satisfies]

end Papers.arxiv_2111_06967
