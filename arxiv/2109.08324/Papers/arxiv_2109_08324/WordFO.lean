module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.CumulativeHierarchy
public import Mathlib.ModelTheory.Semantics

import Mathlib.Tactic.Ring

/-!
# First-Order Word Models $\mathrm{FO}(<, P)$ and Recursive Set Formulas

This module formalizes the first-order word logic $\mathrm{FO}(<, P)$ and the recursive
formulas $\mathtt{set}_i(X)$, $X \in_i Y$, $X =_i Y$, and $\varphi_n$ from Section 4 of
Miikka Vilander, *Games for Succinctness of Regular Expressions* (`arXiv:2109.08324v1`),
together with the syntax-tree formula size `boundedFormulaSize` and the exponential formula-size
bound $\mathrm{size}(\varphi_n) \le C \cdot c^n$.

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `WordFO.lang`: the first-order signature $\mathrm{FO}(<, P)$ with unary predicate `P` and
  binary linear order `<`.
- `WordModel`: the word structure on `Fin w.length` interpreting `P(i)` as `w[i] = Paren.lparen`
  and `i < j` as `i.val < j.val`.
- `WordFO.sentenceLang`: the language `{w | WordModel w ⊨ φ}` defined by a sentence `φ`.
- `boundedFormulaSize`, `sentenceSize`: syntax-tree size of Mathlib first-order formulas.
- `WordFO.pairFormula`, `WordFO.inFormula`, `WordFO.eqFormula`, `WordFO.phi`: the mutually
  recursive formulas $\mathtt{set}_i$, $\in_i$, $=_i$, and $\varphi_n$ of Section 4.
- `WordFO.exists_exp_bound_phi`:
  $\exists C\, c,\ 0 < c \land \forall n,\ \mathrm{size}(\varphi_n) \le C \cdot c^n$.

## Source correspondence

Corresponds to Section 4 of `regame.tex` (lines 354–382).
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open FirstOrder FirstOrder.Language

/-! ### Syntax-tree size of first-order formulas -/

/-- Syntax-tree size of a Mathlib first-order bounded formula (counting atomic formulas,
implications, and universal quantifiers). -/
def boundedFormulaSize {L : FirstOrder.Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 1
  | _, .equal _ _ => 1
  | _, .rel _ _ => 1
  | _, .imp φ ψ => 1 + boundedFormulaSize φ + boundedFormulaSize ψ
  | _, .all φ => 1 + boundedFormulaSize φ

/-- Syntax-tree size of a first-order sentence. -/
def sentenceSize {L : FirstOrder.Language} (φ : L.Sentence) : ℕ :=
  boundedFormulaSize φ

lemma boundedFormulaSize_pos {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) : 1 ≤ boundedFormulaSize φ := by
  cases φ <;> simp [boundedFormulaSize]
  omega

@[simp]
lemma boundedFormulaSize_not {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    boundedFormulaSize φ.not = boundedFormulaSize φ + 2 := by
  change boundedFormulaSize (φ.imp .falsum) = boundedFormulaSize φ + 2
  simp [boundedFormulaSize]
  omega

@[simp]
lemma boundedFormulaSize_ex {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) :
    boundedFormulaSize φ.ex = boundedFormulaSize φ + 5 := by
  change boundedFormulaSize φ.not.all.not = boundedFormulaSize φ + 5
  simp [boundedFormulaSize]
  omega

@[simp]
lemma boundedFormulaSize_inf {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    boundedFormulaSize (φ ⊓ ψ) = boundedFormulaSize φ + boundedFormulaSize ψ + 5 := by
  change boundedFormulaSize (φ.imp ψ.not).not = _
  simp [boundedFormulaSize]
  omega

@[simp]
lemma boundedFormulaSize_sup {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    boundedFormulaSize (φ ⊔ ψ) = boundedFormulaSize φ + boundedFormulaSize ψ + 3 := by
  change boundedFormulaSize (φ.not.imp ψ) = _
  simp [boundedFormulaSize]
  omega

lemma boundedFormulaSize_mapTermRel {L L' : FirstOrder.Language} {α β : Type*}
    {g : ℕ → ℕ} (ft : ∀ n, L.Term (α ⊕ Fin n) → L'.Term (β ⊕ Fin (g n)))
    (fr : ∀ n, L.Relations n → L'.Relations n)
    (h : ∀ n, L'.BoundedFormula β (g (n + 1)) → L'.BoundedFormula β (g n + 1))
    (hh : ∀ n (ψ : L'.BoundedFormula β (g (n + 1))),
      boundedFormulaSize (h n ψ) = boundedFormulaSize ψ) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      boundedFormulaSize (φ.mapTermRel ft fr h) = boundedFormulaSize φ
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .imp φ ψ => by
    simp [BoundedFormula.mapTermRel, boundedFormulaSize,
      boundedFormulaSize_mapTermRel ft fr h hh φ,
      boundedFormulaSize_mapTermRel ft fr h hh ψ]
  | n, .all φ => by
    simp [BoundedFormula.mapTermRel, boundedFormulaSize, hh n,
      boundedFormulaSize_mapTermRel ft fr h hh φ]

lemma boundedFormulaSize_castLE {L : FirstOrder.Language} {α : Type*} {m n : ℕ}
    (h : m ≤ n) : ∀ (φ : L.BoundedFormula α m),
      boundedFormulaSize (φ.castLE h) = boundedFormulaSize φ
  | .falsum => rfl
  | .equal _ _ => rfl
  | .rel _ _ => rfl
  | .imp φ ψ => by
    simp [BoundedFormula.castLE, boundedFormulaSize,
      boundedFormulaSize_castLE h φ, boundedFormulaSize_castLE h ψ]
  | .all φ => by
    have h' : m + 1 ≤ n + 1 := Nat.succ_le_succ h
    simp [BoundedFormula.castLE, boundedFormulaSize, boundedFormulaSize_castLE h' φ]

@[simp]
lemma boundedFormulaSize_relabel {L : FirstOrder.Language} {α β : Type*} {m n : ℕ}
    (g : α → β ⊕ Fin m) (φ : L.BoundedFormula α n) :
    boundedFormulaSize (BoundedFormula.relabel g φ) = boundedFormulaSize φ :=
  boundedFormulaSize_mapTermRel _ _ _ (fun _ ψ => boundedFormulaSize_castLE _ ψ) φ

/-! ### Word models for $\mathrm{FO}(<, P)$ -/

/-- The finite-word domain `Fin w.length` for a parenthesis word `w : List Paren`. -/
def WordModel (w : List Paren) : Type := Fin w.length

namespace WordFO

/-- Unary relation symbols of $\mathrm{FO}(<, P)$. -/
inductive UnaryRel : Type
  | P
  deriving DecidableEq

/-- Binary relation symbols of $\mathrm{FO}(<, P)$. -/
inductive BinaryRel : Type
  | lt
  deriving DecidableEq

/-- The first-order signature $\mathrm{FO}(<, P)$ with a unary relation `P` and a binary
relation `<`. -/
def lang : FirstOrder.Language where
  Functions _ := Empty
  Relations
    | 1 => UnaryRel
    | 2 => BinaryRel
    | _ => Empty

/-- The unary parenthesis predicate symbol `P` (`P(x)` holds iff `w[x] = Paren.lparen`). -/
def P : lang.Relations 1 := UnaryRel.P

/-- The binary strict linear order symbol `<`. -/
def lt : lang.Relations 2 := BinaryRel.lt

/-- Structure interpreting `WordFO.lang` on `WordModel w = Fin w.length`. -/
instance instStructureWordModel (w : List Paren) : lang.Structure (WordModel w) where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs := match n, r with
    | 0, r => Empty.elim r
    | 1, _ => w[(xs 0).val] = Paren.lparen
    | 2, _ => (xs 0).val < (xs 1).val
    | _ + 3, r => Empty.elim r

/-- The language of parenthesis words satisfying a sentence `φ : WordFO.lang.Sentence`. -/
def sentenceLang (φ : lang.Sentence) : Language Paren :=
  {w | WordModel w ⊨ φ}

lemma mem_sentenceLang_iff (φ : lang.Sentence) (w : List Paren) :
    w ∈ sentenceLang φ ↔ WordModel w ⊨ φ := Iff.rfl

lemma relMap_P (w : List Paren) (xs : Fin 1 → WordModel w) :
    Structure.RelMap (M := WordModel w) P xs ↔ w[(xs 0).val] = Paren.lparen :=
  Iff.rfl

lemma relMap_lt (w : List Paren) (xs : Fin 2 → WordModel w) :
    Structure.RelMap (M := WordModel w) lt xs ↔ (xs 0).val < (xs 1).val :=
  Iff.rfl

/-! ### Auxiliary building blocks for $\mathrm{FO}(<, P)$ formulas -/

/-- Free variable `i : Fin k` as a term in `k` free and `m` bound variables. -/
def fvar {k m : ℕ} (i : Fin k) : lang.Term (Fin k ⊕ Fin m) :=
  Term.var (Sum.inl i)

lemma fvar_def {k m : ℕ} (i : Fin k) :
    (fvar i : lang.Term (Fin k ⊕ Fin m)) = Term.var (Sum.inl i) := rfl

/-- Bound variable `j : Fin m` as a term in `k` free and `m` bound variables. -/
def bvar {k m : ℕ} (j : Fin m) : lang.Term (Fin k ⊕ Fin m) :=
  Term.var (Sum.inr j)

lemma bvar_def {k m : ℕ} (j : Fin m) :
    (bvar j : lang.Term (Fin k ⊕ Fin m)) = Term.var (Sum.inr j) := rfl

/-- Atomic formula `L(t) := P(t)` stating that position `t` holds `(`. -/
def isL {k m : ℕ} (t : lang.Term (Fin k ⊕ Fin m)) : lang.BoundedFormula (Fin k) m :=
  P.boundedFormula₁ t

lemma isL_def {k m : ℕ} (t : lang.Term (Fin k ⊕ Fin m)) :
    isL t = P.boundedFormula₁ t := rfl

/-- Formula `R(t) := ¬P(t)` stating that position `t` holds `)`. -/
def isR {k m : ℕ} (t : lang.Term (Fin k ⊕ Fin m)) : lang.BoundedFormula (Fin k) m :=
  (P.boundedFormula₁ t).not

lemma isR_def {k m : ℕ} (t : lang.Term (Fin k ⊕ Fin m)) :
    isR t = (P.boundedFormula₁ t).not := rfl

/-- Atomic formula `t₁ < t₂`. -/
def ltF {k m : ℕ} (t₁ t₂ : lang.Term (Fin k ⊕ Fin m)) : lang.BoundedFormula (Fin k) m :=
  lt.boundedFormula₂ t₁ t₂

lemma ltF_def {k m : ℕ} (t₁ t₂ : lang.Term (Fin k ⊕ Fin m)) :
    ltF t₁ t₂ = lt.boundedFormula₂ t₁ t₂ := rfl

/-- Successor formula `S(t₁, t₂) := t₁ < t₂ ∧ ¬∃ z (t₁ < z ∧ z < t₂)`. -/
def succF {k m : ℕ} (t₁ t₂ : lang.Term (Fin k ⊕ Fin m)) : lang.BoundedFormula (Fin k) m :=
  let t₁' := t₁.relabel (Sum.map id Fin.castSucc)
  let t₂' := t₂.relabel (Sum.map id Fin.castSucc)
  let z := bvar (Fin.last m)
  ltF t₁ t₂ ⊓ (ltF t₁' z ⊓ ltF z t₂').ex.not

lemma succF_def {k m : ℕ} (t₁ t₂ : lang.Term (Fin k ⊕ Fin m)) :
    succF t₁ t₂ =
      ltF t₁ t₂ ⊓
        (ltF (t₁.relabel (Sum.map id Fin.castSucc)) (bvar (Fin.last m)) ⊓
          ltF (bvar (Fin.last m)) (t₂.relabel (Sum.map id Fin.castSucc))).ex.not := rfl

/-- Instantiate a 2-variable formula `ψ : lang.Formula (Fin 2)` on two variable references
`a b : Fin k ⊕ Fin m`. -/
def app2 {k m : ℕ} (ψ : lang.Formula (Fin 2)) (a b : Fin k ⊕ Fin m) :
    lang.BoundedFormula (Fin k) m :=
  BoundedFormula.relabel ![a, b] (ψ : lang.BoundedFormula (Fin 2) 0)

lemma app2_def {k m : ℕ} (ψ : lang.Formula (Fin 2)) (a b : Fin k ⊕ Fin m) :
    app2 ψ a b = BoundedFormula.relabel ![a, b] (ψ : lang.BoundedFormula (Fin 2) 0) := rfl

/-- Instantiate a 4-variable formula `ψ : lang.Formula (Fin 4)` on four variable references
`a₁ a₂ b₁ b₂ : Fin k ⊕ Fin m`. -/
def app4 {k m : ℕ} (ψ : lang.Formula (Fin 4)) (a₁ a₂ b₁ b₂ : Fin k ⊕ Fin m) :
    lang.BoundedFormula (Fin k) m :=
  BoundedFormula.relabel ![a₁, a₂, b₁, b₂] (ψ : lang.BoundedFormula (Fin 4) 0)

lemma app4_def {k m : ℕ} (ψ : lang.Formula (Fin 4)) (a₁ a₂ b₁ b₂ : Fin k ⊕ Fin m) :
    app4 ψ a₁ a₂ b₁ b₂ =
      BoundedFormula.relabel ![a₁, a₂, b₁, b₂] (ψ : lang.BoundedFormula (Fin 4) 0) := rfl

@[simp]
lemma boundedFormulaSize_isL {k m : ℕ} (t : lang.Term (Fin k ⊕ Fin m)) :
    boundedFormulaSize (isL t) = 1 := rfl

@[simp]
lemma boundedFormulaSize_isR {k m : ℕ} (t : lang.Term (Fin k ⊕ Fin m)) :
    boundedFormulaSize (isR t) = 3 := by
  dsimp [isR]
  rw [boundedFormulaSize_not]
  rfl

@[simp]
lemma boundedFormulaSize_ltF {k m : ℕ} (t₁ t₂ : lang.Term (Fin k ⊕ Fin m)) :
    boundedFormulaSize (ltF t₁ t₂) = 1 := rfl

@[simp]
lemma boundedFormulaSize_succF {k m : ℕ} (t₁ t₂ : lang.Term (Fin k ⊕ Fin m)) :
    boundedFormulaSize (succF t₁ t₂) = 20 := by
  simp [succF]

@[simp]
lemma boundedFormulaSize_app2 {k m : ℕ} (ψ : lang.Formula (Fin 2)) (a b : Fin k ⊕ Fin m) :
    boundedFormulaSize (app2 ψ a b) = boundedFormulaSize ψ :=
  boundedFormulaSize_relabel _ _

@[simp]
lemma boundedFormulaSize_app4 {k m : ℕ} (ψ : lang.Formula (Fin 4))
    (a₁ a₂ b₁ b₂ : Fin k ⊕ Fin m) :
    boundedFormulaSize (app4 ψ a₁ a₂ b₁ b₂) = boundedFormulaSize ψ :=
  boundedFormulaSize_relabel _ _

/-! ### Mutually recursive formulas $\mathtt{set}_i(X)$, $X \in_i Y$, $X =_i Y$, and $\varphi_n$ -/

/-- Element-of-encoding formula `X ∈_i Y` (`(x₁, x₂) ∈_i (y₁, y₂)`) parameterized by
`pair_i : lang.Formula (Fin 2)` (`regame.tex` lines 370–371):
`y₁ < x₁ < x₂ < y₂ ∧ pair_i(X) ∧ ¬∃ U (y₁ < u₁ < x₁ ∧ x₂ < u₂ < y₂ ∧ pair_i(U))`. -/
def inOfPair (p : lang.Formula (Fin 2)) : lang.Formula (Fin 4) :=
  let x₁ : Fin 4 ⊕ Fin 0 := Sum.inl 0
  let x₂ : Fin 4 ⊕ Fin 0 := Sum.inl 1
  let u₁ : Fin 4 ⊕ Fin 2 := Sum.inr 0
  let u₂ : Fin 4 ⊕ Fin 2 := Sum.inr 1
  let noOuter :=
    ((ltF (fvar 2) (bvar 0) ⊓ ltF (bvar 0) (fvar 0)) ⊓
      (ltF (fvar 1) (bvar 1) ⊓ ltF (bvar 1) (fvar 3)) ⊓
      app2 p u₁ u₂).ex.ex.not
  (ltF (fvar 2) (fvar 0) ⊓ ltF (fvar 0) (fvar 1) ⊓ ltF (fvar 1) (fvar 3)) ⊓
    app2 p x₁ x₂ ⊓ noOuter

lemma inOfPair_def (p : lang.Formula (Fin 2)) :
    inOfPair p =
      (ltF (fvar 2) (fvar 0) ⊓ ltF (fvar 0) (fvar 1) ⊓ ltF (fvar 1) (fvar 3)) ⊓
        app2 p (Sum.inl 0) (Sum.inl 1) ⊓
        ((ltF (fvar 2) (bvar 0) ⊓ ltF (bvar 0) (fvar 0)) ⊓
          (ltF (fvar 1) (bvar 1) ⊓ ltF (bvar 1) (fvar 3)) ⊓
          app2 p (Sum.inr 0) (Sum.inr 1)).ex.ex.not := rfl

/-- Base formula `set_0(X) := L(x₁) ∧ R(x₂) ∧ S(x₁, x₂)` (`regame.tex` line 365). -/
def pairZero : lang.Formula (Fin 2) :=
  isL (fvar 0) ⊓ isR (fvar 1) ⊓ succF (fvar 0) (fvar 1)

lemma pairZero_def :
    pairZero = isL (fvar 0) ⊓ isR (fvar 1) ⊓ succF (fvar 0) (fvar 1) := rfl

/-- Base equality formula `X =_0 Y := ⊤` (`regame.tex` line 373). -/
def eqZero : lang.Formula (Fin 4) := ⊤

/-- Inductive step for `set_{i+1}(X)` from `pair_i` and `eq_i` (`regame.tex` lines 366–368). -/
def pairStep (p : lang.Formula (Fin 2)) (eqF : lang.Formula (Fin 4)) :
    lang.Formula (Fin 2) :=
  let memF := inOfPair p
  let coverBody :=
    ((ltF (fvar 0) (bvar 1) ⊓ ltF (bvar 1) (fvar 1)) ⊓
      (app2 p (Sum.inr 0) (Sum.inr 1) ⊔ app2 p (Sum.inr 1) (Sum.inr 0))).ex
  let coverClause :=
    ((ltF (fvar 0) (bvar 0) ⊓ ltF (bvar 0) (fvar 1)).imp coverBody).all
  let a₁ : Fin 2 ⊕ Fin 4 := Sum.inr 0
  let a₂ : Fin 2 ⊕ Fin 4 := Sum.inr 1
  let b₁ : Fin 2 ⊕ Fin 4 := Sum.inr 2
  let b₂ : Fin 2 ⊕ Fin 4 := Sum.inr 3
  let x₁ : Fin 2 ⊕ Fin 4 := Sum.inl 0
  let x₂ : Fin 2 ⊕ Fin 4 := Sum.inl 1
  let distinctBody :=
    ((app4 memF a₁ a₂ x₁ x₂ ⊓ app4 memF b₁ b₂ x₁ x₂) ⊓
      (BoundedFormula.equal (bvar 0) (bvar 2)).not).imp
      (app4 eqF a₁ a₂ b₁ b₂).not
  let distinctClause := distinctBody.all.all.all.all
  (ltF (fvar 0) (fvar 1) ⊓ isL (fvar 0) ⊓ isR (fvar 1)) ⊓ coverClause ⊓ distinctClause

lemma pairStep_def (p : lang.Formula (Fin 2)) (eqF : lang.Formula (Fin 4)) :
    pairStep p eqF =
      (ltF (fvar 0) (fvar 1) ⊓ isL (fvar 0) ⊓ isR (fvar 1)) ⊓
        ((ltF (fvar 0) (bvar 0) ⊓ ltF (bvar 0) (fvar 1)).imp
          ((ltF (fvar 0) (bvar 1) ⊓ ltF (bvar 1) (fvar 1)) ⊓
            (app2 p (Sum.inr 0) (Sum.inr 1) ⊔ app2 p (Sum.inr 1) (Sum.inr 0))).ex).all ⊓
        (((app4 (inOfPair p) (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inl 1) ⊓
            app4 (inOfPair p) (Sum.inr 2) (Sum.inr 3) (Sum.inl 0) (Sum.inl 1)) ⊓
          (BoundedFormula.equal (bvar 0) (bvar 2)).not).imp
          (app4 eqF (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)).not).all.all.all.all := rfl

/-- Inductive step for `X =_{i+1} Y` from `pair_i` and `eq_i` (`regame.tex` lines 374–375). -/
def eqStep (p : lang.Formula (Fin 2)) (eqF : lang.Formula (Fin 4)) :
    lang.Formula (Fin 4) :=
  let memF := inOfPair p
  let x₁₂ : Fin 4 ⊕ Fin 2 := Sum.inl 0
  let x₂₂ : Fin 4 ⊕ Fin 2 := Sum.inl 1
  let y₁₂ : Fin 4 ⊕ Fin 2 := Sum.inl 2
  let y₂₂ : Fin 4 ⊕ Fin 2 := Sum.inl 3
  let a₁₂ : Fin 4 ⊕ Fin 2 := Sum.inr 0
  let a₂₂ : Fin 4 ⊕ Fin 2 := Sum.inr 1
  let x₁₄ : Fin 4 ⊕ Fin 4 := Sum.inl 0
  let x₂₄ : Fin 4 ⊕ Fin 4 := Sum.inl 1
  let y₁₄ : Fin 4 ⊕ Fin 4 := Sum.inl 2
  let y₂₄ : Fin 4 ⊕ Fin 4 := Sum.inl 3
  let a₁₄ : Fin 4 ⊕ Fin 4 := Sum.inr 0
  let a₂₄ : Fin 4 ⊕ Fin 4 := Sum.inr 1
  let b₁₄ : Fin 4 ⊕ Fin 4 := Sum.inr 2
  let b₂₄ : Fin 4 ⊕ Fin 4 := Sum.inr 3
  let fwd :=
    ((app4 memF a₁₂ a₂₂ x₁₂ x₂₂).imp
      (app4 memF b₁₄ b₂₄ y₁₄ y₂₄ ⊓ app4 eqF a₁₄ a₂₄ b₁₄ b₂₄).ex.ex).all.all
  let bwd :=
    ((app4 memF a₁₂ a₂₂ y₁₂ y₂₂).imp
      (app4 memF b₁₄ b₂₄ x₁₄ x₂₄ ⊓ app4 eqF b₁₄ b₂₄ a₁₄ a₂₄).ex.ex).all.all
  fwd ⊓ bwd

lemma eqStep_def (p : lang.Formula (Fin 2)) (eqF : lang.Formula (Fin 4)) :
    eqStep p eqF =
      ((app4 (inOfPair p) (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inl 1)).imp
        (app4 (inOfPair p) (Sum.inr 2) (Sum.inr 3) (Sum.inl 2) (Sum.inl 3) ⊓
          app4 eqF (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)).ex.ex).all.all ⊓
      ((app4 (inOfPair p) (Sum.inr 0) (Sum.inr 1) (Sum.inl 2) (Sum.inl 3)).imp
        (app4 (inOfPair p) (Sum.inr 2) (Sum.inr 3) (Sum.inl 0) (Sum.inl 1) ⊓
          app4 eqF (Sum.inr 2) (Sum.inr 3) (Sum.inr 0) (Sum.inr 1)).ex.ex).all.all := rfl

/-- Mutually recursive pair `(set_i, =_i)` of formulas (`regame.tex` lines 365–375). -/
def pairAndEq : ℕ → lang.Formula (Fin 2) × lang.Formula (Fin 4)
  | 0 => (pairZero, eqZero)
  | i + 1 =>
    let ih := pairAndEq i
    (pairStep ih.1 ih.2, eqStep ih.1 ih.2)

/-- Formula `set_i(X)` (`X = (x₁, x₂)` encodes a set in `V_{i+1}`). -/
def pairFormula (i : ℕ) : lang.Formula (Fin 2) :=
  (pairAndEq i).1

/-- Formula `X ∈_i Y` (`(x₁, x₂) ∈_i (y₁, y₂)`). -/
def inFormula (i : ℕ) : lang.Formula (Fin 4) :=
  inOfPair (pairFormula i)

lemma inFormula_def (i : ℕ) : inFormula i = inOfPair (pairFormula i) := rfl

/-- Formula `X =_i Y` (`(x₁, x₂) =_i (y₁, y₂)`). -/
def eqFormula (i : ℕ) : lang.Formula (Fin 4) :=
  (pairAndEq i).2

/-- Sentence `φ_n` (`\mathtt{set}_n` in `regame.tex` line 379):
`∃ X (∀ z (x₁ ≤ z ∧ z ≤ x₂) ∧ set_n(X))`, where `x₁ ≤ z` is expressed as `¬(z < x₁)`. -/
def phi (n : ℕ) : lang.Sentence :=
  let z0 : Empty ⊕ Fin 2 := Sum.inr 0
  let z1 : Empty ⊕ Fin 2 := Sum.inr 1
  let w0 : Empty ⊕ Fin 3 := Sum.inr 0
  let w1 : Empty ⊕ Fin 3 := Sum.inr 1
  let w2 : Empty ⊕ Fin 3 := Sum.inr 2
  let allBounds : lang.BoundedFormula Empty 2 :=
    ((lt.boundedFormula₂ (Term.var w2) (Term.var w0)).not ⊓
      (lt.boundedFormula₂ (Term.var w1) (Term.var w2)).not).all
  let body : lang.BoundedFormula Empty 2 :=
    allBounds ⊓ BoundedFormula.relabel ![z0, z1] (pairFormula n : lang.BoundedFormula (Fin 2) 0)
  body.ex.ex

lemma phi_def (n : ℕ) :
    phi n =
      (((lt.boundedFormula₂ (Term.var (Sum.inr 2)) (Term.var (Sum.inr 0))).not ⊓
        (lt.boundedFormula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))).not).all ⊓
        BoundedFormula.relabel ![Sum.inr 0, Sum.inr 1]
          (pairFormula n : lang.BoundedFormula (Fin 2) 0)).ex.ex := rfl

/-! ### Exponential formula-size upper bound for $\varphi_n$ -/

lemma boundedFormulaSize_inOfPair (p : lang.Formula (Fin 2)) :
    boundedFormulaSize (inOfPair p) ≤ 2 * boundedFormulaSize p + 60 := by
  simp only [inOfPair, boundedFormulaSize_app2, ltF, BoundedFormula.ex, BoundedFormula.not,
    Relations.boundedFormula₂, Relations.boundedFormula, boundedFormulaSize_inf,
    boundedFormulaSize]
  omega

lemma boundedFormulaSize_pairStep (p : lang.Formula (Fin 2)) (eqF : lang.Formula (Fin 4)) :
    boundedFormulaSize (pairStep p eqF) ≤
      6 * boundedFormulaSize p + boundedFormulaSize eqF + 200 := by
  have h := boundedFormulaSize_inOfPair p
  simp only [pairStep, boundedFormulaSize_app2, boundedFormulaSize_app4, ltF, isL, isR,
    BoundedFormula.ex, BoundedFormula.not, Relations.boundedFormula₁, Relations.boundedFormula₂,
    Relations.boundedFormula, boundedFormulaSize_inf, boundedFormulaSize_sup,
    boundedFormulaSize]
  omega

lemma boundedFormulaSize_eqStep (p : lang.Formula (Fin 2)) (eqF : lang.Formula (Fin 4)) :
    boundedFormulaSize (eqStep p eqF) ≤
      8 * boundedFormulaSize p + 2 * boundedFormulaSize eqF + 290 := by
  have h := boundedFormulaSize_inOfPair p
  simp only [eqStep, boundedFormulaSize_app4, BoundedFormula.ex, BoundedFormula.not,
    boundedFormulaSize_inf, boundedFormulaSize]
  omega

lemma sentenceSize_phi (n : ℕ) :
    sentenceSize (phi n) ≤ boundedFormulaSize (pairFormula n) + 30 := by
  simp only [sentenceSize, phi, BoundedFormula.ex, BoundedFormula.not,
    Relations.boundedFormula₂, Relations.boundedFormula, boundedFormulaSize_inf,
    boundedFormulaSize_relabel, boundedFormulaSize]
  omega

/-- Combined size bound for `(pairFormula n, eqFormula n)`:
`boundedFormulaSize (pairFormula n) + boundedFormulaSize (eqFormula n) + 60 ≤ 100 * 15 ^ n`. -/
theorem pairAndEq_size_bound (n : ℕ) :
    boundedFormulaSize (pairFormula n) + boundedFormulaSize (eqFormula n) + 60 ≤ 100 * 15 ^ n := by
  induction n with
  | zero =>
    have hp0 : boundedFormulaSize (pairFormula 0) = 34 := by
      simp [pairFormula, pairAndEq, pairZero]
    have he0 : boundedFormulaSize (eqFormula 0) = 3 := by
      change boundedFormulaSize (BoundedFormula.not .falsum) = 3
      simp [boundedFormulaSize]
    omega
  | succ n ih =>
    have hp := boundedFormulaSize_pairStep (pairFormula n) (eqFormula n)
    have heq := boundedFormulaSize_eqStep (pairFormula n) (eqFormula n)
    have hstep :
        boundedFormulaSize (pairFormula (n + 1)) + boundedFormulaSize (eqFormula (n + 1)) + 60 ≤
          15 * (boundedFormulaSize (pairFormula n) + boundedFormulaSize (eqFormula n) + 60) := by
      change boundedFormulaSize (pairStep (pairFormula n) (eqFormula n)) +
          boundedFormulaSize (eqStep (pairFormula n) (eqFormula n)) + 60 ≤ _
      omega
    calc
      boundedFormulaSize (pairFormula (n + 1)) + boundedFormulaSize (eqFormula (n + 1)) + 60
        ≤ 15 * (boundedFormulaSize (pairFormula n) + boundedFormulaSize (eqFormula n) + 60) :=
          hstep
      _ ≤ 15 * (100 * 15 ^ n) := Nat.mul_le_mul_left 15 ih
      _ = 100 * 15 ^ (n + 1) := by ring

/-- Exponential formula-size upper bound from Section 4 (`regame.tex` line 381):
there exist constants `C, c : ℕ` with `0 < c` such that `sentenceSize (phi n) ≤ C * c ^ n`
for every `n : ℕ`. -/
theorem exists_exp_bound_phi :
    ∃ C c : ℕ, 0 < c ∧ ∀ n : ℕ, sentenceSize (phi n) ≤ C * c ^ n := by
  refine ⟨100, 15, by omega, fun n => ?_⟩
  have h1 := pairAndEq_size_bound n
  have h2 := sentenceSize_phi n
  omega

end WordFO

end Papers.arxiv_2109_08324
