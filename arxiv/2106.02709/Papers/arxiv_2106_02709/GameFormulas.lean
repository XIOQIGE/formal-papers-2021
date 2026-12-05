module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaš Šemrl, "Domain Range Semigroups and
   Finite Representations", arXiv:2106.02709, https://arxiv.org/abs/2106.02709. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02709.Games
public import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem

/-!
# First-Order Game Formulas and Axiomatisation of `R(D, R, *)` (Lemma 2)

Formalization of Lemma 2 (`lem:sigma`, `main.tex:227-259`) of Jaš Šemrl, *Domain Range Semigroups
and Finite Representations* (`arXiv:2106.02709`): construction of first-order sentences `σ_n`
characterising Eloise's winning strategy in `Γ_n(S)`, and proof that `Σ = {σ_n | n < ω}`
axiomatises the representation class `R(D, R, *)` for all (including uncountable) structures.

## Main definitions

* `Papers.arxiv_2106_02709.VarNetwork`: variable network with finite variable-label lists
  (`main.tex:233`).
* `Papers.arxiv_2106_02709.gameFormula`: recursive bounded formula `φ_n(N)` (`main.tex:235-251`).
* `Papers.arxiv_2106_02709.sigmaSentence`: first-order sentence `σ_n` (`main.tex:254-256`).
* `Papers.arxiv_2106_02709.sigmaTheory`: first-order theory `Σ = {σ_n | n < ω}` (`main.tex:229`).

## Main results

* `Papers.arxiv_2106_02709.sigmaSentence_realize_iff`: `S ⊨ σ_n ↔ HasWinningStrategyFin S n`
  (`main.tex:229`).
* `Papers.arxiv_2106_02709.representable_iff_models_sigmaTheory`: `DRRepresentable S ↔ S ⊨ Σ`
  for every `{D, R, *}`-structure `S : Type u` (`main.tex:229,258`).
* `Papers.arxiv_2106_02709.exists_game_sentences`: full packaged statement of Lemma 2
  (`lem:sigma`, `main.tex:227-230`).
-/

public section

namespace Papers.arxiv_2106_02709

open FirstOrder FirstOrder.Language SetRel

universe u v

/-! ### Bounded Formula Helpers and Variable Networks -/

/-- Bound variable `i : Fin m` as a `drLang`-term. -/
private def bvar {m : ℕ} (i : Fin m) : drLang.Term (Empty ⊕ Fin m) :=
  Term.var (.inr i)

/-- Unary domain term `D(t)`. -/
private def domTerm {m : ℕ} (t : drLang.Term (Empty ⊕ Fin m)) : drLang.Term (Empty ⊕ Fin m) :=
  Term.func DRFunc.dom (fun _ ↦ t)

/-- Unary range term `R(t)`. -/
private def ranTerm {m : ℕ} (t : drLang.Term (Empty ⊕ Fin m)) : drLang.Term (Empty ⊕ Fin m) :=
  Term.func DRFunc.ran (fun _ ↦ t)

/-- Binary composition term `t₁ * t₂`. -/
private def compTerm {m : ℕ} (t₁ t₂ : drLang.Term (Empty ⊕ Fin m)) : drLang.Term (Empty ⊕ Fin m) :=
  Term.func DRFunc.comp (fun i ↦ if i.1 = 0 then t₁ else t₂)

private theorem realize_bvar {S : Type u} [drLang.Structure S] {m : ℕ}
    (xs : Fin m → S) (i : Fin m) :
    (bvar i).realize (Sum.elim Empty.elim xs) = xs i := rfl

private theorem realize_domTerm {S : Type u} [drLang.Structure S] {m : ℕ}
    (xs : Fin m → S) (t : drLang.Term (Empty ⊕ Fin m)) :
    (domTerm t).realize (Sum.elim Empty.elim xs) = drDom (t.realize (Sum.elim Empty.elim xs)) :=
  rfl

private theorem realize_ranTerm {S : Type u} [drLang.Structure S] {m : ℕ}
    (xs : Fin m → S) (t : drLang.Term (Empty ⊕ Fin m)) :
    (ranTerm t).realize (Sum.elim Empty.elim xs) = drRan (t.realize (Sum.elim Empty.elim xs)) :=
  rfl

private theorem realize_compTerm {S : Type u} [drLang.Structure S] {m : ℕ}
    (xs : Fin m → S) (t₁ t₂ : drLang.Term (Empty ⊕ Fin m)) :
    (compTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      drComp (t₁.realize (Sum.elim Empty.elim xs)) (t₂.realize (Sum.elim Empty.elim xs)) := by
  change Language.Structure.funMap (L := drLang) DRFunc.comp
    (fun i : Fin 2 ↦ (if i.1 = 0 then t₁ else t₂).realize (Sum.elim Empty.elim xs)) =
    Language.Structure.funMap (L := drLang) DRFunc.comp
      (fun i : Fin 2 ↦ if i.1 = 0 then t₁.realize (Sum.elim Empty.elim xs)
        else t₂.realize (Sum.elim Empty.elim xs))
  congr 1
  funext i
  by_cases hi : i.1 = 0 <;> simp [hi]

/-- Finite conjunction over a list of indices. -/
private def bigAnd {L : Language} {α : Type*} {m : ℕ} (l : List α)
    (f : α → L.BoundedFormula Empty m) : L.BoundedFormula Empty m :=
  (l.map f).foldr (· ⊓ ·) ⊤

/-- Finite disjunction over a list of indices. -/
private def bigOr {L : Language} {α : Type*} {m : ℕ} (l : List α)
    (f : α → L.BoundedFormula Empty m) : L.BoundedFormula Empty m :=
  (l.map f).foldr (· ⊔ ·) ⊥

private theorem realize_bigAnd {L : Language} {M : Type u} [L.Structure M] {α : Type*} {m : ℕ}
    (l : List α) (f : α → L.BoundedFormula Empty m) (xs : Fin m → M) :
    (bigAnd l f).Realize Empty.elim xs ↔ ∀ a ∈ l, (f a).Realize Empty.elim xs := by
  simp only [bigAnd, BoundedFormula.realize_foldr_inf, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

private theorem realize_bigOr {L : Language} {M : Type u} [L.Structure M] {α : Type*} {m : ℕ}
    (l : List α) (f : α → L.BoundedFormula Empty m) (xs : Fin m → M) :
    (bigOr l f).Realize Empty.elim xs ↔ ∃ a ∈ l, (f a).Realize Empty.elim xs := by
  simp only [bigOr, BoundedFormula.realize_foldr_sup, List.mem_map, exists_exists_and_eq_and]

/-- Complete list of elements of `Option (Fin k)`. -/
private def optFinList (k : ℕ) : List (Option (Fin k)) :=
  none :: (List.finRange k).map some

private theorem mem_optFinList {k : ℕ} (o : Option (Fin k)) : o ∈ optFinList k := by
  cases o with
  | none => simp [optFinList]
  | some i => simp [optFinList, List.mem_finRange]

/-- A variable network (`main.tex:233`) whose edge labels are finite lists of bound variable indices
in `Fin m`. -/
@[ext]
structure VarNetwork (m : ℕ) where
  /-- Number of nodes in the variable network. -/
  size : ℕ
  /-- Positive variable labels `⊤(x, y)`. -/
  top : Fin size → Fin size → List (Fin m)
  /-- Negative variable labels `⊥(x, y)`. -/
  bot : Fin size → Fin size → List (Fin m)

namespace VarNetwork

/-- Evaluate a variable network under a valuation `xs : Fin m → S` (`main.tex:233`). -/
@[expose]
def eval {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S) : Network S where
  size := N.size
  top x y := {s | ∃ i ∈ N.top x y, xs i = s}
  bot x y := {s | ∃ i ∈ N.bot x y, xs i = s}

/-- Lift variable indices from `Fin m` to `Fin (m + k)` via `Fin.castAdd k`. -/
abbrev lift {m : ℕ} (k : ℕ) (N : VarNetwork m) : VarNetwork (m + k) where
  size := N.size
  top x y := (N.top x y).map (Fin.castAdd k)
  bot x y := (N.bot x y).map (Fin.castAdd k)

/-- Add one fresh node `Fin.last N.size` with empty label lists. -/
abbrev addNode {m : ℕ} (N : VarNetwork m) : VarNetwork m where
  size := N.size + 1
  top x y :=
    if hx : x.1 < N.size then
      if hy : y.1 < N.size then N.top ⟨x.1, hx⟩ ⟨y.1, hy⟩ else []
    else []
  bot x y :=
    if hx : x.1 < N.size then
      if hy : y.1 < N.size then N.bot ⟨x.1, hx⟩ ⟨y.1, hy⟩ else []
    else []

/-- Insert variable `v : Fin m` into `⊤(x, y)` on existing nodes `x, y : Fin N.size`. -/
abbrev addTopSame {m : ℕ} (N : VarNetwork m) (x y : Fin N.size) (v : Fin m) : VarNetwork m where
  size := N.size
  top u v' := if u = x ∧ v' = y then v :: N.top u v' else N.top u v'
  bot := N.bot

/-- Insert variable `v : Fin m` into `⊥(x, y)` on existing nodes `x, y : Fin N.size`. -/
abbrev addBotSame {m : ℕ} (N : VarNetwork m) (x y : Fin N.size) (v : Fin m) : VarNetwork m where
  size := N.size
  top := N.top
  bot u v' := if u = x ∧ v' = y then v :: N.bot u v' else N.bot u v'

/-- Reflexive initial variable network on variables `i, j : Fin m`. -/
@[expose]
def ref {m : ℕ} (i j : Fin m) : VarNetwork m where
  size := 1
  top _ _ := [i]
  bot _ _ := [j]

/-- Non-reflexive initial variable network on variables `i, j : Fin m`. -/
@[expose]
def nref {m : ℕ} (i j : Fin m) : VarNetwork m where
  size := 2
  top x y := if x = 0 ∧ y = 1 then [i] else []
  bot x y := if x = 0 ∧ y = 1 then [j] else []

private theorem eval_lift_one_top {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a : S) : ((N.lift 1).eval (Fin.snoc (α := fun _ ↦ S) xs a)).top = (N.eval xs).top := by
  funext x y; ext s
  simp only [eval, lift, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have hi : i.castAdd 1 = i.castSucc := rfl
  rw [hi, Fin.snoc_castSucc]

private theorem eval_lift_one_bot {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a : S) : ((N.lift 1).eval (Fin.snoc (α := fun _ ↦ S) xs a)).bot = (N.eval xs).bot := by
  funext x y; ext s
  simp only [eval, lift, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have hi : i.castAdd 1 = i.castSucc := rfl
  rw [hi, Fin.snoc_castSucc]

private theorem eval_lift_two_top {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a b : S) :
    ((N.lift 2).eval (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b)).top =
      (N.eval xs).top := by
  funext x y; ext s
  simp only [eval, lift, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have hi : i.castAdd 2 = i.castSucc.castSucc := rfl
  rw [hi, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem eval_lift_two_bot {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a b : S) :
    ((N.lift 2).eval (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b)).bot =
      (N.eval xs).bot := by
  funext x y; ext s
  simp only [eval, lift, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have hi : i.castAdd 2 = i.castSucc.castSucc := rfl
  rw [hi, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem eval_addNode_top {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S) :
    (N.addNode.eval xs).top = (N.eval xs).addNode.top := by
  funext x y; ext s
  have htop := Network.addNode_top_eq (N.eval xs) x y
  rw [htop]
  by_cases hx : x.1 < N.size <;> by_cases hy : y.1 < N.size
  · simp [eval, addNode, hx, hy]
  · simp [eval, addNode, hx, hy]
  · simp [eval, addNode, hx]
  · simp [eval, addNode, hx]

private theorem eval_addNode_bot {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S) :
    (N.addNode.eval xs).bot = (N.eval xs).addNode.bot := by
  funext x y; ext s
  have hbot := Network.addNode_bot_eq (N.eval xs) x y
  rw [hbot]
  by_cases hx : x.1 < N.size <;> by_cases hy : y.1 < N.size
  · simp [eval, addNode, hx, hy]
  · simp [eval, addNode, hx, hy]
  · simp [eval, addNode, hx]
  · simp [eval, addNode, hx]

private theorem snoc_castAdd_one {α : Type*} {m : ℕ} (xs : Fin m → α) (a : α) (s : Fin m) :
    Fin.snoc (α := fun _ ↦ α) xs a (s.castAdd 1) = xs s := by
  have h : s.castAdd 1 = s.castSucc := rfl
  rw [h, Fin.snoc_castSucc]

private theorem snoc_castAdd_two {α : Type*} {m : ℕ} (xs : Fin m → α) (a b : α) (s : Fin m) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs a) b (s.castAdd 2) = xs s := by
  have h : s.castAdd 2 = s.castSucc.castSucc := rfl
  rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem eval_addTopSame_top {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (x y : Fin N.size) (v : Fin m) :
    ((N.addTopSame x y v).eval xs).top = ((N.eval xs).addTopSame x y (xs v)).top := by
  funext (u : Fin N.size) (w : Fin N.size); ext s
  change (∃ i ∈ if u = x ∧ w = y then v :: N.top u w else N.top u w, xs i = s) ↔
    s ∈ if u = x ∧ w = y then insert (xs v) ((N.eval xs).top u w) else (N.eval xs).top u w
  by_cases h : u = x ∧ w = y
  · simp only [h, and_self, ↓reduceIte, eval, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
    constructor
    · rintro ⟨i, rfl | hi, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨v, .inl rfl, rfl⟩
      · exact ⟨i, .inr hi, rfl⟩
  · simp only [h, ↓reduceIte]; rfl

private theorem eval_addBotSame_bot {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (x y : Fin N.size) (v : Fin m) :
    ((N.addBotSame x y v).eval xs).bot = ((N.eval xs).addBotSame x y (xs v)).bot := by
  funext (u : Fin N.size) (w : Fin N.size); ext s
  change (∃ i ∈ if u = x ∧ w = y then v :: N.bot u w else N.bot u w, xs i = s) ↔
    s ∈ if u = x ∧ w = y then insert (xs v) ((N.eval xs).bot u w) else (N.eval xs).bot u w
  by_cases h : u = x ∧ w = y
  · simp only [h, and_self, ↓reduceIte, eval, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
    constructor
    · rintro ⟨i, rfl | hi, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨v, .inl rfl, rfl⟩
      · exact ⟨i, .inr hi, rfl⟩
  · simp only [h, ↓reduceIte]; rfl

private theorem eval_lift_one {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S) (a : S) :
    (N.lift 1).eval (Fin.snoc (α := fun _ ↦ S) xs a) = N.eval xs :=
  Network.ext rfl (heq_of_eq (eval_lift_one_top N xs a)) (heq_of_eq (eval_lift_one_bot N xs a))

private theorem eval_lift_two {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a b : S) :
    (N.lift 2).eval (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b) = N.eval xs :=
  Network.ext rfl (heq_of_eq (eval_lift_two_top N xs a b)) (heq_of_eq (eval_lift_two_bot N xs a b))

private theorem eval_addNode {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S) :
    N.addNode.eval xs = (N.eval xs).addNode :=
  Network.ext rfl (heq_of_eq (eval_addNode_top N xs)) (heq_of_eq (eval_addNode_bot N xs))

private theorem eval_addTopSame {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (x y : Fin N.size) (v : Fin m) :
    (N.addTopSame x y v).eval xs = (N.eval xs).addTopSame x y (xs v) :=
  Network.ext rfl (heq_of_eq (eval_addTopSame_top N xs x y v)) HEq.rfl

private theorem eval_addBotSame {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (x y : Fin N.size) (v : Fin m) :
    (N.addBotSame x y v).eval xs = (N.eval xs).addBotSame x y (xs v) :=
  Network.ext rfl HEq.rfl (heq_of_eq (eval_addBotSame_bot N xs x y v))

private theorem addTopSame_eq_of_eq {S : Type u} {N₁ N₂ : Network S} (h : N₁ = N₂)
    (x₁ y₁ : Fin N₁.size) (x₂ y₂ : Fin N₂.size) (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) (a : S) :
    N₁.addTopSame x₁ y₁ a = N₂.addTopSame x₂ y₂ a := by
  subst h; cases Fin.ext hx; cases Fin.ext hy; rfl

private theorem addBotSame_eq_of_eq {S : Type u} {N₁ N₂ : Network S} (h : N₁ = N₂)
    (x₁ y₁ : Fin N₁.size) (x₂ y₂ : Fin N₂.size) (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) (a : S) :
    N₁.addBotSame x₁ y₁ a = N₂.addBotSame x₂ y₂ a := by
  subst h; cases Fin.ext hx; cases Fin.ext hy; rfl

private theorem eval_lift1_addTop {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a : S) (x y : Fin N.size) (v : Fin (m + 1)) :
    ((N.lift 1).addTopSame x y v).eval (Fin.snoc (α := fun _ ↦ S) xs a) =
      (N.eval xs).addTopSame x y (Fin.snoc (α := fun _ ↦ S) xs a v) := by
  rw [eval_addTopSame]
  exact addTopSame_eq_of_eq (eval_lift_one N xs a) _ _ _ _ rfl rfl _

private theorem eval_lift1_addNode_addTop {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a : S) (x y : Fin (N.size + 1)) (v : Fin (m + 1)) :
    ((N.lift 1).addNode.addTopSame x y v).eval (Fin.snoc (α := fun _ ↦ S) xs a) =
      (N.eval xs).addNode.addTopSame x y (Fin.snoc (α := fun _ ↦ S) xs a v) := by
  have h1 : (N.lift 1).addNode.eval (Fin.snoc (α := fun _ ↦ S) xs a) = (N.eval xs).addNode := by
    rw [eval_addNode, eval_lift_one]
  rw [eval_addTopSame]
  exact addTopSame_eq_of_eq h1 _ _ _ _ rfl rfl _

private theorem eval_lift2_addTop {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a b : S) (x y : Fin N.size) (v : Fin (m + 2)) :
    ((N.lift 2).addTopSame x y v).eval
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b) =
      (N.eval xs).addTopSame x y
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b v) := by
  rw [eval_addTopSame]
  exact addTopSame_eq_of_eq (eval_lift_two N xs a b) _ _ _ _ rfl rfl _

private theorem eval_lift2_addTop2 {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a b : S) (x₁ y₁ x₂ y₂ : Fin N.size) (v₁ v₂ : Fin (m + 2)) :
    (((N.lift 2).addTopSame x₁ y₁ v₁).addTopSame x₂ y₂ v₂).eval
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b) =
      ((N.eval xs).addTopSame x₁ y₁
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b v₁)).addTopSame x₂ y₂
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b v₂) := by
  rw [eval_addTopSame]
  exact addTopSame_eq_of_eq (eval_lift2_addTop N xs a b x₁ y₁ v₁) _ _ _ _ rfl rfl _

private theorem eval_lift2_addNode_addTop {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a b : S) (x₁ y₁ : Fin (N.size + 1)) (v₁ : Fin (m + 2)) :
    ((N.lift 2).addNode.addTopSame x₁ y₁ v₁).eval
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b) =
      (N.eval xs).addNode.addTopSame x₁ y₁
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b v₁) := by
  have h0 : (N.lift 2).addNode.eval
      (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b) = (N.eval xs).addNode := by
    rw [eval_addNode, eval_lift_two]
  rw [eval_addTopSame]
  exact addTopSame_eq_of_eq h0 _ _ _ _ rfl rfl _

private theorem eval_lift2_addNode_addTop2 {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a b : S) (x₁ y₁ x₂ y₂ : Fin (N.size + 1)) (v₁ v₂ : Fin (m + 2)) :
    (((N.lift 2).addNode.addTopSame x₁ y₁ v₁).addTopSame x₂ y₂ v₂).eval
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b) =
      ((N.eval xs).addNode.addTopSame x₁ y₁
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b v₁)).addTopSame x₂ y₂
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b v₂) := by
  rw [eval_addTopSame]
  exact addTopSame_eq_of_eq (eval_lift2_addNode_addTop N xs a b x₁ y₁ v₁) _ _ _ _ rfl rfl _

private theorem eval_lift2_addTop_addBot {S : Type u} {m : ℕ} (N : VarNetwork m) (xs : Fin m → S)
    (a b : S) (x₁ y₁ x₂ y₂ : Fin N.size) (v₁ v₂ : Fin (m + 2)) :
    (((N.lift 2).addTopSame x₁ y₁ v₁).addBotSame x₂ y₂ v₂).eval
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b) =
      ((N.eval xs).addTopSame x₁ y₁
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b v₁)).addBotSame x₂ y₂
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b v₂) := by
  rw [eval_addBotSame]
  exact addBotSame_eq_of_eq (eval_lift2_addTop N xs a b x₁ y₁ v₁) _ _ _ _ rfl rfl _

private theorem eval_lift2_addNode_addTop_addBot {S : Type u} {m : ℕ} (N : VarNetwork m)
    (xs : Fin m → S) (a b : S) (x₁ y₁ x₂ y₂ : Fin (N.size + 1)) (v₁ v₂ : Fin (m + 2)) :
    (((N.lift 2).addNode.addTopSame x₁ y₁ v₁).addBotSame x₂ y₂ v₂).eval
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b) =
      ((N.eval xs).addNode.addTopSame x₁ y₁
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b v₁)).addBotSame x₂ y₂
        (Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) xs a) b v₂) := by
  rw [eval_addBotSame]
  exact addBotSame_eq_of_eq (eval_lift2_addNode_addTop N xs a b x₁ y₁ v₁) _ _ _ _ rfl rfl _

private theorem eval_ref {S : Type u} {m : ℕ} (xs : Fin m → S) (i j : Fin m) :
    (VarNetwork.ref i j).eval xs = netRef (xs i) (xs j) := by
  refine Network.ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · funext x y; ext s
    have htop := netRef_top (xs i) (xs j) x y
    rw [htop]
    simp [eval, ref, eq_comm]
  · funext x y; ext s
    have hbot := netRef_bot (xs i) (xs j) x y
    rw [hbot]
    simp [eval, ref, eq_comm]

private theorem eval_nref {S : Type u} {m : ℕ} (xs : Fin m → S) (i j : Fin m) :
    (VarNetwork.nref i j).eval xs = netNRef (xs i) (xs j) := by
  refine Network.ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · funext (x : Fin 2) (y : Fin 2); ext s
    have htop := netNRef_top (xs i) (xs j) x y
    rw [htop]
    by_cases h : x = 0 ∧ y = 1
    · rcases h with ⟨rfl, rfl⟩; simp [eval, nref, eq_comm]
    · simp only [eval, nref, h, ↓reduceIte, List.not_mem_nil, false_and, exists_false,
        Set.mem_ofPred_eq, false_iff]
      intro hmem
      split_ifs at hmem with hv
      · exact h ⟨Fin.ext hv.1, Fin.ext hv.2⟩
      · exact hmem
  · funext (x : Fin 2) (y : Fin 2); ext s
    have hbot := netNRef_bot (xs i) (xs j) x y
    rw [hbot]
    by_cases h : x = 0 ∧ y = 1
    · rcases h with ⟨rfl, rfl⟩; simp [eval, nref, eq_comm]
    · simp only [eval, nref, h, ↓reduceIte, List.not_mem_nil, false_and, exists_false,
        Set.mem_ofPred_eq, false_iff]
      intro hmem
      split_ifs at hmem with hv
      · exact h ⟨Fin.ext hv.1, Fin.ext hv.2⟩
      · exact hmem

end VarNetwork

/-! ### Recursive Game Formulas `φ_n(N)` and Sentences `σ_n` -/

/-- Consistency formula `φ_0(N)` (`main.tex:237`). -/
private def consistencyFormula {m : ℕ} (N : VarNetwork m) : drLang.BoundedFormula Empty m :=
  let disjointPart :=
    bigAnd (List.finRange N.size) fun x ↦
      bigAnd (List.finRange N.size) fun y ↦
        bigAnd (N.top x y) fun s ↦
          bigAnd (N.bot x y) fun t ↦
            ((bvar s).bdEqual (bvar t)).not
  let reflPart :=
    bigAnd (List.finRange N.size) fun x ↦
      bigAnd (List.finRange N.size) fun y ↦
        if x = y then ⊤
        else
          bigAnd (N.top x y) fun s ↦
            (((domTerm (bvar (Fin.last m))).bdEqual (bvar s.castSucc)) ⊔
              ((ranTerm (bvar (Fin.last m))).bdEqual (bvar s.castSucc))).ex.not
  disjointPart ⊓ reflPart

private theorem realize_consistencyFormula {S : Type u} [drLang.Structure S] {m : ℕ}
    (N : VarNetwork m) (xs : Fin m → S) :
    (consistencyFormula N).Realize Empty.elim xs ↔ (N.eval xs).Consistent := by
  rw [Network.consistent_iff]
  simp only [consistencyFormula, BoundedFormula.realize_inf, realize_bigAnd, List.mem_finRange,
    true_implies, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_bvar]
  constructor
  · rintro ⟨hdisj, hrefl⟩
    refine ⟨?_, ?_⟩
    · rintro x y s ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
      exact hdisj x y i hi j hj hji.symm
    · rintro x y s t ⟨i, hi, rfl⟩ hdr
      by_contra hxy
      have h := hrefl x y
      split_ifs at h
      · exact hxy ‹x = y›
      · simp only [realize_bigAnd, BoundedFormula.realize_not, BoundedFormula.realize_ex,
          BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_domTerm,
          realize_ranTerm, realize_bvar, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact h i hi ⟨t, hdr.imp Eq.symm Eq.symm⟩
  · rintro ⟨hdisj, hrefl⟩
    refine ⟨?_, ?_⟩
    · intro x y i hi j hj hij
      exact hdisj x y (xs i) ⟨i, hi, rfl⟩ ⟨j, hj, hij.symm⟩
    · intro x y
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte, realize_bigAnd, BoundedFormula.realize_not,
          BoundedFormula.realize_ex, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
          realize_domTerm, realize_ranTerm, realize_bvar, Fin.snoc_last, Fin.snoc_castSucc]
        rintro i hi ⟨t, ht | ht⟩
        · exact hxy (hrefl x y (xs i) t ⟨i, hi, rfl⟩ (.inl ht.symm))
        · exact hxy (hrefl x y (xs i) t ⟨i, hi, rfl⟩ (.inr ht.symm))

/-- Recursive formula `φ_n(N)` asserting that Eloise survives `n` additional conservative moves
starting from `v(N)` (`main.tex:235-251`). -/
def gameFormula : (n : ℕ) → {m : ℕ} → VarNetwork m → drLang.BoundedFormula Empty m
  | 0, _, N => consistencyFormula N
  | n + 1, m, N =>
      let v1_2 : Fin (m + 2) := (Fin.last m).castSucc
      let v2_2 : Fin (m + 2) := Fin.last (m + 1)
      let v1_1 : Fin (m + 1) := Fin.last m
      let N2 := N.lift 2
      let N1 := N.lift 1
      let witnessF :=
        bigAnd (List.finRange N.size) fun x ↦
          bigAnd (List.finRange N.size) fun z ↦
            bigAnd (N.top x z) fun s ↦
              (((compTerm (bvar v1_2) (bvar v2_2)).bdEqual (bvar (s.castAdd 2))).imp
                (bigOr (optFinList N.size) fun y ↦
                  match y with
                  | some j => gameFormula n ((N2.addTopSame x j v1_2).addTopSame j z v2_2)
                  | none =>
                      gameFormula n
                        ((N2.addNode.addTopSame x.castSucc (Fin.last N.size) v1_2).addTopSame
                          (Fin.last N.size) z.castSucc v2_2))).all.all
      let compDomF :=
        bigAnd (List.finRange N.size) fun x ↦
          bigAnd (List.finRange N.size) fun y ↦
            bigAnd (List.finRange N.size) fun z ↦
              bigAnd (N.top x y) fun t ↦
                bigAnd (N.top x z) fun s ↦
                  ((((compTerm (bvar (t.castAdd 2)) (bvar v1_2)).bdEqual (bvar (s.castAdd 2))) ⊓
                    ((domTerm (bvar v1_2)).bdEqual (bvar v2_2))).imp
                      (gameFormula n (N2.addTopSame y y v2_2))).all.all
      let compF :=
        bigAnd (List.finRange N.size) fun x ↦
          bigAnd (List.finRange N.size) fun y ↦
            bigAnd (List.finRange N.size) fun z ↦
              bigAnd (N.top x y) fun t ↦
                bigAnd (N.top y z) fun u ↦
                  ((((compTerm (bvar (t.castAdd 2)) (bvar (u.castAdd 2))).bdEqual (bvar v1_2)) ⊓
                    ((domTerm (bvar (u.castAdd 2))).bdEqual (bvar v2_2))).imp
                      (gameFormula n (N2.addTopSame x z v1_2) ⊔
                        bigOr (optFinList N.size) fun w ↦
                          match w with
                          | some j =>
                              gameFormula n ((N2.addTopSame x j (t.castAdd 2)).addBotSame j j v2_2)
                          | none =>
                              gameFormula n
                                ((N2.addNode.addTopSame x.castSucc (Fin.last N.size)
                                  (t.castAdd 2)).addBotSame
                                  (Fin.last N.size) (Fin.last N.size) v2_2))).all.all
      let domRanF :=
        bigAnd (List.finRange N.size) fun x ↦
          bigAnd (List.finRange N.size) fun y ↦
            bigAnd (N.top x y) fun s ↦
              ((((domTerm (bvar (s.castAdd 2))).bdEqual (bvar v1_2)) ⊓
                ((ranTerm (bvar (s.castAdd 2))).bdEqual (bvar v2_2))).imp
                  (gameFormula n ((N2.addTopSame x x v1_2).addTopSame y y v2_2))).all.all
      let domF :=
        bigAnd (List.finRange N.size) fun x ↦
          bigAnd (N.top x x) fun s ↦
            (((domTerm (bvar v1_1)).bdEqual (bvar (s.castAdd 1))).imp
              (bigOr (optFinList N.size) fun y ↦
                match y with
                | some j => gameFormula n (N1.addTopSame x j v1_1)
                | none =>
                    gameFormula n (N1.addNode.addTopSame x.castSucc (Fin.last N.size) v1_1))).all
      let ranF :=
        bigAnd (List.finRange N.size) fun y ↦
          bigAnd (N.top y y) fun s ↦
            (((ranTerm (bvar v1_1)).bdEqual (bvar (s.castAdd 1))).imp
              (bigOr (optFinList N.size) fun x ↦
                match x with
                | some j => gameFormula n (N1.addTopSame j y v1_1)
                | none =>
                    gameFormula n (N1.addNode.addTopSame (Fin.last N.size) y.castSucc v1_1))).all
      consistencyFormula N ⊓ witnessF ⊓ compDomF ⊓ compF ⊓ domRanF ⊓ domF ⊓ ranF

private theorem realize_gameFormula {S : Type u} [drLang.Structure S] :
    ∀ (n : ℕ) {m : ℕ} (N : VarNetwork m) (xs : Fin m → S),
      (gameFormula n N).Realize Empty.elim xs ↔ CanSurviveConservative n (N.eval xs)
  | 0, _, N, xs => by
    rw [canSurviveConservative_zero]
    exact realize_consistencyFormula N xs
  | n + 1, m, N, xs => by
    rw [canSurviveConservative_succ]
    simp only [gameFormula, BoundedFormula.realize_inf, realize_consistencyFormula]
    have hWit :
        (bigAnd (List.finRange N.size) fun x ↦
          bigAnd (List.finRange N.size) fun z ↦
            bigAnd (N.top x z) fun s ↦
              (((compTerm (bvar (Fin.last m).castSucc) (bvar (Fin.last (m + 1)))).bdEqual
                  (bvar (s.castAdd 2))).imp
                (bigOr (optFinList N.size) fun y ↦
                  match y with
                  | some j =>
                      gameFormula n (((N.lift 2).addTopSame x j (Fin.last m).castSucc).addTopSame
                        j z (Fin.last (m + 1)))
                  | none =>
                      gameFormula n
                        (((N.lift 2).addNode.addTopSame x.castSucc (Fin.last N.size)
                          (Fin.last m).castSucc).addTopSame
                          (Fin.last N.size) z.castSucc (Fin.last (m + 1))))).all.all).Realize
          Empty.elim xs ↔
        ∀ (x z : Fin N.size) (a b : S) (h : drComp a b ∈ (N.eval xs).top x z),
          ∃ c : Option (Fin N.size),
            CanSurviveConservative n (applyChoice (N := N.eval xs) (.witness x z a b h) c) := by
      simp only [realize_bigAnd, List.mem_finRange, true_implies, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_compTerm,
        realize_bvar, realize_bigOr, mem_optFinList, true_and]
      constructor
      · intro hF x z a b hmem
        rcases hmem with ⟨s, hs, hxs⟩
        have h' := hF x z s hs a b (by
          rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last, VarNetwork.snoc_castAdd_two]
          exact hxs.symm)
        rcases h' with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        cases c with
        | some j =>
          rw [realize_gameFormula n, VarNetwork.eval_lift2_addTop2, Fin.snoc_castSucc,
            Fin.snoc_last, Fin.snoc_last] at hc
          exact hc
        | none =>
          rw [realize_gameFormula n, VarNetwork.eval_lift2_addNode_addTop2, Fin.snoc_castSucc,
            Fin.snoc_last, Fin.snoc_last] at hc
          exact hc
      · intro hG x z s hs a b heq
        rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last, VarNetwork.snoc_castAdd_two] at heq
        have hmem : drComp a b ∈ (N.eval xs).top x z := ⟨s, hs, heq.symm⟩
        obtain ⟨c, hc⟩ := hG x z a b hmem
        refine ⟨c, ?_⟩
        cases c with
        | some j =>
          rw [realize_gameFormula n, VarNetwork.eval_lift2_addTop2, Fin.snoc_castSucc,
            Fin.snoc_last, Fin.snoc_last]
          exact hc
        | none =>
          rw [realize_gameFormula n, VarNetwork.eval_lift2_addNode_addTop2, Fin.snoc_castSucc,
            Fin.snoc_last, Fin.snoc_last]
          exact hc
    have hCompDom :
        (bigAnd (List.finRange N.size) fun x ↦
          bigAnd (List.finRange N.size) fun y ↦
            bigAnd (List.finRange N.size) fun z ↦
              bigAnd (N.top x y) fun t ↦
                bigAnd (N.top x z) fun s ↦
                  ((((compTerm (bvar (t.castAdd 2)) (bvar (Fin.last m).castSucc)).bdEqual
                      (bvar (s.castAdd 2))) ⊓
                    ((domTerm (bvar (Fin.last m).castSucc)).bdEqual
                      (bvar (Fin.last (m + 1))))).imp
                      (gameFormula n
                        ((N.lift 2).addTopSame y y (Fin.last (m + 1))))).all.all).Realize
          Empty.elim xs ↔
        ∀ (x y z : Fin N.size) (a b : S) (ha : a ∈ (N.eval xs).top x y)
            (hab : drComp a b ∈ (N.eval xs).top x z),
          ∃ c : Unit,
            CanSurviveConservative n
              (applyChoice (N := N.eval xs) (.compDom x y z a b ha hab) c) := by
      simp only [realize_bigAnd, List.mem_finRange, true_implies, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        realize_compTerm, realize_domTerm, realize_bvar, realize_gameFormula n]
      constructor
      · intro hF x y z a b ha hab
        rcases ha with ⟨t, ht, rfl⟩
        rcases hab with ⟨s, hs, hxs⟩
        have h' := hF x y z t ht s hs b (drDom b) ⟨by
          rw [VarNetwork.snoc_castAdd_two, Fin.snoc_castSucc, Fin.snoc_last,
            VarNetwork.snoc_castAdd_two]
          exact hxs.symm, by rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]⟩
        rw [VarNetwork.eval_lift2_addTop, Fin.snoc_last] at h'
        exact ⟨(), h'⟩
      · intro hG x y z t ht s hs b v ⟨heq₁, heq₂⟩
        rw [VarNetwork.snoc_castAdd_two, Fin.snoc_castSucc, Fin.snoc_last,
          VarNetwork.snoc_castAdd_two] at heq₁
        rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last] at heq₂
        subst heq₂
        obtain ⟨_, hc⟩ := hG x y z (xs t) b ⟨t, ht, rfl⟩ ⟨s, hs, heq₁.symm⟩
        rw [VarNetwork.eval_lift2_addTop, Fin.snoc_last]
        exact hc
    have hComp :
        (bigAnd (List.finRange N.size) fun x ↦
          bigAnd (List.finRange N.size) fun y ↦
            bigAnd (List.finRange N.size) fun z ↦
              bigAnd (N.top x y) fun t ↦
                bigAnd (N.top y z) fun u ↦
                  ((((compTerm (bvar (t.castAdd 2)) (bvar (u.castAdd 2))).bdEqual
                      (bvar (Fin.last m).castSucc)) ⊓
                    ((domTerm (bvar (u.castAdd 2))).bdEqual (bvar (Fin.last (m + 1))))).imp
                      (gameFormula n ((N.lift 2).addTopSame x z (Fin.last m).castSucc) ⊔
                        bigOr (optFinList N.size) fun w ↦
                          match w with
                          | some j =>
                              gameFormula n (((N.lift 2).addTopSame x j (t.castAdd 2)).addBotSame
                                j j (Fin.last (m + 1)))
                          | none =>
                              gameFormula n
                                (((N.lift 2).addNode.addTopSame x.castSucc (Fin.last N.size)
                                  (t.castAdd 2)).addBotSame
                                  (Fin.last N.size) (Fin.last N.size)
                                  (Fin.last (m + 1))))).all.all).Realize Empty.elim xs ↔
        ∀ (x y z : Fin N.size) (a b : S) (ha : a ∈ (N.eval xs).top x y)
            (hb : b ∈ (N.eval xs).top y z),
          ∃ c : Option (Option (Fin N.size)),
            CanSurviveConservative n (applyChoice (N := N.eval xs) (.comp x y z a b ha hb) c) := by
      simp only [realize_bigAnd, List.mem_finRange, true_implies, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
        BoundedFormula.realize_bdEqual, realize_compTerm, realize_domTerm, realize_bvar,
        realize_bigOr, mem_optFinList, true_and]
      constructor
      · intro hF x y z a b ha hb
        rcases ha with ⟨t, ht, rfl⟩
        rcases hb with ⟨u, hu, rfl⟩
        have h' := hF x y z t ht u hu (drComp (xs t) (xs u)) (drDom (xs u))
          ⟨by rw [VarNetwork.snoc_castAdd_two, VarNetwork.snoc_castAdd_two,
                Fin.snoc_castSucc, Fin.snoc_last],
           by rw [VarNetwork.snoc_castAdd_two, Fin.snoc_last]⟩
        rcases h' with h1 | ⟨w, hw⟩
        · rw [realize_gameFormula n, VarNetwork.eval_lift2_addTop,
            Fin.snoc_castSucc, Fin.snoc_last] at h1
          exact ⟨none, h1⟩
        · refine ⟨some w, ?_⟩
          cases w with
          | some j =>
            rw [realize_gameFormula n, VarNetwork.eval_lift2_addTop_addBot,
              VarNetwork.snoc_castAdd_two, Fin.snoc_last] at hw
            exact hw
          | none =>
            rw [realize_gameFormula n, VarNetwork.eval_lift2_addNode_addTop_addBot,
              VarNetwork.snoc_castAdd_two, Fin.snoc_last] at hw
            exact hw
      · intro hG x y z t ht u hu s v ⟨heq₁, heq₂⟩
        rw [VarNetwork.snoc_castAdd_two, VarNetwork.snoc_castAdd_two,
          Fin.snoc_castSucc, Fin.snoc_last] at heq₁
        rw [VarNetwork.snoc_castAdd_two, Fin.snoc_last] at heq₂
        subst heq₁; subst heq₂
        obtain ⟨c, hc⟩ := hG x y z (xs t) (xs u) ⟨t, ht, rfl⟩ ⟨u, hu, rfl⟩
        cases c with
        | none =>
          left
          rw [realize_gameFormula n, VarNetwork.eval_lift2_addTop,
            Fin.snoc_castSucc, Fin.snoc_last]
          exact hc
        | some w =>
          right
          refine ⟨w, ?_⟩
          cases w with
          | some j =>
            rw [realize_gameFormula n, VarNetwork.eval_lift2_addTop_addBot,
              VarNetwork.snoc_castAdd_two, Fin.snoc_last]
            exact hc
          | none =>
            rw [realize_gameFormula n, VarNetwork.eval_lift2_addNode_addTop_addBot,
              VarNetwork.snoc_castAdd_two, Fin.snoc_last]
            exact hc
    have hDomRan :
        (bigAnd (List.finRange N.size) fun x ↦
          bigAnd (List.finRange N.size) fun y ↦
            bigAnd (N.top x y) fun s ↦
              ((((domTerm (bvar (s.castAdd 2))).bdEqual (bvar (Fin.last m).castSucc)) ⊓
                ((ranTerm (bvar (s.castAdd 2))).bdEqual (bvar (Fin.last (m + 1))))).imp
                  (gameFormula n (((N.lift 2).addTopSame x x (Fin.last m).castSucc).addTopSame
                    y y (Fin.last (m + 1))))).all.all).Realize Empty.elim xs ↔
        ∀ (x y : Fin N.size) (a : S) (ha : a ∈ (N.eval xs).top x y),
          ∃ c : Unit,
            CanSurviveConservative n (applyChoice (N := N.eval xs) (.domRan x y a ha) c) := by
      simp only [realize_bigAnd, List.mem_finRange, true_implies, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        realize_domTerm, realize_ranTerm, realize_bvar, realize_gameFormula n]
      constructor
      · intro hF x y a ha
        rcases ha with ⟨s, hs, rfl⟩
        have h' := hF x y s hs (drDom (xs s)) (drRan (xs s))
          ⟨by rw [VarNetwork.snoc_castAdd_two, Fin.snoc_castSucc, Fin.snoc_last],
           by rw [VarNetwork.snoc_castAdd_two, Fin.snoc_last]⟩
        rw [VarNetwork.eval_lift2_addTop2, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last] at h'
        exact ⟨(), h'⟩
      · intro hG x y s hs d r ⟨heq₁, heq₂⟩
        rw [VarNetwork.snoc_castAdd_two, Fin.snoc_castSucc, Fin.snoc_last] at heq₁
        rw [VarNetwork.snoc_castAdd_two, Fin.snoc_last] at heq₂
        subst heq₁; subst heq₂
        obtain ⟨_, hc⟩ := hG x y (xs s) ⟨s, hs, rfl⟩
        rw [VarNetwork.eval_lift2_addTop2, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
        exact hc
    have hDom :
        (bigAnd (List.finRange N.size) fun x ↦
          bigAnd (N.top x x) fun s ↦
            (((domTerm (bvar (Fin.last m))).bdEqual (bvar (s.castAdd 1))).imp
              (bigOr (optFinList N.size) fun y ↦
                match y with
                | some j => gameFormula n ((N.lift 1).addTopSame x j (Fin.last m))
                | none =>
                    gameFormula n ((N.lift 1).addNode.addTopSame x.castSucc (Fin.last N.size)
                      (Fin.last m)))).all).Realize Empty.elim xs ↔
        ∀ (x : Fin N.size) (a : S) (h : drDom a ∈ (N.eval xs).top x x),
          ∃ c : Option (Fin N.size),
            CanSurviveConservative n (applyChoice (N := N.eval xs) (.dom x a h) c) := by
      simp only [realize_bigAnd, List.mem_finRange, true_implies, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_domTerm,
        realize_bvar, realize_bigOr, mem_optFinList, true_and]
      constructor
      · intro hF x a h
        rcases h with ⟨s, hs, hxs⟩
        have h' := hF x s hs a (by
          rw [Fin.snoc_last, VarNetwork.snoc_castAdd_one]
          exact hxs.symm)
        rcases h' with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        cases c with
        | some j =>
          rw [realize_gameFormula n, VarNetwork.eval_lift1_addTop, Fin.snoc_last] at hc
          exact hc
        | none =>
          rw [realize_gameFormula n, VarNetwork.eval_lift1_addNode_addTop, Fin.snoc_last] at hc
          exact hc
      · intro hG x s hs a heq
        rw [Fin.snoc_last, VarNetwork.snoc_castAdd_one] at heq
        obtain ⟨c, hc⟩ := hG x a ⟨s, hs, heq.symm⟩
        refine ⟨c, ?_⟩
        cases c with
        | some j =>
          rw [realize_gameFormula n, VarNetwork.eval_lift1_addTop, Fin.snoc_last]
          exact hc
        | none =>
          rw [realize_gameFormula n, VarNetwork.eval_lift1_addNode_addTop, Fin.snoc_last]
          exact hc
    have hRan :
        (bigAnd (List.finRange N.size) fun y ↦
          bigAnd (N.top y y) fun s ↦
            (((ranTerm (bvar (Fin.last m))).bdEqual (bvar (s.castAdd 1))).imp
              (bigOr (optFinList N.size) fun x ↦
                match x with
                | some j => gameFormula n ((N.lift 1).addTopSame j y (Fin.last m))
                | none =>
                    gameFormula n ((N.lift 1).addNode.addTopSame (Fin.last N.size) y.castSucc
                      (Fin.last m)))).all).Realize Empty.elim xs ↔
        ∀ (y : Fin N.size) (a : S) (h : drRan a ∈ (N.eval xs).top y y),
          ∃ c : Option (Fin N.size),
            CanSurviveConservative n (applyChoice (N := N.eval xs) (.ran y a h) c) := by
      simp only [realize_bigAnd, List.mem_finRange, true_implies, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_ranTerm,
        realize_bvar, realize_bigOr, mem_optFinList, true_and]
      constructor
      · intro hF y a h
        rcases h with ⟨s, hs, hxs⟩
        have h' := hF y s hs a (by
          rw [Fin.snoc_last, VarNetwork.snoc_castAdd_one]
          exact hxs.symm)
        rcases h' with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        cases c with
        | some j =>
          rw [realize_gameFormula n, VarNetwork.eval_lift1_addTop, Fin.snoc_last] at hc
          exact hc
        | none =>
          rw [realize_gameFormula n, VarNetwork.eval_lift1_addNode_addTop, Fin.snoc_last] at hc
          exact hc
      · intro hG y s hs a heq
        rw [Fin.snoc_last, VarNetwork.snoc_castAdd_one] at heq
        obtain ⟨c, hc⟩ := hG y a ⟨s, hs, heq.symm⟩
        refine ⟨c, ?_⟩
        cases c with
        | some j =>
          rw [realize_gameFormula n, VarNetwork.eval_lift1_addTop, Fin.snoc_last]
          exact hc
        | none =>
          rw [realize_gameFormula n, VarNetwork.eval_lift1_addNode_addTop, Fin.snoc_last]
          exact hc
    rw [hWit, hCompDom, hComp, hDomRan, hDom, hRan]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨hCons, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨hCons, fun mv ↦ ?_⟩
      cases mv with
      | witness x z a b h => exact h1 x z a b h
      | compDom x y z a b ha hab => exact h2 x y z a b ha hab
      | comp x y z a b ha hb => exact h3 x y z a b ha hb
      | domRan x y a ha => exact h4 x y a ha
      | dom x a h => exact h5 x a h
      | ran y a h => exact h6 y a h
    · rintro ⟨hCons, hAll⟩
      exact ⟨⟨⟨⟨⟨⟨hCons,
        fun x z a b h ↦ hAll (.witness x z a b h)⟩,
        fun x y z a b ha hab ↦ hAll (.compDom x y z a b ha hab)⟩,
        fun x y z a b ha hb ↦ hAll (.comp x y z a b ha hb)⟩,
        fun x y a ha ↦ hAll (.domRan x y a ha)⟩,
        fun x a h ↦ hAll (.dom x a h)⟩,
        fun y a h ↦ hAll (.ran y a h)⟩

/-- First-order sentence `σ_n` asserting that Eloise has a winning strategy in `Γ_n(S)`
(`main.tex:254-256`). -/
def sigmaSentence (n : ℕ) : drLang.Sentence :=
  ((((bvar (0 : Fin 2)).bdEqual (bvar (1 : Fin 2))).not).imp
    (gameFormula n (VarNetwork.ref (0 : Fin 2) 1) ⊔
      gameFormula n (VarNetwork.nref (0 : Fin 2) 1) ⊔
      gameFormula n (VarNetwork.ref (1 : Fin 2) 0) ⊔
      gameFormula n (VarNetwork.nref (1 : Fin 2) 0))).all.all

/-- The first-order theory `Σ = {σ_n | n < ω}` axiomatising `R(D, R, *)` (`main.tex:229`). -/
@[expose]
def sigmaTheory : drLang.Theory :=
  Set.range sigmaSentence

/-- First half of Lemma 2 (`lem:sigma`, `main.tex:229`): `S ⊨ σ_n` iff Eloise has a winning
strategy in `Γ_n(S)`. -/
theorem sigmaSentence_realize_iff {S : Type u} [drLang.Structure S] (n : ℕ) :
    S ⊨ sigmaSentence n ↔ HasWinningStrategyFin S n := by
  rw [hasWinningStrategyFin_iff_conservative, hasWinningStrategyFinConservative_iff]
  simp only [Sentence.Realize, Formula.Realize, sigmaSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_sup]
  have hdef : (default : Empty → S) = Empty.elim := Subsingleton.elim _ _
  have h0 : ∀ a b : S,
      Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) (default : Fin 0 → S) a) b 0 = a :=
    fun a b ↦ by
      change Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) (default : Fin 0 → S) a) b
        (Fin.last 0).castSucc = a
      rw [Fin.snoc_castSucc, Fin.snoc_last]
  have h1 : ∀ a b : S,
      Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) (default : Fin 0 → S) a) b 1 = b :=
    fun a b ↦ by
      change Fin.snoc (α := fun _ ↦ S) (Fin.snoc (α := fun _ ↦ S) (default : Fin 0 → S) a) b
        (Fin.last 1) = b
      rw [Fin.snoc_last]
  simp only [hdef, realize_bvar, realize_gameFormula, h0, h1]
  constructor
  · intro h a b hab
    rcases h a b hab with ((h' | h') | h') | h'
    · exact ⟨.refAB, by simpa [VarNetwork.eval_ref, h0, h1] using h'⟩
    · exact ⟨.nrefAB, by simpa [VarNetwork.eval_nref, h0, h1] using h'⟩
    · exact ⟨.refBA, by simpa [VarNetwork.eval_ref, h0, h1] using h'⟩
    · exact ⟨.nrefBA, by simpa [VarNetwork.eval_nref, h0, h1] using h'⟩
  · intro h a b hab
    obtain ⟨c, hc⟩ := h a b hab
    cases c with
    | refAB =>
      left; left; left
      simpa [VarNetwork.eval_ref, h0, h1] using hc
    | nrefAB =>
      left; left; right
      simpa [VarNetwork.eval_nref, h0, h1] using hc
    | refBA =>
      left; right
      simpa [VarNetwork.eval_ref, h0, h1] using hc
    | nrefBA =>
      right
      simpa [VarNetwork.eval_nref, h0, h1] using hc

/-! ### Extending Axiomatisation to Uncountable Structures via Löwenheim–Skolem & Compactness -/

/-- Auxiliary language with one binary relation symbol `R_a` for each element `a : S`. -/
private abbrev repLang (S : Type u) : Language.{0, u} where
  Functions := fun _ ↦ Empty
  Relations
    | 2 => S
    | _ => PEmpty

private def repRel {S : Type u} {m : ℕ} (a : S) (t₁ t₂ : (repLang S).Term (Empty ⊕ Fin m)) :
    (repLang S).BoundedFormula Empty m :=
  Relations.boundedFormula₂ (L := repLang S) a t₁ t₂

private def repDomAx {S : Type u} [drLang.Structure S] (a : S) : (repLang S).Sentence :=
  ((repRel (drDom a) (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2)))).iff
    (((Term.var (.inr (0 : Fin 2))).bdEqual (Term.var (.inr (1 : Fin 2)))) ⊓
      (repRel a (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (2 : Fin 3)))).ex)).all.all

private def repRanAx {S : Type u} [drLang.Structure S] (a : S) : (repLang S).Sentence :=
  ((repRel (drRan a) (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2)))).iff
    (((Term.var (.inr (0 : Fin 2))).bdEqual (Term.var (.inr (1 : Fin 2)))) ⊓
      (repRel a (Term.var (.inr (2 : Fin 3))) (Term.var (.inr (1 : Fin 3)))).ex)).all.all

private def repCompAx {S : Type u} [drLang.Structure S] (a b : S) : (repLang S).Sentence :=
  let lhs := repRel (drComp a b) (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2)))
  let compPart :=
    (repRel a (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (2 : Fin 3))) ⊓
      repRel b (Term.var (.inr (2 : Fin 3))) (Term.var (.inr (1 : Fin 3)))).ex
  let domPart :=
    ((repRel a (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (2 : Fin 3)))).imp
      (repRel b (Term.var (.inr (2 : Fin 4))) (Term.var (.inr (3 : Fin 4)))).ex).all
  (lhs.iff (compPart ⊓ domPart)).all.all

private def repSepAx {S : Type u} (a b : S) : (repLang S).Sentence :=
  (((repRel a (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2)))).iff
    (repRel b (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2))))).not).ex.ex

/-- First-order theory in `repLang S` whose models are `{D, R, *}`-representations of `S`. -/
private def repTheory (S : Type u) [drLang.Structure S] : (repLang S).Theory :=
  Set.range (repDomAx (S := S)) ∪
  Set.range (repRanAx (S := S)) ∪
  {φ | ∃ a b : S, φ = repCompAx a b} ∪
  {φ | ∃ a b : S, a ≠ b ∧ φ = repSepAx a b}

private theorem realize_repDomAx {S : Type u} [drLang.Structure S] {X : Type v}
    [(repLang S).Structure X] (a : S) :
    X ⊨ repDomAx a ↔
      {(x, y) : X × X | Language.Structure.RelMap (L := repLang S) (n := 2) (drDom a) ![x, y]} =
        relDom {(x, y) : X × X |
          Language.Structure.RelMap (L := repLang S) (n := 2) a ![x, y]} := by
  simp only [Sentence.Realize, Formula.Realize, repDomAx, repRel, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_ex, BoundedFormula.realize_rel₂, Term.realize, Sum.elim_inr]
  constructor
  · intro h
    ext ⟨x, y⟩
    rw [mem_relDom_iff]
    exact h x y
  · intro h x y
    have hxy := Set.ext_iff.mp h (x, y)
    rw [mem_relDom_iff] at hxy
    exact hxy

private theorem realize_repRanAx {S : Type u} [drLang.Structure S] {X : Type v}
    [(repLang S).Structure X] (a : S) :
    X ⊨ repRanAx a ↔
      {(x, y) : X × X | Language.Structure.RelMap (L := repLang S) (n := 2) (drRan a) ![x, y]} =
        relRan {(x, y) : X × X |
          Language.Structure.RelMap (L := repLang S) (n := 2) a ![x, y]} := by
  simp only [Sentence.Realize, Formula.Realize, repRanAx, repRel, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_ex, BoundedFormula.realize_rel₂, Term.realize, Sum.elim_inr]
  constructor
  · intro h
    ext ⟨x, y⟩
    rw [mem_relRan_iff]
    exact h x y
  · intro h x y
    have hxy := Set.ext_iff.mp h (x, y)
    rw [mem_relRan_iff] at hxy
    exact hxy

private theorem realize_repCompAx {S : Type u} [drLang.Structure S] {X : Type v}
    [(repLang S).Structure X] (a b : S) :
    X ⊨ repCompAx a b ↔
      {(x, y) : X × X |
          Language.Structure.RelMap (L := repLang S) (n := 2) (drComp a b) ![x, y]} =
        relDComp
          {(x, y) : X × X | Language.Structure.RelMap (L := repLang S) (n := 2) a ![x, y]}
          {(x, y) : X × X | Language.Structure.RelMap (L := repLang S) (n := 2) b ![x, y]} := by
  simp only [Sentence.Realize, Formula.Realize, repCompAx, repRel, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_rel₂, Term.realize, Sum.elim_inr]
  constructor
  · intro h
    ext ⟨x, y⟩
    rw [mem_relDComp_iff]
    exact h x y
  · intro h x y
    have hxy := Set.ext_iff.mp h (x, y)
    rw [mem_relDComp_iff] at hxy
    exact hxy

private theorem realize_repSepAx {S : Type u} {X : Type v} [(repLang S).Structure X] (a b : S) :
    X ⊨ repSepAx a b ↔
      {(x, y) : X × X | Language.Structure.RelMap (L := repLang S) (n := 2) a ![x, y]} ≠
        {(x, y) : X × X | Language.Structure.RelMap (L := repLang S) (n := 2) b ![x, y]} := by
  simp only [Sentence.Realize, Formula.Realize, repSepAx, repRel, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_rel₂,
    Term.realize, Sum.elim_inr]
  constructor
  · rintro ⟨x, y, hxy⟩ heq
    exact hxy (Set.ext_iff.mp heq (x, y))
  · intro hne
    by_contra h
    push Not at h
    apply hne
    ext ⟨x, y⟩
    exact h x y

private theorem drLang_card_le_aleph0 : drLang.card ≤ Cardinal.aleph0 := by
  have : Finite drLang.Symbols := by
    let f : drLang.Symbols → Fin 3
      | .inl ⟨1, DRFunc.dom⟩ => 0
      | .inl ⟨1, DRFunc.ran⟩ => 1
      | .inl ⟨2, DRFunc.comp⟩ => 2
      | .inr ⟨_, r⟩ => Empty.elim r
    refine Finite.of_injective f ?_
    rintro (⟨_, x₁⟩ | ⟨_, r⟩) (⟨_, x₂⟩ | ⟨_, r'⟩) h
    · cases x₁ <;> cases x₂ <;> simp_all [f]
    · exact Empty.elim r'
    · exact Empty.elim r
    · exact Empty.elim r
  exact (Cardinal.lt_aleph0_of_finite _).le

private theorem drRepresentable_of_models_sigmaTheory {S : Type u} [drLang.Structure S]
    (hSigma : S ⊨ sigmaTheory) : DRRepresentable S := by
  by_cases hsub : Subsingleton S
  · refine drRepresentable_iff.mpr ⟨PUnit.{u + 1}, ⟨{
      toFun := fun _ ↦ ∅
      injective := fun _ _ _ ↦ Subsingleton.elim _ _
      map_dom := fun _ ↦ relDom_empty.symm
      map_ran := fun _ ↦ relRan_empty.symm
      map_comp := fun _ _ ↦ (relDComp_empty_left ∅).symm
    }⟩⟩
  by_cases hcnt : Countable S
  · rw [representable_iff_hasWinningStrategyOmega]
    apply hasWinningStrategyOmega_of_forall_fin
    intro n
    rw [← sigmaSentence_realize_iff]
    exact Theory.realize_sentence_of_mem sigmaTheory (Set.mem_range_self n)
  · -- Uncountable `S`: show `repTheory S` is finitely satisfiable via Downward Löwenheim–Skolem.
    have hinf : Infinite S := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      exact hcnt inferInstance
    have htwo : ∃ a₀ b₀ : S, a₀ ≠ b₀ := by
      by_contra h
      push Not at h
      exact hsub ⟨h⟩
    obtain ⟨a₀, b₀, hab₀⟩ := htwo
    have hfinSat : (repTheory S).IsFinitelySatisfiable := by
      classical
      intro T₀ hT₀
      -- Collect the finite subset `F ⊆ S` of elements referenced by sentences in `T₀`,
      -- plus the distinct pair `a₀ ≠ b₀` to ensure a nonempty representation base.
      let params : (repLang S).Sentence → Finset S := fun φ ↦
        if h1 : ∃ a : S, φ = repDomAx a then {Classical.choose h1}
        else if h2 : ∃ a : S, φ = repRanAx a then {Classical.choose h2}
        else if h3 : ∃ a b : S, φ = repCompAx a b then
          {Classical.choose h3, Classical.choose (Classical.choose_spec h3)}
        else if h4 : ∃ a b : S, a ≠ b ∧ φ = repSepAx a b then
          {Classical.choose h4, Classical.choose (Classical.choose_spec h4)}
        else ∅
      let F : Finset S := insert a₀ (insert b₀ (T₀.biUnion params))
      have hcardF : Cardinal.lift.{u} (Cardinal.mk (F : Set S)) ≤
          Cardinal.lift.{u} Cardinal.aleph0.{u} := by
        rw [Cardinal.lift_id, Cardinal.lift_id]
        exact (Cardinal.lt_aleph0_of_finite _).le
      have hcardL : Cardinal.lift.{u} drLang.card ≤ Cardinal.lift.{0} Cardinal.aleph0.{u} := by
        simpa using Cardinal.lift_le.{u}.mpr drLang_card_le_aleph0
      have hcardM : Cardinal.lift.{u} Cardinal.aleph0.{u} ≤
          Cardinal.lift.{u} (Cardinal.mk S) := by
        rw [Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.aleph0_le_mk S
      obtain ⟨E, hFE, hcardE⟩ :=
        exists_elementarySubstructure_card_eq (L := drLang) (F : Set S) Cardinal.aleph0.{u}
          le_rfl hcardF hcardL hcardM
      have hE_cnt : Countable E := by
        rw [Cardinal.lift_id, Cardinal.lift_id] at hcardE
        exact Cardinal.mk_le_aleph0_iff.mp hcardE.le
      have hE_mod : E ⊨ sigmaTheory :=
        (ElementarySubstructure.theory_model_iff E sigmaTheory).mpr hSigma
      have hE_rep : DRRepresentable E := by
        rw [representable_iff_hasWinningStrategyOmega]
        apply hasWinningStrategyOmega_of_forall_fin
        intro n
        rw [← sigmaSentence_realize_iff]
        exact Theory.realize_sentence_of_mem sigmaTheory (Set.mem_range_self n)
      rcases drRepresentable_iff.mp hE_rep with ⟨X₀, ⟨θ₀⟩⟩
      have ha₀E : a₀ ∈ E := hFE (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      have hb₀E : b₀ ∈ E :=
        hFE (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have hX₀_ne : Nonempty X₀ := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        have heq : θ₀ ⟨a₀, ha₀E⟩ = θ₀ ⟨b₀, hb₀E⟩ := by
          ext ⟨x, _⟩
          exact (hempty.false x).elim
        have hsub_eq := θ₀.coe_injective heq
        exact hab₀ (congrArg Subtype.val hsub_eq)
      let _ : (repLang S).Structure X₀ :=
        { funMap := fun f _ ↦ Empty.elim f
          RelMap := fun {n} r v ↦
            match n, r with
            | 2, a => if ha : a ∈ E then (v 0, v 1) ∈ θ₀ ⟨a, ha⟩ else False
            | 0, r => PEmpty.elim r
            | 1, r => PEmpty.elim r
            | _ + 3, r => PEmpty.elim r }
      have hrel_eq : ∀ a (ha : a ∈ E),
          {(x, y) : X₀ × X₀ |
            Language.Structure.RelMap (L := repLang S) (n := 2) a ![x, y]} = θ₀ ⟨a, ha⟩ := by
        intro a ha
        ext ⟨x, y⟩
        change (if h : a ∈ E then ((![x, y] : Fin 2 → X₀) 0, (![x, y] : Fin 2 → X₀) 1) ∈ θ₀ ⟨a, h⟩
          else False) ↔ (x, y) ∈ θ₀ ⟨a, ha⟩
        simp [ha]
      have hdom_mem : ∀ a, a ∈ E → drDom a ∈ E := by
        intro a ha
        exact (E : drLang.Substructure S).fun_mem DRFunc.dom (fun _ ↦ a) (fun _ ↦ ha)
      have hran_mem : ∀ a, a ∈ E → drRan a ∈ E := by
        intro a ha
        exact (E : drLang.Substructure S).fun_mem DRFunc.ran (fun _ ↦ a) (fun _ ↦ ha)
      have hcomp_mem : ∀ a b, a ∈ E → b ∈ E → drComp a b ∈ E := by
        intro a b ha hb
        exact (E : drLang.Substructure S).fun_mem DRFunc.comp
          (fun i ↦ if i.1 = 0 then a else b) (fun i ↦ by
            split_ifs
            · exact ha
            · exact hb)
      have hcomp_sub : ∀ (a b : S) (ha : a ∈ E) (hb : b ∈ E),
          (⟨drComp a b, hcomp_mem a b ha hb⟩ : E) = drComp ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b ha hb
        apply Subtype.ext
        change drComp a b = Language.Structure.funMap (L := drLang) DRFunc.comp
          (fun i : Fin 2 ↦ (if i.1 = 0 then (⟨a, ha⟩ : E) else ⟨b, hb⟩).1)
        rw [drComp_eq_funMap]
        congr 1
        funext i
        by_cases hi : i.1 = 0 <;> simp [hi]
      have hX₀_mod : X₀ ⊨ (T₀ : (repLang S).Theory) := by
        refine ⟨fun φ hφ ↦ ?_⟩
        have hmem_T : φ ∈ repTheory S := hT₀ hφ
        have hparams_sub : ∀ a ∈ params φ, a ∈ E := fun a ha ↦
          hFE (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨φ, hφ, ha⟩))))
        rcases hmem_T with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, b, rfl⟩) | ⟨a, b, hab, rfl⟩
        · have h1 : ∃ a' : S, repDomAx a = repDomAx a' := ⟨a, rfl⟩
          set a' := Classical.choose h1
          have ha'_eq : repDomAx a = repDomAx a' := Classical.choose_spec h1
          have ha'E : a' ∈ E := by
            apply hparams_sub
            simp only [params, h1, ↓reduceDIte, Finset.mem_singleton]; rfl
          rw [ha'_eq, realize_repDomAx, hrel_eq _ (hdom_mem a' ha'E), hrel_eq _ ha'E]
          exact θ₀.coe_dom ⟨a', ha'E⟩
        · by_cases h1 : ∃ a' : S, repRanAx a = repDomAx a'
          · set a' := Classical.choose h1
            have ha'_eq : repRanAx a = repDomAx a' := Classical.choose_spec h1
            have ha'E : a' ∈ E := by
              apply hparams_sub
              simp only [params, h1, ↓reduceDIte, Finset.mem_singleton]; rfl
            rw [ha'_eq, realize_repDomAx, hrel_eq _ (hdom_mem a' ha'E), hrel_eq _ ha'E]
            exact θ₀.coe_dom ⟨a', ha'E⟩
          · have h2 : ∃ a' : S, repRanAx a = repRanAx a' := ⟨a, rfl⟩
            set a' := Classical.choose h2
            have ha'_eq : repRanAx a = repRanAx a' := Classical.choose_spec h2
            have ha'E : a' ∈ E := by
              apply hparams_sub
              simp only [params, h1, h2, ↓reduceDIte, Finset.mem_singleton]; rfl
            rw [ha'_eq, realize_repRanAx, hrel_eq _ (hran_mem a' ha'E), hrel_eq _ ha'E]
            exact θ₀.coe_ran ⟨a', ha'E⟩
        · by_cases h1 : ∃ a' : S, repCompAx a b = repDomAx a'
          · set a' := Classical.choose h1
            have ha'_eq := Classical.choose_spec h1
            have ha'E : a' ∈ E := by
              apply hparams_sub; simp only [params, h1, ↓reduceDIte, Finset.mem_singleton]; rfl
            rw [ha'_eq, realize_repDomAx, hrel_eq _ (hdom_mem a' ha'E), hrel_eq _ ha'E]
            exact θ₀.coe_dom ⟨a', ha'E⟩
          · by_cases h2 : ∃ a' : S, repCompAx a b = repRanAx a'
            · set a' := Classical.choose h2
              have ha'_eq := Classical.choose_spec h2
              have ha'E : a' ∈ E := by
                apply hparams_sub
                simp only [params, h1, h2, ↓reduceDIte, Finset.mem_singleton]; rfl
              rw [ha'_eq, realize_repRanAx, hrel_eq _ (hran_mem a' ha'E), hrel_eq _ ha'E]
              exact θ₀.coe_ran ⟨a', ha'E⟩
            · have h3 : ∃ a' b' : S, repCompAx a b = repCompAx a' b' := ⟨a, b, rfl⟩
              set a' := Classical.choose h3
              set b' := Classical.choose (Classical.choose_spec h3)
              have hab'_eq : repCompAx a b = repCompAx a' b' :=
                Classical.choose_spec (Classical.choose_spec h3)
              have ha'E : a' ∈ E := by
                apply hparams_sub
                simp only [params, h1, h2, h3, ↓reduceDIte, Finset.mem_insert]
                exact .inl rfl
              have hb'E : b' ∈ E := by
                apply hparams_sub
                simp only [params, h1, h2, h3, ↓reduceDIte, Finset.mem_insert,
                  Finset.mem_singleton]
                exact .inr rfl
              rw [hab'_eq, realize_repCompAx, hrel_eq _ (hcomp_mem a' b' ha'E hb'E),
                hrel_eq _ ha'E, hrel_eq _ hb'E, hcomp_sub a' b' ha'E hb'E]
              exact θ₀.coe_comp ⟨a', ha'E⟩ ⟨b', hb'E⟩
        · by_cases h1 : ∃ a' : S, repSepAx a b = repDomAx a'
          · set a' := Classical.choose h1
            have ha'_eq := Classical.choose_spec h1
            have ha'E : a' ∈ E := by
              apply hparams_sub; simp only [params, h1, ↓reduceDIte, Finset.mem_singleton]; rfl
            rw [ha'_eq, realize_repDomAx, hrel_eq _ (hdom_mem a' ha'E), hrel_eq _ ha'E]
            exact θ₀.coe_dom ⟨a', ha'E⟩
          · by_cases h2 : ∃ a' : S, repSepAx a b = repRanAx a'
            · set a' := Classical.choose h2
              have ha'_eq := Classical.choose_spec h2
              have ha'E : a' ∈ E := by
                apply hparams_sub
                simp only [params, h1, h2, ↓reduceDIte, Finset.mem_singleton]; rfl
              rw [ha'_eq, realize_repRanAx, hrel_eq _ (hran_mem a' ha'E), hrel_eq _ ha'E]
              exact θ₀.coe_ran ⟨a', ha'E⟩
            · by_cases h3 : ∃ a' b' : S, repSepAx a b = repCompAx a' b'
              · set a' := Classical.choose h3
                set b' := Classical.choose (Classical.choose_spec h3)
                have hab'_eq := Classical.choose_spec (Classical.choose_spec h3)
                have ha'E : a' ∈ E := by
                  apply hparams_sub
                  simp only [params, h1, h2, h3, ↓reduceDIte, Finset.mem_insert]
                  exact .inl rfl
                have hb'E : b' ∈ E := by
                  apply hparams_sub
                  simp only [params, h1, h2, h3, ↓reduceDIte, Finset.mem_insert,
                    Finset.mem_singleton]
                  exact .inr rfl
                rw [hab'_eq, realize_repCompAx, hrel_eq _ (hcomp_mem a' b' ha'E hb'E),
                  hrel_eq _ ha'E, hrel_eq _ hb'E, hcomp_sub a' b' ha'E hb'E]
                exact θ₀.coe_comp ⟨a', ha'E⟩ ⟨b', hb'E⟩
              · have h4 : ∃ a' b' : S, a' ≠ b' ∧ repSepAx a b = repSepAx a' b' := ⟨a, b, hab, rfl⟩
                set a' := Classical.choose h4
                set b' := Classical.choose (Classical.choose_spec h4)
                have hspec := Classical.choose_spec (Classical.choose_spec h4)
                have ha'E : a' ∈ E := by
                  apply hparams_sub
                  simp only [params, h1, h2, h3, h4, ↓reduceDIte, Finset.mem_insert]
                  exact .inl rfl
                have hb'E : b' ∈ E := by
                  apply hparams_sub
                  simp only [params, h1, h2, h3, h4, ↓reduceDIte, Finset.mem_insert,
                    Finset.mem_singleton]
                  exact .inr rfl
                rw [hspec.2, realize_repSepAx, hrel_eq _ ha'E, hrel_eq _ hb'E]
                intro heq
                exact hspec.1 (congrArg Subtype.val (θ₀.coe_injective heq))
      exact Theory.Model.isSatisfiable X₀
    obtain ⟨M⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfinSat
    let X : Type u := M.Carrier
    refine drRepresentable_iff.mpr ⟨X, ⟨{
      toFun := fun a ↦
        {(x, y) : X × X | Language.Structure.RelMap (L := repLang S) (n := 2) a ![x, y]}
      injective := by
        intro a b hab
        by_contra hne
        have hsep : M ⊨ repSepAx a b :=
          Theory.realize_sentence_of_mem (repTheory S) (.inr ⟨a, b, hne, rfl⟩)
        exact (realize_repSepAx a b).mp hsep hab
      map_dom := fun a ↦
        (realize_repDomAx a).mp
          (Theory.realize_sentence_of_mem (repTheory S) (.inl (.inl (.inl ⟨a, rfl⟩))))
      map_ran := fun a ↦
        (realize_repRanAx a).mp
          (Theory.realize_sentence_of_mem (repTheory S) (.inl (.inl (.inr ⟨a, rfl⟩))))
      map_comp := fun a b ↦
        (realize_repCompAx a b).mp
          (Theory.realize_sentence_of_mem (repTheory S) (.inl (.inr ⟨a, b, rfl⟩)))
    }⟩⟩

/-- Second half of Lemma 2 (`lem:sigma`, `main.tex:229,258`): the first-order theory
`Σ = {σ_n | n < ω}` axiomatises the representation class `R(D, R, *)` for arbitrary (countable or
uncountable) `{D, R, *}`-structures. -/
theorem representable_iff_models_sigmaTheory {S : Type u} [drLang.Structure S] :
    DRRepresentable S ↔ S ⊨ sigmaTheory := by
  constructor
  · intro hrep
    rcases drRepresentable_iff.mp hrep with ⟨X, ⟨θ⟩⟩
    refine ⟨fun φ hφ ↦ ?_⟩
    rcases hφ with ⟨n, rfl⟩
    rw [sigmaSentence_realize_iff]
    exact θ.hasWinningStrategyOmega.to_fin n
  · exact drRepresentable_of_models_sigmaTheory

/-- Lemma 2 (`lem:sigma`, `main.tex:227-230`): there exists a family `σ : ℕ → drLang.Sentence`
such that for every `n < ω` and every `{D, R, *}`-structure `S`, `S ⊨ σ n` iff Eloise has a
winning strategy in `Γ_n(S)`, and `Σ = {σ n | n < ω}` axiomatises `R(D, R, *)`. -/
theorem exists_game_sentences :
    ∃ σ : ℕ → drLang.Sentence,
      (∀ (n : ℕ) (S : Type u) [drLang.Structure S],
        HasWinningStrategyFin S n ↔ S ⊨ σ n) ∧
      (∀ (S : Type u) [drLang.Structure S],
        DRRepresentable S ↔ S ⊨ Set.range σ) :=
  ⟨sigmaSentence,
    fun n _ _ ↦ (sigmaSentence_realize_iff n).symm,
    fun _ _ ↦ representable_iff_models_sigmaTheory⟩

/-- Universe-invariance of representability: a representation over any base `X : Type v` implies
`DRRepresentable S` (in `Type u`). -/
theorem drRepresentable_of_representation {S : Type u} [drLang.Structure S] {X : Type v}
    (θ : DRRepresentation S X) : DRRepresentable S := by
  rw [representable_iff_models_sigmaTheory]
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with ⟨n, rfl⟩
  rw [sigmaSentence_realize_iff]
  exact θ.hasWinningStrategyOmega.to_fin n

end Papers.arxiv_2106_02709
