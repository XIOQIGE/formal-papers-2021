module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Machine-Assisted
   Proof of G\"odel's Incompleteness Theorems for the Theory of Hereditarily Finite Sets",
   arXiv:2104.14260, https://arxiv.org/abs/2104.14260, DOI:
   https://doi.org/10.1017/S1755020314000112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Denumerable
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Order.Nat

/-!
# Syntax and Tarski Semantics of the Hereditarily Finite Set Calculus

Complete formalization of the nominal and locally-nameless de Bruijn syntax, capture-avoiding
substitution, derived connectives, and general Tarski semantics for the first-order theory of
hereditarily finite sets (`HF`) from Lawrence C. Paulson, *A Machine-Assisted Proof of Gödel's
Incompleteness Theorems for the Theory of Hereditarily Finite Sets* (`arxiv-2104.14260`,
`logic-paper.tex`).

## Main declarations

- `Papers.arxiv_2104_14260.HFName`, `Papers.arxiv_2104_14260.HFName.fresh`,
  `Papers.arxiv_2104_14260.HFName.freshN`:
  denumerable variable atoms with fresh-name generation outside any `Finset HFName`.
- `Papers.arxiv_2104_14260.HFTerm`, `Papers.arxiv_2104_14260.HFTerm.supp`,
  `Papers.arxiv_2104_14260.HFTerm.subst`:
  HF terms (`Zero`, `Var`, `Eats`), support, substitution, and finite-set term abbreviations
  (`succ`, `singleton`, `upair`, `pair`, `tuple3`, `ofNat`).
- `Papers.arxiv_2104_14260.DBTerm`, `Papers.arxiv_2104_14260.DBFormula`,
  `Papers.arxiv_2104_14260.DBFormula.abst`, `Papers.arxiv_2104_14260.DBFormula.openBVar`,
  `Papers.arxiv_2104_14260.DBFormula.substFVar`:
  locally-nameless de Bruijn terms and formulas with local closure `lcAt`, abstraction, opening,
  and free-variable substitution.
- `Papers.arxiv_2104_14260.RawHFFormula`, `Papers.arxiv_2104_14260.RawHFFormula.AlphaEquiv`,
  `Papers.arxiv_2104_14260.HFFormula`, `Papers.arxiv_2104_14260.HFFormula.equivLocallyClosedDB`:
  explicit inductive α-equivalence, the nominal α-quotient `HFFormula`, its exact equivalence with
  locally-closed `DBFormula`s, capture-avoiding `HFFormula.subst`, and fresh structural induction
  `HFFormula.induction_on_fresh`.
- `Papers.arxiv_2104_14260.HFFormula.subset`, `Papers.arxiv_2104_14260.HFStructure`,
  `Papers.arxiv_2104_14260.HFTerm.evalIn`, `Papers.arxiv_2104_14260.HFFormula.evalIn`:
  derived connectives (`tru`, `fls`, `imp`, `conj`, `iff`, `all`, `ex2`, `all2`, `subset`),
  semantic structures interpreting `(0, ◁, ∈)`, Tarski evaluation clauses, support coincidence,
  and the term and formula substitution lemmas.

## Source correspondence

* `logic-paper.tex`:
  - Section 2 (``, lines 184–229): `RawHFFormula.AlphaEquiv`, `HFFormula`,
    `HFFormula.ex_ex_mem_eq_of_ne`, `HFFormula.equivLocallyClosedDB`,
    `HFFormula.induction_on_fresh`.
  - Section 3 (``, lines 253–310 & 342–364): `HFTerm`, `HFFormula`,
    `HFTerm.subst`, `HFFormula.subst`, `HFFormula.subst_ex_of_fresh`, `HFFormula.subst_comm`,
    `HFFormula.subset`, `HFFormula.subset_eq_all2`, `HFStructure`, `HFFormula.evalIn`.
  - Section 4 (``, lines 430–443): `DBTerm`, `DBFormula`, `DBFormula.abst`,
    `DBFormula.openBVar`, `DBFormula.substFVar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Variable names and fresh atom generation -/

/-- Variable atom name in the HF calculus (`name` in Paulson). -/
@[ext] structure HFName : Type where
  /-- Underlying natural-number atom index. -/
  idx : ℕ
  deriving DecidableEq, Repr, Inhabited

private theorem finset_ite_union (s₁ s₂ u : Finset HFName) (i : HFName) :
    (if i ∈ s₁ then (s₁ \ {i}) ∪ u else s₁) ∪ (if i ∈ s₂ then (s₂ \ {i}) ∪ u else s₂) =
      if i ∈ s₁ ∨ i ∈ s₂ then ((s₁ ∪ s₂) \ {i}) ∪ u else s₁ ∪ s₂ := by
  ext a; by_cases h₁ : i ∈ s₁ <;> by_cases h₂ : i ∈ s₂ <;> simp [h₁, h₂] <;> grind

namespace HFName

/-- Construct an `HFName` from a natural number index. -/
def ofNat (n : ℕ) : HFName := ⟨n⟩
theorem ofNat_def (n : ℕ) : ofNat n = ⟨n⟩ := by rfl
@[simp, grind =] theorem idx_ofNat (n : ℕ) : (ofNat n).idx = n := by rfl
@[simp, grind =] theorem ofNat_idx (x : HFName) : ofNat x.idx = x := by rfl
/-- `HFName.ofNat` is injective. -/
theorem ofNat_injective : Function.Injective ofNat := fun _ _ h ↦ congrArg idx h
@[simp, grind =] theorem ofNat_inj {m n : ℕ} : ofNat m = ofNat n ↔ m = n := ofNat_injective.eq_iff
/-- Canonical equivalence between `HFName` and `ℕ`. -/
def equivNat : HFName ≃ ℕ := ⟨idx, ofNat, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equivNat_apply (x : HFName) : equivNat x = x.idx := by rfl
@[simp, grind =] theorem equivNat_symm_apply (n : ℕ) : equivNat.symm n = ofNat n := by rfl
/-- `HFName` is denumerable (hence `Encodable`, `Countable`, and `Infinite`). -/
instance instDenumerable : Denumerable HFName := Denumerable.ofEquiv ℕ equivNat

/-- Canonical fresh variable name strictly above all indices in `s`. -/
def fresh (s : Finset HFName) : HFName := ⟨s.sup fun x ↦ x.idx + 1⟩
theorem fresh_def (s : Finset HFName) : fresh s = ⟨s.sup fun x ↦ x.idx + 1⟩ := by rfl
@[simp, grind =] theorem idx_fresh (s : Finset HFName) :
    (fresh s).idx = s.sup fun x ↦ x.idx + 1 := by rfl
/-- Every atom in `s` has index strictly smaller than `(fresh s).idx`. -/
theorem lt_idx_fresh_of_mem {s : Finset HFName} {x : HFName} (hx : x ∈ s) :
    x.idx < (fresh s).idx := Finset.le_sup (f := fun y : HFName ↦ y.idx + 1) hx
@[simp] theorem fresh_notMem (s : Finset HFName) : fresh s ∉ s :=
  fun h ↦ Nat.lt_irrefl _ (lt_idx_fresh_of_mem h)

/-- Indexed family of pairwise-distinct fresh variable names outside `s`. -/
def freshN (s : Finset HFName) (k : ℕ) : HFName := ⟨s.sup (fun x ↦ x.idx + 1) + k⟩
theorem freshN_def (s : Finset HFName) (k : ℕ) :
    freshN s k = ⟨s.sup (fun x ↦ x.idx + 1) + k⟩ := by rfl
@[simp, grind =] theorem idx_freshN (s : Finset HFName) (k : ℕ) :
    (freshN s k).idx = s.sup (fun x ↦ x.idx + 1) + k := by rfl
@[simp, grind =] theorem freshN_zero (s : Finset HFName) : freshN s 0 = fresh s := by ext; simp
@[simp] theorem freshN_notMem (s : Finset HFName) (k : ℕ) : freshN s k ∉ s := by
  intro h; have hlt := lt_idx_fresh_of_mem h; simp only [idx_freshN, idx_fresh] at hlt; omega
/-- `HFName.freshN s` is injective in the offset `k`. -/
theorem freshN_injective (s : Finset HFName) : Function.Injective (freshN s) := by
  intro k l h; have hidx := congrArg idx h; simp only [idx_freshN] at hidx; omega
@[simp, grind =] theorem freshN_inj (s : Finset HFName) {k l : ℕ} :
    freshN s k = freshN s l ↔ k = l := (freshN_injective s).eq_iff

end HFName

/-! ### Nominal HF terms (`HFTerm`) -/

/-- Terms of the hereditarily finite set calculus (`tm` in Paulson). -/
inductive HFTerm : Type where
  /-- Constant `0` denoting the empty set (`Zero`). -/
  | zero : HFTerm
  /-- Variable term (`Var i`). -/
  | var (i : HFName) : HFTerm
  /-- Augmentation term `t₁ ◁ t₂` denoting `t₁ ∪ {t₂}` (`Eats t₁ t₂`). -/
  | eats (t₁ t₂ : HFTerm) : HFTerm
  deriving DecidableEq, Repr, Inhabited

namespace HFTerm

/-- Finite set of free variable names occurring in an `HFTerm` (`supp`). -/
def supp : HFTerm → Finset HFName
  | .zero => ∅
  | .var i => {i}
  | .eats t₁ t₂ => t₁.supp ∪ t₂.supp

@[simp, grind =] theorem supp_zero : zero.supp = ∅ := by rfl
@[simp, grind =] theorem supp_var (i : HFName) : (var i).supp = {i} := by rfl
@[simp, grind =] theorem supp_eats (t u : HFTerm) : (eats t u).supp = t.supp ∪ u.supp := by rfl

/-- A term is closed (`ground`) when its support is empty. -/
def IsClosed (t : HFTerm) : Prop := t.supp = ∅
theorem isClosed_def (t : HFTerm) : t.IsClosed ↔ t.supp = ∅ := by rfl
@[simp, grind =] theorem isClosed_iff (t : HFTerm) : t.IsClosed ↔ t.supp = ∅ := by rfl
/-- Decidability of `HFTerm.IsClosed`. -/
instance instDecidableIsClosed (t : HFTerm) : Decidable t.IsClosed :=
  inferInstanceAs (Decidable (t.supp = ∅))

/-- Term substitution `t(i ::= x)` replacing variable `i` by `x` in `t`. -/
def subst (t : HFTerm) (i : HFName) (x : HFTerm) : HFTerm :=
  match t with
  | .zero => .zero
  | .var k => if i = k then x else .var k
  | .eats t₁ t₂ => .eats (t₁.subst i x) (t₂.subst i x)

@[simp, grind =] theorem subst_zero (i : HFName) (x : HFTerm) : zero.subst i x = zero := by rfl
/-- Evaluation of `HFTerm.subst` on a variable term `var k`. -/
theorem subst_var (k i : HFName) (x : HFTerm) :
    (var k).subst i x = if i = k then x else var k := by rfl
@[simp, grind =] theorem subst_var_self (i : HFName) (x : HFTerm) : (var i).subst i x = x := by
  simp [subst_var]
@[simp, grind =] theorem subst_var_of_ne {k i : HFName} (h : k ≠ i) (x : HFTerm) :
    (var k).subst i x = var k := by simp [subst_var, h.symm]
@[simp, grind =] theorem subst_eats (t u : HFTerm) (i : HFName) (x : HFTerm) :
    (eats t u).subst i x = eats (t.subst i x) (u.subst i x) := by rfl
@[simp, grind =] theorem subst_var_id (t : HFTerm) (i : HFName) : t.subst i (var i) = t := by
  induction t with
  | var _ => rw [subst_var]; split_ifs with h <;> [exact congrArg var h; rfl]
  | _ => simp_all

/-- Substituting for a variable absent from `t.supp` leaves `t` unchanged. -/
theorem subst_eq_self_of_notMem_supp {t : HFTerm} {i : HFName} (h : i ∉ t.supp) (x : HFTerm) :
    t.subst i x = t := by
  induction t with
  | var _ => exact subst_var_of_ne (fun hki ↦ h (by simp [hki])) x
  | _ => simp_all

/-- Exact formula for the support of `t.subst i x`. -/
theorem supp_subst (t : HFTerm) (i : HFName) (x : HFTerm) :
    (t.subst i x).supp = if i ∈ t.supp then (t.supp \ {i}) ∪ x.supp else t.supp := by
  induction t with
  | var k => rw [subst_var]; by_cases hik : i = k <;> [subst k; skip] <;> simp [*]
  | _ => simp_all [finset_ite_union]

/-- Upper bound `(t.subst i x).supp ⊆ (t.supp \ {i}) ∪ x.supp`. -/
theorem supp_subst_subset (t : HFTerm) (i : HFName) (x : HFTerm) :
    (t.subst i x).supp ⊆ (t.supp \ {i}) ∪ x.supp := by
  rw [supp_subst]; split_ifs with h
  · exact Finset.Subset.refl _
  · intro a ha; simp [ha, show a ≠ i from fun heq ↦ h (heq ▸ ha)]

/-- Commutativity of independent term substitutions. -/
theorem subst_comm (t : HFTerm) {i j : HFName} {x y : HFTerm}
    (hij : i ≠ j) (hi : i ∉ y.supp) (hj : j ∉ x.supp) :
    (t.subst i x).subst j y = (t.subst j y).subst i x := by
  induction t with
  | var k =>
    by_cases hki : k = i
    · subst k; simp [hij, subst_eq_self_of_notMem_supp hj]
    · by_cases hkj : k = j <;> [subst k; skip] <;>
        simp [hij.symm, subst_eq_self_of_notMem_supp hi, *]
  | _ => simp_all

/-- Ordinal successor term `t ◁ t` (`SUCC t`). -/
def succ (t : HFTerm) : HFTerm := t.eats t
theorem succ_def (t : HFTerm) : t.succ = t.eats t := by rfl
@[simp, grind =] theorem supp_succ (t : HFTerm) : t.succ.supp = t.supp := by simp [succ]
@[simp, grind =] theorem subst_succ (t : HFTerm) (i : HFName) (x : HFTerm) :
    t.succ.subst i x = (t.subst i x).succ := by rfl
/-- Singleton set term `{t} = 0 ◁ t`. -/
def singleton (t : HFTerm) : HFTerm := zero.eats t
theorem singleton_def (t : HFTerm) : t.singleton = zero.eats t := by rfl
@[simp, grind =] theorem supp_singleton (t : HFTerm) : t.singleton.supp = t.supp := by
  simp [singleton]
@[simp, grind =] theorem subst_singleton (t : HFTerm) (i : HFName) (x : HFTerm) :
    t.singleton.subst i x = (t.subst i x).singleton := by rfl
/-- Unordered pair term `{t, u} = (0 ◁ t) ◁ u`. -/
def upair (t u : HFTerm) : HFTerm := (zero.eats t).eats u
theorem upair_def (t u : HFTerm) : t.upair u = (zero.eats t).eats u := by rfl
@[simp, grind =] theorem supp_upair (t u : HFTerm) : (t.upair u).supp = t.supp ∪ u.supp := by
  simp [upair]
@[simp, grind =] theorem subst_upair (t u : HFTerm) (i : HFName) (x : HFTerm) :
    (t.upair u).subst i x = (t.subst i x).upair (u.subst i x) := by rfl
/-- Kuratowski ordered pair term `⟨t, u⟩ = {{t}, {t, u}}`. -/
def pair (t u : HFTerm) : HFTerm := upair (singleton t) (upair t u)
theorem pair_def (t u : HFTerm) : t.pair u = upair (singleton t) (upair t u) := by rfl
@[simp, grind =] theorem supp_pair (t u : HFTerm) : (t.pair u).supp = t.supp ∪ u.supp := by
  simp [pair]
@[simp, grind =] theorem subst_pair (t u : HFTerm) (i : HFName) (x : HFTerm) :
    (t.pair u).subst i x = (t.subst i x).pair (u.subst i x) := by rfl
/-- Kuratowski ordered triple term `⟨t, u, v⟩ = ⟨t, ⟨u, v⟩⟩`. -/
def tuple3 (t u v : HFTerm) : HFTerm := pair t (pair u v)
theorem tuple3_def (t u v : HFTerm) : t.tuple3 u v = pair t (pair u v) := by rfl
@[simp, grind =] theorem supp_tuple3 (t u v : HFTerm) :
    (t.tuple3 u v).supp = t.supp ∪ u.supp ∪ v.supp := by simp [tuple3, Finset.union_assoc]
@[simp, grind =] theorem subst_tuple3 (t u v : HFTerm) (i : HFName) (x : HFTerm) :
    (t.tuple3 u v).subst i x = (t.subst i x).tuple3 (u.subst i x) (v.subst i x) := by rfl

/-- Canonical numeral term `SUCC^n 0` representing `n : ℕ`. -/
def ofNat : ℕ → HFTerm
  | 0 => .zero
  | n + 1 => (ofNat n).succ

@[simp, grind =] theorem ofNat_zero : ofNat 0 = zero := by rfl
@[simp, grind =] theorem ofNat_succ (n : ℕ) : ofNat (n + 1) = (ofNat n).succ := by rfl
@[simp, grind =] theorem supp_ofNat (n : ℕ) : (ofNat n).supp = ∅ := by induction n <;> simp [*]
/-- Numeral terms are closed. -/
theorem isClosed_ofNat (n : ℕ) : (ofNat n).IsClosed := supp_ofNat n
@[simp, grind =] theorem subst_ofNat (n : ℕ) (i : HFName) (x : HFTerm) :
    (ofNat n).subst i x = ofNat n := subst_eq_self_of_notMem_supp (by simp) x
/-- `HFTerm.ofNat` is injective. -/
theorem ofNat_injective : Function.Injective ofNat
  | 0, 0, _ => rfl
  | 0, _ + 1, h | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => by injection h with h₁ _; exact congrArg Nat.succ (ofNat_injective h₁)
@[simp, grind =] theorem ofNat_inj {m n : ℕ} : ofNat m = ofNat n ↔ m = n := ofNat_injective.eq_iff

end HFTerm

/-! ### Locally-nameless de Bruijn syntax (`DBTerm`, `DBFormula`) -/

/-- Locally-nameless de Bruijn HF terms with free `HFName`s and bound `ℕ` indices. -/
inductive DBTerm : Type where
  /-- Constant `0`. -/
  | zero : DBTerm
  /-- Named free variable. -/
  | fvar (i : HFName) : DBTerm
  /-- Nameless bound variable index (`0` is the innermost enclosing quantifier). -/
  | bvar (k : ℕ) : DBTerm
  /-- Augmentation `t₁ ◁ t₂`. -/
  | eats (t₁ t₂ : DBTerm) : DBTerm
  deriving DecidableEq, Repr, Inhabited

/-- Locally-nameless de Bruijn HF formulas with nameless existential binders. -/
inductive DBFormula : Type where
  /-- Atomic membership `t₁ ∈ t₂`. -/
  | mem (t₁ t₂ : DBTerm) : DBFormula
  /-- Atomic equality `t₁ = t₂`. -/
  | eq (t₁ t₂ : DBTerm) : DBFormula
  /-- Disjunction `φ ∨ ψ`. -/
  | disj (φ ψ : DBFormula) : DBFormula
  /-- Negation `¬ φ`. -/
  | neg (φ : DBFormula) : DBFormula
  /-- Nameless existential quantifier `∃ φ` binding index `0`. -/
  | ex (φ : DBFormula) : DBFormula
  deriving DecidableEq, Repr, Inhabited

namespace DBTerm

private def encodeNat : DBTerm → ℕ
  | .zero => Nat.pair 0 0 + 1
  | .fvar i => Nat.pair 1 i.idx + 1
  | .bvar k => Nat.pair 2 k + 1
  | .eats t₁ t₂ => Nat.pair 3 (Nat.pair (encodeNat t₁) (encodeNat t₂)) + 1

private def decodeNat : ℕ → Option DBTerm
  | 0 => none
  | m + 1 =>
    let p := Nat.unpair m
    if p.1 = 0 then some .zero else if p.1 = 1 then some (.fvar ⟨p.2⟩)
    else if p.1 = 2 then some (.bvar p.2)
    else if p.1 = 3 then do
      pure (.eats (← decodeNat (Nat.unpair p.2).1) (← decodeNat (Nat.unpair p.2).2))
    else none
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _))
  · exact Nat.lt_succ_of_le (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))

/-- `DBTerm` is computably encodable. -/
@[no_expose] instance instEncodable : Encodable DBTerm :=
  ⟨encodeNat, decodeNat, fun t ↦ by induction t <;> simp [encodeNat, decodeNat, *]⟩

/-- Local closure of a `DBTerm` at binder depth `d` (all bound indices `< d`). -/
@[expose, simp] def lcAt (d : ℕ) : DBTerm → Prop
  | .zero | .fvar _ => True
  | .bvar k => k < d
  | .eats t₁ t₂ => t₁.lcAt d ∧ t₂.lcAt d

/-- Decidability of `DBTerm.lcAt`. -/
instance instDecidableLcAt (d : ℕ) : (t : DBTerm) → Decidable (t.lcAt d)
  | .zero | .fvar _ => isTrue trivial
  | .bvar k => inferInstanceAs (Decidable (k < d))
  | .eats t₁ t₂ =>
    let _ := instDecidableLcAt d t₁; let _ := instDecidableLcAt d t₂
    inferInstanceAs (Decidable (t₁.lcAt d ∧ t₂.lcAt d))

/-- Monotonicity of `DBTerm.lcAt` in the binder depth. -/
theorem lcAt_mono {d d' : ℕ} (h : d ≤ d') {t : DBTerm} (ht : t.lcAt d) : t.lcAt d' := by
  induction t <;> simp_all; omega

/-- Embed a nominal `HFTerm` into `DBTerm` with no bound indices. -/
@[expose, simp] def ofHFTerm : HFTerm → DBTerm
  | .zero => .zero
  | .var i => .fvar i
  | .eats t₁ t₂ => .eats (ofHFTerm t₁) (ofHFTerm t₂)

@[simp] theorem ofHFTerm_lcAt (d : ℕ) (t : HFTerm) : (ofHFTerm t).lcAt d := by
  induction t <;> simp [*]
/-- `DBTerm.ofHFTerm` is injective. -/
theorem ofHFTerm_injective : Function.Injective ofHFTerm
  | .zero, .zero, _ => rfl
  | .var _, .var _, h => by injection h with h'; rw [h']
  | .eats _ _, .eats _ _, h => by
    injection h with h₁ h₂; rw [ofHFTerm_injective h₁, ofHFTerm_injective h₂]
@[simp, grind =] theorem ofHFTerm_inj {t u : HFTerm} : ofHFTerm t = ofHFTerm u ↔ t = u :=
  ofHFTerm_injective.eq_iff

private def toHFTermAux : (t : DBTerm) → t.lcAt 0 → HFTerm
  | .zero, _ => .zero
  | .fvar i, _ => .var i
  | .bvar k, hk => absurd hk (Nat.not_lt_zero k)
  | .eats t₁ t₂, ⟨h₁, h₂⟩ => .eats (toHFTermAux t₁ h₁) (toHFTermAux t₂ h₂)

private theorem ofHFTerm_toHFTermAux (t : DBTerm) (ht : t.lcAt 0) :
    ofHFTerm (toHFTermAux t ht) = t := by
  induction t with
  | bvar k => exact absurd ht (Nat.not_lt_zero k)
  | _ => simp_all [toHFTermAux]

private theorem toHFTermAux_ofHFTerm (t : HFTerm) :
    toHFTermAux (ofHFTerm t) (ofHFTerm_lcAt 0 t) = t := by
  induction t <;> simp_all [toHFTermAux]

/-- Equivalence between locally-closed `DBTerm`s (`lcAt 0`) and `HFTerm`. -/
def toHFTerm : { t : DBTerm // t.lcAt 0 } ≃ HFTerm :=
  ⟨fun t ↦ toHFTermAux t.1 t.2, fun t ↦ ⟨ofHFTerm t, ofHFTerm_lcAt 0 t⟩,
    fun t ↦ Subtype.ext (ofHFTerm_toHFTermAux t.1 t.2), toHFTermAux_ofHFTerm⟩
@[simp, grind =] theorem toHFTerm_symm_apply (t : HFTerm) :
    toHFTerm.symm t = ⟨ofHFTerm t, ofHFTerm_lcAt 0 t⟩ := by rfl
@[simp, grind =] theorem ofHFTerm_toHFTerm (t : { t : DBTerm // t.lcAt 0 }) :
    ofHFTerm (toHFTerm t) = t.1 := congrArg Subtype.val (toHFTerm.symm_apply_apply t)
@[simp, grind =] theorem toHFTerm_ofHFTerm (t : HFTerm) (h : (ofHFTerm t).lcAt 0) :
    toHFTerm ⟨ofHFTerm t, h⟩ = t := toHFTerm.apply_symm_apply t

/-- Finite set of free variable names occurring in a `DBTerm`. -/
@[expose, simp] def fvars : DBTerm → Finset HFName
  | .zero | .bvar _ => ∅
  | .fvar i => {i}
  | .eats t₁ t₂ => t₁.fvars ∪ t₂.fvars
@[simp, grind =] theorem fvars_ofHFTerm (t : HFTerm) : (ofHFTerm t).fvars = t.supp := by
  induction t <;> simp [*]

/-- De Bruijn abstraction on `DBTerm`: replaces `.fvar i` with `.bvar d`. -/
@[expose, simp] def abst (i : HFName) (d : ℕ) : DBTerm → DBTerm
  | .zero => .zero
  | .fvar j => if i = j then .bvar d else .fvar j
  | .bvar k => .bvar k
  | .eats t₁ t₂ => .eats (t₁.abst i d) (t₂.abst i d)

/-- De Bruijn opening on `DBTerm`: replaces `.bvar d` with `ofHFTerm u`. -/
@[expose, simp] def openBVar (u : HFTerm) (d : ℕ) : DBTerm → DBTerm
  | .zero => .zero
  | .fvar j => .fvar j
  | .bvar k => if k = d then ofHFTerm u else .bvar k
  | .eats t₁ t₂ => .eats (t₁.openBVar u d) (t₂.openBVar u d)

/-- Free-variable substitution on `DBTerm`: replaces `.fvar i` with `ofHFTerm x`. -/
@[expose, simp] def substFVar (i : HFName) (x : HFTerm) : DBTerm → DBTerm
  | .zero => .zero
  | .fvar j => if i = j then ofHFTerm x else .fvar j
  | .bvar k => .bvar k
  | .eats t₁ t₂ => .eats (t₁.substFVar i x) (t₂.substFVar i x)

@[simp, grind =] theorem substFVar_ofHFTerm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (ofHFTerm t).substFVar i x = ofHFTerm (t.subst i x) := by
  induction t with
  | var _ => simp [HFTerm.subst_var]; split_ifs <;> rfl
  | _ => simp_all

/-- Abstracting a free variable at depth `d` yields a term locally closed at depth `d + 1`. -/
theorem lcAt_succ_abst {t : DBTerm} {d : ℕ} (ht : t.lcAt d) (i : HFName) :
    (t.abst i d).lcAt (d + 1) := by
  induction t with
  | fvar _ => simp; split_ifs <;> simp
  | bvar _ => exact Nat.lt_succ_of_lt ht
  | _ => simp_all

/-- Opening index `d` with an `HFTerm` lowers local closure from `d + 1` to `d`. -/
theorem lcAt_openBVar {t : DBTerm} {d : ℕ} (ht : t.lcAt (d + 1)) (u : HFTerm) :
    (t.openBVar u d).lcAt d := by
  induction t with
  | bvar _ =>
    simp only [openBVar]; split_ifs with hkd
    · exact ofHFTerm_lcAt d u
    · exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) hkd
  | _ => simp_all

/-- Free-variable substitution preserves `DBTerm.lcAt`. -/
theorem lcAt_substFVar {t : DBTerm} {d : ℕ} (ht : t.lcAt d) (i : HFName) (x : HFTerm) :
    (t.substFVar i x).lcAt d := by
  induction t with
  | fvar _ => simp only [substFVar]; split_ifs <;> [exact ofHFTerm_lcAt d x; trivial]
  | _ => simp_all

private theorem abst_eq_self_of_notMem {t : DBTerm} {i : HFName} (h : i ∉ t.fvars) (d : ℕ) :
    t.abst i d = t := by induction t <;> simp_all
private theorem openBVar_abst_eq_substFVar {t : DBTerm} {d : ℕ} (ht : t.lcAt d)
    (i : HFName) (u : HFTerm) : (t.abst i d).openBVar u d = t.substFVar i u := by
  induction t with
  | fvar _ => simp only [abst, substFVar]; split_ifs <;> simp
  | bvar _ => simp [Nat.ne_of_lt ht]
  | _ => simp_all
@[simp, grind =] theorem substFVar_var_self (t : DBTerm) (i : HFName) :
    t.substFVar i (.var i) = t := by
  induction t with
  | fvar _ => simp only [substFVar, ofHFTerm]; split_ifs with h <;> [exact congrArg fvar h; rfl]
  | _ => simp_all

/-- Opening `t.abst i d` with `.var i` recovers `t` when `t.lcAt d`. -/
theorem openBVar_abst {t : DBTerm} {d : ℕ} (ht : t.lcAt d) (i : HFName) :
    (t.abst i d).openBVar (.var i) d = t := by
  rw [openBVar_abst_eq_substFVar ht, substFVar_var_self]

/-- Abstracting `i` after opening index `d` with `.var i` recovers `t` when `i ∉ t.fvars`. -/
theorem abst_openBVar {t : DBTerm} {d : ℕ} (ht : t.lcAt (d + 1)) {i : HFName} (hi : i ∉ t.fvars) :
    (t.openBVar (.var i) d).abst i d = t := by
  induction t with
  | bvar _ => simp only [openBVar]; split_ifs with hkd <;> [subst hkd; skip] <;> simp
  | _ => simp_all

@[simp, grind =] theorem fvars_abst (t : DBTerm) (i : HFName) (d : ℕ) :
    (t.abst i d).fvars = t.fvars \ {i} := by
  induction t with
  | fvar j =>
    by_cases hij : i = j
    · subst j; simp
    · ext; simp [hij]; grind
  | _ => simp_all [Finset.union_sdiff_distrib]

private theorem fvars_substFVar (t : DBTerm) (i : HFName) (x : HFTerm) :
    (t.substFVar i x).fvars = if i ∈ t.fvars then (t.fvars \ {i}) ∪ x.supp else t.fvars := by
  induction t with
  | fvar j => by_cases hij : i = j <;> [subst j; skip] <;> simp [*]
  | _ => simp_all [finset_ite_union]
private theorem substFVar_eq_self_of_notMem {t : DBTerm} {i : HFName} (h : i ∉ t.fvars)
    (x : HFTerm) : t.substFVar i x = t := by induction t <;> simp_all

/-- Commutation of `DBTerm.abst` and `DBTerm.substFVar` for fresh `j`. -/
theorem abst_substFVar {t : DBTerm} {i j : HFName} {x : HFTerm}
    (hij : i ≠ j) (hj : j ∉ x.supp) (d : ℕ) :
    (t.substFVar i x).abst j d = (t.abst j d).substFVar i x := by
  induction t with
  | fvar k =>
    by_cases hik : i = k
    · subst k; simp [hij.symm, abst_eq_self_of_notMem (t := ofHFTerm x) (by simpa using hj)]
    · by_cases hjk : j = k
      · subst k; simp [hik]
      · simp [hik, hjk]
  | _ => simp_all

private theorem abst_substFVar_var_of_notMem {t : DBTerm} {z : HFName} (hz : z ∉ t.fvars)
    (i : HFName) (d : ℕ) : (t.substFVar i (.var z)).abst z d = t.abst i d := by
  induction t with
  | fvar k =>
    simp only [fvars, Finset.mem_singleton] at hz
    by_cases hik : i = k
    · subst k; simp
    · simp [hz, hik]
  | _ => simp_all

private theorem substFVar_comm (t : DBTerm) {i j : HFName} {x y : HFTerm}
    (hij : i ≠ j) (hi : i ∉ y.supp) (hj : j ∉ x.supp) :
    (t.substFVar i x).substFVar j y = (t.substFVar j y).substFVar i x := by
  induction t with
  | fvar k =>
    by_cases hik : i = k
    · subst k; simp [hij.symm, HFTerm.subst_eq_self_of_notMem_supp hj]
    · by_cases hjk : j = k
      · subst k; simp [hik, HFTerm.subst_eq_self_of_notMem_supp hi]
      · simp [hik, hjk]
  | _ => simp_all

end DBTerm

namespace DBFormula

private def encodeNat : DBFormula → ℕ
  | .mem t₁ t₂ => Nat.pair 0 (Nat.pair (Encodable.encode t₁) (Encodable.encode t₂)) + 1
  | .eq t₁ t₂ => Nat.pair 1 (Nat.pair (Encodable.encode t₁) (Encodable.encode t₂)) + 1
  | .disj φ ψ => Nat.pair 2 (Nat.pair (encodeNat φ) (encodeNat ψ)) + 1
  | .neg φ => Nat.pair 3 (encodeNat φ) + 1
  | .ex φ => Nat.pair 4 (encodeNat φ) + 1

private def decodeNat : ℕ → Option DBFormula
  | 0 => none
  | m + 1 =>
    let p := Nat.unpair m
    if p.1 = 0 then do
      pure (.mem (← Encodable.decode (Nat.unpair p.2).1) (← Encodable.decode (Nat.unpair p.2).2))
    else if p.1 = 1 then do
      pure (.eq (← Encodable.decode (Nat.unpair p.2).1) (← Encodable.decode (Nat.unpair p.2).2))
    else if p.1 = 2 then do
      pure (.disj (← decodeNat (Nat.unpair p.2).1) (← decodeNat (Nat.unpair p.2).2))
    else if p.1 = 3 then (decodeNat p.2).map .neg
    else if p.1 = 4 then (decodeNat p.2).map .ex
    else none
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _))
  · exact Nat.lt_succ_of_le (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))
  · exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
  · exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

/-- `DBFormula` is computably encodable. -/
@[no_expose] instance instEncodable : Encodable DBFormula :=
  ⟨encodeNat, decodeNat, fun φ ↦ by induction φ <;> simp [encodeNat, decodeNat, *]⟩

/-- Connective/quantifier depth of a `DBFormula`. -/
@[expose, simp] def depth : DBFormula → ℕ
  | .mem _ _ | .eq _ _ => 0
  | .disj φ ψ => max φ.depth ψ.depth + 1
  | .neg φ | .ex φ => φ.depth + 1

/-- Local closure of a `DBFormula` at binder depth `d`. -/
@[expose, simp] def lcAt : ℕ → DBFormula → Prop
  | d, .mem t₁ t₂ | d, .eq t₁ t₂ => t₁.lcAt d ∧ t₂.lcAt d
  | d, .disj φ ψ => φ.lcAt d ∧ ψ.lcAt d
  | d, .neg φ => φ.lcAt d
  | d, .ex φ => φ.lcAt (d + 1)

/-- Decidability of `DBFormula.lcAt`. -/
instance instDecidableLcAt : (d : ℕ) → (φ : DBFormula) → Decidable (φ.lcAt d)
  | d, .mem t₁ t₂ | d, .eq t₁ t₂ => inferInstanceAs (Decidable (t₁.lcAt d ∧ t₂.lcAt d))
  | d, .disj φ ψ =>
    let _ := instDecidableLcAt d φ; let _ := instDecidableLcAt d ψ
    inferInstanceAs (Decidable (φ.lcAt d ∧ ψ.lcAt d))
  | d, .neg φ => instDecidableLcAt d φ
  | d, .ex φ => instDecidableLcAt (d + 1) φ

/-- Monotonicity of `DBFormula.lcAt` in the binder depth. -/
theorem lcAt_mono {d d' : ℕ} (h : d ≤ d') {φ : DBFormula} (hφ : φ.lcAt d) : φ.lcAt d' := by
  induction φ generalizing d d' with
  | ex _ ih => exact ih (Nat.add_le_add_right h 1) hφ
  | _ => simp_all; grind [DBTerm.lcAt_mono]

/-- Finite set of free variable names occurring in a `DBFormula`. -/
@[expose, simp] def fvars : DBFormula → Finset HFName
  | .mem t₁ t₂ | .eq t₁ t₂ => t₁.fvars ∪ t₂.fvars
  | .disj φ ψ => φ.fvars ∪ ψ.fvars
  | .neg φ | .ex φ => φ.fvars

/-- De Bruijn abstraction on `DBFormula`: replaces free `i` by bound index `d`. -/
@[expose, simp] def abst (i : HFName) : ℕ → DBFormula → DBFormula
  | d, .mem t₁ t₂ => .mem (t₁.abst i d) (t₂.abst i d)
  | d, .eq t₁ t₂ => .eq (t₁.abst i d) (t₂.abst i d)
  | d, .disj φ ψ => .disj (φ.abst i d) (ψ.abst i d)
  | d, .neg φ => .neg (φ.abst i d)
  | d, .ex φ => .ex (φ.abst i (d + 1))

/-- De Bruijn opening on `DBFormula`: replaces bound index `d` with `DBTerm.ofHFTerm u`. -/
@[expose, simp] def openBVar (u : HFTerm) : ℕ → DBFormula → DBFormula
  | d, .mem t₁ t₂ => .mem (t₁.openBVar u d) (t₂.openBVar u d)
  | d, .eq t₁ t₂ => .eq (t₁.openBVar u d) (t₂.openBVar u d)
  | d, .disj φ ψ => .disj (φ.openBVar u d) (ψ.openBVar u d)
  | d, .neg φ => .neg (φ.openBVar u d)
  | d, .ex φ => .ex (φ.openBVar u (d + 1))
@[simp, grind =] theorem depth_openBVar (φ : DBFormula) (u : HFTerm) (d : ℕ) :
    (φ.openBVar u d).depth = φ.depth := by induction φ generalizing d <;> simp [*]

/-- Free-variable substitution on `DBFormula`: replaces `.fvar i` with `DBTerm.ofHFTerm x`. -/
@[expose, simp] def substFVar (i : HFName) (x : HFTerm) : DBFormula → DBFormula
  | .mem t₁ t₂ => .mem (t₁.substFVar i x) (t₂.substFVar i x)
  | .eq t₁ t₂ => .eq (t₁.substFVar i x) (t₂.substFVar i x)
  | .disj φ ψ => .disj (φ.substFVar i x) (ψ.substFVar i x)
  | .neg φ => .neg (φ.substFVar i x)
  | .ex φ => .ex (φ.substFVar i x)

/-- Abstracting a free variable at depth `d` raises local closure from `d` to `d + 1`. -/
theorem lcAt_succ_abst {φ : DBFormula} {d : ℕ} (hφ : φ.lcAt d) (i : HFName) :
    (φ.abst i d).lcAt (d + 1) := by induction φ generalizing d <;> simp_all [DBTerm.lcAt_succ_abst]
/-- Opening bound index `d` with an `HFTerm` lowers local closure from `d + 1` to `d`. -/
theorem lcAt_openBVar {φ : DBFormula} {d : ℕ} (hφ : φ.lcAt (d + 1)) (u : HFTerm) :
    (φ.openBVar u d).lcAt d := by induction φ generalizing d <;> simp_all [DBTerm.lcAt_openBVar]
/-- Free-variable substitution preserves `DBFormula.lcAt`. -/
theorem lcAt_substFVar {φ : DBFormula} {d : ℕ} (hφ : φ.lcAt d) (i : HFName) (x : HFTerm) :
    (φ.substFVar i x).lcAt d := by induction φ generalizing d <;> simp_all [DBTerm.lcAt_substFVar]
/-- Opening `φ.abst i d` with `u` at depth `d` on a locally-closed `φ` equals `φ.substFVar i u`. -/
theorem openBVar_abst_eq_substFVar {φ : DBFormula} {d : ℕ} (hφ : φ.lcAt d)
    (i : HFName) (u : HFTerm) : (φ.abst i d).openBVar u d = φ.substFVar i u := by
  induction φ generalizing d <;> simp_all [DBTerm.openBVar_abst_eq_substFVar]
@[simp, grind =] theorem substFVar_var_self (φ : DBFormula) (i : HFName) :
    φ.substFVar i (.var i) = φ := by induction φ <;> simp [*]
/-- Opening `φ.abst i d` with `.var i` recovers `φ` when `φ.lcAt d`. -/
theorem openBVar_abst {φ : DBFormula} {d : ℕ} (hφ : φ.lcAt d) (i : HFName) :
    (φ.abst i d).openBVar (.var i) d = φ := by
  rw [openBVar_abst_eq_substFVar hφ, substFVar_var_self]
/-- Abstracting `i` after opening index `d` with `.var i` recovers `φ` when `i ∉ φ.fvars`. -/
theorem abst_openBVar {φ : DBFormula} {d : ℕ} (hφ : φ.lcAt (d + 1))
    {i : HFName} (hi : i ∉ φ.fvars) : (φ.openBVar (.var i) d).abst i d = φ := by
  induction φ generalizing d <;> simp_all [DBTerm.abst_openBVar]
@[simp, grind =] theorem fvars_abst (φ : DBFormula) (i : HFName) (d : ℕ) :
    (φ.abst i d).fvars = φ.fvars \ {i} := by
  induction φ generalizing d <;> simp [Finset.union_sdiff_distrib, *]

private theorem fvars_substFVar (φ : DBFormula) (i : HFName) (x : HFTerm) :
    (φ.substFVar i x).fvars = if i ∈ φ.fvars then (φ.fvars \ {i}) ∪ x.supp else φ.fvars := by
  induction φ <;> simp [DBTerm.fvars_substFVar, finset_ite_union, *] <;> rfl
private theorem substFVar_eq_self_of_notMem {φ : DBFormula} {i : HFName} (h : i ∉ φ.fvars)
    (x : HFTerm) : φ.substFVar i x = φ := by
  induction φ <;> simp_all [DBTerm.substFVar_eq_self_of_notMem]
@[simp, grind =] theorem substFVar_abst_self (φ : DBFormula) (i : HFName) (d : ℕ) (x : HFTerm) :
    (φ.abst i d).substFVar i x = φ.abst i d := substFVar_eq_self_of_notMem (by simp) x
/-- Commutation of `DBFormula.abst` and `DBFormula.substFVar` for fresh `j`. -/
theorem abst_substFVar {φ : DBFormula} {i j : HFName} {x : HFTerm}
    (hij : i ≠ j) (hj : j ∉ x.supp) (d : ℕ) :
    (φ.substFVar i x).abst j d = (φ.abst j d).substFVar i x := by
  induction φ generalizing d <;> simp [DBTerm.abst_substFVar hij hj, *]
private theorem abst_substFVar_var_of_notMem {φ : DBFormula} {z : HFName} (hz : z ∉ φ.fvars)
    (i : HFName) (d : ℕ) : (φ.substFVar i (.var z)).abst z d = φ.abst i d := by
  induction φ generalizing d <;> simp_all [DBTerm.abst_substFVar_var_of_notMem]
private theorem substFVar_comm (φ : DBFormula) {i j : HFName} {x y : HFTerm}
    (hij : i ≠ j) (hi : i ∉ y.supp) (hj : j ∉ x.supp) :
    (φ.substFVar i x).substFVar j y = (φ.substFVar j y).substFVar i x := by
  induction φ <;> simp [DBTerm.substFVar_comm _ hij hi hj, *]

end DBFormula

/-! ### Raw named formulas, explicit α-equivalence, and nominal `HFFormula` -/

/-- Raw (unquotiented) first-order HF formulas with named existential binders. -/
inductive RawHFFormula : Type where
  /-- Atomic membership `t₁ ∈ t₂`. -/
  | mem (t₁ t₂ : HFTerm) : RawHFFormula
  /-- Atomic equality `t₁ = t₂`. -/
  | eq (t₁ t₂ : HFTerm) : RawHFFormula
  /-- Disjunction `A ∨ B`. -/
  | disj (A B : RawHFFormula) : RawHFFormula
  /-- Negation `¬ A`. -/
  | neg (A : RawHFFormula) : RawHFFormula
  /-- Named existential quantification `∃ i, A`. -/
  | ex (i : HFName) (A : RawHFFormula) : RawHFFormula
  deriving DecidableEq, Repr, Inhabited

namespace RawHFFormula

/-- Connective/quantifier depth of a `RawHFFormula`. -/
@[expose, simp] def depth : RawHFFormula → ℕ
  | .mem _ _ | .eq _ _ => 0
  | .disj A B => max A.depth B.depth + 1
  | .neg A | .ex _ A => A.depth + 1

/-- Finite set of all free and bound variable names appearing in a `RawHFFormula`. -/
@[expose, simp] def allVars : RawHFFormula → Finset HFName
  | .mem t₁ t₂ | .eq t₁ t₂ => t₁.supp ∪ t₂.supp
  | .disj A B => A.allVars ∪ B.allVars
  | .neg A => A.allVars
  | .ex i A => insert i A.allVars

/-- Rename free occurrences of `i` to `.var z` in a `RawHFFormula` without traversing `ex i`. -/
def renameFree (i z : HFName) : RawHFFormula → RawHFFormula
  | .mem t₁ t₂ => .mem (t₁.subst i (.var z)) (t₂.subst i (.var z))
  | .eq t₁ t₂ => .eq (t₁.subst i (.var z)) (t₂.subst i (.var z))
  | .disj A B => .disj (A.renameFree i z) (B.renameFree i z)
  | .neg A => .neg (A.renameFree i z)
  | .ex k A => if i = k then .ex k A else .ex k (A.renameFree i z)

@[simp, grind =] theorem depth_renameFree (A : RawHFFormula) (i z : HFName) :
    (A.renameFree i z).depth = A.depth := by
  induction A with
  | ex _ _ ih => rw [renameFree]; split_ifs <;> simp [ih]
  | _ => simp_all [renameFree]

/-- Translate a raw named formula to locally-nameless de Bruijn representation. -/
@[expose, simp] def toDB : RawHFFormula → DBFormula
  | .mem t₁ t₂ => .mem (.ofHFTerm t₁) (.ofHFTerm t₂)
  | .eq t₁ t₂ => .eq (.ofHFTerm t₁) (.ofHFTerm t₂)
  | .disj A B => .disj A.toDB B.toDB
  | .neg A => .neg A.toDB
  | .ex i A => .ex (A.toDB.abst i 0)

@[simp] theorem toDB_lcAt (A : RawHFFormula) : A.toDB.lcAt 0 := by
  induction A <;> simp_all [DBFormula.lcAt_succ_abst]

private theorem fvars_toDB_subset_allVars (A : RawHFFormula) : A.toDB.fvars ⊆ A.allVars := by
  induction A with
  | disj _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | ex _ _ ih =>
    intro a ha; simp only [toDB, DBFormula.fvars, DBFormula.fvars_abst, Finset.mem_sdiff] at ha
    exact Finset.mem_insert_of_mem (ih ha.1)
  | _ => simp_all

private theorem toDB_renameFree {A : RawHFFormula} {z : HFName} (hz : z ∉ A.allVars) (i : HFName) :
    (A.renameFree i z).toDB = A.toDB.substFVar i (.var z) := by
  induction A with
  | ex k A ih =>
    simp only [allVars, Finset.mem_insert, not_or] at hz; rw [renameFree]; split_ifs with hik
    · subst k; simp
    · simp only [toDB, DBFormula.substFVar, ih hz.2, DBFormula.ex.injEq]
      exact DBFormula.abst_substFVar (x := .var z) hik
        (fun hmem ↦ hz.1 (Finset.mem_singleton.mp (HFTerm.supp_var z ▸ hmem)).symm) 0
  | _ => simp_all [renameFree]

/-- Explicit structural α-equivalence on `RawHFFormula` via fresh variable renaming. -/
inductive AlphaEquiv : RawHFFormula → RawHFFormula → Prop where
  /-- Atomic membership α-equivalence. -/
  | mem (t₁ t₂ : HFTerm) : AlphaEquiv (.mem t₁ t₂) (.mem t₁ t₂)
  /-- Atomic equality α-equivalence. -/
  | eq (t₁ t₂ : HFTerm) : AlphaEquiv (.eq t₁ t₂) (.eq t₁ t₂)
  /-- Disjunction α-equivalence. -/
  | disj {A₁ B₁ A₂ B₂ : RawHFFormula} :
      AlphaEquiv A₁ A₂ → AlphaEquiv B₁ B₂ → AlphaEquiv (.disj A₁ B₁) (.disj A₂ B₂)
  /-- Negation α-equivalence. -/
  | neg {A₁ A₂ : RawHFFormula} : AlphaEquiv A₁ A₂ → AlphaEquiv (.neg A₁) (.neg A₂)
  /-- Existential α-equivalence via renaming both binders to a common fresh atom `z`. -/
  | ex {i j : HFName} {A B : RawHFFormula} (z : HFName) :
      z ∉ A.allVars → z ∉ B.allVars →
      AlphaEquiv (A.renameFree i z) (B.renameFree j z) → AlphaEquiv (.ex i A) (.ex j B)

private theorem toDB_eq_of_alphaEquiv {A B : RawHFFormula} (h : AlphaEquiv A B) :
    A.toDB = B.toDB := by
  induction h with
  | @ex i j A B z hzA hzB _ ih =>
    rw [toDB_renameFree hzA, toDB_renameFree hzB] at ih
    have hzA' : z ∉ A.toDB.fvars := fun h ↦ hzA (fvars_toDB_subset_allVars A h)
    have hzB' : z ∉ B.toDB.fvars := fun h ↦ hzB (fvars_toDB_subset_allVars B h)
    simp only [toDB, DBFormula.ex.injEq]
    rw [← DBFormula.abst_substFVar_var_of_notMem hzA' i 0, ih,
      DBFormula.abst_substFVar_var_of_notMem hzB' j 0]
  | _ => simp_all

private theorem alphaEquiv_of_toDB_eq {A B : RawHFFormula} (h : A.toDB = B.toDB) :
    AlphaEquiv A B := by
  induction hn : A.depth using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
    subst hn; cases A <;> cases B <;> simp only [toDB, reduceCtorEq] at h
    · simp only [DBFormula.mem.injEq, DBTerm.ofHFTerm_inj] at h; rcases h with ⟨rfl, rfl⟩
      exact .mem _ _
    · simp only [DBFormula.eq.injEq, DBTerm.ofHFTerm_inj] at h; rcases h with ⟨rfl, rfl⟩
      exact .eq _ _
    · simp only [DBFormula.disj.injEq] at h
      exact .disj (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) h.1 rfl)
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) h.2 rfl)
    · simp only [DBFormula.neg.injEq] at h; exact .neg (ih _ (Nat.lt_succ_self _) h rfl)
    · rename_i i A₁ j B₁; simp only [DBFormula.ex.injEq] at h
      let z := HFName.fresh (A₁.allVars ∪ B₁.allVars)
      have hz : z ∉ A₁.allVars ∪ B₁.allVars := HFName.fresh_notMem _
      simp only [Finset.mem_union, not_or] at hz
      refine AlphaEquiv.ex z hz.1 hz.2 (ih A₁.depth (Nat.lt_succ_self _) ?_ (depth_renameFree ..))
      rw [toDB_renameFree hz.1, toDB_renameFree hz.2,
        ← DBFormula.openBVar_abst_eq_substFVar A₁.toDB_lcAt, h,
        DBFormula.openBVar_abst_eq_substFVar B₁.toDB_lcAt]

/-- Explicit α-equivalence coincides with equality of locally-nameless de Bruijn translations. -/
theorem alphaEquiv_iff_toDB_eq {A B : RawHFFormula} : AlphaEquiv A B ↔ A.toDB = B.toDB :=
  ⟨toDB_eq_of_alphaEquiv, alphaEquiv_of_toDB_eq⟩

/-- Setoid of `RawHFFormula`s modulo `AlphaEquiv`. -/
instance alphaSetoid : Setoid RawHFFormula :=
  ⟨AlphaEquiv, fun _ ↦ alphaEquiv_iff_toDB_eq.mpr rfl,
    fun h ↦ alphaEquiv_iff_toDB_eq.mpr (alphaEquiv_iff_toDB_eq.mp h).symm,
    fun h₁ h₂ ↦ alphaEquiv_iff_toDB_eq.mpr
      ((alphaEquiv_iff_toDB_eq.mp h₁).trans (alphaEquiv_iff_toDB_eq.mp h₂))⟩

private def ofDB : (φ : DBFormula) → φ.lcAt 0 → RawHFFormula
  | .mem t₁ t₂, ⟨h₁, h₂⟩ => .mem (DBTerm.toHFTerm ⟨t₁, h₁⟩) (DBTerm.toHFTerm ⟨t₂, h₂⟩)
  | .eq t₁ t₂, ⟨h₁, h₂⟩ => .eq (DBTerm.toHFTerm ⟨t₁, h₁⟩) (DBTerm.toHFTerm ⟨t₂, h₂⟩)
  | .disj φ ψ, ⟨h₁, h₂⟩ => .disj (ofDB φ h₁) (ofDB ψ h₂)
  | .neg φ, h => .neg (ofDB φ h)
  | .ex φ, h =>
    let z := HFName.fresh φ.fvars
    .ex z (ofDB (φ.openBVar (.var z) 0) (DBFormula.lcAt_openBVar h (.var z)))
termination_by φ => φ.depth
decreasing_by
  · exact Nat.lt_succ_of_le (le_max_left _ _)
  · exact Nat.lt_succ_of_le (le_max_right _ _)
  · exact Nat.lt_succ_self _
  · simp

private theorem toDB_ofDB (φ : DBFormula) (hφ : φ.lcAt 0) : (ofDB φ hφ).toDB = φ := by
  induction hdepth : φ.depth using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    subst hdepth; cases φ with
    | mem _ _ | eq _ _ => unfold ofDB; simp
    | disj φ₁ φ₂ =>
      unfold ofDB; simp [ih φ₁.depth (Nat.lt_succ_of_le (le_max_left _ _)) φ₁ hφ.1 rfl,
        ih φ₂.depth (Nat.lt_succ_of_le (le_max_right _ _)) φ₂ hφ.2 rfl]
    | neg φ₁ => unfold ofDB; simp [ih φ₁.depth (Nat.lt_succ_self _) φ₁ hφ rfl]
    | ex ψ =>
      let z := HFName.fresh ψ.fvars
      unfold ofDB; simp [z, ih ψ.depth (Nat.lt_succ_self _) (ψ.openBVar (.var z) 0)
        (DBFormula.lcAt_openBVar hφ (.var z)) (DBFormula.depth_openBVar ..),
        DBFormula.abst_openBVar hφ (HFName.fresh_notMem ψ.fvars)]

end RawHFFormula

/-- Nominal α-quotiented first-order formulas of the HF calculus (`fm` in Paulson). -/
def HFFormula : Type := Quotient RawHFFormula.alphaSetoid

namespace HFFormula

/-- Canonical locally-nameless de Bruijn translation of an α-quotiented `HFFormula`. -/
def toDB : HFFormula → DBFormula :=
  Quotient.lift RawHFFormula.toDB fun _ _ h ↦ RawHFFormula.alphaEquiv_iff_toDB_eq.mp h
@[simp] theorem toDB_lcAt (A : HFFormula) : A.toDB.lcAt 0 := by
  induction A using Quotient.ind; exact RawHFFormula.toDB_lcAt _
/-- `HFFormula.toDB` is injective. -/
theorem toDB_injective : Function.Injective toDB :=
  Quotient.ind₂ fun _ _ h ↦ Quotient.sound (RawHFFormula.alphaEquiv_iff_toDB_eq.mpr h)
@[ext] theorem ext {A B : HFFormula} (h : A.toDB = B.toDB) : A = B := toDB_injective h
@[simp, grind =] theorem toDB_inj {A B : HFFormula} : A.toDB = B.toDB ↔ A = B :=
  toDB_injective.eq_iff

private def ofLocallyClosedDB (φ : { ψ : DBFormula // ψ.lcAt 0 }) : HFFormula :=
  Quotient.mk _ (RawHFFormula.ofDB φ.1 φ.2)
/-- Exact equivalence between nominal `HFFormula` and locally-closed de Bruijn formulas. -/
def equivLocallyClosedDB : HFFormula ≃ { φ : DBFormula // φ.lcAt 0 } :=
  ⟨fun A ↦ ⟨A.toDB, A.toDB_lcAt⟩, ofLocallyClosedDB,
    fun _ ↦ toDB_injective (RawHFFormula.toDB_ofDB _ _),
    fun φ ↦ Subtype.ext (RawHFFormula.toDB_ofDB φ.1 φ.2)⟩
@[simp, grind =] theorem equivLocallyClosedDB_apply_coe (A : HFFormula) :
    (equivLocallyClosedDB A : DBFormula) = A.toDB := by rfl
@[simp, grind =] theorem toDB_equivLocallyClosedDB_symm (φ : { ψ : DBFormula // ψ.lcAt 0 }) :
    (equivLocallyClosedDB.symm φ).toDB = φ.1 := RawHFFormula.toDB_ofDB φ.1 φ.2
/-- Decidable equality on `HFFormula` via `toDB`. -/
instance instDecidableEq : DecidableEq HFFormula :=
  fun A B ↦ decidable_of_iff (A.toDB = B.toDB) toDB_inj

/-- Atomic membership formula `t₁ ∈ t₂` (`Mem t₁ t₂`). -/
def mem (t₁ t₂ : HFTerm) : HFFormula := Quotient.mk _ (.mem t₁ t₂)
/-- Atomic equality formula `t₁ = t₂` (`Eq t₁ t₂`). -/
def eq (t₁ t₂ : HFTerm) : HFFormula := Quotient.mk _ (.eq t₁ t₂)
/-- Disjunction formula `A ∨ B` (`Disj A B`). -/
def disj : HFFormula → HFFormula → HFFormula :=
  Quotient.map₂ RawHFFormula.disj fun _ _ h₁ _ _ h₂ ↦ .disj h₁ h₂
/-- Negation formula `¬ A` (`Neg A`). -/
def neg : HFFormula → HFFormula := Quotient.map RawHFFormula.neg fun _ _ h ↦ .neg h
/-- Existential formula `∃ i, A` binding `i` modulo α-equivalence (`Ex i A`). -/
def ex (i : HFName) : HFFormula → HFFormula :=
  Quotient.map (RawHFFormula.ex i) fun _ _ h ↦ RawHFFormula.alphaEquiv_iff_toDB_eq.mpr
    (by simp [RawHFFormula.alphaEquiv_iff_toDB_eq.mp h])
/-- Default `HFFormula` inhabitant (`0 ∈ 0`). -/
instance instInhabited : Inhabited HFFormula := ⟨mem .zero .zero⟩
/-- Computable encoding of `HFFormula` via `equivLocallyClosedDB`. -/
instance instEncodable : Encodable HFFormula :=
  Encodable.ofEquiv { φ : DBFormula // φ.lcAt 0 } equivLocallyClosedDB

@[simp, grind =] theorem toDB_mem (t u : HFTerm) :
    (mem t u).toDB = .mem (.ofHFTerm t) (.ofHFTerm u) := by rfl
@[simp, grind =] theorem toDB_eq (t u : HFTerm) :
    (eq t u).toDB = .eq (.ofHFTerm t) (.ofHFTerm u) := by rfl
@[simp, grind =] theorem toDB_disj (A B : HFFormula) : (disj A B).toDB = .disj A.toDB B.toDB := by
  induction A using Quotient.ind; induction B using Quotient.ind; rfl
@[simp, grind =] theorem toDB_neg (A : HFFormula) : (neg A).toDB = .neg A.toDB := by
  induction A using Quotient.ind; rfl
@[simp, grind =] theorem toDB_ex (i : HFName) (A : HFFormula) :
    (ex i A).toDB = .ex (A.toDB.abst i 0) := by induction A using Quotient.ind; rfl

@[simp, grind =] theorem mem_inj {t₁ t₂ u₁ u₂ : HFTerm} :
    mem t₁ t₂ = mem u₁ u₂ ↔ t₁ = u₁ ∧ t₂ = u₂ := by rw [← toDB_inj]; simp
@[simp, grind =] theorem eq_inj {t₁ t₂ u₁ u₂ : HFTerm} :
    eq t₁ t₂ = eq u₁ u₂ ↔ t₁ = u₁ ∧ t₂ = u₂ := by rw [← toDB_inj]; simp
@[simp, grind =] theorem disj_inj {A₁ B₁ A₂ B₂ : HFFormula} :
    disj A₁ B₁ = disj A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by rw [← toDB_inj]; simp
@[simp, grind =] theorem neg_inj {A₁ A₂ : HFFormula} : neg A₁ = neg A₂ ↔ A₁ = A₂ := by
  rw [← toDB_inj]; simp
@[simp, grind =] theorem ex_inj_same (i : HFName) {A B : HFFormula} : ex i A = ex i B ↔ A = B := by
  refine ⟨fun h ↦ ext ?_, congrArg (ex i)⟩
  have habst : A.toDB.abst i 0 = B.toDB.abst i 0 := by simpa [toDB_ex] using congrArg toDB h
  rw [← DBFormula.openBVar_abst A.toDB_lcAt i, habst, DBFormula.openBVar_abst B.toDB_lcAt i]

section Disjoint
variable {t₁ t₂ u₁ u₂ : HFTerm} {A B C : HFFormula} {i : HFName}
@[simp] theorem mem_ne_eq : mem t₁ t₂ ≠ eq u₁ u₂ := fun h ↦ by simpa using congrArg toDB h
@[simp] theorem mem_ne_disj : mem t₁ t₂ ≠ disj A B := fun h ↦ by simpa using congrArg toDB h
@[simp] theorem mem_ne_neg : mem t₁ t₂ ≠ neg A := fun h ↦ by simpa using congrArg toDB h
@[simp] theorem mem_ne_ex : mem t₁ t₂ ≠ ex i A := fun h ↦ by simpa using congrArg toDB h
@[simp] theorem eq_ne_disj : eq t₁ t₂ ≠ disj A B := fun h ↦ by simpa using congrArg toDB h
@[simp] theorem eq_ne_neg : eq t₁ t₂ ≠ neg A := fun h ↦ by simpa using congrArg toDB h
@[simp] theorem eq_ne_ex : eq t₁ t₂ ≠ ex i A := fun h ↦ by simpa using congrArg toDB h
@[simp] theorem disj_ne_neg : disj A B ≠ neg C := fun h ↦ by simpa using congrArg toDB h
@[simp] theorem disj_ne_ex : disj A B ≠ ex i C := fun h ↦ by simpa using congrArg toDB h
@[simp] theorem neg_ne_ex : neg A ≠ ex i B := fun h ↦ by simpa using congrArg toDB h
end Disjoint

/-- Support (finite set of free variable names) of an `HFFormula` (`supp`). -/
def supp (A : HFFormula) : Finset HFName := A.toDB.fvars
theorem supp_def (A : HFFormula) : A.supp = A.toDB.fvars := by rfl
@[simp, grind =] theorem supp_mem (t u : HFTerm) : (mem t u).supp = t.supp ∪ u.supp := by
  simp [supp]
@[simp, grind =] theorem supp_eq (t u : HFTerm) : (eq t u).supp = t.supp ∪ u.supp := by simp [supp]
@[simp, grind =] theorem supp_disj (A B : HFFormula) : (disj A B).supp = A.supp ∪ B.supp := by
  simp [supp]
@[simp, grind =] theorem supp_neg (A : HFFormula) : (neg A).supp = A.supp := by simp [supp]
@[simp, grind =] theorem supp_ex (i : HFName) (A : HFFormula) : (ex i A).supp = A.supp \ {i} := by
  simp [supp]

/-- A formula is a sentence (`ground_fm`) when its support is empty. -/
def IsGround (A : HFFormula) : Prop := A.supp = ∅
theorem isGround_def (A : HFFormula) : A.IsGround ↔ A.supp = ∅ := by rfl
@[simp, grind =] theorem isGround_iff (A : HFFormula) : A.IsGround ↔ A.supp = ∅ := by rfl
/-- Decidability of `HFFormula.IsGround`. -/
instance instDecidableIsGround (A : HFFormula) : Decidable A.IsGround :=
  inferInstanceAs (Decidable (A.supp = ∅))

/-- Capture-avoiding substitution `A(i ::= x)` on nominal `HFFormula`s. -/
def subst (i : HFName) (x : HFTerm) (A : HFFormula) : HFFormula :=
  equivLocallyClosedDB.symm ⟨A.toDB.substFVar i x, DBFormula.lcAt_substFVar A.toDB_lcAt i x⟩
@[simp, grind =] theorem toDB_subst (i : HFName) (x : HFTerm) (A : HFFormula) :
    (A.subst i x).toDB = A.toDB.substFVar i x := toDB_equivLocallyClosedDB_symm _
@[simp, grind =] theorem subst_mem (t u : HFTerm) (i : HFName) (x : HFTerm) :
    (mem t u).subst i x = mem (t.subst i x) (u.subst i x) := by ext; simp
@[simp, grind =] theorem subst_eq (t u : HFTerm) (i : HFName) (x : HFTerm) :
    (eq t u).subst i x = eq (t.subst i x) (u.subst i x) := by ext; simp
@[simp, grind =] theorem subst_disj (A B : HFFormula) (i : HFName) (x : HFTerm) :
    (disj A B).subst i x = disj (A.subst i x) (B.subst i x) := by ext; simp
@[simp, grind =] theorem subst_neg (A : HFFormula) (i : HFName) (x : HFTerm) :
    (neg A).subst i x = neg (A.subst i x) := by ext; simp
/-- Capture-avoiding substitution under an existential quantifier with a fresh bound variable. -/
theorem subst_ex_of_fresh {i j : HFName} {x : HFTerm} (hij : i ≠ j) (hj : j ∉ x.supp)
    (A : HFFormula) : (ex j A).subst i x = ex j (A.subst i x) := by
  ext; simp [DBFormula.abst_substFVar hij hj]
@[simp, grind =] theorem subst_ex_self (i : HFName) (x : HFTerm) (A : HFFormula) :
    (ex i A).subst i x = ex i A := by ext; simp
/-- Substituting for a variable absent from `A.supp` leaves `A` unchanged. -/
theorem subst_eq_self_of_notMem_supp {A : HFFormula} {i : HFName} (h : i ∉ A.supp) (x : HFTerm) :
    A.subst i x = A := by ext; simp [DBFormula.substFVar_eq_self_of_notMem h]
@[simp, grind =] theorem subst_var_self (A : HFFormula) (i : HFName) : A.subst i (.var i) = A := by
  ext; simp
/-- Exact formula for the support of `A.subst i x`. -/
theorem supp_subst (A : HFFormula) (i : HFName) (x : HFTerm) :
    (A.subst i x).supp = if i ∈ A.supp then (A.supp \ {i}) ∪ x.supp else A.supp := by
  rw [supp_def, toDB_subst, DBFormula.fvars_substFVar]; rfl
/-- Upper bound `(A.subst i x).supp ⊆ (A.supp \ {i}) ∪ x.supp`. -/
theorem supp_subst_subset (A : HFFormula) (i : HFName) (x : HFTerm) :
    (A.subst i x).supp ⊆ (A.supp \ {i}) ∪ x.supp := by
  rw [supp_subst]; split_ifs with h
  · exact Finset.Subset.refl _
  · intro a ha; simp [ha, show a ≠ i from fun heq ↦ h (heq ▸ ha)]
/-- Commutativity of independent formula substitutions. -/
theorem subst_comm (A : HFFormula) {i j : HFName} {x y : HFTerm}
    (hij : i ≠ j) (hi : i ∉ y.supp) (hj : j ∉ x.supp) :
    (A.subst i x).subst j y = (A.subst j y).subst i x := by
  ext; simp [DBFormula.substFVar_comm _ hij hi hj]
/-- Bound-variable α-renaming on `HFFormula.ex` whenever `j ∉ A.supp`. -/
theorem ex_eq_ex_of_notMem {i j : HFName} {A : HFFormula} (hj : j ∉ A.supp) :
    ex i A = ex j (A.subst i (.var j)) := by
  ext; simp [DBFormula.abst_substFVar_var_of_notMem hj]
/-- Quotient equality `∃ x ∃ y (x ∈ y) = ∃ v ∃ w (v ∈ w)` for any distinct pairs `x ≠ y`,
`v ≠ w`. -/
theorem ex_ex_mem_eq_of_ne {x y v w : HFName} (hxy : x ≠ y) (hvw : v ≠ w) :
    ex x (ex y (mem (.var x) (.var y))) = ex v (ex w (mem (.var v) (.var w))) := by
  ext; simp [hxy.symm, hvw.symm]

/-- Fresh structural induction principle on `HFFormula`: bound variables in the existential step
can always be chosen outside any finite avoidance set `avoid`. -/
theorem induction_on_fresh (avoid : Finset HFName) {P : HFFormula → Prop}
    (hmem : ∀ t₁ t₂, P (mem t₁ t₂)) (heq : ∀ t₁ t₂, P (eq t₁ t₂))
    (hdisj : ∀ A B, P A → P B → P (disj A B)) (hneg : ∀ A, P A → P (neg A))
    (hex : ∀ i A, i ∉ avoid → P A → P (ex i A)) (A : HFFormula) : P A := by
  induction hdepth : A.toDB.depth using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hdepth; rcases hφ : A.toDB with ⟨t₁, t₂⟩ | ⟨t₁, t₂⟩ | ⟨φ₁, φ₂⟩ | ⟨φ₁⟩ | ⟨ψ⟩
    · have hlc : (DBFormula.mem t₁ t₂).lcAt 0 := hφ ▸ A.toDB_lcAt
      exact (show A = mem (DBTerm.toHFTerm ⟨t₁, hlc.1⟩) (DBTerm.toHFTerm ⟨t₂, hlc.2⟩) by
        ext; simp [hφ]) ▸ hmem _ _
    · have hlc : (DBFormula.eq t₁ t₂).lcAt 0 := hφ ▸ A.toDB_lcAt
      exact (show A = eq (DBTerm.toHFTerm ⟨t₁, hlc.1⟩) (DBTerm.toHFTerm ⟨t₂, hlc.2⟩) by
        ext; simp [hφ]) ▸ heq _ _
    · have hlc : (DBFormula.disj φ₁ φ₂).lcAt 0 := hφ ▸ A.toDB_lcAt
      let A₁ := equivLocallyClosedDB.symm ⟨φ₁, hlc.1⟩
      let A₂ := equivLocallyClosedDB.symm ⟨φ₂, hlc.2⟩
      have hA : A = disj A₁ A₂ := by ext; simp [A₁, A₂, hφ]
      exact hA ▸ hdisj A₁ A₂
        (ih φ₁.depth (by rw [hφ]; exact Nat.lt_succ_of_le (le_max_left _ _)) A₁ (by simp [A₁]))
        (ih φ₂.depth (by rw [hφ]; exact Nat.lt_succ_of_le (le_max_right _ _)) A₂ (by simp [A₂]))
    · have hlc : (DBFormula.neg φ₁).lcAt 0 := hφ ▸ A.toDB_lcAt
      let A₁ := equivLocallyClosedDB.symm ⟨φ₁, hlc⟩
      have hA : A = neg A₁ := by ext; simp [A₁, hφ]
      exact hA ▸ hneg A₁ (ih φ₁.depth (by rw [hφ]; exact Nat.lt_succ_self _) A₁ (by simp [A₁]))
    · have hlc : ψ.lcAt 1 := by simpa [hφ] using A.toDB_lcAt
      let z := HFName.fresh (avoid ∪ ψ.fvars)
      have hz : z ∉ avoid ∪ ψ.fvars := HFName.fresh_notMem _
      simp only [Finset.mem_union, not_or] at hz
      let B := equivLocallyClosedDB.symm ⟨ψ.openBVar (.var z) 0, DBFormula.lcAt_openBVar hlc _⟩
      have hA : A = ex z B := by ext; simp [B, hφ, DBFormula.abst_openBVar hlc hz.2]
      exact hA ▸ hex z B hz.1 (ih ψ.depth (by rw [hφ]; exact Nat.lt_succ_self _) B (by simp [B]))

/-! ### Derived logical connectives and `subset` (`SUBS`) -/

/-- Truth constant `0 = 0` (`Tru`). -/
def tru : HFFormula := eq .zero .zero
theorem tru_def : tru = eq .zero .zero := by rfl
/-- Falsity constant `¬ (0 = 0)` (`Fls`). -/
def fls : HFFormula := neg tru
theorem fls_def : fls = neg tru := by rfl
/-- Material implication `(¬ A) ∨ B` (`A IMP B`). -/
def imp (A B : HFFormula) : HFFormula := disj (neg A) B
theorem imp_def (A B : HFFormula) : imp A B = disj (neg A) B := by rfl
/-- Conjunction `¬ ((¬ A) ∨ (¬ B))` (`A AND B`). -/
def conj (A B : HFFormula) : HFFormula := neg (disj (neg A) (neg B))
theorem conj_def (A B : HFFormula) : conj A B = neg (disj (neg A) (neg B)) := by rfl
/-- Biconditional `(A → B) ∧ (B → A)` (`A IFF B`). -/
def iff (A B : HFFormula) : HFFormula := conj (imp A B) (imp B A)
theorem iff_def (A B : HFFormula) : iff A B = conj (imp A B) (imp B A) := by rfl
/-- Universal quantification `¬ ∃ i, ¬ A` (`All i A`). -/
def all (i : HFName) (A : HFFormula) : HFFormula := neg (ex i (neg A))
theorem all_def (i : HFName) (A : HFFormula) : all i A = neg (ex i (neg A)) := by rfl
/-- Bounded existential quantification `∃ i, (i ∈ t ∧ A)` (`Ex2 i t A`). -/
def ex2 (i : HFName) (t : HFTerm) (A : HFFormula) : HFFormula := ex i (conj (mem (.var i) t) A)
theorem ex2_def (i : HFName) (t : HFTerm) (A : HFFormula) :
    ex2 i t A = ex i (conj (mem (.var i) t) A) := by rfl
/-- Bounded universal quantification `∀ i, (i ∈ t → A)` (`All2 i t A`). -/
def all2 (i : HFName) (t : HFTerm) (A : HFFormula) : HFFormula := all i (imp (mem (.var i) t) A)
theorem all2_def (i : HFName) (t : HFTerm) (A : HFFormula) :
    all2 i t A = all i (imp (mem (.var i) t) A) := by rfl
/-- Subset formula `t ⊆ u` defined via a fresh bounded universal quantifier (`t SUBS u`). -/
def subset (t u : HFTerm) : HFFormula :=
  let z := HFName.fresh (t.supp ∪ u.supp); all2 z t (mem (.var z) u)
theorem subset_def (t u : HFTerm) : subset t u =
    all2 (HFName.fresh (t.supp ∪ u.supp)) t (mem (.var (HFName.fresh (t.supp ∪ u.supp))) u) := by
  rfl

@[simp, grind =] theorem supp_tru : tru.supp = ∅ := by simp [tru]
@[simp, grind =] theorem supp_fls : fls.supp = ∅ := by simp [fls]
@[simp, grind =] theorem supp_imp (A B : HFFormula) : (imp A B).supp = A.supp ∪ B.supp := by
  simp [imp]
@[simp, grind =] theorem supp_conj (A B : HFFormula) : (conj A B).supp = A.supp ∪ B.supp := by
  simp [conj]
@[simp, grind =] theorem supp_iff (A B : HFFormula) : (iff A B).supp = A.supp ∪ B.supp := by
  ext; simp [iff]
@[simp, grind =] theorem supp_all (i : HFName) (A : HFFormula) :
    (all i A).supp = A.supp \ {i} := by simp [all]
@[simp, grind =] theorem supp_ex2 (i : HFName) (t : HFTerm) (A : HFFormula) :
    (ex2 i t A).supp = (t.supp ∪ A.supp) \ {i} := by ext; simp [ex2]; grind
@[simp, grind =] theorem supp_all2 (i : HFName) (t : HFTerm) (A : HFFormula) :
    (all2 i t A).supp = (t.supp ∪ A.supp) \ {i} := by ext; simp [all2]; grind
@[simp, grind =] theorem subst_tru (i : HFName) (x : HFTerm) : tru.subst i x = tru := by simp [tru]
@[simp, grind =] theorem subst_fls (i : HFName) (x : HFTerm) : fls.subst i x = fls := by simp [fls]
@[simp, grind =] theorem subst_imp (A B : HFFormula) (i : HFName) (x : HFTerm) :
    (imp A B).subst i x = imp (A.subst i x) (B.subst i x) := by simp [imp]
@[simp, grind =] theorem subst_conj (A B : HFFormula) (i : HFName) (x : HFTerm) :
    (conj A B).subst i x = conj (A.subst i x) (B.subst i x) := by simp [conj]
@[simp, grind =] theorem subst_iff (A B : HFFormula) (i : HFName) (x : HFTerm) :
    (iff A B).subst i x = iff (A.subst i x) (B.subst i x) := by simp [iff]
/-- Substitution under `all j` when `j` is fresh for `(i, x)`. -/
theorem subst_all_of_fresh {i j : HFName} {x : HFTerm} (hij : i ≠ j) (hj : j ∉ x.supp)
    (A : HFFormula) : (all j A).subst i x = all j (A.subst i x) := by
  simp [all, subst_ex_of_fresh hij hj]
@[simp, grind =] theorem subst_all_self (i : HFName) (x : HFTerm) (A : HFFormula) :
    (all i A).subst i x = all i A := by simp [all]
/-- Bound-variable α-renaming on `HFFormula.all` whenever `j ∉ A.supp`. -/
theorem all_eq_all_of_notMem {i j : HFName} {A : HFFormula} (hj : j ∉ A.supp) :
    all i A = all j (A.subst i (.var j)) := by
  rw [all, ex_eq_ex_of_notMem (by simpa using hj), subst_neg, ← all]
/-- Substitution under `ex2 j` when `j` is fresh for `(i, x)`. -/
theorem subst_ex2_of_fresh {i j : HFName} {x : HFTerm} (hij : i ≠ j) (hj : j ∉ x.supp)
    (t : HFTerm) (A : HFFormula) : (ex2 j t A).subst i x = ex2 j (t.subst i x) (A.subst i x) := by
  simp [ex2, subst_ex_of_fresh hij hj, hij.symm]
@[simp, grind =] theorem subst_ex2_self (i : HFName) (x t : HFTerm) (A : HFFormula) :
    (ex2 i t A).subst i x = ex2 i t A := by simp [ex2]
/-- Substitution under `all2 j` when `j` is fresh for `(i, x)`. -/
theorem subst_all2_of_fresh {i j : HFName} {x : HFTerm} (hij : i ≠ j) (hj : j ∉ x.supp)
    (t : HFTerm) (A : HFFormula) :
    (all2 j t A).subst i x = all2 j (t.subst i x) (A.subst i x) := by
  simp [all2, subst_all_of_fresh hij hj, hij.symm]
@[simp, grind =] theorem subst_all2_self (i : HFName) (x t : HFTerm) (A : HFFormula) :
    (all2 i t A).subst i x = all2 i t A := by simp [all2]

/-- Independence of `HFFormula.subset` from the choice of fresh bound variable `z`. -/
theorem subset_eq_all2 {z : HFName} {t u : HFTerm} (ht : z ∉ t.supp) (hu : z ∉ u.supp) :
    subset t u = all2 z t (mem (.var z) u) := by
  let w := HFName.fresh (t.supp ∪ u.supp)
  have hw : w ∉ t.supp ∪ u.supp := HFName.fresh_notMem _
  simp only [Finset.mem_union, not_or] at hw
  by_cases hzw : z = w
  · subst hzw; rfl
  · change all w (imp (mem (.var w) t) (mem (.var w) u)) =
      all z (imp (mem (.var z) t) (mem (.var z) u))
    rw [all_eq_all_of_notMem (j := z) (by simp [hzw, ht, hu])]
    simp [HFTerm.subst_eq_self_of_notMem_supp hw.1, HFTerm.subst_eq_self_of_notMem_supp hw.2]

@[simp, grind =] theorem supp_subset (t u : HFTerm) : (subset t u).supp = t.supp ∪ u.supp := by
  have hz : HFName.fresh (t.supp ∪ u.supp) ∉ t.supp ∪ u.supp := HFName.fresh_notMem _
  rw [subset_def, supp_all2, supp_mem, HFTerm.supp_var]
  ext; simp only [Finset.mem_union, not_or] at hz; simp; grind

@[simp, grind =] theorem subst_subset (t u : HFTerm) (i : HFName) (x : HFTerm) :
    (subset t u).subst i x = subset (t.subst i x) (u.subst i x) := by
  let avoid := {i} ∪ x.supp ∪ t.supp ∪ u.supp ∪ (t.subst i x).supp ∪ (u.subst i x).supp
  let z := HFName.fresh avoid
  have hz : z ∉ avoid := HFName.fresh_notMem avoid
  simp only [avoid, Finset.mem_union, Finset.mem_singleton, not_or] at hz
  rcases hz with ⟨⟨⟨⟨⟨hzi, hzx⟩, hzt⟩, hzu⟩, hzts⟩, hzus⟩
  rw [subset_eq_all2 hzt hzu, subst_all2_of_fresh (Ne.symm hzi) hzx, subst_mem,
    HFTerm.subst_var_of_ne hzi, ← subset_eq_all2 hzts hzus]

end HFFormula

/-! ### General Tarski semantics (`HFStructure`, `evalIn`) -/

/-- Semantic structure interpreting the first-order HF signature `(0, ◁, ∈)`. -/
class HFStructure (M : Type*) where
  /-- Interpretation of `0` (empty set). -/
  zero : M
  /-- Interpretation of `◁` (`Eats` / augmentation). -/
  eats : M → M → M
  /-- Interpretation of `∈` (`Mem`). -/
  mem : M → M → Prop

namespace HFTerm

/-- Evaluate an `HFTerm` in `M` under variable assignment `e`. -/
def evalIn (M : Type*) [HFStructure M] (e : HFName → M) : HFTerm → M
  | .zero => HFStructure.zero
  | .var i => e i
  | .eats t₁ t₂ => HFStructure.eats (t₁.evalIn M e) (t₂.evalIn M e)

section Semantics
variable (M : Type*) [HFStructure M]
@[simp, grind =] theorem evalIn_zero (e : HFName → M) : zero.evalIn M e = HFStructure.zero := by rfl
@[simp, grind =] theorem evalIn_var (e : HFName → M) (i : HFName) : (var i).evalIn M e = e i := by
  rfl
@[simp, grind =] theorem evalIn_eats (e : HFName → M) (t u : HFTerm) :
    (t.eats u).evalIn M e = HFStructure.eats (t.evalIn M e) (u.evalIn M e) := by rfl
@[simp, grind =] theorem evalIn_succ (e : HFName → M) (t : HFTerm) :
    t.succ.evalIn M e = HFStructure.eats (t.evalIn M e) (t.evalIn M e) := by rfl
@[simp, grind =] theorem evalIn_singleton (e : HFName → M) (t : HFTerm) :
    t.singleton.evalIn M e = HFStructure.eats HFStructure.zero (t.evalIn M e) := by rfl
@[simp, grind =] theorem evalIn_upair (e : HFName → M) (t u : HFTerm) :
    (t.upair u).evalIn M e =
      HFStructure.eats (HFStructure.eats HFStructure.zero (t.evalIn M e)) (u.evalIn M e) := by rfl
/-- Term evaluation depends only on the assignment of variables in `t.supp`. -/
theorem evalIn_congr {e₁ e₂ : HFName → M} {t : HFTerm} (h : ∀ i ∈ t.supp, e₁ i = e₂ i) :
    t.evalIn M e₁ = t.evalIn M e₂ := by
  induction t with
  | zero => rfl
  | var i => exact h i (by simp)
  | eats _ _ ih₁ ih₂ =>
    simp [ih₁ fun i hi ↦ h i (by simp [hi]), ih₂ fun i hi ↦ h i (by simp [hi])]
/-- Closed terms evaluate identically in all variable environments. -/
theorem evalIn_eq_of_isClosed {t : HFTerm} (ht : t.IsClosed) (e₁ e₂ : HFName → M) :
    t.evalIn M e₁ = t.evalIn M e₂ :=
  evalIn_congr M fun _ hi ↦ absurd (ht ▸ hi) (Finset.notMem_empty _)
/-- Term Substitution Lemma: evaluating `t.subst i x` updates `e` at `i` by `x.evalIn M e`. -/
@[simp, grind =] theorem evalIn_subst (t : HFTerm) (i : HFName) (x : HFTerm) (e : HFName → M) :
    (t.subst i x).evalIn M e = t.evalIn M (Function.update e i (x.evalIn M e)) := by
  induction t with
  | var k => by_cases hki : k = i <;> [subst k; skip] <;> simp [*]
  | _ => simp_all
end Semantics

end HFTerm

/-- Evaluate a locally-nameless `DBTerm` under free environment `e` and bound stack `b`. -/
@[expose, simp] def DBTerm.evalIn (M : Type*) [HFStructure M] (e : HFName → M) (b : List M) :
    DBTerm → M
  | .zero => HFStructure.zero
  | .fvar i => e i
  | .bvar k => (b[k]?).getD HFStructure.zero
  | .eats t₁ t₂ => HFStructure.eats (t₁.evalIn M e b) (t₂.evalIn M e b)

/-- Evaluate a locally-nameless `DBFormula` under free environment `e` and bound stack `b`. -/
@[expose, simp] def DBFormula.evalIn (M : Type*) [HFStructure M] (e : HFName → M) :
    List M → DBFormula → Prop
  | b, .mem t₁ t₂ => HFStructure.mem (t₁.evalIn M e b) (t₂.evalIn M e b)
  | b, .eq t₁ t₂ => t₁.evalIn M e b = t₂.evalIn M e b
  | b, .disj φ ψ => φ.evalIn M e b ∨ ψ.evalIn M e b
  | b, .neg φ => ¬ φ.evalIn M e b
  | b, .ex φ => ∃ a : M, φ.evalIn M e (a :: b)

section DBSemantics
variable (M : Type*) [HFStructure M]
@[simp, grind =] theorem DBTerm.evalIn_ofHFTerm (e : HFName → M) (b : List M) (t : HFTerm) :
    (DBTerm.ofHFTerm t).evalIn M e b = t.evalIn M e := by induction t <;> simp [*]

private theorem DBTerm.evalIn_congr_fvars {e₁ e₂ : HFName → M} (b : List M) {t : DBTerm}
    (h : ∀ i ∈ t.fvars, e₁ i = e₂ i) : t.evalIn M e₁ b = t.evalIn M e₂ b := by
  induction t with
  | fvar i => exact h i (by simp)
  | eats _ _ ih₁ ih₂ =>
    simp [ih₁ fun i hi ↦ h i (by simp [hi]), ih₂ fun i hi ↦ h i (by simp [hi])]
  | _ => rfl

private theorem DBTerm.evalIn_abst (e : HFName → M) (ctx b : List M) (a : M) (i : HFName)
    {t : DBTerm} (ht : t.lcAt ctx.length) :
    (t.abst i ctx.length).evalIn M e (ctx ++ a :: b) =
      t.evalIn M (Function.update e i a) (ctx ++ b) := by
  induction t with
  | fvar j =>
    by_cases hij : i = j
    · subst j; simp
    · simp [hij, Ne.symm hij]
  | bvar _ => simp [List.getElem?_append_left ht]
  | _ => simp_all

private theorem DBTerm.evalIn_substFVar (e : HFName → M) (b : List M) (i : HFName) (x : HFTerm)
    (t : DBTerm) :
    (t.substFVar i x).evalIn M e b = t.evalIn M (Function.update e i (x.evalIn M e)) b := by
  induction t with
  | fvar j =>
    by_cases hij : i = j
    · subst j; simp
    · simp [hij, Ne.symm hij]
  | _ => simp_all

private theorem DBFormula.evalIn_congr_fvars {e₁ e₂ : HFName → M} (b : List M) {φ : DBFormula}
    (h : ∀ i ∈ φ.fvars, e₁ i = e₂ i) : φ.evalIn M e₁ b ↔ φ.evalIn M e₂ b := by
  induction φ generalizing b with
  | mem t₁ t₂ | eq t₁ t₂ =>
    simp [DBTerm.evalIn_congr_fvars M b (t := t₁) fun i hi ↦ h i (by simp [hi]),
      DBTerm.evalIn_congr_fvars M b (t := t₂) fun i hi ↦ h i (by simp [hi])]
  | disj _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ b fun i hi ↦ h i (by simp [hi])) (ih₂ b fun i hi ↦ h i (by simp [hi]))
  | neg _ ih => exact not_congr (ih b h)
  | ex _ ih => exact exists_congr fun a ↦ ih (a :: b) h

private theorem DBFormula.evalIn_abst (e : HFName → M) (ctx b : List M) (a : M) (i : HFName)
    {φ : DBFormula} (hφ : φ.lcAt ctx.length) :
    (φ.abst i ctx.length).evalIn M e (ctx ++ a :: b) ↔
      φ.evalIn M (Function.update e i a) (ctx ++ b) := by
  induction φ generalizing ctx with
  | mem _ _ | eq _ _ =>
    simp [DBTerm.evalIn_abst M e ctx b a i hφ.1, DBTerm.evalIn_abst M e ctx b a i hφ.2]
  | disj _ _ ih₁ ih₂ => exact or_congr (ih₁ ctx hφ.1) (ih₂ ctx hφ.2)
  | neg _ ih => exact not_congr (ih ctx hφ)
  | ex _ ih =>
    simp only [DBFormula.abst, DBFormula.evalIn]
    exact exists_congr fun c ↦ by simpa using ih (c :: ctx) hφ

private theorem DBFormula.evalIn_substFVar (e : HFName → M) (b : List M) (i : HFName) (x : HFTerm)
    (φ : DBFormula) :
    (φ.substFVar i x).evalIn M e b ↔ φ.evalIn M (Function.update e i (x.evalIn M e)) b := by
  induction φ generalizing b <;> simp_all [DBTerm.evalIn_substFVar]
end DBSemantics

namespace HFFormula

/-- Tarski truth evaluation of an `HFFormula` in `M` under variable assignment `e` (`eval_fm`). -/
def evalIn (M : Type*) [HFStructure M] (e : HFName → M) (A : HFFormula) : Prop :=
  A.toDB.evalIn M e []

section Semantics
variable (M : Type*) [HFStructure M]
theorem evalIn_def (e : HFName → M) (A : HFFormula) : A.evalIn M e ↔ A.toDB.evalIn M e [] := by rfl
@[simp, grind =] theorem evalIn_mem (e : HFName → M) (t u : HFTerm) :
    (mem t u).evalIn M e ↔ HFStructure.mem (t.evalIn M e) (u.evalIn M e) := by simp [evalIn]
@[simp, grind =] theorem evalIn_eq (e : HFName → M) (t u : HFTerm) :
    (eq t u).evalIn M e ↔ t.evalIn M e = u.evalIn M e := by simp [evalIn]
@[simp, grind =] theorem evalIn_disj (e : HFName → M) (A B : HFFormula) :
    (disj A B).evalIn M e ↔ A.evalIn M e ∨ B.evalIn M e := by simp [evalIn]
@[simp, grind =] theorem evalIn_neg (e : HFName → M) (A : HFFormula) :
    (neg A).evalIn M e ↔ ¬ A.evalIn M e := by simp [evalIn]
@[simp, grind =] theorem evalIn_ex (e : HFName → M) (i : HFName) (A : HFFormula) :
    (ex i A).evalIn M e ↔ ∃ a : M, A.evalIn M (Function.update e i a) := by
  simp only [evalIn, toDB_ex, DBFormula.evalIn]
  exact exists_congr fun a ↦ DBFormula.evalIn_abst M e [] [] a i A.toDB_lcAt
@[simp, grind =] theorem evalIn_tru (e : HFName → M) : tru.evalIn M e ↔ True := by simp [tru]
@[simp, grind =] theorem evalIn_fls (e : HFName → M) : fls.evalIn M e ↔ False := by simp [fls]
@[simp, grind =] theorem evalIn_imp (e : HFName → M) (A B : HFFormula) :
    (imp A B).evalIn M e ↔ (A.evalIn M e → B.evalIn M e) := by simp [imp, imp_iff_not_or]
@[simp, grind =] theorem evalIn_conj (e : HFName → M) (A B : HFFormula) :
    (conj A B).evalIn M e ↔ A.evalIn M e ∧ B.evalIn M e := by simp [conj]
@[simp, grind =] theorem evalIn_iff (e : HFName → M) (A B : HFFormula) :
    (iff A B).evalIn M e ↔ (A.evalIn M e ↔ B.evalIn M e) := by
  simp [iff, iff_iff_implies_and_implies]
@[simp, grind =] theorem evalIn_all (e : HFName → M) (i : HFName) (A : HFFormula) :
    (all i A).evalIn M e ↔ ∀ a : M, A.evalIn M (Function.update e i a) := by simp [all]
@[simp, grind =] theorem evalIn_ex2 (e : HFName → M) (i : HFName) (t : HFTerm) (A : HFFormula) :
    (ex2 i t A).evalIn M e ↔
      ∃ a : M, HFStructure.mem a (t.evalIn M (Function.update e i a)) ∧
        A.evalIn M (Function.update e i a) := by simp [ex2]
/-- Bounded existential evaluation when `i ∉ t.supp`. -/
theorem evalIn_ex2_of_notMem_supp (e : HFName → M) {i : HFName} {t : HFTerm} (hi : i ∉ t.supp)
    (A : HFFormula) : (ex2 i t A).evalIn M e ↔
      ∃ a : M, HFStructure.mem a (t.evalIn M e) ∧ A.evalIn M (Function.update e i a) := by
  simp only [evalIn_ex2]; refine exists_congr fun a ↦ and_congr_left' ?_
  rw [HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun hki : k = i ↦ hi (hki ▸ hk)) a e]
@[simp, grind =] theorem evalIn_all2 (e : HFName → M) (i : HFName) (t : HFTerm) (A : HFFormula) :
    (all2 i t A).evalIn M e ↔
      ∀ a : M, HFStructure.mem a (t.evalIn M (Function.update e i a)) →
        A.evalIn M (Function.update e i a) := by simp [all2]
/-- Bounded universal evaluation when `i ∉ t.supp`. -/
theorem evalIn_all2_of_notMem_supp (e : HFName → M) {i : HFName} {t : HFTerm} (hi : i ∉ t.supp)
    (A : HFFormula) : (all2 i t A).evalIn M e ↔
      ∀ a : M, HFStructure.mem a (t.evalIn M e) → A.evalIn M (Function.update e i a) := by
  simp only [evalIn_all2]; refine forall_congr' fun a ↦ imp_congr_left ?_
  rw [HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun hki : k = i ↦ hi (hki ▸ hk)) a e]
@[simp, grind =] theorem evalIn_subset (e : HFName → M) (t u : HFTerm) :
    (subset t u).evalIn M e ↔
      ∀ a : M, HFStructure.mem a (t.evalIn M e) → HFStructure.mem a (u.evalIn M e) := by
  let z := HFName.fresh (t.supp ∪ u.supp)
  have hz : z ∉ t.supp ∪ u.supp := HFName.fresh_notMem _
  simp only [Finset.mem_union, not_or] at hz
  rw [subset_eq_all2 hz.1 hz.2, evalIn_all2_of_notMem_supp M e hz.1]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  simp only [evalIn_mem, HFTerm.evalIn_var, Function.update_self]
  rw [HFTerm.evalIn_congr M fun k hk ↦
    Function.update_of_ne (fun hkz : k = z ↦ hz.2 (hkz ▸ hk)) a e]
/-- Formula truth depends only on the assignment of variables in `A.supp`. -/
theorem evalIn_congr {e₁ e₂ : HFName → M} {A : HFFormula} (h : ∀ i ∈ A.supp, e₁ i = e₂ i) :
    A.evalIn M e₁ ↔ A.evalIn M e₂ := DBFormula.evalIn_congr_fvars M [] h
/-- Sentences (`IsGround`) have identical truth values in all variable environments. -/
theorem evalIn_iff_of_isGround {A : HFFormula} (hA : A.IsGround) (e₁ e₂ : HFName → M) :
    A.evalIn M e₁ ↔ A.evalIn M e₂ :=
  evalIn_congr M fun _ hi ↦ absurd (hA ▸ hi) (Finset.notMem_empty _)
/-- Formula Substitution Lemma: `(A.subst i x)` holds in `e` iff `A` holds in
`Function.update e i (x.evalIn M e)`. -/
@[simp, grind =] theorem evalIn_subst (A : HFFormula) (i : HFName) (x : HFTerm) (e : HFName → M) :
    (A.subst i x).evalIn M e ↔ A.evalIn M (Function.update e i (x.evalIn M e)) := by
  simp only [evalIn, toDB_subst]; exact DBFormula.evalIn_substFVar M e [] i x A.toDB
end Semantics

end HFFormula

end Papers.arxiv_2104_14260
