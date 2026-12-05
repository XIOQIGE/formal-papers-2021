module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Romano, "On the complexity of SAT",
   arXiv:2111.06967, https://arxiv.org/abs/2111.06967. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2111_06967.Syntax
import Cslib.Foundations.Data.Nat.Asymptotics
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boolean Function Theory, Counting Bounds, and Expression Simplification

This module formalizes Section 3 (`on_the_complexity_of_sat.tex:131-187`) and the counting and
simplification results of Section 4 (`on_the_complexity_of_sat.tex:203-331`, `arXiv:2111.06967`):
Boolean functions `Cslib.BooleanFunction n`, arity-independent equivalence `BoolFuncEquiv`,
interpretation `BoolExpr.interp` of Boolean expressions, functional completeness of `{¬, ∧, ∨}`,
expression length `funcLength`, cardinality comparison (`lemma:card_compare`), injectivity on
distinct functions (`prop:diff_exp_for_diff_func`), existence of hard functions
(`lemma:func_length_greater_poly`), and variable-index simplification (`lemma:simplification`).

## Main definitions

* `Papers.arxiv_2111_06967.BoolFunc`: `n`-ary Boolean functions (`Cslib.BooleanFunction n`).
* `Papers.arxiv_2111_06967.BoolFuncEquiv`: equivalence of Boolean functions across arities
  (Definition 3.3 `def:bool_func_equiv`).
* `Papers.arxiv_2111_06967.BoolExpr.interp`: interpretation `I_E` of a Boolean expression
  (Definition 3.4).
* `Papers.arxiv_2111_06967.funcLength`: minimal expression length `length(f)`
  (Definition 3.5 `def:func_length`).
* `Papers.arxiv_2111_06967.boolFunctions`: the set `BoolFunctions(n)` of all `n`-ary Boolean
  functions (Definition 3.6 `def:n-ary_bool_func`).

## Main results

* `Papers.arxiv_2111_06967.isEquivalence_boolFuncEquiv`: `BoolFuncEquiv` is an equivalence
  relation on `Σ n, Cslib.BooleanFunction n`.
* `Papers.arxiv_2111_06967.exists_boolExpr_equiv`: functional completeness of `{¬, ∧, ∨}`.
* `Papers.arxiv_2111_06967.lemma_card_compare`: Lemma `lemma:card_compare`
  (`on_the_complexity_of_sat.tex:203-209`).
* `Papers.arxiv_2111_06967.prop_diff_exp_for_diff_func`: Proposition
  `prop:diff_exp_for_diff_func` (`on_the_complexity_of_sat.tex:248-250`).
* `Papers.arxiv_2111_06967.lemma_func_length_greater_poly`: Lemma
  `lemma:func_length_greater_poly` (`on_the_complexity_of_sat.tex:256-258`).
* `Papers.arxiv_2111_06967.lemma_simplification`: Lemma `lemma:simplification`
  (`on_the_complexity_of_sat.tex:284-286`).
-/

public section

namespace Papers.arxiv_2111_06967

open Cslib

/-! ### Boolean Functions and Equivalence (Definitions 3.1–3.6) -/

/-- Total `n`-ary Boolean functions `𝔹^n → 𝔹`, reusing `Cslib.BooleanFunction`
(Definitions 3.1–3.2, `on_the_complexity_of_sat.tex:133-139`). -/
abbrev BoolFunc (n : ℕ) : Type := Cslib.BooleanFunction n

/-- The set `BoolFunctions(n)` of all total `n`-ary Boolean functions
(Definition 3.6 `def:n-ary_bool_func`, `on_the_complexity_of_sat.tex:179-187`). -/
def boolFunctions (n : ℕ) : Set (Cslib.BooleanFunction n) :=
  Set.univ

/-- Cardinality of `BoolFunctions(n)` is `2 ^ 2 ^ n` (`on_the_complexity_of_sat.tex:229`). -/
theorem ncard_boolFunctions (n : ℕ) : (boolFunctions n).ncard = 2 ^ 2 ^ n := by
  rw [boolFunctions, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Equivalence of Boolean functions `f : 𝔹^n → 𝔹` and `g : 𝔹^m → 𝔹` ignoring trailing
coordinates beyond `min n m`
(Definition 3.3 `def:bool_func_equiv`, `on_the_complexity_of_sat.tex:141-155`). -/
def BoolFuncEquiv {n m : ℕ} (f : Cslib.BooleanFunction n) (g : Cslib.BooleanFunction m) : Prop :=
  if h : m ≤ n then
    ∀ v : BitString n, f v = g (fun i ↦ v (Fin.castLE h i))
  else
    ∀ v : BitString m, g v = f (fun i ↦ v (Fin.castLE (Nat.le_of_not_ge h) i))

/-- Extension of an `n`-ary Boolean function to infinite sequences `ℕ → Bool` by reading its first
`n` coordinates. -/
def extendBoolFunc {n : ℕ} (f : Cslib.BooleanFunction n) (env : ℕ → Bool) : Bool :=
  f (fun i ↦ env i.val)

/-- Two Boolean functions are equivalent iff their extensions to `ℕ → Bool` are equal. -/
theorem boolFuncEquiv_iff_extend_eq {n m : ℕ}
    (f : Cslib.BooleanFunction n) (g : Cslib.BooleanFunction m) :
    BoolFuncEquiv f g ↔ extendBoolFunc f = extendBoolFunc g := by
  unfold BoolFuncEquiv
  split_ifs with h
  · constructor
    · intro hfg
      funext env
      exact hfg (fun i ↦ env i.val)
    · intro heq v
      let env : ℕ → Bool := fun j ↦ if hj : j < n then v ⟨j, hj⟩ else false
      have h1 : extendBoolFunc f env = f v := by
        simp only [extendBoolFunc]
        congr 1; funext i; simp [env, i.isLt]
      have h2 : extendBoolFunc g env = g (fun i ↦ v (Fin.castLE h i)) := by
        simp only [extendBoolFunc]
        congr 1; funext i; simp [env, Nat.lt_of_lt_of_le i.isLt h]; rfl
      rw [← h1, ← h2, heq]
  · constructor
    · intro hgf
      funext env
      exact (hgf (fun i ↦ env i.val)).symm
    · intro heq v
      let env : ℕ → Bool := fun j ↦ if hj : j < m then v ⟨j, hj⟩ else false
      have h1 : extendBoolFunc g env = g v := by
        simp only [extendBoolFunc]
        congr 1; funext i; simp [env, i.isLt]
      have h2 : extendBoolFunc f env = f (fun i ↦ v (Fin.castLE (Nat.le_of_not_ge h) i)) := by
        simp only [extendBoolFunc]
        congr 1; funext i; simp [env, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_ge h)]; rfl
      rw [← h1, ← h2, heq]

/-- Reflexivity of `BoolFuncEquiv`. -/
theorem BoolFuncEquiv.refl {n : ℕ} (f : Cslib.BooleanFunction n) : BoolFuncEquiv f f :=
  (boolFuncEquiv_iff_extend_eq f f).mpr rfl

/-- Symmetry of `BoolFuncEquiv`. -/
theorem BoolFuncEquiv.symm {n m : ℕ} {f : Cslib.BooleanFunction n} {g : Cslib.BooleanFunction m}
    (h : BoolFuncEquiv f g) : BoolFuncEquiv g f :=
  (boolFuncEquiv_iff_extend_eq g f).mpr ((boolFuncEquiv_iff_extend_eq f g).mp h).symm

/-- Transitivity of `BoolFuncEquiv`. -/
theorem BoolFuncEquiv.trans {n m k : ℕ} {f : Cslib.BooleanFunction n}
    {g : Cslib.BooleanFunction m} {h : Cslib.BooleanFunction k}
    (h₁ : BoolFuncEquiv f g) (h₂ : BoolFuncEquiv g h) : BoolFuncEquiv f h :=
  (boolFuncEquiv_iff_extend_eq f h).mpr
    (((boolFuncEquiv_iff_extend_eq f g).mp h₁).trans ((boolFuncEquiv_iff_extend_eq g h).mp h₂))

/-- Equivalent Boolean functions of the same arity are equal. -/
theorem BoolFuncEquiv.eq_of_same_arity {n : ℕ} {f g : Cslib.BooleanFunction n}
    (h : BoolFuncEquiv f g) : f = g := by
  funext v
  have h' : ∀ w : BitString n, f w = g (fun i ↦ w (Fin.castLE le_rfl i)) := by
    simpa [BoolFuncEquiv] using h
  simpa using h' v

/-- `BoolFuncEquiv` is an equivalence relation on the sigma type of all finite-arity Boolean
functions (`on_the_complexity_of_sat.tex:154`). -/
theorem isEquivalence_boolFuncEquiv :
    Equivalence (fun a b : Σ n, Cslib.BooleanFunction n ↦ BoolFuncEquiv a.2 b.2) :=
  ⟨fun a ↦ BoolFuncEquiv.refl a.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Interpretation `I_E : 𝔹^{k_n} → 𝔹` of a Boolean expression `E` as a Boolean function whose
arity is the maximum variable index of `E`
(Definition 3.4, `on_the_complexity_of_sat.tex:157-167`). -/
def BoolExpr.interp (e : BoolExpr) : Cslib.BooleanFunction e.maxVar :=
  fun v ↦ e.eval (fun k ↦ if h : 0 < k ∧ k ≤ e.maxVar then v ⟨k - 1, by omega⟩ else false)

/-- Extending `e.interp` to `ℕ → Bool` agrees with evaluating `e` on shifted coordinates
`k ↦ env (k - 1)`. -/
theorem extendBoolFunc_interp (e : BoolExpr) (env : ℕ → Bool) :
    extendBoolFunc e.interp env = e.eval (fun k ↦ env (k - 1)) := by
  simp only [extendBoolFunc, BoolExpr.interp]
  apply e.eval_congr
  intro k hk
  have hpos := e.pos_of_mem_vars hk
  have hle := e.le_maxVar_of_mem_vars hk
  simp [hpos, hle]

/-- Characterization of `BoolFuncEquiv e.interp f` via truth assignments on `ℕ → Bool`. -/
theorem boolFuncEquiv_interp_iff {n : ℕ} (e : BoolExpr) (f : Cslib.BooleanFunction n) :
    BoolFuncEquiv e.interp f ↔
      ∀ env : ℕ → Bool, e.eval (fun k ↦ env (k - 1)) = f (fun i ↦ env i.val) := by
  rw [boolFuncEquiv_iff_extend_eq, funext_iff]
  constructor
  · intro h env
    have h' := h env
    rwa [extendBoolFunc_interp, extendBoolFunc] at h'
  · intro h env
    rw [extendBoolFunc_interp, extendBoolFunc]
    exact h env

/-- Canonical constant-false expression `x1 ∧ ¬x1` (length 6). -/
def constFalseExpr : BoolExpr :=
  .ofTerm (.and (.ofAtom (.var 1 Nat.one_pos)) (.ofNeg (.not (.ofAtom (.var 1 Nat.one_pos)))))

/-- Canonical constant-true expression `x1 ∨ ¬x1` (length 6). -/
def constTrueExpr : BoolExpr :=
  .or (.ofNeg (.ofAtom (.var 1 Nat.one_pos)))
    (.ofTerm (.ofNeg (.not (.ofAtom (.var 1 Nat.one_pos)))))

/-- `constFalseExpr` evaluates to `false` under every truth assignment. -/
@[simp]
theorem eval_constFalseExpr (T : ℕ → Bool) : constFalseExpr.eval T = false := by
  simp [constFalseExpr]

/-- `constTrueExpr` evaluates to `true` under every truth assignment. -/
@[simp]
theorem eval_constTrueExpr (T : ℕ → Bool) : constTrueExpr.eval T = true := by
  simp [constTrueExpr]

/-- `constFalseExpr` has length 6 (`x1∧¬x1`). -/
@[simp]
theorem length_constFalseExpr : constFalseExpr.length = 6 := by
  simp [constFalseExpr]

/-- `constTrueExpr` has length 6 (`x1∨¬x1`). -/
@[simp]
theorem length_constTrueExpr : constTrueExpr.length = 6 := by
  simp [constTrueExpr]

/-- `constFalseExpr` contains only variable `x_1`. -/
@[simp]
theorem vars_constFalseExpr : constFalseExpr.vars = {1} := by
  simp [constFalseExpr]

/-- `constTrueExpr` contains only variable `x_1`. -/
@[simp]
theorem vars_constTrueExpr : constTrueExpr.vars = {1} := by
  simp [constTrueExpr]

private def mkLiteral (k : ℕ) (hk : 0 < k) (b : Bool) : StratExpr .neg :=
  if b then .ofAtom (.var k hk) else .not (.ofAtom (.var k hk))

private theorem eval_mkLiteral (k : ℕ) (hk : 0 < k) (b : Bool) (T : ℕ → Bool) :
    (mkLiteral k hk b).eval T = (T k == b) := by
  cases b <;> simp [mkLiteral]

private def mkMintermAux {n : ℕ} (v : BitString n) : (m : ℕ) → m < n → StratExpr .term
  | 0, h => .ofNeg (mkLiteral 1 Nat.one_pos (v ⟨0, h⟩))
  | m + 1, h =>
      .and (mkLiteral (m + 2) (Nat.succ_pos _) (v ⟨m + 1, h⟩))
        (mkMintermAux v m (Nat.lt_of_succ_lt h))

private theorem eval_mkMintermAux {n : ℕ} (v : BitString n) (m : ℕ) (hm : m < n) (env : ℕ → Bool) :
    (mkMintermAux v m hm).eval (fun k ↦ env (k - 1)) = true ↔
      ∀ i : Fin n, i.val ≤ m → env i.val = v i := by
  induction m with
  | zero =>
    simp only [mkMintermAux, StratExpr.eval_ofNeg, eval_mkLiteral, Nat.sub_self, beq_iff_eq]
    constructor
    · intro h i hi
      have hi0 : i = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
      subst hi0; exact h
    · intro h
      exact h ⟨0, hm⟩ le_rfl
  | succ m ih =>
    simp only [mkMintermAux, StratExpr.eval_and, Bool.and_eq_true, eval_mkLiteral,
      beq_iff_eq, ih (Nat.lt_of_succ_lt hm)]
    constructor
    · rintro ⟨hlast, hprev⟩ i hi
      rcases eq_or_lt_of_le hi with heq | hlt
      · have hi' : i = ⟨m + 1, hm⟩ := Fin.ext heq
        subst hi'; exact hlast
      · exact hprev i (Nat.lt_succ_iff.mp hlt)
    · intro h
      exact ⟨h ⟨m + 1, hm⟩ le_rfl, fun i hi ↦ h i (Nat.le_succ_of_le hi)⟩

private def mkDisj {n : ℕ} (hn : 0 < n) : BitString n → List (BitString n) → BoolExpr
  | v, [] => .ofTerm (mkMintermAux v (n - 1) (Nat.sub_lt hn Nat.one_pos))
  | v, w :: ws => .or (mkMintermAux v (n - 1) (Nat.sub_lt hn Nat.one_pos)) (mkDisj hn w ws)

private theorem eval_mkDisj {n : ℕ} (hn : 0 < n) (v : BitString n) (vs : List (BitString n))
    (env : ℕ → Bool) :
    (mkDisj hn v vs).eval (fun k ↦ env (k - 1)) = true ↔
      (fun i : Fin n ↦ env i.val) ∈ v :: vs := by
  induction vs generalizing v with
  | nil =>
    simp only [mkDisj, StratExpr.eval_ofTerm, eval_mkMintermAux, List.mem_singleton]
    constructor
    · intro h; funext i; exact h i (Nat.le_sub_one_of_lt i.isLt)
    · intro h i _; exact congrFun h i
  | cons w ws ih =>
    simp only [mkDisj, StratExpr.eval_or, Bool.or_eq_true, eval_mkMintermAux, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · left; funext i; exact h i (Nat.le_sub_one_of_lt i.isLt)
      · exact Or.inr h
    · rintro (h | h)
      · left; intro i _; exact congrFun h i
      · exact Or.inr h

/-- **Functional completeness of `{¬, ∧, ∨}`** (`on_the_complexity_of_sat.tex:279,340`):
every `n`-ary Boolean function (`n ≥ 1`) is represented by a Boolean expression. -/
theorem exists_boolExpr_equiv {n : ℕ} (hn : 0 < n) (f : Cslib.BooleanFunction n) :
    ∃ e : BoolExpr, BoolFuncEquiv e.interp f := by
  let S : Finset (BitString n) := Finset.univ.filter (fun v ↦ f v = true)
  cases hl : S.toList with
  | nil =>
    refine ⟨constFalseExpr, (boolFuncEquiv_interp_iff _ _).mpr fun env ↦ ?_⟩
    rw [eval_constFalseExpr]
    symm
    by_contra h
    have htrue : f (fun i ↦ env i.val) = true := by
      cases hf : f (fun i ↦ env i.val) <;> simp_all
    have hmem : (fun i ↦ env i.val) ∈ S.toList := by
      rw [Finset.mem_toList]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
    rw [hl] at hmem
    simp at hmem
  | cons v vs =>
    refine ⟨mkDisj hn v vs, (boolFuncEquiv_interp_iff _ _).mpr fun env ↦ ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [eval_mkDisj, ← hl, Finset.mem_toList]
    simp [S]

/-- Length `length(f)` of a Boolean function `f : 𝔹^n → 𝔹`, defined as the minimum length of a
Boolean expression whose interpretation is equivalent to `f`
(Definition 3.5 `def:func_length`, `on_the_complexity_of_sat.tex:169-177`). -/
noncomputable def funcLength {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  sInf {m : ℕ | ∃ e : BoolExpr, BoolFuncEquiv e.interp f ∧ e.length = m}

/-- Any Boolean expression representing `f` has length at least `funcLength f`. -/
theorem funcLength_le {n : ℕ} {f : Cslib.BooleanFunction n} {e : BoolExpr}
    (h : BoolFuncEquiv e.interp f) : funcLength f ≤ e.length :=
  Nat.sInf_le ⟨e, h, rfl⟩

/-- Every `n`-ary Boolean function (`n ≥ 1`) is realized by a shortest Boolean expression achieving
`funcLength f`. -/
theorem exists_boolExpr_length_eq {n : ℕ} (hn : 0 < n) (f : Cslib.BooleanFunction n) :
    ∃ e : BoolExpr, BoolFuncEquiv e.interp f ∧ e.length = funcLength f := by
  obtain ⟨e₀, he₀⟩ := exists_boolExpr_equiv hn f
  have hne : {m : ℕ | ∃ e : BoolExpr, BoolFuncEquiv e.interp f ∧ e.length = m}.Nonempty :=
    ⟨e₀.length, e₀, he₀, rfl⟩
  exact Nat.sInf_mem hne

/-! ### Cardinality Bounds and Counting Lemmas (Lemma 1, Prop. 2, Lemma 2) -/

/-- `wordsOfLength k` is finite. -/
theorem finite_wordsOfLength (k : ℕ) : (wordsOfLength k).Finite := by
  have hrange : wordsOfLength k = Set.range (List.ofFn (α := SatSymbol) (n := k)) := by
    ext w
    constructor
    · intro hw
      refine ⟨fun i ↦ w[i.val]'(by rw [mem_wordsOfLength] at hw; omega), ?_⟩
      apply List.ext_getElem
      · rw [mem_wordsOfLength] at hw; simp [hw]
      · intro i h1 h2; simp
    · rintro ⟨f, rfl⟩
      exact mem_wordsOfLength.mpr List.length_ofFn
  rw [hrange]
  exact Set.finite_range _

/-- Cardinality of `Σ^k` is `8 ^ k`. -/
theorem ncard_wordsOfLength (k : ℕ) : (wordsOfLength k).ncard = 8 ^ k := by
  have hrange : wordsOfLength k = Set.range (List.ofFn (α := SatSymbol) (n := k)) := by
    ext w
    constructor
    · intro hw
      refine ⟨fun i ↦ w[i.val]'(by rw [mem_wordsOfLength] at hw; omega), ?_⟩
      apply List.ext_getElem
      · rw [mem_wordsOfLength] at hw; simp [hw]
      · intro i h1 h2; simp
    · rintro ⟨f, rfl⟩
      exact mem_wordsOfLength.mpr List.length_ofFn
  rw [hrange, Set.ncard_range_of_injective List.ofFn_injective, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, card_satSymbol]

/-- The union `⋃ k ≤ n, Σ^k` is finite. -/
theorem finite_iUnion_wordsOfLength (n : ℕ) : (⋃ k ≤ n, wordsOfLength k).Finite := by
  have h : (⋃ k ≤ n, wordsOfLength k) = ⋃ k ∈ Finset.range (n + 1), wordsOfLength k := by
    ext w
    simp
  rw [h]
  exact Set.Finite.biUnion (Finset.finite_toSet _) (fun k _ ↦ finite_wordsOfLength k)

/-- `BoolExp_≤(n)` is finite. -/
theorem finite_boolExpLe (n : ℕ) : (boolExpLe n).Finite :=
  (finite_iUnion_wordsOfLength n).subset (prop_bool_exp_subset n)

/-- Cardinality of `⋃_{k=0}^n Σ^k` equals the geometric sum `∑_{k=0}^n 8^k`
(`on_the_complexity_of_sat.tex:217-219`). -/
theorem ncard_iUnion_wordsOfLength (n : ℕ) :
    (⋃ k ≤ n, wordsOfLength k).ncard = ∑ k ∈ Finset.range (n + 1), 8 ^ k := by
  induction n with
  | zero =>
    have h : (⋃ k ≤ 0, wordsOfLength k) = wordsOfLength 0 := by
      ext w; simp
    rw [h, ncard_wordsOfLength]
    simp
  | succ n ih =>
    have hunion :
        (⋃ k ≤ n + 1, wordsOfLength k) =
          (⋃ k ≤ n, wordsOfLength k) ∪ wordsOfLength (n + 1) := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨k, hk, hw⟩
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact Or.inr hw
        · exact Or.inl ⟨k, Nat.lt_succ_iff.mp hlt, hw⟩
      · rintro (⟨k, hk, hw⟩ | hw)
        · exact ⟨k, Nat.le_succ_of_le hk, hw⟩
        · exact ⟨n + 1, le_rfl, hw⟩
    have hdisj : Disjoint (⋃ k ≤ n, wordsOfLength k) (wordsOfLength (n + 1)) := by
      rw [Set.disjoint_left]
      intro w hw1 hw2
      rcases Set.mem_iUnion₂.mp hw1 with ⟨k, hk, hwk⟩
      rw [mem_wordsOfLength] at hwk hw2
      omega
    rw [hunion, Set.ncard_union_eq hdisj (finite_iUnion_wordsOfLength n)
      (finite_wordsOfLength (n + 1)), ih, ncard_wordsOfLength, ← Finset.sum_range_succ]

private theorem seven_mul_geom_sum_add_one (m : ℕ) :
    7 * (∑ k ∈ Finset.range (m + 1), 8 ^ k) + 1 = 8 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hpow : 8 ^ (m + 2) = 8 ^ (m + 1) + 7 * 8 ^ (m + 1) := by
      rw [pow_succ]; omega
    omega

/-- Upper bound `|BoolExp_≤(m)| < 2 ^ (3 * m + 3)`. -/
theorem ncard_boolExpLe_lt (m : ℕ) : (boolExpLe m).ncard < 2 ^ (3 * m + 3) := by
  have h1 : (boolExpLe m).ncard ≤ (⋃ k ≤ m, wordsOfLength k).ncard :=
    Set.ncard_le_ncard (prop_bool_exp_subset m) (finite_iUnion_wordsOfLength m)
  rw [ncard_iUnion_wordsOfLength] at h1
  have h2 := seven_mul_geom_sum_add_one m
  have h3 : (∑ k ∈ Finset.range (m + 1), 8 ^ k) < 8 ^ (m + 1) := by omega
  have h4 : 8 ^ (m + 1) = 2 ^ (3 * m + 3) := by
    calc 8 ^ (m + 1) = (2 ^ 3) ^ (m + 1) := by norm_num
      _ = 2 ^ (3 * (m + 1)) := (pow_mul 2 3 (m + 1)).symm
      _ = 2 ^ (3 * m + 3) := by ring_nf
  exact lt_of_le_of_lt h1 (h4 ▸ h3)

private theorem polynomial_eval_le_const_mul_pow (P : Polynomial ℕ) {n : ℕ} (hn : 1 ≤ n) :
    P.eval n ≤ (P.support.sum fun i ↦ P.coeff i) * n ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hid : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hid)

/-- **Lemma 1** (`lemma:card_compare`, `on_the_complexity_of_sat.tex:203-209`):
for every polynomial `P`, there exists `N_P ≥ 1` such that
`|BoolExp_≤(P(N_P))| < |BoolFunctions(N_P)|`. -/
theorem lemma_card_compare (P : Polynomial ℕ) :
    ∃ N : ℕ, 0 < N ∧ (boolExpLe (P.eval N)).ncard < (boolFunctions N).ncard := by
  let C : ℕ := P.support.sum fun i ↦ P.coeff i
  let d : ℕ := P.natDegree
  have hev := Nat.eventually_mul_pow_le_pow (3 * C + 4) d one_lt_two
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ := max M 1
  have hNpos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_right M 1)
  have hNM : M ≤ N := le_max_left M 1
  have hpow : (3 * C + 4) * N ^ d ≤ 2 ^ N := hM N hNM
  have hPeval : P.eval N ≤ C * N ^ d := polynomial_eval_le_const_mul_pow P hNpos
  have hNd : 1 ≤ N ^ d := Nat.one_le_pow d N hNpos
  have hexp_lt : 3 * P.eval N + 3 < 2 ^ N := by
    have h1 : 3 * P.eval N + 3 ≤ 3 * (C * N ^ d) + 3 := by omega
    have h2 : 3 * (C * N ^ d) + 3 < (3 * C + 4) * N ^ d := by
      have : (3 * C + 4) * N ^ d = 3 * (C * N ^ d) + 4 * N ^ d := by ring
      omega
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hpow)
  refine ⟨N, hNpos, ?_⟩
  rw [ncard_boolFunctions]
  exact lt_trans (ncard_boolExpLe_lt (P.eval N)) (Nat.pow_lt_pow_right one_lt_two hexp_lt)

/-- **Proposition 2** (`prop:diff_exp_for_diff_func`, `on_the_complexity_of_sat.tex:248-250`):
distinct `n`-ary Boolean functions cannot be represented by the same Boolean expression. -/
theorem prop_diff_exp_for_diff_func {n : ℕ} {f g : Cslib.BooleanFunction n} (hfg : f ≠ g)
    {F G : BoolExpr} (hF : BoolFuncEquiv F.interp f) (hG : BoolFuncEquiv G.interp g) :
    F.toWord ≠ G.toWord := by
  intro heq
  have hFG : F = G := StratExpr.toWord_injective heq
  subst hFG
  exact hfg ((hF.symm.trans hG).eq_of_same_arity)

/-- **Lemma 2** (`lemma:func_length_greater_poly`, `on_the_complexity_of_sat.tex:256-258`):
for every polynomial `P`, there exists `N_P ≥ 1` and a Boolean function `F : 𝔹^{N_P} → 𝔹`
such that `P(N_P) < length(F)`. -/
theorem lemma_func_length_greater_poly (P : Polynomial ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : Cslib.BooleanFunction N, P.eval N < funcLength f := by
  obtain ⟨N, hN, hcard⟩ := lemma_card_compare P
  refine ⟨N, hN, ?_⟩
  by_contra h
  push Not at h
  classical
  let witness : Cslib.BooleanFunction N → BoolExpr :=
    fun f ↦ (exists_boolExpr_length_eq hN f).choose
  have hw_spec : ∀ f : Cslib.BooleanFunction N,
      BoolFuncEquiv (witness f).interp f ∧ (witness f).length = funcLength f :=
    fun f ↦ (exists_boolExpr_length_eq hN f).choose_spec
  let embed : Cslib.BooleanFunction N → List SatSymbol := fun f ↦ (witness f).toWord
  have hinj : Function.Injective embed := by
    intro f g hfg
    by_contra hne
    exact prop_diff_exp_for_diff_func hne (hw_spec f).1 (hw_spec g).1 hfg
  have hsub : Set.range embed ⊆ boolExpLe (P.eval N) := by
    rintro _ ⟨f, rfl⟩
    refine mem_boolExpLe.mpr ⟨(witness f).isBoolExprStr_toWord, ?_⟩
    rw [← (witness f).length_eq_toWord_length, (hw_spec f).2]
    exact h f
  have hle : (boolFunctions N).ncard ≤ (boolExpLe (P.eval N)).ncard := by
    rw [ncard_boolFunctions]
    have hrange_card : (Set.range embed).ncard = 2 ^ 2 ^ N := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← hrange_card]
    exact Set.ncard_le_ncard hsub (finite_boolExpLe (P.eval N))
  exact not_lt_of_ge hle hcard

/-! ### Variable Substitution and Simplification (Lemma 3) -/

/-- Truth assignment obtained from `T` by setting all variables with index `> n` to `false`. -/
private def clampAssign (n : ℕ) (T : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ if k ≤ n then T k else false

/-- Replace every variable `x_k` with `k > n` by `false` and simplify via the Boolean identities
of Lemma `lemma:simplification` (`on_the_complexity_of_sat.tex:300-328`), returning either a
constant truth value `.inl b` or a simplified expression `.inr e'` at the same precedence level. -/
private def StratExpr.simplify (n : ℕ) : {p : Precedence} → StratExpr p → Bool ⊕ StratExpr p
  | _, .var k hk => if k ≤ n then .inr (.var k hk) else .inl false
  | _, .paren e =>
    match e.simplify n with
    | .inl b => .inl b
    | .inr e' => .inr (.paren e')
  | _, .ofAtom a =>
    match a.simplify n with
    | .inl b => .inl b
    | .inr a' => .inr (.ofAtom a')
  | _, .not u =>
    match u.simplify n with
    | .inl b => .inl (!b)
    | .inr u' => .inr (.not u')
  | _, .ofNeg u =>
    match u.simplify n with
    | .inl b => .inl b
    | .inr u' => .inr (.ofNeg u')
  | _, .and u t =>
    match u.simplify n, t.simplify n with
    | .inl false, _ => .inl false
    | .inl true, r => r
    | .inr _, .inl false => .inl false
    | .inr u', .inl true => .inr (.ofNeg u')
    | .inr u', .inr t' => .inr (.and u' t')
  | _, .ofTerm t =>
    match t.simplify n with
    | .inl b => .inl b
    | .inr t' => .inr (.ofTerm t')
  | _, .or t e =>
    match t.simplify n, e.simplify n with
    | .inl true, _ => .inl true
    | .inl false, r => r
    | .inr _, .inl true => .inl true
    | .inr t', .inl false => .inr (.ofTerm t')
    | .inr t', .inr e' => .inr (.or t' e')

private theorem StratExpr.simplify_eval (n : ℕ) :
    ∀ {p : Precedence} (e : StratExpr p) (T : ℕ → Bool),
      match e.simplify n with
      | .inl b => e.eval (clampAssign n T) = b
      | .inr e' => e'.eval T = e.eval (clampAssign n T)
  | _, .var k hk, T => by
    simp only [simplify, eval_var, clampAssign]
    split_ifs <;> simp
  | _, .paren e, T => by
    have ih := e.simplify_eval n T
    simp only [simplify, eval_paren]
    cases hs : e.simplify n with
    | inl b => simpa only [hs] using ih
    | inr e' => simpa only [hs, eval_paren] using ih
  | _, .ofAtom a, T => by
    have ih := a.simplify_eval n T
    simp only [simplify, eval_ofAtom]
    cases hs : a.simplify n with
    | inl b => simpa only [hs] using ih
    | inr a' => simpa only [hs, eval_ofAtom] using ih
  | _, .not u, T => by
    have ih := u.simplify_eval n T
    simp only [simplify, eval_not]
    cases hs : u.simplify n with
    | inl b => simp only [hs] at ih; simp [ih]
    | inr u' => simp only [hs] at ih; simp [ih]
  | _, .ofNeg u, T => by
    have ih := u.simplify_eval n T
    simp only [simplify, eval_ofNeg]
    cases hs : u.simplify n with
    | inl b => simpa only [hs] using ih
    | inr u' => simpa only [hs, eval_ofNeg] using ih
  | _, .and u t, T => by
    have ihu := u.simplify_eval n T
    have iht := t.simplify_eval n T
    simp only [simplify, eval_and]
    cases hsu : u.simplify n with
    | inl bu =>
      simp only [hsu] at ihu
      cases hst : t.simplify n with
      | inl bt =>
        simp only [hst] at iht
        cases bu <;> simp [ihu, iht]
      | inr t' =>
        simp only [hst] at iht
        cases bu <;> simp [ihu, iht]
    | inr u' =>
      simp only [hsu] at ihu
      cases hst : t.simplify n with
      | inl bt =>
        simp only [hst] at iht
        cases bt <;> simp [ihu, iht]
      | inr t' =>
        simp only [hst] at iht
        simp [ihu, iht]
  | _, .ofTerm t, T => by
    have ih := t.simplify_eval n T
    simp only [simplify, eval_ofTerm]
    cases hs : t.simplify n with
    | inl b => simpa only [hs] using ih
    | inr t' => simpa only [hs, eval_ofTerm] using ih
  | _, .or t e, T => by
    have iht := t.simplify_eval n T
    have ihe := e.simplify_eval n T
    simp only [simplify, eval_or]
    cases hst : t.simplify n with
    | inl bt =>
      simp only [hst] at iht
      cases hse : e.simplify n with
      | inl be =>
        simp only [hse] at ihe
        cases bt <;> simp [iht, ihe]
      | inr e' =>
        simp only [hse] at ihe
        cases bt <;> simp [iht, ihe]
    | inr t' =>
      simp only [hst] at iht
      cases hse : e.simplify n with
      | inl be =>
        simp only [hse] at ihe
        cases be <;> simp [iht, ihe]
      | inr e' =>
        simp only [hse] at ihe
        simp [iht, ihe]

private theorem StratExpr.simplify_vars_le (n : ℕ) :
    ∀ {p : Precedence} (e : StratExpr p) {e' : StratExpr p},
      e.simplify n = .inr e' → ∀ k ∈ e'.vars, k ≤ n
  | _, .var j hj, e', h => by
    simp only [simplify] at h
    split_ifs at h with hjn
    cases h
    intro k hk
    simp only [vars_var, Finset.mem_singleton] at hk
    exact hk ▸ hjn
  | _, .paren e, e', h => by
    simp only [simplify] at h
    cases hs : e.simplify n with
    | inl _ => simp [hs] at h
    | inr e1 =>
      simp only [hs, Sum.inr.injEq] at h
      subst h
      simpa using e.simplify_vars_le n hs
  | _, .ofAtom a, e', h => by
    simp only [simplify] at h
    cases hs : a.simplify n with
    | inl _ => simp [hs] at h
    | inr a1 =>
      simp only [hs, Sum.inr.injEq] at h
      subst h
      simpa using a.simplify_vars_le n hs
  | _, .not u, e', h => by
    simp only [simplify] at h
    cases hs : u.simplify n with
    | inl _ => simp [hs] at h
    | inr u1 =>
      simp only [hs, Sum.inr.injEq] at h
      subst h
      simpa using u.simplify_vars_le n hs
  | _, .ofNeg u, e', h => by
    simp only [simplify] at h
    cases hs : u.simplify n with
    | inl _ => simp [hs] at h
    | inr u1 =>
      simp only [hs, Sum.inr.injEq] at h
      subst h
      simpa using u.simplify_vars_le n hs
  | _, .and u t, e', h => by
    simp only [simplify] at h
    cases hsu : u.simplify n with
    | inl bu =>
      cases bu with
      | false => simp [hsu] at h
      | true =>
        simp only [hsu] at h
        exact t.simplify_vars_le n h
    | inr u1 =>
      cases hst : t.simplify n with
      | inl bt =>
        cases bt with
        | false => simp [hsu, hst] at h
        | true =>
          simp only [hsu, hst, Sum.inr.injEq] at h
          subst h
          simpa using u.simplify_vars_le n hsu
      | inr t1 =>
        simp only [hsu, hst, Sum.inr.injEq] at h
        subst h
        intro k hk
        simp only [vars_and, Finset.mem_union] at hk
        rcases hk with hku | hkt
        · exact u.simplify_vars_le n hsu k hku
        · exact t.simplify_vars_le n hst k hkt
  | _, .ofTerm t, e', h => by
    simp only [simplify] at h
    cases hs : t.simplify n with
    | inl _ => simp [hs] at h
    | inr t1 =>
      simp only [hs, Sum.inr.injEq] at h
      subst h
      simpa using t.simplify_vars_le n hs
  | _, .or t e, e', h => by
    simp only [simplify] at h
    cases hst : t.simplify n with
    | inl bt =>
      cases bt with
      | true => simp [hst] at h
      | false =>
        simp only [hst] at h
        exact e.simplify_vars_le n h
    | inr t1 =>
      cases hse : e.simplify n with
      | inl be =>
        cases be with
        | true => simp [hst, hse] at h
        | false =>
          simp only [hst, hse, Sum.inr.injEq] at h
          subst h
          simpa using t.simplify_vars_le n hst
      | inr e1 =>
        simp only [hst, hse, Sum.inr.injEq] at h
        subst h
        intro k hk
        simp only [vars_or, Finset.mem_union] at hk
        rcases hk with hkt | hke
        · exact t.simplify_vars_le n hst k hkt
        · exact e.simplify_vars_le n hse k hke

private theorem StratExpr.simplify_length_le (n : ℕ) :
    ∀ {p : Precedence} (e : StratExpr p) {e' : StratExpr p},
      e.simplify n = .inr e' → e'.length ≤ e.length
  | _, .var j hj, e', h => by
    simp only [simplify] at h
    split_ifs at h with hjn
    cases h
    exact le_rfl
  | _, .paren e, e', h => by
    simp only [simplify] at h
    cases hs : e.simplify n with
    | inl _ => simp [hs] at h
    | inr e1 =>
      simp only [hs, Sum.inr.injEq] at h; subst h
      have := e.simplify_length_le n hs
      simp only [length_paren]; omega
  | _, .ofAtom a, e', h => by
    simp only [simplify] at h
    cases hs : a.simplify n with
    | inl _ => simp [hs] at h
    | inr a1 =>
      simp only [hs, Sum.inr.injEq] at h; subst h
      simpa using a.simplify_length_le n hs
  | _, .not u, e', h => by
    simp only [simplify] at h
    cases hs : u.simplify n with
    | inl _ => simp [hs] at h
    | inr u1 =>
      simp only [hs, Sum.inr.injEq] at h; subst h
      have := u.simplify_length_le n hs
      simp only [length_not]; omega
  | _, .ofNeg u, e', h => by
    simp only [simplify] at h
    cases hs : u.simplify n with
    | inl _ => simp [hs] at h
    | inr u1 =>
      simp only [hs, Sum.inr.injEq] at h; subst h
      simpa using u.simplify_length_le n hs
  | _, .and u t, e', h => by
    simp only [simplify] at h
    cases hsu : u.simplify n with
    | inl bu =>
      cases bu with
      | false => simp [hsu] at h
      | true =>
        simp only [hsu] at h
        have := t.simplify_length_le n h
        simp only [length_and]; omega
    | inr u1 =>
      cases hst : t.simplify n with
      | inl bt =>
        cases bt with
        | false => simp [hsu, hst] at h
        | true =>
          simp only [hsu, hst, Sum.inr.injEq] at h; subst h
          have := u.simplify_length_le n hsu
          simp only [length_ofNeg, length_and]; omega
      | inr t1 =>
        simp only [hsu, hst, Sum.inr.injEq] at h; subst h
        have hu := u.simplify_length_le n hsu
        have ht := t.simplify_length_le n hst
        simp only [length_and]; omega
  | _, .ofTerm t, e', h => by
    simp only [simplify] at h
    cases hs : t.simplify n with
    | inl _ => simp [hs] at h
    | inr t1 =>
      simp only [hs, Sum.inr.injEq] at h; subst h
      simpa using t.simplify_length_le n hs
  | _, .or t e, e', h => by
    simp only [simplify] at h
    cases hst : t.simplify n with
    | inl bt =>
      cases bt with
      | true => simp [hst] at h
      | false =>
        simp only [hst] at h
        have := e.simplify_length_le n h
        simp only [length_or]; omega
    | inr t1 =>
      cases hse : e.simplify n with
      | inl be =>
        cases be with
        | true => simp [hst, hse] at h
        | false =>
          simp only [hst, hse, Sum.inr.injEq] at h; subst h
          have := t.simplify_length_le n hst
          simp only [length_ofTerm, length_or]; omega
      | inr e1 =>
        simp only [hst, hse, Sum.inr.injEq] at h; subst h
        have ht := t.simplify_length_le n hst
        have he := e.simplify_length_le n hse
        simp only [length_or]; omega

private theorem StratExpr.simplify_length_lt_of_var_gt (n : ℕ) :
    ∀ {p : Precedence} (e : StratExpr p) {e' : StratExpr p},
      e.simplify n = .inr e' → (∃ k ∈ e.vars, n < k) → e'.length < e.length
  | _, .var j hj, e', h, ⟨k, hk, hnk⟩ => by
    simp only [vars_var, Finset.mem_singleton] at hk
    subst hk
    simp only [simplify] at h
    have hnot : ¬ k ≤ n := by omega
    simp [hnot] at h
  | _, .paren e, e', h, hvar => by
    simp only [simplify] at h
    cases hs : e.simplify n with
    | inl _ => simp [hs] at h
    | inr e1 =>
      simp only [hs, Sum.inr.injEq] at h; subst h
      have := e.simplify_length_lt_of_var_gt n hs (by simpa using hvar)
      simp only [length_paren]; omega
  | _, .ofAtom a, e', h, hvar => by
    simp only [simplify] at h
    cases hs : a.simplify n with
    | inl _ => simp [hs] at h
    | inr a1 =>
      simp only [hs, Sum.inr.injEq] at h; subst h
      simpa using a.simplify_length_lt_of_var_gt n hs (by simpa using hvar)
  | _, .not u, e', h, hvar => by
    simp only [simplify] at h
    cases hs : u.simplify n with
    | inl _ => simp [hs] at h
    | inr u1 =>
      simp only [hs, Sum.inr.injEq] at h; subst h
      have := u.simplify_length_lt_of_var_gt n hs (by simpa using hvar)
      simp only [length_not]; omega
  | _, .ofNeg u, e', h, hvar => by
    simp only [simplify] at h
    cases hs : u.simplify n with
    | inl _ => simp [hs] at h
    | inr u1 =>
      simp only [hs, Sum.inr.injEq] at h; subst h
      simpa using u.simplify_length_lt_of_var_gt n hs (by simpa using hvar)
  | _, .and u t, e', h, ⟨k, hk, hnk⟩ => by
    simp only [simplify] at h
    cases hsu : u.simplify n with
    | inl bu =>
      cases bu with
      | false => simp [hsu] at h
      | true =>
        simp only [hsu] at h
        have := t.simplify_length_le n h
        simp only [length_and]; omega
    | inr u1 =>
      cases hst : t.simplify n with
      | inl bt =>
        cases bt with
        | false => simp [hsu, hst] at h
        | true =>
          simp only [hsu, hst, Sum.inr.injEq] at h; subst h
          have := u.simplify_length_le n hsu
          simp only [length_ofNeg, length_and]; omega
      | inr t1 =>
        simp only [hsu, hst, Sum.inr.injEq] at h; subst h
        simp only [vars_and, Finset.mem_union] at hk
        rcases hk with hku | hkt
        · have hu := u.simplify_length_lt_of_var_gt n hsu ⟨k, hku, hnk⟩
          have ht := t.simplify_length_le n hst
          simp only [length_and]; omega
        · have hu := u.simplify_length_le n hsu
          have ht := t.simplify_length_lt_of_var_gt n hst ⟨k, hkt, hnk⟩
          simp only [length_and]; omega
  | _, .ofTerm t, e', h, hvar => by
    simp only [simplify] at h
    cases hs : t.simplify n with
    | inl _ => simp [hs] at h
    | inr t1 =>
      simp only [hs, Sum.inr.injEq] at h; subst h
      simpa using t.simplify_length_lt_of_var_gt n hs (by simpa using hvar)
  | _, .or t e, e', h, ⟨k, hk, hnk⟩ => by
    simp only [simplify] at h
    cases hst : t.simplify n with
    | inl bt =>
      cases bt with
      | true => simp [hst] at h
      | false =>
        simp only [hst] at h
        have := e.simplify_length_le n h
        simp only [length_or]; omega
    | inr t1 =>
      cases hse : e.simplify n with
      | inl be =>
        cases be with
        | true => simp [hst, hse] at h
        | false =>
          simp only [hst, hse, Sum.inr.injEq] at h; subst h
          have := t.simplify_length_le n hst
          simp only [length_ofTerm, length_or]; omega
      | inr e1 =>
        simp only [hst, hse, Sum.inr.injEq] at h; subst h
        simp only [vars_or, Finset.mem_union] at hk
        rcases hk with hkt | hke
        · have ht := t.simplify_length_lt_of_var_gt n hst ⟨k, hkt, hnk⟩
          have he := e.simplify_length_le n hse
          simp only [length_or]; omega
        · have ht := t.simplify_length_le n hst
          have he := e.simplify_length_lt_of_var_gt n hse ⟨k, hke, hnk⟩
          simp only [length_or]; omega

private def StratExpr.notCount : {p : Precedence} → StratExpr p → ℕ
  | _, .var _ _ => 0
  | _, .paren e => e.notCount
  | _, .ofAtom a => a.notCount
  | _, .not u => u.notCount + 1
  | _, .ofNeg u => u.notCount
  | _, .and u t => u.notCount + t.notCount
  | _, .ofTerm t => t.notCount
  | _, .or t e => t.notCount + e.notCount

private def StratExpr.binCount : {p : Precedence} → StratExpr p → ℕ
  | _, .var _ _ => 0
  | _, .paren e => e.binCount
  | _, .ofAtom a => a.binCount
  | _, .not u => u.binCount
  | _, .ofNeg u => u.binCount
  | _, .and u t => u.binCount + t.binCount + 1
  | _, .ofTerm t => t.binCount
  | _, .or t e => t.binCount + e.binCount + 1

private def StratExpr.varCount : {p : Precedence} → StratExpr p → ℕ
  | _, .var _ _ => 1
  | _, .paren e => e.varCount
  | _, .ofAtom a => a.varCount
  | _, .not u => u.varCount
  | _, .ofNeg u => u.varCount
  | _, .and u t => u.varCount + t.varCount
  | _, .ofTerm t => t.varCount
  | _, .or t e => t.varCount + e.varCount

private def StratExpr.varLenSum : {p : Precedence} → StratExpr p → ℕ
  | _, .var k _ => (varWord k).length
  | _, .paren e => e.varLenSum
  | _, .ofAtom a => a.varLenSum
  | _, .not u => u.varLenSum
  | _, .ofNeg u => u.varLenSum
  | _, .and u t => u.varLenSum + t.varLenSum
  | _, .ofTerm t => t.varLenSum
  | _, .or t e => t.varLenSum + e.varLenSum

private theorem StratExpr.varCount_eq_binCount_add_one :
    ∀ {p : Precedence} (e : StratExpr p), e.varCount = e.binCount + 1
  | _, .var _ _ => rfl
  | _, .paren e => e.varCount_eq_binCount_add_one
  | _, .ofAtom a => a.varCount_eq_binCount_add_one
  | _, .not u => u.varCount_eq_binCount_add_one
  | _, .ofNeg u => u.varCount_eq_binCount_add_one
  | _, .and u t => by
    have hu := u.varCount_eq_binCount_add_one
    have ht := t.varCount_eq_binCount_add_one
    simp only [varCount, binCount]; omega
  | _, .ofTerm t => t.varCount_eq_binCount_add_one
  | _, .or t e => by
    have ht := t.varCount_eq_binCount_add_one
    have he := e.varCount_eq_binCount_add_one
    simp only [varCount, binCount]; omega

private theorem StratExpr.counts_le_length :
    ∀ {p : Precedence} (e : StratExpr p),
      e.varLenSum + e.binCount + e.notCount ≤ e.length
  | _, .var _ _ => by simp [varLenSum, binCount, notCount]
  | _, .paren e => by
    have := e.counts_le_length
    simp only [varLenSum, binCount, notCount, length_paren]; omega
  | _, .ofAtom a => by simpa [varLenSum, binCount, notCount] using a.counts_le_length
  | _, .not u => by
    have := u.counts_le_length
    simp only [varLenSum, binCount, notCount, length_not]; omega
  | _, .ofNeg u => by simpa [varLenSum, binCount, notCount] using u.counts_le_length
  | _, .and u t => by
    have hu := u.counts_le_length
    have ht := t.counts_le_length
    simp only [varLenSum, binCount, notCount, length_and]; omega
  | _, .ofTerm t => by simpa [varLenSum, binCount, notCount] using t.counts_le_length
  | _, .or t e => by
    have ht := t.counts_le_length
    have he := e.counts_le_length
    simp only [varLenSum, binCount, notCount, length_or]; omega

private theorem StratExpr.two_mul_varCount_le_varLenSum :
    ∀ {p : Precedence} (e : StratExpr p), 2 * e.varCount ≤ e.varLenSum
  | _, .var k hk => by
    simp only [varCount, varLenSum, mul_one]
    exact two_le_length_varWord hk
  | _, .paren e => e.two_mul_varCount_le_varLenSum
  | _, .ofAtom a => a.two_mul_varCount_le_varLenSum
  | _, .not u => u.two_mul_varCount_le_varLenSum
  | _, .ofNeg u => u.two_mul_varCount_le_varLenSum
  | _, .and u t => by
    have hu := u.two_mul_varCount_le_varLenSum
    have ht := t.two_mul_varCount_le_varLenSum
    simp only [varCount, varLenSum]; omega
  | _, .ofTerm t => t.two_mul_varCount_le_varLenSum
  | _, .or t e => by
    have ht := t.two_mul_varCount_le_varLenSum
    have he := e.two_mul_varCount_le_varLenSum
    simp only [varCount, varLenSum]; omega

private theorem StratExpr.two_mul_varCount_add_one_le_varLenSum :
    ∀ {p : Precedence} (e : StratExpr p),
      (∃ k ∈ e.vars, 2 ≤ k) → 2 * e.varCount + 1 ≤ e.varLenSum
  | _, .var j hj, ⟨k, hk, hk2⟩ => by
    simp only [vars_var, Finset.mem_singleton] at hk
    subst hk
    simp only [varCount, varLenSum, mul_one]
    exact three_le_length_varWord hk2
  | _, .paren e, h => e.two_mul_varCount_add_one_le_varLenSum (by simpa using h)
  | _, .ofAtom a, h => a.two_mul_varCount_add_one_le_varLenSum (by simpa using h)
  | _, .not u, h => u.two_mul_varCount_add_one_le_varLenSum (by simpa using h)
  | _, .ofNeg u, h => u.two_mul_varCount_add_one_le_varLenSum (by simpa using h)
  | _, .and u t, ⟨k, hk, hk2⟩ => by
    simp only [vars_and, Finset.mem_union] at hk
    rcases hk with hku | hkt
    · have hu := u.two_mul_varCount_add_one_le_varLenSum ⟨k, hku, hk2⟩
      have ht := t.two_mul_varCount_le_varLenSum
      simp only [varCount, varLenSum]; omega
    · have hu := u.two_mul_varCount_le_varLenSum
      have ht := t.two_mul_varCount_add_one_le_varLenSum ⟨k, hkt, hk2⟩
      simp only [varCount, varLenSum]; omega
  | _, .ofTerm t, h => t.two_mul_varCount_add_one_le_varLenSum (by simpa using h)
  | _, .or t e, ⟨k, hk, hk2⟩ => by
    simp only [vars_or, Finset.mem_union] at hk
    rcases hk with hkt | hke
    · have ht := t.two_mul_varCount_add_one_le_varLenSum ⟨k, hkt, hk2⟩
      have he := e.two_mul_varCount_le_varLenSum
      simp only [varCount, varLenSum]; omega
    · have ht := t.two_mul_varCount_le_varLenSum
      have he := e.two_mul_varCount_add_one_le_varLenSum ⟨k, hke, hk2⟩
      simp only [varCount, varLenSum]; omega

private theorem StratExpr.eval_const_of_notCount_zero :
    ∀ {p : Precedence} (e : StratExpr p) (b : Bool),
      e.notCount = 0 → e.eval (fun _ ↦ b) = b
  | _, .var _ _, _, _ => by simp
  | _, .paren e, b, h => by simpa using e.eval_const_of_notCount_zero b h
  | _, .ofAtom a, b, h => by simpa using a.eval_const_of_notCount_zero b h
  | _, .not _, _, h => by simp [notCount] at h
  | _, .ofNeg u, b, h => by simpa using u.eval_const_of_notCount_zero b h
  | _, .and u t, b, h => by
    simp only [notCount, Nat.add_eq_zero_iff] at h
    simp [u.eval_const_of_notCount_zero b h.1, t.eval_const_of_notCount_zero b h.2]
  | _, .ofTerm t, b, h => by simpa using t.eval_const_of_notCount_zero b h
  | _, .or t e, b, h => by
    simp only [notCount, Nat.add_eq_zero_iff] at h
    simp [t.eval_const_of_notCount_zero b h.1, e.eval_const_of_notCount_zero b h.2]

private theorem StratExpr.eval_single_var_of_binCount_zero :
    ∀ {p : Precedence} (e : StratExpr p),
      e.binCount = 0 → ∃ k : ℕ, ∃ flip : Bool, ∀ T : ℕ → Bool, e.eval T = xor (T k) flip
  | _, .var k _, _ => ⟨k, false, fun T ↦ by simp⟩
  | _, .paren e, h => by simpa using e.eval_single_var_of_binCount_zero h
  | _, .ofAtom a, h => by simpa using a.eval_single_var_of_binCount_zero h
  | _, .not u, h => by
    obtain ⟨k, flip, hu⟩ := u.eval_single_var_of_binCount_zero h
    refine ⟨k, !flip, fun T ↦ ?_⟩
    simp only [eval_not, hu T]
    cases T k <;> cases flip <;> rfl
  | _, .ofNeg u, h => by simpa using u.eval_single_var_of_binCount_zero h
  | _, .and _ _, h => by simp [binCount] at h
  | _, .ofTerm t, h => by simpa using t.eval_single_var_of_binCount_zero h
  | _, .or _ _, h => by simp [binCount] at h

private theorem seven_le_length_of_const_of_two_le_var (F : BoolExpr)
    {b : Bool} (hconst : ∀ T : ℕ → Bool, F.eval T = b)
    (hvar : ∃ k ∈ F.vars, 2 ≤ k) : 7 ≤ F.length := by
  have hnot : 1 ≤ F.notCount := by
    by_contra h
    have h0 : F.notCount = 0 := by omega
    have ht := F.eval_const_of_notCount_zero true h0
    have hf := F.eval_const_of_notCount_zero false h0
    rw [hconst (fun _ ↦ true)] at ht
    rw [hconst (fun _ ↦ false)] at hf
    exact Bool.noConfusion (ht.symm.trans hf)
  have hbin : 1 ≤ F.binCount := by
    by_contra h
    have h0 : F.binCount = 0 := by omega
    obtain ⟨k, flip, hev⟩ := F.eval_single_var_of_binCount_zero h0
    have ht := hev (fun _ ↦ true)
    have hf := hev (fun _ ↦ false)
    rw [hconst (fun _ ↦ true)] at ht
    rw [hconst (fun _ ↦ false)] at hf
    have heq : xor true flip = xor false flip := ht.symm.trans hf
    cases flip <;> simp at heq
  have hvc := F.varCount_eq_binCount_add_one
  have hvls := F.two_mul_varCount_add_one_le_varLenSum hvar
  have hlen := F.counts_le_length
  omega

/-- **Lemma 3** (`lemma:simplification`, `on_the_complexity_of_sat.tex:284-286`):
if `f : 𝔹^n → 𝔹` (`n ≥ 1`) and `F` is a Boolean expression with `I_F ≡ f` whose maximum variable
index exceeds `n`, then there exists a strictly shorter Boolean expression `F'` with all variable
indices at most `n` and `I_{F'} ≡ f`. -/
theorem lemma_simplification {n : ℕ} (hn : 0 < n) (f : Cslib.BooleanFunction n) (F : BoolExpr)
    (hF : BoolFuncEquiv F.interp f) (hmax : n < F.maxVar) :
    ∃ F' : BoolExpr, F'.maxVar ≤ n ∧ BoolFuncEquiv F'.interp f ∧ F'.length < F.length := by
  have hev_clamp : ∀ T : ℕ → Bool, F.eval T = F.eval (clampAssign n T) := by
    intro T
    let env₁ : ℕ → Bool := fun j ↦ T (j + 1)
    let env₂ : ℕ → Bool := fun j ↦ if j < n then T (j + 1) else false
    have h1 : F.eval T = F.eval (fun k ↦ env₁ (k - 1)) := by
      apply F.eval_congr
      intro k hk
      have hpos := F.pos_of_mem_vars hk
      simp [env₁, Nat.sub_add_cancel hpos]
    have h2 : F.eval (clampAssign n T) = F.eval (fun k ↦ env₂ (k - 1)) := by
      apply F.eval_congr
      intro k hk
      have hpos := F.pos_of_mem_vars hk
      have hiff : k - 1 < n ↔ k ≤ n := by omega
      simp [clampAssign, env₂, hiff, Nat.sub_add_cancel hpos]
    rw [h1, h2, (boolFuncEquiv_interp_iff F f).mp hF env₁,
      (boolFuncEquiv_interp_iff F f).mp hF env₂]
    congr 1
    funext i
    simp [env₁, env₂, i.isLt]
  have hvar_gt : ∃ k ∈ F.vars, n < k := ⟨F.maxVar, F.maxVar_mem_vars, hmax⟩
  cases hs : F.simplify n with
  | inr F' =>
    refine ⟨F', F'.maxVar_le_iff.mpr (F.simplify_vars_le n hs), ?_,
      F.simplify_length_lt_of_var_gt n hs hvar_gt⟩
    rw [boolFuncEquiv_interp_iff]
    intro env
    have hse := F.simplify_eval n (fun k ↦ env (k - 1))
    rw [hs] at hse
    rw [hse, ← hev_clamp]
    exact (boolFuncEquiv_interp_iff F f).mp hF env
  | inl b =>
    have hconst : ∀ T : ℕ → Bool, F.eval T = b := by
      intro T
      rw [hev_clamp T]
      have hse := F.simplify_eval n T
      rw [hs] at hse
      exact hse
    have hvar2 : ∃ k ∈ F.vars, 2 ≤ k :=
      ⟨F.maxVar, F.maxVar_mem_vars, by omega⟩
    have hlen7 : 7 ≤ F.length := seven_le_length_of_const_of_two_le_var F hconst hvar2
    let F' : BoolExpr := if b then constTrueExpr else constFalseExpr
    refine ⟨F', ?_, ?_, ?_⟩
    · rw [StratExpr.maxVar_le_iff]
      intro k hk
      cases b <;> simp only [F', ↓reduceIte, Bool.false_eq_true, vars_constTrueExpr,
        vars_constFalseExpr, Finset.mem_singleton] at hk <;> omega
    · rw [boolFuncEquiv_interp_iff]
      intro env
      have hevF' : F'.eval (fun k ↦ env (k - 1)) = b := by
        cases b <;> simp [F']
      rw [hevF', ← hconst (fun k ↦ env (k - 1))]
      exact (boolFuncEquiv_interp_iff F f).mp hF env
    · have hlenF' : F'.length = 6 := by cases b <;> simp [F']
      omega

end Papers.arxiv_2111_06967
