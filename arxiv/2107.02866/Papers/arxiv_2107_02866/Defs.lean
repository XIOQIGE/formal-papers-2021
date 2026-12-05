module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Lee, Samuel McCauley, Shikha
   Singh, Max Stein, "Telescoping Filter: A Practical Adaptive Filter", arXiv:2107.02866,
   https://arxiv.org/abs/2107.02866. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Telescoping Adaptive Filter: Core Definitions and Deterministic Invariants

This module defines the Telescoping Adaptive Filter (TAF) from Lee, McCauley, Singh, and Stein,
*Telescoping Filter: A Practical Adaptive Filter* (`arXiv:2107.02866`, Sections 2–4 and
Appendix B), together with its hash-function model, soft and hard collisions, insert/query/adapt
transitions, predetermined and adaptive query executions, and deterministic invariants.

## Main definitions

* `Papers.arxiv_2107_02866.HashFn`: hash function assigning to each universe element `x` a
  quotient `quot x : Fin n` and `K` remainder chunks `rem x : Fin K → Fin m` (modeling
  `ε = 1 / m` with `log₂ n` quotient bits and `log₂ (1 / ε)` bits per remainder chunk).
* `Papers.arxiv_2107_02866.FilterState`: active set `active : Finset U` and per-element
  hash-selector values `selector : U → ℕ`.
* `Papers.arxiv_2107_02866.SoftCollision`, `Papers.arxiv_2107_02866.HardCollision`:
  soft collision (`q(x) = q(y)`) and hard collision (`y ∈ S`, `q(x) = q(y)`, and
  `r_{v(y)}(x) = r_{v(y)}(y)`) from Section 4 (`main.tex:523`).
* `Papers.arxiv_2107_02866.TafOp`, `Papers.arxiv_2107_02866.step`,
  `Papers.arxiv_2107_02866.runOps`: filter operations (insertions and queries with adaptation on
  false positives) on predetermined sequences.
* `Papers.arxiv_2107_02866.AdaptiveAdversary`, `Papers.arxiv_2107_02866.runAdaptive`:
  adaptively generated query sequences reacting to prior query outcomes.
* `Papers.arxiv_2107_02866.selectorCeiling`: first hash-selector level `k < K` at which no
  element of a query set `Q` has a soft and remainder collision with `y`.

## Main results

* `Papers.arxiv_2107_02866.queryBool_eq_true_of_mem`: zero false negatives on present keys.
* `Papers.arxiv_2107_02866.selector_runOps_le_selectorCeiling`,
  `Papers.arxiv_2107_02866.selector_runAdaptive_le_selectorCeiling`: pointwise upper bound
  `v(y) ≤ selectorCeiling h Q y` for arbitrary predetermined or adaptive query sequences.
* `Papers.arxiv_2107_02866.selector_eq_iff_selectorCeiling_eq_of_rounds`: exact characterization
  of `v(y) = k` after `R ≥ k + 1` round-robin passes over a query set `Q`.
-/

public section

namespace Papers.arxiv_2107_02866

/-- A hash function for a Telescoping Adaptive Filter over universe `U` with `n` quotient values,
`m` remainder values (corresponding to false-positive parameter `ε = 1 / m`), and `K` remainder
slots per element. -/
@[ext]
public structure HashFn (U : Type*) (n m K : ℕ) where
  /-- The quotient `q(x) ∈ Fin n` (first `log₂ n` bits of `h(x)`). -/
  quot : U → Fin n
  /-- The `k`-th remainder `r_k(x) ∈ Fin m` (`log₂ (1 / ε)` bits starting at bit
  `log₂ n + k · log₂ (1 / ε)` of `h(x)`). -/
  rem : U → Fin K → Fin m

/-- Equivalence identifying `HashFn U n m K` with a product of function spaces. -/
public def HashFn.equivProd (U : Type*) (n m K : ℕ) :
    HashFn U n m K ≃ (U → Fin n) × (U → Fin K → Fin m) where
  toFun h := (h.quot, h.rem)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
public theorem HashFn.equivProd_apply {U : Type*} {n m K : ℕ} (h : HashFn U n m K) :
    HashFn.equivProd U n m K h = (h.quot, h.rem) := by
  rfl

@[simp]
public theorem HashFn.equivProd_symm_apply {U : Type*} {n m K : ℕ}
    (p : (U → Fin n) × (U → Fin K → Fin m)) :
    (HashFn.equivProd U n m K).symm p = ⟨p.1, p.2⟩ := by
  rfl

public instance instFintypeHashFn {U : Type*} [Fintype U] [DecidableEq U] (n m K : ℕ) :
    Fintype (HashFn U n m K) :=
  Fintype.ofEquiv _ (HashFn.equivProd U n m K).symm

public instance instDecidableEqHashFn {U : Type*} [Fintype U] (n m K : ℕ) :
    DecidableEq (HashFn U n m K) :=
  (HashFn.equivProd U n m K).decidableEq

public instance instNonemptyHashFn {U : Type*} (n m K : ℕ) [NeZero n] [NeZero m] :
    Nonempty (HashFn U n m K) :=
  ⟨⟨fun _ ↦ 0, fun _ _ ↦ 0⟩⟩

/-- Logical state of a Telescoping Adaptive Filter (without rebuilds): the represented set
`active` together with each element's current hash-selector index `selector`. -/
@[ext]
public structure FilterState (U : Type*) where
  /-- The currently stored set `S ⊆ U`. -/
  active : Finset U
  /-- Current hash-selector index `v(y) ∈ ℕ` for each element `y`. -/
  selector : U → ℕ

/-- The empty Telescoping Adaptive Filter state. -/
public def FilterState.empty (U : Type*) : FilterState U :=
  ⟨∅, fun _ ↦ 0⟩

/-- A Telescoping Adaptive Filter initialized with a stored set `S` and all selectors at `0`. -/
public def FilterState.ofSet {U : Type*} (S : Finset U) : FilterState U :=
  ⟨S, fun _ ↦ 0⟩

@[simp]
public theorem FilterState.active_empty (U : Type*) : (FilterState.empty U).active = ∅ := by
  rfl

@[simp]
public theorem FilterState.selector_empty (U : Type*) (y : U) :
    (FilterState.empty U).selector y = 0 := by
  rfl

@[simp]
public theorem FilterState.active_ofSet {U : Type*} (S : Finset U) :
    (FilterState.ofSet S).active = S := by
  rfl

@[simp]
public theorem FilterState.selector_ofSet {U : Type*} (S : Finset U) (y : U) :
    (FilterState.ofSet S).selector y = 0 := by
  rfl

/-- Soft collision between `x` and `y` (`main.tex:523`): `q(x) = q(y)`. -/
public def SoftCollision {U : Type*} {n m K : ℕ} (h : HashFn U n m K) (x y : U) : Prop :=
  h.quot x = h.quot y

public theorem softCollision_iff {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (x y : U) :
    SoftCollision h x y ↔ h.quot x = h.quot y := by
  rfl

public instance instDecidableSoftCollision {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (x y : U) : Decidable (SoftCollision h x y) :=
  decidable_of_iff (h.quot x = h.quot y) (softCollision_iff h x y).symm

/-- Hard collision between query `x` and stored element `y` in state `st` (`main.tex:523`):
`y ∈ st.active`, `q(x) = q(y)`, and `r_{v(y)}(x) = r_{v(y)}(y)` (with `v(y) < K`). -/
public def HardCollision {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x y : U) : Prop :=
  y ∈ st.active ∧ h.quot x = h.quot y ∧
    ∃ hk : st.selector y < K, h.rem x ⟨st.selector y, hk⟩ = h.rem y ⟨st.selector y, hk⟩

public theorem hardCollision_iff {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x y : U) :
    HardCollision h st x y ↔
      y ∈ st.active ∧ h.quot x = h.quot y ∧
        ∃ hk : st.selector y < K, h.rem x ⟨st.selector y, hk⟩ = h.rem y ⟨st.selector y, hk⟩ := by
  rfl

public instance instDecidableHardCollision {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x y : U) :
    Decidable (HardCollision h st x y) :=
  decidable_of_iff _ (hardCollision_iff h st x y).symm

/-- Boolean query result of the Telescoping Adaptive Filter: `true` iff some `y ∈ st.active`
has a hard collision with `x`. -/
public def queryBool {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x : U) : Bool :=
  decide (∃ y ∈ st.active, HardCollision h st x y)

public theorem queryBool_eq_true_iff {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x : U) :
    queryBool h st x = true ↔ ∃ y ∈ st.active, HardCollision h st x y := by
  simp [queryBool]

/-- Zero false negatives: any currently stored element `x ∈ st.active` (with selector in range)
queries as `true`. -/
public theorem queryBool_eq_true_of_mem {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) {x : U}
    (hx : x ∈ st.active) (hk : st.selector x < K) :
    queryBool h st x = true := by
  rw [queryBool_eq_true_iff]
  exact ⟨x, hx, hx, rfl, hk, rfl⟩

/-- Insert `x` into the filter state. If `x` is not yet stored, its hash-selector value is
initialized to `0`; if `x` is already stored, the state is unchanged. -/
public def insertElem {U : Type*} [DecidableEq U] (st : FilterState U) (x : U) :
    FilterState U :=
  if x ∈ st.active then st else ⟨insert x st.active, Function.update st.selector x 0⟩

@[simp]
public theorem active_insertElem {U : Type*} [DecidableEq U] (st : FilterState U) (x : U) :
    (insertElem st x).active = insert x st.active := by
  unfold insertElem
  split_ifs with hx
  · exact (Finset.insert_eq_of_mem hx).symm
  · rfl

public theorem selector_insertElem_of_ne {U : Type*} [DecidableEq U] (st : FilterState U)
    {x y : U} (hxy : y ≠ x) :
    (insertElem st x).selector y = st.selector y := by
  unfold insertElem
  split_ifs
  · rfl
  · exact Function.update_of_ne hxy 0 st.selector

public theorem selector_insertElem_of_notMem {U : Type*} [DecidableEq U] (st : FilterState U)
    {x : U} (hx : x ∉ st.active) :
    (insertElem st x).selector x = 0 := by
  simp [insertElem, hx]

public theorem selector_insertElem_of_mem {U : Type*} [DecidableEq U] (st : FilterState U)
    {x : U} (hx : x ∈ st.active) (y : U) :
    (insertElem st x).selector y = st.selector y := by
  simp [insertElem, hx]

/-- Adapt on query `x` (`main.tex:468-470, 1071-1075`): if `x ∉ st.active`, increment the
hash-selector value of every `y ∈ st.active` that has a hard collision with `x`. -/
public def adapt {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x : U) : FilterState U :=
  if x ∈ st.active then st
  else ⟨st.active, fun y ↦ if HardCollision h st x y then st.selector y + 1 else st.selector y⟩

@[simp]
public theorem active_adapt {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x : U) :
    (adapt h st x).active = st.active := by
  unfold adapt
  split_ifs <;> rfl

public theorem adapt_of_mem {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) {x : U} (hx : x ∈ st.active) :
    adapt h st x = st := by
  simp [adapt, hx]

public theorem selector_adapt_of_mem {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) {x : U} (hx : x ∈ st.active) (y : U) :
    (adapt h st x).selector y = st.selector y := by
  simp [adapt, hx]

public theorem selector_adapt_of_notMem {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) {x : U} (hx : x ∉ st.active) (y : U) :
    (adapt h st x).selector y =
      if HardCollision h st x y then st.selector y + 1 else st.selector y := by
  simp [adapt, hx]

public theorem selector_le_selector_adapt {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x y : U) :
    st.selector y ≤ (adapt h st x).selector y := by
  by_cases hx : x ∈ st.active
  · rw [selector_adapt_of_mem h st hx]
  · rw [selector_adapt_of_notMem h st hx]
    split_ifs <;> omega

public theorem selector_adapt_le_succ {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x y : U) :
    (adapt h st x).selector y ≤ st.selector y + 1 := by
  by_cases hx : x ∈ st.active
  · rw [selector_adapt_of_mem h st hx]
    omega
  · rw [selector_adapt_of_notMem h st hx]
    split_ifs <;> omega

/-- Operations supported by the Telescoping Adaptive Filter (insertions and queries; the TAF does
not support deletions, `main.tex:1040`). -/
public inductive TafOp (U : Type*) : Type _ where
  /-- Insert element `x` into the represented set. -/
  | insert (x : U) : TafOp U
  /-- Query element `x` and adapt on a false positive. -/
  | query (x : U) : TafOp U
  deriving DecidableEq, Repr

/-- Single-step execution of a `TafOp`, returning the updated filter state and boolean outcome
(`false` for inserts, `queryBool` for queries). -/
public def step {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) : TafOp U → FilterState U × Bool
  | .insert x => (insertElem st x, false)
  | .query x => (adapt h st x, queryBool h st x)

@[simp]
public theorem step_insert {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x : U) :
    step h st (.insert x) = (insertElem st x, false) := by
  rfl

@[simp]
public theorem step_query {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x : U) :
    step h st (.query x) = (adapt h st x, queryBool h st x) := by
  rfl

/-- Deterministic evolution of the active set under a single `TafOp`. -/
public def stepActive {U : Type*} [DecidableEq U] (S : Finset U) : TafOp U → Finset U
  | .insert x => insert x S
  | .query _ => S

@[simp]
public theorem stepActive_insert {U : Type*} [DecidableEq U] (S : Finset U) (x : U) :
    stepActive S (.insert x) = insert x S := by
  rfl

@[simp]
public theorem stepActive_query {U : Type*} [DecidableEq U] (S : Finset U) (x : U) :
    stepActive S (.query x) = S := by
  rfl

/-- Deterministic evolution of the active set under a list of operations. -/
public def activeAfter {U : Type*} [DecidableEq U] (S : Finset U) (ops : List (TafOp U)) :
    Finset U :=
  ops.foldl stepActive S

@[simp]
public theorem activeAfter_nil {U : Type*} [DecidableEq U] (S : Finset U) :
    activeAfter S [] = S := by
  rfl

@[simp]
public theorem activeAfter_cons {U : Type*} [DecidableEq U] (S : Finset U)
    (op : TafOp U) (ops : List (TafOp U)) :
    activeAfter S (op :: ops) = activeAfter (stepActive S op) ops := by
  rfl

public theorem activeAfter_append {U : Type*} [DecidableEq U] (S : Finset U)
    (ops₁ ops₂ : List (TafOp U)) :
    activeAfter S (ops₁ ++ ops₂) = activeAfter (activeAfter S ops₁) ops₂ := by
  simp [activeAfter, List.foldl_append]

/-- Execute a predetermined sequence of operations `ops` starting from state `st`. -/
public def runOps {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) : List (TafOp U) → FilterState U
  | [] => st
  | op :: rest => runOps h (step h st op).1 rest

@[simp]
public theorem runOps_nil {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) :
    runOps h st [] = st := by
  rfl

@[simp]
public theorem runOps_cons {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (op : TafOp U) (rest : List (TafOp U)) :
    runOps h st (op :: rest) = runOps h (step h st op).1 rest := by
  rfl

public theorem runOps_append {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops₁ ops₂ : List (TafOp U)) :
    runOps h st (ops₁ ++ ops₂) = runOps h (runOps h st ops₁) ops₂ := by
  induction ops₁ generalizing st with
  | nil => rfl
  | cons op rest ih => simp [ih]

@[simp]
public theorem active_step {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (op : TafOp U) :
    (step h st op).1.active = stepActive st.active op := by
  cases op <;> simp [step, stepActive]

/-- The active set after `runOps` is independent of the hash function `h`. -/
@[simp]
public theorem active_runOps {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops : List (TafOp U)) :
    (runOps h st ops).active = activeAfter st.active ops := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih => simp [activeAfter, ih]

/-- Selector values increase by at most `1` per operation. -/
public theorem selector_runOps_le {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops : List (TafOp U)) (y : U) :
    (runOps h st ops).selector y ≤ st.selector y + ops.length := by
  induction ops generalizing st with
  | nil => simp
  | cons op rest ih =>
    have hstep : (step h st op).1.selector y ≤ st.selector y + 1 := by
      cases op with
      | insert x =>
        simp only [step]
        by_cases hxy : y = x
        · subst hxy
          by_cases hmem : y ∈ st.active
          · rw [selector_insertElem_of_mem _ hmem]
            omega
          · rw [selector_insertElem_of_notMem _ hmem]
            omega
        · rw [selector_insertElem_of_ne _ hxy]
          omega
      | query x =>
        exact selector_adapt_le_succ h st x y
    have hrest := ih (step h st op).1
    simp only [runOps_cons, List.length_cons]
    omega

/-- Querying `ops` starting from `st`: state immediately before step `i`. -/
public def stateBefore {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops : List (TafOp U)) (i : ℕ) : FilterState U :=
  runOps h st (ops.take i)

public theorem stateBefore_eq {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops : List (TafOp U)) (i : ℕ) :
    stateBefore h st ops i = runOps h st (ops.take i) := by
  rfl

/-- Query answer at step `i` of a predetermined sequence `ops` (returns `false` for non-query
or out-of-bounds indices). -/
public def answerAt {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops : List (TafOp U)) (i : ℕ) : Bool :=
  match ops[i]? with
  | some (.query x) => queryBool h (stateBefore h st ops i) x
  | _ => false

public theorem answerAt_of_query {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops : List (TafOp U)) (i : ℕ) {x : U}
    (hop : ops[i]? = some (.query x)) :
    answerAt h st ops i = queryBool h (stateBefore h st ops i) x := by
  simp [answerAt, hop]

/-- Execute a sequence of pure queries `qs : List U` (shorthand for `qs.map TafOp.query`). -/
public def runQueries {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (qs : List U) : FilterState U :=
  runOps h st (qs.map TafOp.query)

@[simp]
public theorem runQueries_nil {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) :
    runQueries h st [] = st := by
  rfl

@[simp]
public theorem runQueries_cons {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (x : U) (qs : List U) :
    runQueries h st (x :: qs) = runQueries h (adapt h st x) qs := by
  rfl

public theorem runQueries_append {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (qs₁ qs₂ : List U) :
    runQueries h st (qs₁ ++ qs₂) = runQueries h (runQueries h st qs₁) qs₂ := by
  simp [runQueries, runOps_append]

@[simp]
public theorem active_runQueries {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (qs : List U) :
    (runQueries h st qs).active = st.active := by
  induction qs generalizing st with
  | nil => rfl
  | cons x qs ih => simp [ih]

/-- Monotonicity of selector values across a sequence of pure queries. -/
public theorem selector_le_runQueries {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (qs : List U) (y : U) :
    st.selector y ≤ (runQueries h st qs).selector y := by
  induction qs generalizing st with
  | nil => exact le_rfl
  | cons x qs ih =>
    exact (selector_le_selector_adapt h st x y).trans (ih (adapt h st x))

/-- An adaptive adversary choosing the next query element from the history of previous boolean
query responses (`main.tex:411-416`). -/
public structure AdaptiveAdversary (U : Type*) where
  /-- Given the transcript `[b_0, ..., b_{i-1}]` of prior query answers, choose query `x_i`. -/
  choose : List Bool → U

/-- Execute an adaptive adversary for `t` query steps, returning `(finalState, transcript)` where
`transcript[i]` is the boolean answer to the `i`-th adaptive query. -/
public def runAdaptive {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) :
    ℕ → FilterState U × List Bool
  | 0 => (st, [])
  | t + 1 =>
    let (st', hist) := runAdaptive h st adv t
    let x := adv.choose hist
    let ans := queryBool h st' x
    (adapt h st' x, hist ++ [ans])

@[simp]
public theorem runAdaptive_zero {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) :
    runAdaptive h st adv 0 = (st, []) := by
  rfl

public theorem runAdaptive_succ {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) (t : ℕ) :
    runAdaptive h st adv (t + 1) =
      (adapt h (runAdaptive h st adv t).1 (adv.choose (runAdaptive h st adv t).2),
       (runAdaptive h st adv t).2 ++
         [queryBool h (runAdaptive h st adv t).1 (adv.choose (runAdaptive h st adv t).2)]) := by
  rfl

@[simp]
public theorem length_snd_runAdaptive {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) (t : ℕ) :
    (runAdaptive h st adv t).2.length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runAdaptive, ih]

@[simp]
public theorem active_fst_runAdaptive {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) (t : ℕ) :
    (runAdaptive h st adv t).1.active = st.active := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runAdaptive, ih]

/-- Answer to the `t`-th (0-indexed) query of an adaptive adversary `adv`. -/
public def adaptiveAnswerAt {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) (t : ℕ) : Bool :=
  let (st', hist) := runAdaptive h st adv t
  queryBool h st' (adv.choose hist)

public theorem adaptiveAnswerAt_eq {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) (t : ℕ) :
    adaptiveAnswerAt h st adv t =
      queryBool h (runAdaptive h st adv t).1 (adv.choose (runAdaptive h st adv t).2) := by
  rfl

public theorem selector_runAdaptive_le {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) (t : ℕ) (y : U) :
    (runAdaptive h st adv t).1.selector y ≤ st.selector y + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [runAdaptive]
    have h1 := selector_adapt_le_succ h (runAdaptive h st adv t).1
      (adv.choose (runAdaptive h st adv t).2) y
    omega

/-- Does some element `x ∈ Q` collide with `y` in both quotient and `k`-th remainder? -/
public def levelHit {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (Q : Finset U) (y : U) (k : Fin K) : Prop :=
  ∃ x ∈ Q, h.quot x = h.quot y ∧ h.rem x k = h.rem y k

public theorem levelHit_iff {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (Q : Finset U) (y : U) (k : Fin K) :
    levelHit h Q y k ↔ ∃ x ∈ Q, h.quot x = h.quot y ∧ h.rem x k = h.rem y k := by
  rfl

public instance instDecidableLevelHit {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (Q : Finset U) (y : U) (k : Fin K) :
    Decidable (levelHit h Q y k) :=
  decidable_of_iff _ (levelHit_iff h Q y k).symm

/-- The ceiling `V*_K(y)`: the number of consecutive initial levels `0, 1, ..., j - 1` (up to `K`)
at which `levelHit h Q y` holds. Equivalently, the smallest `k ≤ K` such that either `k = K` or
`¬ levelHit h Q y ⟨k, _⟩`. -/
public def selectorCeiling {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (Q : Finset U) (y : U) : ℕ :=
  (Finset.range (K + 1)).sup fun k ↦
    if ∀ j : Fin K, (j : ℕ) < k → levelHit h Q y j then k else 0

public theorem selectorCeiling_le {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (Q : Finset U) (y : U) :
    selectorCeiling h Q y ≤ K := by
  unfold selectorCeiling
  refine Finset.sup_le fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  split_ifs <;> omega

public theorem le_selectorCeiling_iff {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (Q : Finset U) (y : U) {k : ℕ} (hk : k ≤ K) :
    k ≤ selectorCeiling h Q y ↔ ∀ j : Fin K, (j : ℕ) < k → levelHit h Q y j := by
  constructor
  · intro hle j hj
    unfold selectorCeiling at hle
    have hex : ∃ r ∈ Finset.range (K + 1),
        k ≤ (if ∀ l : Fin K, (l : ℕ) < r → levelHit h Q y l then r else 0) := by
      by_contra hnone
      push Not at hnone
      have hlt : (Finset.range (K + 1)).sup (fun r ↦
          if ∀ l : Fin K, (l : ℕ) < r → levelHit h Q y l then r else 0) < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact absurd hj (Nat.not_lt_zero _)
        · exact (Finset.sup_lt_iff hkpos).2 fun r hr ↦ hnone r hr
      omega
    obtain ⟨r, _, hr⟩ := hex
    split_ifs at hr with hall
    · exact hall j (lt_of_lt_of_le hj hr)
    · omega
  · intro hall
    unfold selectorCeiling
    have hmem : k ∈ Finset.range (K + 1) := Finset.mem_range.2 (by omega)
    have hle := Finset.le_sup (f := fun r ↦
      if ∀ l : Fin K, (l : ℕ) < r → levelHit h Q y l then r else 0) hmem
    split_ifs at hle
    exact hle

public theorem selectorCeiling_eq_iff {U : Type*} {n m K : ℕ}
    (h : HashFn U n m K) (Q : Finset U) (y : U) {k : ℕ} (hk : k < K) :
    selectorCeiling h Q y = k ↔
      (∀ j : Fin K, (j : ℕ) < k → levelHit h Q y j) ∧ ¬ levelHit h Q y ⟨k, hk⟩ := by
  constructor
  · intro heq
    have hle : k ≤ selectorCeiling h Q y := heq ▸ le_rfl
    have hnot : ¬ (k + 1 ≤ selectorCeiling h Q y) := by omega
    rw [le_selectorCeiling_iff h Q y (le_of_lt hk)] at hle
    rw [le_selectorCeiling_iff h Q y (Nat.succ_le_of_lt hk)] at hnot
    refine ⟨hle, fun hhit ↦ hnot fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heqj
    · exact hle j hlt
    · have : j = ⟨k, hk⟩ := Fin.ext heqj
      exact this ▸ hhit
  · rintro ⟨hall, hnot⟩
    have hge : k ≤ selectorCeiling h Q y :=
      (le_selectorCeiling_iff h Q y (le_of_lt hk)).2 hall
    have hlt : ¬ (k + 1 ≤ selectorCeiling h Q y) := by
      rw [le_selectorCeiling_iff h Q y (Nat.succ_le_of_lt hk)]
      intro hsucc
      exact hnot (hsucc ⟨k, hk⟩ (Nat.lt_succ_self k))
    omega

/-- Single-step ceiling preservation: if `st.selector y ≤ selectorCeiling h Q y` and we adapt on
`x ∈ Q`, the selector remains `≤ selectorCeiling h Q y`. -/
public theorem selector_adapt_le_selectorCeiling {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) {Q : Finset U} {x y : U}
    (hxQ : x ∈ Q) (hle : st.selector y ≤ selectorCeiling h Q y) :
    (adapt h st x).selector y ≤ selectorCeiling h Q y := by
  by_cases hmem : x ∈ st.active
  · rw [selector_adapt_of_mem h st hmem]
    exact hle
  · rw [selector_adapt_of_notMem h st hmem]
    split_ifs with hcoll
    · obtain ⟨_, hq, hk, hrem⟩ := hcoll
      have hhit : levelHit h Q y ⟨st.selector y, hk⟩ := ⟨x, hxQ, hq, hrem⟩
      have hprev : ∀ j : Fin K, (j : ℕ) < st.selector y → levelHit h Q y j :=
        (le_selectorCeiling_iff h Q y (le_of_lt hk)).1 hle
      rw [le_selectorCeiling_iff h Q y (Nat.succ_le_of_lt hk)]
      intro j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heqj
      · exact hprev j hlt
      · have : j = ⟨st.selector y, hk⟩ := Fin.ext heqj
        exact this ▸ hhit
    · exact hle

/-- Pointwise ceiling bound for any predetermined operation sequence `ops` whose queries to
non-members all lie in `Q`. -/
public theorem selector_runOps_le_selectorCeiling {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (ops : List (TafOp U)) (Q : Finset U) (y : U)
    (hinit : st.selector y ≤ selectorCeiling h Q y)
    (hQ : ∀ op ∈ ops, ∀ x, op = .query x → x ∈ Q) :
    (runOps h st ops).selector y ≤ selectorCeiling h Q y := by
  induction ops generalizing st with
  | nil => exact hinit
  | cons op rest ih =>
    apply ih
    · cases op with
      | insert x =>
        simp only [step]
        by_cases hxy : y = x
        · subst hxy
          by_cases hmem : y ∈ st.active
          · rw [selector_insertElem_of_mem _ hmem]
            exact hinit
          · rw [selector_insertElem_of_notMem _ hmem]
            exact Nat.zero_le _
        · rw [selector_insertElem_of_ne _ hxy]
          exact hinit
      | query x =>
        exact selector_adapt_le_selectorCeiling h st (hQ (.query x) (by simp) x rfl) hinit
    · intro op' hop' x hx
      exact hQ op' (by simp [hop']) x hx

/-- Pointwise ceiling bound for any adaptive adversary whose queries all lie in `Q`. -/
public theorem selector_runAdaptive_le_selectorCeiling {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (adv : AdaptiveAdversary U) (Q : Finset U)
    (t : ℕ) (y : U)
    (hinit : st.selector y ≤ selectorCeiling h Q y)
    (hQ : ∀ hist, adv.choose hist ∈ Q) :
    (runAdaptive h st adv t).1.selector y ≤ selectorCeiling h Q y := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
    simp only [runAdaptive]
    exact selector_adapt_le_selectorCeiling h _ (hQ _) ih

/-- Single round-robin pass progress: if `qs` contains every element of `Q`, all elements of `Q`
are outside `st.active`, `y ∈ st.active`, and `st.selector y < selectorCeiling h Q y`, then
executing `qs` strictly increases `st.selector y`. -/
public theorem selector_lt_runQueries_of_pass {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (qs : List U) (Q : Finset U) (y : U)
    (hy : y ∈ st.active) (hdisj : ∀ x ∈ Q, x ∉ st.active) (hsub : ∀ x ∈ Q, x ∈ qs)
    (hlt : st.selector y < selectorCeiling h Q y) :
    st.selector y < (runQueries h st qs).selector y := by
  have hk : st.selector y < K := lt_of_lt_of_le hlt (selectorCeiling_le h Q y)
  have hhit : levelHit h Q y ⟨st.selector y, hk⟩ :=
    (le_selectorCeiling_iff h Q y (selectorCeiling_le h Q y)).1 le_rfl ⟨st.selector y, hk⟩ hlt
  obtain ⟨x, hxQ, hq, hrem⟩ := hhit
  have hxqs : x ∈ qs := hsub x hxQ
  obtain ⟨qs₁, qs₂, rfl⟩ := List.append_of_mem hxqs
  rw [runQueries_append, runQueries_cons]
  set st₁ := runQueries h st qs₁
  have hle1 : st.selector y ≤ st₁.selector y := selector_le_runQueries h st qs₁ y
  have hle2 : (adapt h st₁ x).selector y ≤ (runQueries h (adapt h st₁ x) qs₂).selector y :=
    selector_le_runQueries h (adapt h st₁ x) qs₂ y
  by_cases hgt : st.selector y < st₁.selector y
  · exact lt_of_lt_of_le hgt ((selector_le_selector_adapt h st₁ x y).trans hle2)
  · have heq : st₁.selector y = st.selector y := by omega
    have hy1 : y ∈ st₁.active := by simp [st₁, hy]
    have hx1 : x ∉ st₁.active := by simp [st₁, hdisj x hxQ]
    have hcoll : HardCollision h st₁ x y := ⟨hy1, hq, heq ▸ hk, by simpa [heq] using hrem⟩
    have hinc : (adapt h st₁ x).selector y = st.selector y + 1 := by
      rw [selector_adapt_of_notMem h st₁ hx1 y]
      simp only [hcoll, ↓reduceIte, heq]
    omega

/-- Repeat a list `qs` exactly `R` times (`qs ++ qs ++ ... ++ qs`). -/
public def repeatList {α : Type*} (qs : List α) : ℕ → List α
  | 0 => []
  | R + 1 => repeatList qs R ++ qs

@[simp]
public theorem repeatList_zero {α : Type*} (qs : List α) : repeatList qs 0 = [] := by
  rfl

@[simp]
public theorem repeatList_succ {α : Type*} (qs : List α) (R : ℕ) :
    repeatList qs (R + 1) = repeatList qs R ++ qs := by
  rfl

public theorem mem_repeatList_iff {α : Type*} {qs : List α} {R : ℕ} {x : α} (hR : 0 < R) :
    x ∈ repeatList qs R ↔ x ∈ qs := by
  induction R with
  | zero => omega
  | succ R ih =>
    rcases Nat.eq_zero_or_pos R with rfl | hRpos
    · simp [repeatList]
    · simp [repeatList, ih hRpos]

/-- After `R` full passes over `qs` containing `Q`, `v(y) ≥ min R (selectorCeiling h Q y)`. -/
public theorem min_le_selector_runQueries_repeatList {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (st : FilterState U) (qs : List U) (Q : Finset U) (y : U) (R : ℕ)
    (hy : y ∈ st.active) (hdisj : ∀ x ∈ Q, x ∉ st.active) (hsub : ∀ x ∈ Q, x ∈ qs) :
    min R (selectorCeiling h Q y) ≤ (runQueries h st (repeatList qs R)).selector y := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [repeatList_succ, runQueries_append]
    set stR := runQueries h st (repeatList qs R)
    by_cases hlt : stR.selector y < selectorCeiling h Q y
    · have hyR : y ∈ stR.active := by simp [stR, hy]
      have hdisjR : ∀ x ∈ Q, x ∉ stR.active := by intro x hx; simp [stR, hdisj x hx]
      have hstrict := selector_lt_runQueries_of_pass h stR qs Q y hyR hdisjR hsub hlt
      omega
    · have hmono := selector_le_runQueries h stR qs y
      omega

/-- Exact characterization of `v(y) = k` after `R ≥ k + 1` round-robin passes over `qs` with
support equal to `Q` (when `st.selector y = 0`): `v(y) = k ↔ selectorCeiling h Q y = k`. -/
public theorem selector_eq_iff_selectorCeiling_eq_of_rounds {U : Type*} [DecidableEq U]
    {n m K : ℕ} (h : HashFn U n m K) (st : FilterState U) (qs : List U) (Q : Finset U)
    (y : U) {k R : ℕ} (hy : y ∈ st.active) (hsel : st.selector y = 0)
    (hdisj : ∀ x ∈ Q, x ∉ st.active) (hmem : ∀ x, x ∈ qs ↔ x ∈ Q) (hR : k + 1 ≤ R) :
    (runQueries h st (repeatList qs R)).selector y = k ↔ selectorCeiling h Q y = k := by
  have hub : (runQueries h st (repeatList qs R)).selector y ≤ selectorCeiling h Q y := by
    apply selector_runOps_le_selectorCeiling h st _ Q y (by omega)
    intro op hop x hx
    rw [List.mem_map] at hop
    obtain ⟨z, hz, hzx⟩ := hop
    have hxeq : z = x := TafOp.query.inj (hzx.trans hx)
    subst hxeq
    exact (hmem z).1 ((mem_repeatList_iff (by omega)).1 hz)
  have hlb : min R (selectorCeiling h Q y) ≤ (runQueries h st (repeatList qs R)).selector y :=
    min_le_selector_runQueries_repeatList h st qs Q y R hy hdisj (fun x hx ↦ (hmem x).2 hx)
  omega

/-- Single-element locality of `runOps`: the final selector value of `y` depends only on `h` at
`y` and at elements queried in `ops`, and is unaffected by any other elements in `st.active`. -/
public theorem selector_runOps_congr {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h₁ h₂ : HashFn U n m K) (st₁ st₂ : FilterState U) (ops : List (TafOp U)) (y : U)
    (hact : st₁.active = st₂.active) (hsel : st₁.selector y = st₂.selector y)
    (hy_q : h₁.quot y = h₂.quot y) (hy_r : h₁.rem y = h₂.rem y)
    (hqs : ∀ x, TafOp.query x ∈ ops → h₁.quot x = h₂.quot x ∧ h₁.rem x = h₂.rem x) :
    (runOps h₁ st₁ ops).selector y = (runOps h₂ st₂ ops).selector y := by
  induction ops generalizing st₁ st₂ with
  | nil => exact hsel
  | cons op rest ih =>
    apply ih
    · simp [hact]
    · cases op with
      | insert x =>
        simp only [step]
        by_cases hxy : y = x
        · subst hxy
          by_cases hmem : y ∈ st₁.active
          · have hmem2 : y ∈ st₂.active := hact ▸ hmem
            rw [selector_insertElem_of_mem _ hmem, selector_insertElem_of_mem _ hmem2, hsel]
          · have hmem2 : y ∉ st₂.active := hact ▸ hmem
            rw [selector_insertElem_of_notMem _ hmem, selector_insertElem_of_notMem _ hmem2]
        · rw [selector_insertElem_of_ne _ hxy, selector_insertElem_of_ne _ hxy, hsel]
      | query x =>
        simp only [step]
        have hx := hqs x (by simp)
        have hcoll : HardCollision h₁ st₁ x y ↔ HardCollision h₂ st₂ x y := by
          simp only [HardCollision, hact, hsel, hy_q, hy_r, hx.1, hx.2]
        by_cases hmem : x ∈ st₁.active
        · have hmem2 : x ∈ st₂.active := hact ▸ hmem
          rw [selector_adapt_of_mem _ _ hmem, selector_adapt_of_mem _ _ hmem2, hsel]
        · have hmem2 : x ∉ st₂.active := hact ▸ hmem
          rw [selector_adapt_of_notMem _ _ hmem, selector_adapt_of_notMem _ _ hmem2]
          simp only [hcoll, hsel]
    · intro x hx
      exact hqs x (by simp [hx])

end Papers.arxiv_2107_02866
