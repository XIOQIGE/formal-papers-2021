module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2106_05638.Defs
import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Comparison-Model Core Primitives: Sorting, Binary Search, and Lifting (Section 4)

Implements reusable comparison-model primitives in `FreeM (CompOp n)` with explicit RAM step
accounting:

1. Core operations `cmpAxisM`, `tickM`, `tickN`, and query-model lifts `liftCompToLin` and
   `liftLEToComp`.
2. Comparison sorting (`sortAxisM`) lifted from `Cslib.Query.mergeSort` (`O(m log m)` queries)
   and sorted deduplication (`dedupSortedAxisM`).
3. Binary search (`lowerBoundLtAxisM`, `lowerBoundLeAxisM`, `lowerBoundDescGeAxisM`,
   `lowerBoundDescGtAxisM`) lifted from `Cslib.Query.lowerBoundBy` (`O(log(m + 2))` queries),
   plus compressed rank slot lookup (`slotAxisM`).

## Main definitions

- `cmpAxisM`, `tickM`, `tickN`, `liftCompToLin`, `leOracle`, `liftLEToComp`
- `sortAxisM`, `dedupSortedAxisM`
- `lowerBoundLtAxisM`, `lowerBoundLeAxisM`, `lowerBoundDescGeAxisM`, `lowerBoundDescGtAxisM`
- `slotAxisM`

## Main results

- `eval_liftCompToLin`, `countQueries_liftCompToLin`
- `sortAxisM_perm`, `sortAxisM_sorted`, `sortAxisM_sorted_lt`, `sortAxisM_countQueries_le`
- `dedupSortedAxisM_sorted_lt`, `dedupSortedAxisM_coord_mem`, `dedupSortedAxisM_countQueries_le`
- `lowerBoundLtAxisM_spec`, `lowerBoundLeAxisM_spec`, `lowerBoundDescGeAxisM_spec`,
  `lowerBoundDescGtAxisM_spec`
- `slotAxisM_spec`, `slotAxisM_countQueries_le`
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib Cslib.Query
open scoped List

/-! ### Core comparison, RAM-tick, and lifting primitives -/

/-- Compare two point indices along axis `ax` (`coord ax (σ i) ≤ coord ax (σ j)`). -/
@[expose] def cmpAxisM {n : ℕ} (ax : Axis) (i j : Fin n) : FreeM (CompOp n) Bool :=
  match ax with
  | .x => FreeM.lift (.cmpX i j)
  | .y => FreeM.lift (.cmpY i j)

/-- Charge one internal unit-cost RAM step. -/
@[expose] def tickM {n : ℕ} : FreeM (CompOp n) Unit :=
  FreeM.lift .step

/-- Charge `k` internal unit-cost RAM steps. -/
@[expose] def tickN {n : ℕ} : ℕ → FreeM (CompOp n) Unit
  | 0 => pure ()
  | k + 1 => tickM >>= fun _ ↦ tickN k

/-- Evaluating `cmpAxisM` decides `(σ i).coord ax ≤ (σ j).coord ax`. -/
@[simp] theorem eval_cmpAxisM {n : ℕ} (σ : Fin n → ColoredPoint) (ax : Axis) (i j : Fin n) :
    (cmpAxisM ax i j).eval (compOracle σ) =
      (by classical exact decide ((σ i).coord ax ≤ (σ j).coord ax)) := by
  cases ax <;> rfl

/-- `cmpAxisM` uses exactly `1` query. -/
@[simp] theorem countQueries_cmpAxisM {n : ℕ} (σ : Fin n → ColoredPoint) (ax : Axis)
    (i j : Fin n) :
    (cmpAxisM ax i j).countQueries (compOracle σ) = 1 := by
  cases ax <;> simp [cmpAxisM]

/-- Evaluating `tickM` returns `()`. -/
@[simp] theorem eval_tickM {n : ℕ} (σ : Fin n → ColoredPoint) :
    (tickM (n := n)).eval (compOracle σ) = () := rfl

/-- `tickM` costs `1` step. -/
@[simp] theorem countQueries_tickM {n : ℕ} (σ : Fin n → ColoredPoint) :
    (tickM (n := n)).countQueries (compOracle σ) = 1 := by
  simp [tickM]

/-- Evaluating `tickN k` returns `()`. -/
@[simp] theorem eval_tickN {n : ℕ} (σ : Fin n → ColoredPoint) (k : ℕ) :
    (tickN (n := n) k).eval (compOracle σ) = () := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tickN, ih]

/-- `tickN k` costs exactly `k` steps. -/
@[simp] theorem countQueries_tickN {n : ℕ} (σ : Fin n → ColoredPoint) (k : ℕ) :
    (tickN (n := n) k).countQueries (compOracle σ) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tickN, FreeM.countQueries_bind, countQueries_tickM, ih]
    omega

/-- Lift a comparison-model program into the linear-query model `LinCompOp n`. -/
@[expose] def liftCompToLin {n : ℕ} {α : Type} : FreeM (CompOp n) α → FreeM (LinCompOp n) α
  | .pure a => .pure a
  | .liftBind op cont =>
      match op with
      | .cmpX i j => FreeM.lift (.cmpX i j) >>= fun b ↦ liftCompToLin (cont b)
      | .cmpY i j => FreeM.lift (.cmpY i j) >>= fun b ↦ liftCompToLin (cont b)
      | .step => FreeM.lift .step >>= fun u ↦ liftCompToLin (cont u)

/-- Lifting into `LinCompOp` preserves evaluation semantics. -/
@[simp] theorem eval_liftCompToLin {n : ℕ} {α : Type} (σ : Fin n → ColoredPoint)
    (p : FreeM (CompOp n) α) :
    (liftCompToLin p).eval (linCompOracle σ) = p.eval (compOracle σ) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | cmpX i j =>
      change (FreeM.lift (LinCompOp.cmpX i j) >>= _).eval (linCompOracle σ) =
        (FreeM.lift (CompOp.cmpX i j) >>= cont).eval (compOracle σ)
      simp only [FreeM.eval_liftBind]
      exact ih _
    | cmpY i j =>
      change (FreeM.lift (LinCompOp.cmpY i j) >>= _).eval (linCompOracle σ) =
        (FreeM.lift (CompOp.cmpY i j) >>= cont).eval (compOracle σ)
      simp only [FreeM.eval_liftBind]
      exact ih _
    | step =>
      change (FreeM.lift (LinCompOp.step (n := n)) >>= _).eval (linCompOracle σ) =
        (FreeM.lift (CompOp.step (n := n)) >>= cont).eval (compOracle σ)
      simp only [FreeM.eval_liftBind]
      exact ih _

/-- Lifting into `LinCompOp` preserves exact query count. -/
@[simp] theorem countQueries_liftCompToLin {n : ℕ} {α : Type} (σ : Fin n → ColoredPoint)
    (p : FreeM (CompOp n) α) :
    (liftCompToLin p).countQueries (linCompOracle σ) = p.countQueries (compOracle σ) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | cmpX i j =>
      change (FreeM.lift (LinCompOp.cmpX i j) >>= _).countQueries (linCompOracle σ) =
        (FreeM.lift (CompOp.cmpX i j) >>= cont).countQueries (compOracle σ)
      simp only [FreeM.countQueries_liftBind]
      exact congrArg (1 + ·) (ih _)
    | cmpY i j =>
      change (FreeM.lift (LinCompOp.cmpY i j) >>= _).countQueries (linCompOracle σ) =
        (FreeM.lift (CompOp.cmpY i j) >>= cont).countQueries (compOracle σ)
      simp only [FreeM.countQueries_liftBind]
      exact congrArg (1 + ·) (ih _)
    | step =>
      change (FreeM.lift (LinCompOp.step (n := n)) >>= _).countQueries (linCompOracle σ) =
        (FreeM.lift (CompOp.step (n := n)) >>= cont).countQueries (compOracle σ)
      simp only [FreeM.countQueries_liftBind]
      exact congrArg (1 + ·) (ih _)

/-- Oracle for `LEQuery (Fin n)` comparing coordinates along axis `ax`. -/
@[expose] noncomputable def leOracle {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) :
    {ι : Type} → LEQuery (Fin n) ι → ι
  | _, .le i j => by classical exact decide ((σ i).coord ax ≤ (σ j).coord ax)

/-- Translate a `Cslib.Query.LEQuery (Fin n)` program into `CompOp n` along axis `ax`. -/
@[expose] def liftLEToComp {n : ℕ} {α : Type} (ax : Axis) :
    FreeM (LEQuery (Fin n)) α → FreeM (CompOp n) α
  | .pure a => .pure a
  | .liftBind op cont =>
      match op with
      | .le i j => cmpAxisM ax i j >>= fun b ↦ liftLEToComp ax (cont b)

/-- Evaluating `liftLEToComp ax p` agrees with `p.eval (leOracle ax σ)`. -/
@[simp] theorem eval_liftLEToComp {n : ℕ} {α : Type} (ax : Axis) (σ : Fin n → ColoredPoint)
    (p : FreeM (LEQuery (Fin n)) α) :
    (liftLEToComp ax p).eval (compOracle σ) = p.eval (leOracle ax σ) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le i j =>
      change (cmpAxisM ax i j >>= _).eval (compOracle σ) =
        (FreeM.lift (LEQuery.le i j) >>= cont).eval (leOracle ax σ)
      simp only [FreeM.eval_bind, eval_cmpAxisM]
      exact ih _

/-- `liftLEToComp ax p` makes the exact same number of queries as `p`. -/
@[simp] theorem countQueries_liftLEToComp {n : ℕ} {α : Type} (ax : Axis)
    (σ : Fin n → ColoredPoint) (p : FreeM (LEQuery (Fin n)) α) :
    (liftLEToComp ax p).countQueries (compOracle σ) = p.countQueries (leOracle ax σ) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le i j =>
      change (cmpAxisM ax i j >>= _).countQueries (compOracle σ) =
        (FreeM.lift (LEQuery.le i j) >>= cont).countQueries (leOracle ax σ)
      simp only [FreeM.countQueries_bind, countQueries_cmpAxisM, eval_cmpAxisM]
      exact congrArg (1 + ·) (ih _)

/-! ### Sorting and sorted deduplication -/

/-- Comparison-based merge sort along axis `ax`, lifted from `Cslib.Query.mergeSort`. -/
@[expose] def sortAxisM {n : ℕ} (ax : Axis) (xs : List (Fin n)) :
    FreeM (CompOp n) (List (Fin n)) :=
  liftLEToComp ax (Cslib.Query.mergeSort xs)

/-- `sortAxisM` outputs a permutation of its input list. -/
theorem sortAxisM_perm {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) (xs : List (Fin n)) :
    (sortAxisM ax xs).eval (compOracle σ) ~ xs := by
  simp only [sortAxisM, eval_liftLEToComp]
  exact Cslib.Query.mergeSort_perm (leOracle ax σ) xs

/-- `sortAxisM` preserves list length. -/
theorem sortAxisM_length {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) (xs : List (Fin n)) :
    ((sortAxisM ax xs).eval (compOracle σ)).length = xs.length :=
  (sortAxisM_perm ax σ xs).length_eq

/-- `sortAxisM` sorts its input in nondecreasing order along `ax`. -/
theorem sortAxisM_sorted {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) (xs : List (Fin n)) :
    ((sortAxisM ax xs).eval (compOracle σ)).Pairwise
      (fun i j ↦ (σ i).coord ax ≤ (σ j).coord ax) := by
  classical
  simp only [sortAxisM, eval_liftLEToComp]
  let r : Fin n → Fin n → Prop := fun i j ↦ (σ i).coord ax ≤ (σ j).coord ax
  have : Std.Total r := ⟨fun a b ↦ le_total ((σ a).coord ax) ((σ b).coord ax)⟩
  have : IsTrans (Fin n) r := ⟨fun _ _ _ ↦ le_trans⟩
  refine Cslib.Query.mergeSort_sorted r (leOracle ax σ) (fun a b ↦ ?_) xs
  simp only [leOracle, r]

/-- Under general position, a duplicate-free list sorted by `sortAxisM` is strictly increasing. -/
theorem sortAxisM_sorted_lt {n : ℕ} (ax : Axis) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {xs : List (Fin n)} (hnodup : xs.Nodup) :
    ((sortAxisM ax xs).eval (compOracle σ)).Pairwise
      (fun i j ↦ (σ i).coord ax < (σ j).coord ax) := by
  have hle := sortAxisM_sorted ax σ xs
  have hnd : ((sortAxisM ax xs).eval (compOracle σ)).Nodup :=
    (sortAxisM_perm ax σ xs).nodup_iff.mpr hnodup
  refine (hle.and hnd).imp ?_
  intro i j ⟨hij, hne⟩
  have hσne : σ i ≠ σ j := fun h ↦ hne (hperm.1 h)
  have hne_c : (σ i).coord ax ≠ (σ j).coord ax := by
    have hxy := hgp (σ i) (hperm.mem i) (σ j) (hperm.mem j) hσne
    cases ax
    · exact hxy.1
    · exact hxy.2
  exact lt_of_le_of_ne hij hne_c

/-- `sortAxisM` makes at most `m * ⌈log₂ m⌉` comparisons. -/
theorem sortAxisM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (xs : List (Fin n)) :
    (sortAxisM ax xs).countQueries (compOracle σ) ≤ xs.length * Nat.clog 2 xs.length := by
  simp only [sortAxisM, countQueries_liftLEToComp]
  exact Cslib.Query.mergeSort_countQueries_le (leOracle ax σ) xs

/-- Deduplicate adjacent equal coordinates in a list already sorted along `ax`. -/
@[expose] def dedupSortedAxisM {n : ℕ} (ax : Axis) : List (Fin n) → FreeM (CompOp n) (List (Fin n))
  | [] => pure []
  | [x] => pure [x]
  | x :: y :: rest => do
      let eq ← cmpAxisM ax y x
      let tail ← dedupSortedAxisM ax (y :: rest)
      pure (if eq then tail else x :: tail)

/-- Every element output by `dedupSortedAxisM` comes from the input list. -/
theorem dedupSortedAxisM_subset {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (xs : List (Fin n)) :
    ∀ p ∈ (dedupSortedAxisM ax xs).eval (compOracle σ), p ∈ xs := by
  induction xs with
  | nil => intro p hp; exact hp
  | cons x rest ih =>
    cases rest with
    | nil => intro p hp; exact hp
    | cons y rest' =>
      intro p hp
      simp only [dedupSortedAxisM, FreeM.eval_bind, eval_cmpAxisM, FreeM.eval_pure] at hp
      split_ifs at hp
      · exact List.mem_cons_of_mem x (ih p hp)
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (ih p hp')

/-- `dedupSortedAxisM` does not increase list length. -/
theorem dedupSortedAxisM_length_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (xs : List (Fin n)) :
    ((dedupSortedAxisM ax xs).eval (compOracle σ)).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedupSortedAxisM]
  | cons x rest ih =>
    cases rest with
    | nil => simp [dedupSortedAxisM]
    | cons y rest' =>
      simp only [dedupSortedAxisM, FreeM.eval_bind, eval_cmpAxisM, FreeM.eval_pure]
      split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

/-- On a sorted list, `dedupSortedAxisM` outputs a strictly increasing list along `ax`. -/
theorem dedupSortedAxisM_sorted_lt {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    {xs : List (Fin n)} (hsorted : xs.Pairwise (fun i j ↦ (σ i).coord ax ≤ (σ j).coord ax)) :
    ((dedupSortedAxisM ax xs).eval (compOracle σ)).Pairwise
      (fun i j ↦ (σ i).coord ax < (σ j).coord ax) := by
  induction xs with
  | nil => simp [dedupSortedAxisM]
  | cons x rest ih =>
    cases rest with
    | nil => simp [dedupSortedAxisM]
    | cons y rest' =>
      have htail_sorted := (List.pairwise_cons.mp hsorted).2
      have htail_lt := ih htail_sorted
      simp only [dedupSortedAxisM, FreeM.eval_bind, eval_cmpAxisM, FreeM.eval_pure]
      by_cases hyx : (σ y).coord ax ≤ (σ x).coord ax
      · have hdec : (by classical exact decide ((σ y).coord ax ≤ (σ x).coord ax)) = true := by
          classical exact decide_eq_true hyx
        simp only [hdec, ↓reduceIte]
        exact htail_lt
      · have hdec : (by classical exact decide ((σ y).coord ax ≤ (σ x).coord ax)) = false := by
          classical exact decide_eq_false hyx
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, htail_lt⟩
        have hz_in : z ∈ y :: rest' := dedupSortedAxisM_subset ax σ (y :: rest') z hz
        have hyz : (σ y).coord ax ≤ (σ z).coord ax := by
          rcases List.mem_cons.mp hz_in with rfl | hz'
          · exact le_rfl
          · exact (List.pairwise_cons.mp htail_sorted).1 z hz'
        exact lt_of_lt_of_le (lt_of_not_ge hyx) hyz

/-- On a sorted list, every input coordinate is realized by some element of `dedupSortedAxisM`. -/
theorem dedupSortedAxisM_coord_mem {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    {xs : List (Fin n)} (hsorted : xs.Pairwise (fun i j ↦ (σ i).coord ax ≤ (σ j).coord ax)) :
    ∀ p ∈ xs, ∃ q ∈ (dedupSortedAxisM ax xs).eval (compOracle σ),
      (σ q).coord ax = (σ p).coord ax := by
  induction xs with
  | nil => intro p hp; cases hp
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨p, List.mem_singleton.mpr rfl, rfl⟩
    | cons y rest' =>
      have htail_sorted := (List.pairwise_cons.mp hsorted).2
      have hxy : (σ x).coord ax ≤ (σ y).coord ax :=
        (List.pairwise_cons.mp hsorted).1 y List.mem_cons_self
      intro p hp
      simp only [dedupSortedAxisM, FreeM.eval_bind, eval_cmpAxisM, FreeM.eval_pure]
      by_cases hyx : (σ y).coord ax ≤ (σ x).coord ax
      · have hdec : (by classical exact decide ((σ y).coord ax ≤ (σ x).coord ax)) = true := by
          classical exact decide_eq_true hyx
        simp only [hdec, ↓reduceIte]
        rcases List.mem_cons.mp hp with rfl | hp'
        · obtain ⟨q, hq, hqc⟩ := ih htail_sorted y List.mem_cons_self
          exact ⟨q, hq, hqc.trans (le_antisymm hyx hxy)⟩
        · exact ih htail_sorted p hp'
      · have hdec : (by classical exact decide ((σ y).coord ax ≤ (σ x).coord ax)) = false := by
          classical exact decide_eq_false hyx
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨p, List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hqc⟩ := ih htail_sorted p hp'
          exact ⟨q, List.mem_cons_of_mem x hq, hqc⟩

/-- `dedupSortedAxisM` uses at most `xs.length` queries. -/
theorem dedupSortedAxisM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (xs : List (Fin n)) :
    (dedupSortedAxisM ax xs).countQueries (compOracle σ) ≤ xs.length := by
  induction xs with
  | nil => simp [dedupSortedAxisM]
  | cons x rest ih =>
    cases rest with
    | nil => simp [dedupSortedAxisM]
    | cons y rest' =>
      simp only [dedupSortedAxisM, FreeM.countQueries_bind, countQueries_cmpAxisM,
        FreeM.countQueries_pure, add_zero, List.length_cons] at ih ⊢
      omega

/-! ### Binary search primitives via `Cslib.Query.lowerBoundBy` -/

/-- Binary search in an ascending-sorted array along `ax`: returns the first index `k` with
`(σ pivot).coord ax ≤ (σ arr[k]).coord ax` (or `arr.size` if all elements are `< pivot`). -/
@[expose] def lowerBoundLtAxisM {n : ℕ} (ax : Axis) (arr : Array (Fin n)) (pivot : Fin n) :
    FreeM (CompOp n) ℕ :=
  Cslib.Query.lowerBoundBy
    (fun m ↦ if h : m < arr.size then (! ·) <$> cmpAxisM ax pivot arr[m] else pure false)
    0 arr.size

/-- Binary search in an ascending-sorted array along `ax`: returns the first index `k` with
`(σ pivot).coord ax < (σ arr[k]).coord ax` (or `arr.size` if all elements are `≤ pivot`). -/
@[expose] def lowerBoundLeAxisM {n : ℕ} (ax : Axis) (arr : Array (Fin n)) (pivot : Fin n) :
    FreeM (CompOp n) ℕ :=
  Cslib.Query.lowerBoundBy
    (fun m ↦ if h : m < arr.size then cmpAxisM ax arr[m] pivot else pure false)
    0 arr.size

/-- Binary search in a descending-sorted array along `ax`: returns the first index `k` with
`(σ arr[k]).coord ax < (σ pivot).coord ax` (or `arr.size` if all elements are `≥ pivot`). -/
@[expose] def lowerBoundDescGeAxisM {n : ℕ} (ax : Axis) (arr : Array (Fin n)) (pivot : Fin n) :
    FreeM (CompOp n) ℕ :=
  Cslib.Query.lowerBoundBy
    (fun m ↦ if h : m < arr.size then cmpAxisM ax pivot arr[m] else pure false)
    0 arr.size

/-- Binary search in a descending-sorted array along `ax`: returns the first index `k` with
`(σ arr[k]).coord ax ≤ (σ pivot).coord ax` (or `arr.size` if all elements are `> pivot`). -/
@[expose] def lowerBoundDescGtAxisM {n : ℕ} (ax : Axis) (arr : Array (Fin n)) (pivot : Fin n) :
    FreeM (CompOp n) ℕ :=
  Cslib.Query.lowerBoundBy
    (fun m ↦ if h : m < arr.size then (! ·) <$> cmpAxisM ax arr[m] pivot else pure false)
    0 arr.size

/-- Specification of `lowerBoundLtAxisM` on an ascending-sorted array. -/
theorem lowerBoundLtAxisM_spec {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (pivot : Fin n)
    (hsorted : ∀ i j (hi : i < arr.size) (hj : j < arr.size),
      i ≤ j → (σ arr[i]).coord ax ≤ (σ arr[j]).coord ax) :
    let k := (lowerBoundLtAxisM ax arr pivot).eval (compOracle σ)
    k ≤ arr.size ∧
      (∀ m, m < k → ∃ hm' : m < arr.size, (σ arr[m]).coord ax < (σ pivot).coord ax) ∧
      (∀ m (hm : m < arr.size), k ≤ m → (σ pivot).coord ax ≤ (σ arr[m]).coord ax) := by
  dsimp only
  simp only [lowerBoundLtAxisM, Cslib.Query.eval_lowerBoundBy]
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.size →
      (if h : m' < arr.size then (! ·) <$> cmpAxisM ax pivot arr[m'] else pure false).eval
        (compOracle σ) = true →
      (if h : m < arr.size then (! ·) <$> cmpAxisM ax pivot arr[m] else pure false).eval
        (compOracle σ) = true := by
    intro m m' _ hmm' hm' ht'
    have hm : m < arr.size := lt_of_le_of_lt hmm' hm'
    simp only [hm', hm, ↓reduceDIte, FreeM.eval_map, eval_cmpAxisM, Bool.not_eq_true'] at ht' ⊢
    classical
    have hlt' : (σ arr[m']).coord ax < (σ pivot).coord ax :=
      lt_of_not_ge (of_decide_eq_false ht')
    exact decide_eq_false (not_le.mpr (lt_of_le_of_lt (hsorted m m' hm hm' hmm') hlt'))
  obtain ⟨_, hle, htrue, hfalse⟩ := Cslib.Algorithms.Lean.lowerBound_spec _ hmono
  simp only [Nat.zero_max] at hle
  refine ⟨hle, fun m hm ↦ ?_, fun m hm hkm ↦ ?_⟩
  · have hm' : m < arr.size := lt_of_lt_of_le hm hle
    have ht := htrue m (Nat.zero_le m) hm
    simp only [hm', ↓reduceDIte, FreeM.eval_map, eval_cmpAxisM, Bool.not_eq_true'] at ht
    classical
    exact ⟨hm', lt_of_not_ge (of_decide_eq_false ht)⟩
  · have hf := hfalse m hkm hm
    simp only [hm, ↓reduceDIte, FreeM.eval_map, eval_cmpAxisM, Bool.not_eq_false'] at hf
    classical
    exact of_decide_eq_true hf

/-- Specification of `lowerBoundLeAxisM` on an ascending-sorted array. -/
theorem lowerBoundLeAxisM_spec {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (pivot : Fin n)
    (hsorted : ∀ i j (hi : i < arr.size) (hj : j < arr.size),
      i ≤ j → (σ arr[i]).coord ax ≤ (σ arr[j]).coord ax) :
    let k := (lowerBoundLeAxisM ax arr pivot).eval (compOracle σ)
    k ≤ arr.size ∧
      (∀ m, m < k → ∃ hm' : m < arr.size, (σ arr[m]).coord ax ≤ (σ pivot).coord ax) ∧
      (∀ m (hm : m < arr.size), k ≤ m → (σ pivot).coord ax < (σ arr[m]).coord ax) := by
  dsimp only
  simp only [lowerBoundLeAxisM, Cslib.Query.eval_lowerBoundBy]
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.size →
      (if h : m' < arr.size then cmpAxisM ax arr[m'] pivot else pure false).eval
        (compOracle σ) = true →
      (if h : m < arr.size then cmpAxisM ax arr[m] pivot else pure false).eval
        (compOracle σ) = true := by
    intro m m' _ hmm' hm' ht'
    have hm : m < arr.size := lt_of_le_of_lt hmm' hm'
    simp only [hm', hm, ↓reduceDIte, eval_cmpAxisM] at ht' ⊢
    classical
    exact decide_eq_true (le_trans (hsorted m m' hm hm' hmm') (of_decide_eq_true ht'))
  obtain ⟨_, hle, htrue, hfalse⟩ := Cslib.Algorithms.Lean.lowerBound_spec _ hmono
  simp only [Nat.zero_max] at hle
  refine ⟨hle, fun m hm ↦ ?_, fun m hm hkm ↦ ?_⟩
  · have hm' : m < arr.size := lt_of_lt_of_le hm hle
    have ht := htrue m (Nat.zero_le m) hm
    simp only [hm', ↓reduceDIte, eval_cmpAxisM] at ht
    classical
    exact ⟨hm', of_decide_eq_true ht⟩
  · have hf := hfalse m hkm hm
    simp only [hm, ↓reduceDIte, eval_cmpAxisM] at hf
    classical
    exact lt_of_not_ge (of_decide_eq_false hf)

/-- Specification of `lowerBoundDescGeAxisM` on a descending-sorted array. -/
theorem lowerBoundDescGeAxisM_spec {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (pivot : Fin n)
    (hsorted : ∀ i j (hi : i < arr.size) (hj : j < arr.size),
      i ≤ j → (σ arr[j]).coord ax ≤ (σ arr[i]).coord ax) :
    let k := (lowerBoundDescGeAxisM ax arr pivot).eval (compOracle σ)
    k ≤ arr.size ∧
      (∀ m, m < k → ∃ hm' : m < arr.size, (σ pivot).coord ax ≤ (σ arr[m]).coord ax) ∧
      (∀ m (hm : m < arr.size), k ≤ m → (σ arr[m]).coord ax < (σ pivot).coord ax) := by
  dsimp only
  simp only [lowerBoundDescGeAxisM, Cslib.Query.eval_lowerBoundBy]
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.size →
      (if h : m' < arr.size then cmpAxisM ax pivot arr[m'] else pure false).eval
        (compOracle σ) = true →
      (if h : m < arr.size then cmpAxisM ax pivot arr[m] else pure false).eval
        (compOracle σ) = true := by
    intro m m' _ hmm' hm' ht'
    have hm : m < arr.size := lt_of_le_of_lt hmm' hm'
    simp only [hm', hm, ↓reduceDIte, eval_cmpAxisM] at ht' ⊢
    classical
    exact decide_eq_true (le_trans (of_decide_eq_true ht') (hsorted m m' hm hm' hmm'))
  obtain ⟨_, hle, htrue, hfalse⟩ := Cslib.Algorithms.Lean.lowerBound_spec _ hmono
  simp only [Nat.zero_max] at hle
  refine ⟨hle, fun m hm ↦ ?_, fun m hm hkm ↦ ?_⟩
  · have hm' : m < arr.size := lt_of_lt_of_le hm hle
    have ht := htrue m (Nat.zero_le m) hm
    simp only [hm', ↓reduceDIte, eval_cmpAxisM] at ht
    classical
    exact ⟨hm', of_decide_eq_true ht⟩
  · have hf := hfalse m hkm hm
    simp only [hm, ↓reduceDIte, eval_cmpAxisM] at hf
    classical
    exact lt_of_not_ge (of_decide_eq_false hf)

/-- Specification of `lowerBoundDescGtAxisM` on a descending-sorted array. -/
theorem lowerBoundDescGtAxisM_spec {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (pivot : Fin n)
    (hsorted : ∀ i j (hi : i < arr.size) (hj : j < arr.size),
      i ≤ j → (σ arr[j]).coord ax ≤ (σ arr[i]).coord ax) :
    let k := (lowerBoundDescGtAxisM ax arr pivot).eval (compOracle σ)
    k ≤ arr.size ∧
      (∀ m, m < k → ∃ hm' : m < arr.size, (σ pivot).coord ax < (σ arr[m]).coord ax) ∧
      (∀ m (hm : m < arr.size), k ≤ m → (σ arr[m]).coord ax ≤ (σ pivot).coord ax) := by
  dsimp only
  simp only [lowerBoundDescGtAxisM, Cslib.Query.eval_lowerBoundBy]
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.size →
      (if h : m' < arr.size then (! ·) <$> cmpAxisM ax arr[m'] pivot else pure false).eval
        (compOracle σ) = true →
      (if h : m < arr.size then (! ·) <$> cmpAxisM ax arr[m] pivot else pure false).eval
        (compOracle σ) = true := by
    intro m m' _ hmm' hm' ht'
    have hm : m < arr.size := lt_of_le_of_lt hmm' hm'
    simp only [hm', hm, ↓reduceDIte, FreeM.eval_map, eval_cmpAxisM, Bool.not_eq_true'] at ht' ⊢
    classical
    have hlt' : (σ pivot).coord ax < (σ arr[m']).coord ax :=
      lt_of_not_ge (of_decide_eq_false ht')
    exact decide_eq_false (not_le.mpr (lt_of_lt_of_le hlt' (hsorted m m' hm hm' hmm')))
  obtain ⟨_, hle, htrue, hfalse⟩ := Cslib.Algorithms.Lean.lowerBound_spec _ hmono
  simp only [Nat.zero_max] at hle
  refine ⟨hle, fun m hm ↦ ?_, fun m hm hkm ↦ ?_⟩
  · have hm' : m < arr.size := lt_of_lt_of_le hm hle
    have ht := htrue m (Nat.zero_le m) hm
    simp only [hm', ↓reduceDIte, FreeM.eval_map, eval_cmpAxisM, Bool.not_eq_true'] at ht
    classical
    exact ⟨hm', lt_of_not_ge (of_decide_eq_false ht)⟩
  · have hf := hfalse m hkm hm
    simp only [hm, ↓reduceDIte, FreeM.eval_map, eval_cmpAxisM, Bool.not_eq_false'] at hf
    classical
    exact of_decide_eq_true hf

/-- Query bound for `lowerBoundLtAxisM`. -/
theorem lowerBoundLtAxisM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (pivot : Fin n) :
    (lowerBoundLtAxisM ax arr pivot).countQueries (compOracle σ) ≤ Nat.log 2 arr.size + 1 := by
  have h := Cslib.Query.countQueries_lowerBoundBy_le (compOracle σ)
    (fun m ↦ if h : m < arr.size then (! ·) <$> cmpAxisM ax pivot arr[m] else pure false)
    (c := 1) (lo := 0) (hi := arr.size) (by
      intro m _ hm
      simp [hm])
  simpa [lowerBoundLtAxisM] using h

/-- Query bound for `lowerBoundLeAxisM`. -/
theorem lowerBoundLeAxisM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (pivot : Fin n) :
    (lowerBoundLeAxisM ax arr pivot).countQueries (compOracle σ) ≤ Nat.log 2 arr.size + 1 := by
  have h := Cslib.Query.countQueries_lowerBoundBy_le (compOracle σ)
    (fun m ↦ if h : m < arr.size then cmpAxisM ax arr[m] pivot else pure false)
    (c := 1) (lo := 0) (hi := arr.size) (by
      intro m _ hm
      simp [hm])
  simpa [lowerBoundLeAxisM] using h

/-- Query bound for `lowerBoundDescGeAxisM`. -/
theorem lowerBoundDescGeAxisM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (pivot : Fin n) :
    (lowerBoundDescGeAxisM ax arr pivot).countQueries (compOracle σ) ≤
      Nat.log 2 arr.size + 1 := by
  have h := Cslib.Query.countQueries_lowerBoundBy_le (compOracle σ)
    (fun m ↦ if h : m < arr.size then cmpAxisM ax pivot arr[m] else pure false)
    (c := 1) (lo := 0) (hi := arr.size) (by
      intro m _ hm
      simp [hm])
  simpa [lowerBoundDescGeAxisM] using h

/-- Query bound for `lowerBoundDescGtAxisM`. -/
theorem lowerBoundDescGtAxisM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (pivot : Fin n) :
    (lowerBoundDescGtAxisM ax arr pivot).countQueries (compOracle σ) ≤
      Nat.log 2 arr.size + 1 := by
  have h := Cslib.Query.countQueries_lowerBoundBy_le (compOracle σ)
    (fun m ↦ if h : m < arr.size then (! ·) <$> cmpAxisM ax arr[m] pivot else pure false)
    (c := 1) (lo := 0) (hi := arr.size) (by
      intro m _ hm
      simp [hm])
  simpa [lowerBoundDescGtAxisM] using h

/-- Compressed slot of a point `p` relative to a strictly increasing sorted array `arr`:
`slot = lowerBoundLt + lowerBoundLe ∈ {0, ..., 2 * arr.size}`. -/
@[expose] def slotAxisM {n : ℕ} (ax : Axis) (arr : Array (Fin n)) (p : Fin n) :
    FreeM (CompOp n) ℕ := do
  let lo ← lowerBoundLtAxisM ax arr p
  let hi ← lowerBoundLeAxisM ax arr p
  pure (lo + hi)

/-- Slot order equivalences on a strictly increasing coordinate array. -/
theorem slotAxisM_spec {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (p : Fin n)
    (hstrict : ∀ i j (hi : i < arr.size) (hj : j < arr.size),
      i < j → (σ arr[i]).coord ax < (σ arr[j]).coord ax) :
    let s := (slotAxisM ax arr p).eval (compOracle σ)
    s ≤ 2 * arr.size ∧
      ∀ k (hk : k < arr.size),
        ((σ arr[k]).coord ax < (σ p).coord ax ↔ 2 * k + 1 < s) ∧
        ((σ arr[k]).coord ax ≤ (σ p).coord ax ↔ 2 * k + 1 ≤ s) ∧
        ((σ p).coord ax < (σ arr[k]).coord ax ↔ s < 2 * k + 1) ∧
        ((σ p).coord ax ≤ (σ arr[k]).coord ax ↔ s ≤ 2 * k + 1) := by
  have hsorted : ∀ i j (hi : i < arr.size) (hj : j < arr.size),
      i ≤ j → (σ arr[i]).coord ax ≤ (σ arr[j]).coord ax := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hstrict i j hi hj hlt)
  obtain ⟨hlo_le, hlo_lt, hlo_ge⟩ := lowerBoundLtAxisM_spec ax σ arr p hsorted
  obtain ⟨hhi_le, hhi_le_spec, hhi_gt⟩ := lowerBoundLeAxisM_spec ax σ arr p hsorted
  set lo := (lowerBoundLtAxisM ax arr p).eval (compOracle σ)
  set hi := (lowerBoundLeAxisM ax arr p).eval (compOracle σ)
  have hlo_le_hi : lo ≤ hi := by
    by_contra h
    have hlt : hi < lo := lt_of_not_ge h
    obtain ⟨hhi_sz, h1⟩ := hlo_lt hi hlt
    have h2 := hhi_gt hi hhi_sz le_rfl
    linarith
  have hhi_le_lo1 : hi ≤ lo + 1 := by
    by_contra h
    have h1lt : lo + 1 < hi := lt_of_not_ge h
    obtain ⟨hlo1_sz, hle1⟩ := hhi_le_spec (lo + 1) h1lt
    have hlo_sz : lo < arr.size := by omega
    have hge0 := hlo_ge lo hlo_sz le_rfl
    have hstr := hstrict lo (lo + 1) hlo_sz hlo1_sz (by omega)
    linarith
  simp only [slotAxisM, FreeM.eval_bind, FreeM.eval_pure]
  refine ⟨by omega, fun k hk ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hlt
      have hkl : k < lo := by
        by_contra h; exact absurd (hlo_ge k hk (le_of_not_gt h)) (not_le.mpr hlt)
      omega
    · intro hs
      have hkl : k < lo := by omega
      exact (hlo_lt k hkl).2
  · constructor
    · intro hle
      have hkh : k < hi := by
        by_contra h; exact absurd (hhi_gt k hk (le_of_not_gt h)) (not_lt.mpr hle)
      omega
    · intro hs
      have hkh : k < hi := by omega
      exact (hhi_le_spec k hkh).2
  · constructor
    · intro hlt
      have hhk : hi ≤ k := by
        by_contra h; exact absurd ((hhi_le_spec k (lt_of_not_ge h)).2) (not_le.mpr hlt)
      omega
    · intro hs
      have hhk : hi ≤ k := by omega
      exact hhi_gt k hk hhk
  · constructor
    · intro hle
      have hlk : lo ≤ k := by
        by_contra h; exact absurd ((hlo_lt k (lt_of_not_ge h)).2) (not_lt.mpr hle)
      omega
    · intro hs
      have hlk : lo ≤ k := by omega
      exact hlo_ge k hk hlk

/-- Query bound for `slotAxisM`. -/
theorem slotAxisM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (p : Fin n) :
    (slotAxisM ax arr p).countQueries (compOracle σ) ≤ 2 * (Nat.log 2 arr.size + 1) := by
  simp only [slotAxisM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have h1 := lowerBoundLtAxisM_countQueries_le ax σ arr p
  have h2 := lowerBoundLeAxisM_countQueries_le ax σ arr p
  omega

end Papers.arxiv_2106_05638
