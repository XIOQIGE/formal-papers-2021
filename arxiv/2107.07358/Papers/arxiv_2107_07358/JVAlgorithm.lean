module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Rafail Ostrovsky, Yuval
   Rabani, Leonard J. Schulman, Rakesh Venkat, "A Refined Approximation for Euclidean k-Means",
   arXiv:2107.07358, https://arxiv.org/abs/2107.07358. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07358.RatGeometry
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rational Jain–Vazirani Phase 1 Dual Growth

Implements the deterministic exact-rational Phase 1 dual-growth algorithm (`JV(δ)` Phase 1,
Section 2.1 of `arXiv:2107.07358`, `main.tex:185-204`) as an `n`-step `Nat.iterate` over a
computable state `JVState`, proves that its output satisfies all invariants of `DualGrowthOutput`,
and establishes exact rational denominator and magnitude bounds required for polynomial-time
Turing-machine verification.

## Main definitions

* `Papers.arxiv_2107_07358.JVState`: state of the exact-rational dual-growth process.
* `Papers.arxiv_2107_07358.facBudget`, `facContrib`, `facActiveSlope`, `facOpenTime`,
  `nextEventTime`, `jvInit`, `jvStep`, `jvDualGrowth`: computable Phase 1 dual growth.

## Main results

* `Papers.arxiv_2107_07358.jvDualGrowth_toOutput`: for any nonempty rational demand/facility cost
  matrix and `z > 0`, `jvDualGrowth` produces a valid `DualGrowthOutput`.
* `Papers.arxiv_2107_07358.jvDualGrowth_step_bounds`: exact denominator divisibility
  `q.den ∣ D₀ * (n!)^step` and value bound `0 ≤ q ≤ maxCost + z` at every iteration `step ≤ n`.
-/

public section

namespace Papers.arxiv_2107_07358

/-! ### Exact Rational Phase 1 Dual-Growth State and Transition -/

/-- State of exact-rational Jain–Vazirani Phase 1 dual growth on `n` demands and `M` facilities. -/
@[ext]
public structure JVState where
  /-- Current dual time `t ≥ 0`. -/
  time : ℚ
  /-- Current dual variables `α_j` (length `n`). -/
  alpha : List ℚ
  /-- Active mask for clients (`true` iff still growing; length `n`). -/
  active : List Bool
  /-- Temporarily open mask for facilities (length `M`). -/
  isOpen : List Bool
  /-- Opening time `t_i` of each temporarily open facility (length `M`). -/
  openTime : List ℚ
  /-- Witness open facility index for each frozen client (length `n`). -/
  witness : List ℕ
  deriving DecidableEq

/-- Minimum element of a list of rationals, with a fallback on the empty list. -/
@[expose] public def listMinRat (l : List ℚ) (fallback : ℚ) : ℚ :=
  match l with
  | [] => fallback
  | t₀ :: rest => rest.foldl min t₀

/-- Initial state of Phase 1 dual growth: `t = 0`, all `α_j = 0`, all clients active, no
facilities open. -/
@[expose] public def jvInit (n M : ℕ) : JVState where
  time := 0
  alpha := List.replicate n 0
  active := List.replicate n true
  isOpen := List.replicate M false
  openTime := List.replicate M 0
  witness := List.replicate n 0

/-- Total dual contribution `∑_{j < n} max(0, α_j - c(j, i))` to facility `i`. -/
@[expose] public def facBudget (costs : List (List ℚ)) (alpha : List ℚ) (i : ℕ) : ℚ :=
  (costs.zip alpha).foldl (fun acc p => acc + max 0 (p.2 - p.1.getD i 0)) 0

/-- Projected dual contribution `B_i(t)` to facility `i` if all active clients grow to time `t`. -/
@[expose] public def facContrib (costs : List (List ℚ)) (alpha : List ℚ) (active : List Bool)
    (i : ℕ) (t : ℚ) : ℚ :=
  (costs.zip (alpha.zip active)).foldl
    (fun acc p => acc + max 0 ((if p.2.2 then t else p.2.1) - p.1.getD i 0)) 0

/-- Number of active clients `j` with `c(j, i) ≤ b` (right-derivative slope of `B_i` at `b`). -/
@[expose] public def facActiveSlope (costs : List (List ℚ)) (active : List Bool)
    (i : ℕ) (b : ℚ) : ℕ :=
  (costs.zip active).foldl
    (fun acc p => if p.2 && decide (p.1.getD i 0 ≤ b) then acc + 1 else acc) 0

/-- Exact rational opening time `t_open(i)` of closed facility `i` assuming all currently active
clients keep growing at rate `1`. -/
@[expose] public def facOpenTime (costs : List (List ℚ)) (z : ℚ) (st : JVState) (i : ℕ) : ℚ :=
  let brks : List ℚ :=
    st.time :: ((costs.zip st.active).filter
      (fun p => p.2 && decide (st.time ≤ p.1.getD i 0))).map (fun p => p.1.getD i 0)
  let feas : List ℚ :=
    brks.filter (fun b => decide (facContrib costs st.alpha st.active i b ≤ z))
  let bMax : ℚ := feas.foldl max st.time
  let slope : ℕ := facActiveSlope costs st.active i bMax
  if slope = 0 then st.time
  else bMax + (z - facContrib costs st.alpha st.active i bMax) / (slope : ℚ)

/-- Next event time `t_next`: minimum of opening times of all closed facilities and tight-edge
times `c(j, i) ≥ st.time` between active clients `j` and already-open facilities `i`. -/
@[expose] public def nextEventTime (costs : List (List ℚ)) (M : ℕ) (z : ℚ) (st : JVState) : ℚ :=
  let closedTimes : List ℚ :=
    ((List.range M).filter (fun i => !(st.isOpen.getD i false))).map
      (fun i => facOpenTime costs z st i)
  let edgeTimes : List ℚ :=
    ((costs.zip st.active).filter (fun p => p.2)).flatMap fun p =>
      ((List.range M).filter
        (fun i => st.isOpen.getD i false && decide (st.time ≤ p.1.getD i 0))).map
        (fun i => p.1.getD i 0)
  listMinRat (closedTimes ++ edgeTimes) st.time

/-- One event step of exact-rational Phase 1 dual growth: advance all active clients to
`t_next`, open all newly tight facilities, and freeze all active clients with a tight edge to
any open facility. -/
@[expose] public def jvStep (costs : List (List ℚ)) (M : ℕ) (z : ℚ) (st : JVState) : JVState :=
  if !(st.active.any id) then st
  else
    let tNext := nextEventTime costs M z st
    let alpha1 := (st.alpha.zip st.active).map (fun p => if p.2 then tNext else p.1)
    let isOpen1 := (List.range M).map fun i =>
      st.isOpen.getD i false || decide (z ≤ facBudget costs alpha1 i)
    let openTime1 := (List.range M).map fun i =>
      if st.isOpen.getD i false then st.openTime.getD i 0
      else if decide (z ≤ facBudget costs alpha1 i) then tNext
      else 0
    let findWit (j : ℕ) : Option ℕ :=
      let row := costs.getD j []
      let a := alpha1.getD j 0
      (List.range M).find? (fun i => isOpen1.getD i false && decide (row.getD i 0 ≤ a))
    let active1 := (List.range costs.length).map fun j =>
      if !(st.active.getD j false) then false
      else (findWit j).isNone
    let witness1 := (List.range costs.length).map fun j =>
      if !(st.active.getD j false) then st.witness.getD j 0
      else (findWit j).getD 0
    { time := tNext
      alpha := alpha1
      active := active1
      isOpen := isOpen1
      openTime := openTime1
      witness := witness1 }

/-- Complete Phase 1 dual growth: `costs.length` iterations of `jvStep` starting from `jvInit`. -/
@[expose] public def jvDualGrowth (costs : List (List ℚ)) (M : ℕ) (z : ℚ) : JVState :=
  (jvStep costs M z)^[costs.length] (jvInit costs.length M)

/-- Build the `n × M` rational squared-distance cost matrix from demand list `D` and facility
list `F`. -/
@[expose] public def costMatrix (D F : List RatPoint) : List (List ℚ) :=
  D.map fun x => F.map fun y => ratSqDist x y

/-- On the empty list, `listMinRat` returns the fallback value. -/
public theorem listMinRat_nil (fallback : ℚ) : listMinRat [] fallback = fallback := rfl

/-- On a nonempty list `a :: rest`, `listMinRat` folds `min` from `a`. -/
public theorem listMinRat_cons (a : ℚ) (rest : List ℚ) (fallback : ℚ) :
    listMinRat (a :: rest) fallback = rest.foldl min a := rfl

/-- Field characterizations of the initial dual-growth state `jvInit`. -/
public theorem jvInit_fields (n M : ℕ) :
    (jvInit n M).time = 0 ∧
    (jvInit n M).alpha = List.replicate n 0 ∧
    (jvInit n M).active = List.replicate n true ∧
    (jvInit n M).isOpen = List.replicate M false ∧
    (jvInit n M).openTime = List.replicate M 0 ∧
    (jvInit n M).witness = List.replicate n 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `costMatrix D F` has `D.length` rows. -/
public theorem costMatrix_length (D F : List RatPoint) :
    (costMatrix D F).length = D.length := List.length_map _

/-- Every row of `costMatrix D F` has length `F.length`. -/
public theorem costMatrix_row_length (D F : List RatPoint) (j : Fin (costMatrix D F).length) :
    ((costMatrix D F)[j]).length = F.length := by
  rw [Fin.getElem_fin]; simp [costMatrix]

/-- Every entry (and out-of-bounds default) of `costMatrix D F` is nonnegative. -/
public theorem costMatrix_getD_nonneg (D F : List RatPoint) (j : Fin (costMatrix D F).length)
    (i : ℕ) : 0 ≤ ((costMatrix D F)[j]).getD i 0 := by
  by_cases hi : i < ((costMatrix D F)[j]).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    change 0 ≤ ((costMatrix D F)[j.val]'j.isLt)[i]'hi
    simp only [costMatrix, List.getElem_map]
    exact ratSqDist_nonneg _ _
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]; rfl

/-- Fold-map characterization of `facBudget`. -/
public theorem facBudget_eq_foldl_add (costs : List (List ℚ)) (alpha : List ℚ) (i : ℕ) :
    facBudget costs alpha i =
      ((costs.zip alpha).map fun p => max 0 (p.2 - p.1.getD i 0)).foldl (· + ·) 0 := by
  unfold facBudget; rw [List.foldl_map]

/-- Fold-map characterization of `facContrib`. -/
public theorem facContrib_eq_foldl_add (costs : List (List ℚ)) (alpha : List ℚ)
    (active : List Bool) (i : ℕ) (t : ℚ) :
    facContrib costs alpha active i t =
      ((costs.zip (alpha.zip active)).map fun p =>
        max 0 ((if p.2.2 then t else p.2.1) - p.1.getD i 0)).foldl (· + ·) 0 := by
  unfold facContrib; rw [List.foldl_map]

/-- Filter-length characterization of `facActiveSlope`. -/
public theorem facActiveSlope_eq_filter_length (costs : List (List ℚ)) (active : List Bool)
    (i : ℕ) (b : ℚ) :
    facActiveSlope costs active i b =
      ((costs.zip active).filter fun r => r.2 && decide (r.1.getD i 0 ≤ b)).length := by
  unfold facActiveSlope
  suffices ∀ (l : List (List ℚ × Bool)) (P : List ℚ × Bool → Bool) (init : ℕ),
      l.foldl (fun acc r => if P r then acc + 1 else acc) init = init + (l.filter P).length by
    simpa using this (costs.zip active) (fun r => r.2 && decide (r.1.getD i 0 ≤ b)) 0
  intro l P
  induction l with
  | nil => intro init; simp
  | cons a t ih => intro init; cases hpa : P a <;> simp [hpa, ih]; omega

/-- Branching characterization of `facOpenTime`. -/
public theorem facOpenTime_eq_ite (costs : List (List ℚ)) (z : ℚ) (st : JVState) (i : ℕ) :
    facOpenTime costs z st i =
      let brks := st.time :: ((costs.zip st.active).filter
        (fun p => p.2 && decide (st.time ≤ p.1.getD i 0))).map (fun p => p.1.getD i 0)
      let bMax :=
        (brks.filter (fun b => decide (facContrib costs st.alpha st.active i b ≤ z))).foldl
          max st.time
      let slope := facActiveSlope costs st.active i bMax
      if slope = 0 then st.time
      else bMax + (z - facContrib costs st.alpha st.active i bMax) / (slope : ℚ) := rfl

/-- Iteration characterization of `jvDualGrowth`. -/
public theorem jvDualGrowth_eq_iterate (costs : List (List ℚ)) (M : ℕ) (z : ℚ) :
    jvDualGrowth costs M z = (jvStep costs M z)^[costs.length] (jvInit costs.length M) := rfl

/-! ### Elementary Fold and Denominator Lemmas -/

private theorem foldl_add_rat_init {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a), add_assoc]

private theorem foldl_add_rat_eq_sum {α : Type*} (l : List α) (f : α → ℚ) :
    l.foldl (fun acc a => acc + f a) 0 = ∑ j : Fin l.length, f l[j] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_rat_init, ih]
    exact (Fin.sum_univ_succ fun j : Fin (a :: t).length => f (a :: t)[j]).symm

private theorem foldl_count_init {α : Type*} (l : List α) (p : α → Bool) (init : ℕ) :
    l.foldl (fun acc a => if p a then acc + 1 else acc) init =
      init + l.foldl (fun acc a => if p a then acc + 1 else acc) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    split_ifs
    · rw [ih (init + 1), ih (0 + 1)]; omega
    · exact ih init

private theorem foldl_count_eq_card {α : Type*} (l : List α) (p : α → Bool) :
    l.foldl (fun acc a => if p a then acc + 1 else acc) 0 =
      (Finset.univ.filter (fun j : Fin l.length => p l[j] = true)).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hcard :
        (Finset.univ.filter (fun j : Fin (a :: t).length => p (a :: t)[j] = true)).card =
          (if p a = true then 1 else 0) +
            (Finset.univ.filter (fun j : Fin t.length => p t[j] = true)).card := by
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      exact Fin.sum_univ_succ fun j : Fin (a :: t).length => if p (a :: t)[j] = true then 1 else 0
    rw [hcard]
    split_ifs with h
    · rw [foldl_count_init, ih]
    · rw [ih, zero_add]

private theorem foldl_max_ge_init (l : List ℚ) (init : ℚ) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init a).trans (ih (max init a))

private theorem foldl_max_ge_mem (l : List ℚ) (init : ℚ) {a : ℚ} (ha : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases ha
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · exact (le_max_right init a).trans (foldl_max_ge_init t _)
    · exact ih (max init b) ht

private theorem foldl_max_mem (l : List ℚ) (init : ℚ) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases ih (max init b) with h | h
    · rw [h]
      rcases le_total init b with hle | hle
      · rw [max_eq_right hle]; exact Or.inr List.mem_cons_self
      · rw [max_eq_left hle]; exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem b h)

private theorem foldl_min_le_init_rat (l : List ℚ) (init : ℚ) :
    l.foldl min init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact (ih (min init a)).trans (min_le_left init a)

private theorem foldl_min_le_mem_rat (l : List ℚ) (init : ℚ) {a : ℚ} (ha : a ∈ l) :
    l.foldl min init ≤ a := by
  induction l generalizing init with
  | nil => cases ha
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · exact (foldl_min_le_init_rat t _).trans (min_le_right init a)
    · exact ih (min init b) ht

private theorem foldl_min_mem_rat (l : List ℚ) (init : ℚ) :
    l.foldl min init = init ∨ l.foldl min init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases ih (min init b) with h | h
    · rw [h]
      rcases le_total init b with hle | hle
      · rw [min_eq_left hle]; exact Or.inl rfl
      · rw [min_eq_right hle]; exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem b h)

/-- On any nonempty list `l`, `listMinRat l fallback` belongs to `l`. -/
public theorem listMinRat_mem {l : List ℚ} (hl : l ≠ []) (fallback : ℚ) :
    listMinRat l fallback ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons t₀ rest =>
    dsimp only [listMinRat]
    rcases foldl_min_mem_rat rest t₀ with heq | hmem
    · rw [heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem t₀ hmem

/-- `listMinRat l fallback ≤ a` for every `a ∈ l`. -/
public theorem listMinRat_le {l : List ℚ} {a : ℚ} (ha : a ∈ l) (fallback : ℚ) :
    listMinRat l fallback ≤ a := by
  cases l with
  | nil => cases ha
  | cons t₀ rest =>
    dsimp only [listMinRat]
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact foldl_min_le_init_rat rest a
    · exact foldl_min_le_mem_rat rest t₀ hrest

/-- Core denominator-divisibility criterion: if `(m : ℚ) * q = (k : ℚ)` for `m : ℕ`, `k : ℤ`,
then `q.den ∣ m`. -/
private theorem rat_den_dvd_of_mul_eq_int {q : ℚ} {m : ℕ} {k : ℤ}
    (h : (m : ℚ) * q = (k : ℚ)) : q.den ∣ m := by
  have hmul : (q.den : ℚ) * ((m : ℚ) * q) = (q.den : ℚ) * (k : ℚ) := congrArg _ h
  have hqn : (q.den : ℚ) * q = (q.num : ℚ) := by
    rw [mul_comm]
    exact Rat.mul_den_eq_num q
  have heq_q : ((m : ℤ) * q.num : ℚ) = ((k * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    linear_combination hmul - (m : ℚ) * hqn
  have heq_int : (m : ℤ) * q.num = k * (q.den : ℤ) := by exact_mod_cast heq_q
  have heq_nat : m * q.num.natAbs = k.natAbs * q.den := by
    have := congrArg Int.natAbs heq_int
    simpa [Int.natAbs_mul] using this
  have hdvd : q.den ∣ m * q.num.natAbs := ⟨k.natAbs, by linarith⟩
  exact q.reduced.symm.dvd_of_dvd_mul_right hdvd

/-- Rational denominator divisibility is preserved by addition. -/
public theorem rat_den_add_dvd {a b : ℚ} {D : ℕ} (ha : a.den ∣ D) (hb : b.den ∣ D) :
    (a + b).den ∣ D := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  have ha_mul : (D : ℚ) * a = ((a.num * (ka : ℤ) : ℤ) : ℚ) := by
    have hD : (D : ℚ) = (a.den : ℚ) * (ka : ℚ) := by exact_mod_cast hka
    have hnum := Rat.mul_den_eq_num a
    rw [hD]; push_cast; linear_combination (ka : ℚ) * hnum
  have hb_mul : (D : ℚ) * b = ((b.num * (kb : ℤ) : ℤ) : ℚ) := by
    have hD : (D : ℚ) = (b.den : ℚ) * (kb : ℚ) := by exact_mod_cast hkb
    have hnum := Rat.mul_den_eq_num b
    rw [hD]; push_cast; linear_combination (kb : ℚ) * hnum
  refine rat_den_dvd_of_mul_eq_int (k := a.num * (ka : ℤ) + b.num * (kb : ℤ)) ?_
  rw [mul_add, ha_mul, hb_mul]
  push_cast
  rfl

/-- Rational denominator divisibility is preserved by subtraction. -/
public theorem rat_den_sub_dvd {a b : ℚ} {D : ℕ} (ha : a.den ∣ D) (hb : b.den ∣ D) :
    (a - b).den ∣ D := by
  rw [sub_eq_add_neg]
  exact rat_den_add_dvd ha (by simpa using hb)

/-- Rational denominator divisibility after division by a nonzero natural number `s`. -/
public theorem rat_den_div_nat_dvd {a : ℚ} {D s : ℕ} (ha : a.den ∣ D) (hs : s ≠ 0) :
    (a / (s : ℚ)).den ∣ D * s := by
  obtain ⟨ka, hka⟩ := ha
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  refine rat_den_dvd_of_mul_eq_int (k := a.num * (ka : ℤ)) ?_
  have hD : ((D * s : ℕ) : ℚ) = (a.den : ℚ) * (ka : ℚ) * (s : ℚ) := by
    rw [hka]; push_cast; ring
  have hnum := Rat.mul_den_eq_num a
  rw [hD]
  push_cast
  have hmul : (a.den : ℚ) * (ka : ℚ) * (s : ℚ) * (a / (s : ℚ)) =
      (ka : ℚ) * (a * (a.den : ℚ)) := by
    field_simp [hs0]
  rw [hmul, hnum]
  ring

private theorem rat_den_sum_dvd {ι : Type*} (s : Finset ι) (f : ι → ℚ) {D : ℕ}
    (hf : ∀ i ∈ s, (f i).den ∣ D) : (∑ i ∈ s, f i).den ∣ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rat_den_add_dvd (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Exact Formula Lemmas for `facBudget`, `facContrib`, `facActiveSlope`, `facOpenTime` -/

private theorem facBudget_eq_sum (costs : List (List ℚ)) (alpha : List ℚ)
    (hlen : alpha.length = costs.length) (i : ℕ) :
    facBudget costs alpha i =
      ∑ j : Fin costs.length, max 0 (alpha.getD j.val 0 - (costs[j]).getD i 0) := by
  unfold facBudget
  rw [foldl_add_rat_eq_sum]
  have hzl : (costs.zip alpha).length = costs.length := by simp [hlen]
  refine Finset.sum_bij (fun (j : Fin (costs.zip alpha).length) _ => ⟨j.val, hzl ▸ j.isLt⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin costs.length → ℕ) h))
    (fun b _ => ⟨⟨b.val, hzl.symm ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ => ?_)
  have hj_a : j.val < alpha.length := by omega
  simp only [Fin.getElem_fin, List.getElem_zip, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj_a, Option.getD_some]

private theorem facContrib_eq_sum (costs : List (List ℚ)) (alpha : List ℚ) (active : List Bool)
    (h1 : alpha.length = costs.length) (h2 : active.length = costs.length) (i : ℕ) (t : ℚ) :
    facContrib costs alpha active i t =
      ∑ j : Fin costs.length,
        max 0 ((if active.getD j.val false then t else alpha.getD j.val 0) -
          (costs[j]).getD i 0) := by
  unfold facContrib
  rw [foldl_add_rat_eq_sum]
  have hzl : (costs.zip (alpha.zip active)).length = costs.length := by simp [h1, h2]
  refine Finset.sum_bij
    (fun (j : Fin (costs.zip (alpha.zip active)).length) _ => ⟨j.val, hzl ▸ j.isLt⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin costs.length → ℕ) h))
    (fun b _ => ⟨⟨b.val, hzl.symm ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ => ?_)
  have hj_a : j.val < alpha.length := by omega
  have hj_act : j.val < active.length := by omega
  simp only [Fin.getElem_fin, List.getElem_zip, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj_a, List.getElem?_eq_getElem hj_act, Option.getD_some]

private theorem facActiveSlope_eq_card (costs : List (List ℚ)) (active : List Bool)
    (h2 : active.length = costs.length) (i : ℕ) (b : ℚ) :
    facActiveSlope costs active i b =
      (Finset.univ.filter (fun j : Fin costs.length =>
        active.getD j.val false = true ∧ (costs[j]).getD i 0 ≤ b)).card := by
  unfold facActiveSlope
  rw [foldl_count_eq_card]
  have hzl : (costs.zip active).length = costs.length := by simp [h2]
  refine Finset.card_bij (fun (j : Fin (costs.zip active).length) _ => ⟨j.val, hzl ▸ j.isLt⟩)
    ?_ (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin costs.length → ℕ) h)) ?_
  · intro j hj
    have hj_act : j.val < active.length := by omega
    have hpred := (Finset.mem_filter.mp hj).2
    simp only [Fin.getElem_fin, List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq] at hpred
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hpred.2⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_act] using hpred.1
  · intro j hj
    have hj_z : j.val < (costs.zip active).length := hzl.symm ▸ j.isLt
    have hj_act : j.val < active.length := h2.symm ▸ j.isLt
    have hpred := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val, hj_z⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    simp only [Fin.getElem_fin, List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, hpred.2⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_act] using hpred.1

private theorem facContrib_mono (costs : List (List ℚ)) (alpha : List ℚ) (active : List Bool)
    (h1 : alpha.length = costs.length) (h2 : active.length = costs.length) (i : ℕ)
    {t₁ t₂ : ℚ} (hle : t₁ ≤ t₂) :
    facContrib costs alpha active i t₁ ≤ facContrib costs alpha active i t₂ := by
  rw [facContrib_eq_sum costs alpha active h1 h2, facContrib_eq_sum costs alpha active h1 h2]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact max_le_max_left 0 (by linarith)
  · exact le_rfl

/-- Exact root properties of `facOpenTime`. -/
private theorem facOpenTime_spec (costs : List (List ℚ)) (z maxCost : ℚ) (st : JVState) (i : ℕ)
    (h1 : st.alpha.length = costs.length) (h2 : st.active.length = costs.length)
    (hact : ∃ j : Fin costs.length, st.active.getD j.val false = true)
    (hcur : facContrib costs st.alpha st.active i st.time ≤ z)
    (hmax : ∀ j : Fin costs.length, (costs[j]).getD i 0 ≤ maxCost)
    {D : ℕ} (ht_den : st.time.den ∣ D) (hz_den : z.den ∣ D)
    (hα_den : ∀ j : Fin costs.length, (st.alpha.getD j.val 0).den ∣ D)
    (hc_den : ∀ j : Fin costs.length, ((costs[j]).getD i 0).den ∣ D) :
    let tStar := facOpenTime costs z st i
    st.time ≤ tStar ∧
    facContrib costs st.alpha st.active i tStar = z ∧
    tStar ≤ maxCost + z ∧
    (∃ j : Fin costs.length, st.active.getD j.val false = true ∧ (costs[j]).getD i 0 ≤ tStar) ∧
    tStar.den ∣ D * Nat.factorial costs.length := by
  classical
  dsimp only [facOpenTime]
  set brks : List ℚ :=
    st.time :: ((costs.zip st.active).filter
      (fun p => p.2 && decide (st.time ≤ p.1.getD i 0))).map (fun p => p.1.getD i 0)
  set feas : List ℚ :=
    brks.filter (fun b => decide (facContrib costs st.alpha st.active i b ≤ z))
  set bMax : ℚ := feas.foldl max st.time
  set slope : ℕ := facActiveSlope costs st.active i bMax
  have hbrks_mem : ∀ j : Fin costs.length,
      st.active.getD j.val false = true → st.time ≤ (costs[j]).getD i 0 →
      (costs[j]).getD i 0 ∈ brks := by
    intro j hj hle
    apply List.mem_cons_of_mem
    refine List.mem_map.mpr ⟨(costs[j], true),
      List.mem_filter.mpr ⟨?_, by simp only [Bool.true_and, decide_eq_true_eq]; exact hle⟩, rfl⟩
    have hj_z : j.val < (costs.zip st.active).length := by simp [h2]
    have hj_act : j.val < st.active.length := h2.symm ▸ j.isLt
    have hget : (costs.zip st.active)[j.val]'hj_z = (costs[j], true) := by
      simp only [List.getElem_zip]
      congr 1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_act] using hj
    rw [← hget]
    exact List.getElem_mem hj_z
  have hbMax_ge : st.time ≤ bMax := foldl_max_ge_init feas st.time
  have hbMax_mem_or : bMax = st.time ∨ bMax ∈ feas := foldl_max_mem feas st.time
  have hbMax_feas : facContrib costs st.alpha st.active i bMax ≤ z := by
    rcases hbMax_mem_or with heq | hmem
    · rw [heq]; exact hcur
    · exact of_decide_eq_true (List.mem_filter.mp hmem).2
  have hbMax_max : ∀ b ∈ brks, facContrib costs st.alpha st.active i b ≤ z → b ≤ bMax := by
    intro b hb hfb
    exact foldl_max_ge_mem feas st.time (List.mem_filter.mpr ⟨hb, decide_eq_true hfb⟩)
  have hbMax_den : bMax.den ∣ D := by
    rcases hbMax_mem_or with heq | hmem
    · rw [heq]; exact ht_den
    · have hmem_b := (List.mem_filter.mp hmem).1
      rcases List.mem_cons.mp hmem_b with heq | hmap
      · rw [heq]; exact ht_den
      · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmap
        have hp_zip := (List.mem_filter.mp hp).1
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hp_zip
        have hk_c : k < costs.length := by simpa only [List.length_zip, h2, min_self] using hk
        have h1' : p.1 = costs[k]'hk_c := by
          have := congrArg Prod.fst hget
          simpa [List.getElem_zip] using this.symm
        rw [← hpeq, h1']
        exact hc_den ⟨k, hk_c⟩
  have hslope_eq : slope =
      (Finset.univ.filter (fun j : Fin costs.length =>
        st.active.getD j.val false = true ∧ (costs[j]).getD i 0 ≤ bMax)).card :=
    facActiveSlope_eq_card costs st.active h2 i bMax
  have hslope_pos : 1 ≤ slope := by
    by_contra h0
    have hzero : slope = 0 := by omega
    rw [hslope_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    let actFin : Finset (Fin costs.length) :=
      Finset.univ.filter (fun j => st.active.getD j.val false = true)
    have hact_ne : actFin.Nonempty := by
      obtain ⟨j, hj⟩ := hact
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image actFin (fun j => (costs[j]).getD i 0) hact_ne
    have hj₀_act : st.active.getD j₀.val false = true := (Finset.mem_filter.mp hj₀).2
    have hgt : bMax < (costs[j₀]).getD i 0 := by
      by_contra hle; push Not at hle
      exact hzero (Finset.mem_univ j₀) ⟨hj₀_act, hle⟩
    set b' := (costs[j₀]).getD i 0
    have hb'_mem : b' ∈ brks := hbrks_mem j₀ hj₀_act (hbMax_ge.trans hgt.le)
    have hBeq : facContrib costs st.alpha st.active i b' =
        facContrib costs st.alpha st.active i bMax := by
      rw [facContrib_eq_sum _ _ _ h1 h2, facContrib_eq_sum _ _ _ h1 h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : st.active.getD j.val false = true
      · simp only [hj, ↓reduceIte]
        have hle1 : b' ≤ (costs[j]).getD i 0 :=
          hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      · simp only [hj, Bool.false_eq_true, ↓reduceIte]
    have hb'_le : b' ≤ bMax := hbMax_max b' hb'_mem (hBeq ▸ hbMax_feas)
    linarith
  have hslope_ne : slope ≠ 0 := by omega
  have hslope_le : slope ≤ costs.length := by
    rw [hslope_eq]
    exact (Finset.card_le_univ _).trans (by simp)
  simp only [hslope_ne, ↓reduceIte]
  set tStar : ℚ := bMax + (z - facContrib costs st.alpha st.active i bMax) / (slope : ℚ)
  have hslope_q_pos : (0 : ℚ) < (slope : ℚ) := by exact_mod_cast hslope_pos
  have htStar_ge_bMax : bMax ≤ tStar := by
    have hnn : 0 ≤ (z - facContrib costs st.alpha st.active i bMax) / (slope : ℚ) :=
      div_nonneg (by linarith) hslope_q_pos.le
    linarith
  have hlin : ∀ t : ℚ, bMax ≤ t →
      (∀ j : Fin costs.length, st.active.getD j.val false = true →
        bMax < (costs[j]).getD i 0 → t ≤ (costs[j]).getD i 0) →
      facContrib costs st.alpha st.active i t =
        facContrib costs st.alpha st.active i bMax + (slope : ℚ) * (t - bMax) := by
    intro t ht hnc
    rw [facContrib_eq_sum _ _ _ h1 h2, facContrib_eq_sum _ _ _ h1 h2]
    let S_act := Finset.univ.filter (fun j : Fin costs.length =>
      st.active.getD j.val false = true ∧ (costs[j]).getD i 0 ≤ bMax)
    have hterm : ∀ j : Fin costs.length,
        max 0 ((if st.active.getD j.val false then t else st.alpha.getD j.val 0) -
          (costs[j]).getD i 0) =
        max 0 ((if st.active.getD j.val false then bMax else st.alpha.getD j.val 0) -
          (costs[j]).getD i 0) + (if j ∈ S_act then t - bMax else 0) := by
      intro j
      by_cases hj : st.active.getD j.val false = true
      · simp only [hj, ↓reduceIte]
        by_cases hle : (costs[j]).getD i 0 ≤ bMax
        · have hmem : j ∈ S_act := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hle⟩
          simp only [hmem, ↓reduceIte]
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · have hnotmem : j ∉ S_act := fun hm => hle (Finset.mem_filter.mp hm).2.2
          simp only [hnotmem, ↓reduceIte, add_zero]
          have hge_t := hnc j hj (lt_of_not_ge hle)
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      · have hnotmem : j ∉ S_act := fun hm => hj (Finset.mem_filter.mp hm).2.1
        simp only [hj, hnotmem, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hslope_eq]
  have hno_cross : ∀ j : Fin costs.length,
      st.active.getD j.val false = true → bMax < (costs[j]).getD i 0 →
      tStar < (costs[j]).getD i 0 := by
    by_contra hnot
    push Not at hnot
    let cross : Finset (Fin costs.length) :=
      Finset.univ.filter (fun j => st.active.getD j.val false = true ∧ bMax < (costs[j]).getD i 0)
    have hcross_ne : cross.Nonempty := by
      obtain ⟨j, hj, hgt, _⟩ := hnot
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hgt⟩⟩
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image cross (fun j => (costs[j]).getD i 0) hcross_ne
    have hj₀_spec := (Finset.mem_filter.mp hj₀).2
    set b' := (costs[j₀]).getD i 0
    have hb'_le_tStar : b' ≤ tStar := by
      obtain ⟨j, hj, hgt, hle⟩ := hnot
      exact (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hgt⟩)).trans hle
    have hBb' : facContrib costs st.alpha st.active i b' =
        facContrib costs st.alpha st.active i bMax + (slope : ℚ) * (b' - bMax) :=
      hlin b' hj₀_spec.2.le fun j hj hgt => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj,
        hgt⟩)
    have hBb'_le : facContrib costs st.alpha st.active i b' ≤ z := by
      rw [hBb']
      have h1' : (slope : ℚ) * (b' - bMax) ≤ (slope : ℚ) * (tStar - bMax) :=
        mul_le_mul_of_nonneg_left (by linarith) hslope_q_pos.le
      have h2' : (slope : ℚ) * (tStar - bMax) =
          z - facContrib costs st.alpha st.active i bMax := by
        dsimp only [tStar]; field_simp [hslope_q_pos.ne']; ring
      linarith
    have hb'_le : b' ≤ bMax :=
      hbMax_max b' (hbrks_mem j₀ hj₀_spec.1 (hbMax_ge.trans hj₀_spec.2.le)) hBb'_le
    linarith [hj₀_spec.2]
  have hBtStar : facContrib costs st.alpha st.active i tStar = z := by
    rw [hlin tStar htStar_ge_bMax fun j hj hgt => (hno_cross j hj hgt).le]
    dsimp only [tStar]; field_simp [hslope_q_pos.ne']; ring
  have htStar_le_max : tStar ≤ maxCost + z := by
    by_contra hgt
    push Not at hgt
    obtain ⟨j₀, hj₀⟩ := hact
    have hterm_ge : z < max 0 ((if st.active.getD j₀.val false then tStar else
        st.alpha.getD j₀.val 0) - (costs[j₀]).getD i 0) := by
      simp only [hj₀, ↓reduceIte]
      exact lt_of_lt_of_le (by linarith [hmax j₀]) (le_max_right _ _)
    have hsum_gt : z < facContrib costs st.alpha st.active i tStar := by
      rw [facContrib_eq_sum _ _ _ h1 h2]
      have hle_sum := Finset.single_le_sum (f := fun j : Fin costs.length =>
        max 0 ((if st.active.getD j.val false then tStar else st.alpha.getD j.val 0) -
          (costs[j]).getD i 0)) (fun _ _ => le_max_left _ _) (Finset.mem_univ j₀)
      linarith
    linarith
  have hex_act : ∃ j : Fin costs.length,
      st.active.getD j.val false = true ∧ (costs[j]).getD i 0 ≤ tStar := by
    have hne : (Finset.univ.filter (fun j : Fin costs.length =>
        st.active.getD j.val false = true ∧ (costs[j]).getD i 0 ≤ bMax)).Nonempty :=
      Finset.card_pos.mp (hslope_eq ▸ hslope_pos)
    obtain ⟨j, hj⟩ := hne
    have hspec := (Finset.mem_filter.mp hj).2
    exact ⟨j, hspec.1, hspec.2.trans htStar_ge_bMax⟩
  have htStar_den : tStar.den ∣ D * Nat.factorial costs.length := by
    have hB_den : (facContrib costs st.alpha st.active i bMax).den ∣ D := by
      rw [facContrib_eq_sum _ _ _ h1 h2]
      refine rat_den_sum_dvd Finset.univ _ fun j _ => ?_
      by_cases hm : 0 ≤ (if st.active.getD j.val false then bMax else st.alpha.getD j.val 0) -
          (costs[j]).getD i 0
      · rw [max_eq_right hm]
        split_ifs
        · exact rat_den_sub_dvd hbMax_den (hc_den j)
        · exact rat_den_sub_dvd (hα_den j) (hc_den j)
      · rw [max_eq_left (le_of_not_ge hm)]
        simp
    have hsub_den : (z - facContrib costs st.alpha st.active i bMax).den ∣ D :=
      rat_den_sub_dvd hz_den hB_den
    have hdiv_den : ((z - facContrib costs st.alpha st.active i bMax) / (slope : ℚ)).den ∣
        D * slope := rat_den_div_nat_dvd hsub_den hslope_ne
    have hfac_dvd : slope ∣ Nat.factorial costs.length :=
      Nat.dvd_factorial hslope_pos hslope_le
    have hdiv_den' : ((z - facContrib costs st.alpha st.active i bMax) / (slope : ℚ)).den ∣
        D * Nat.factorial costs.length :=
      hdiv_den.trans (Nat.mul_dvd_mul_left D hfac_dvd)
    exact rat_den_add_dvd (hbMax_den.trans (Nat.dvd_mul_right D _)) hdiv_den'
  exact ⟨hbMax_ge.trans htStar_ge_bMax, hBtStar, htStar_le_max, hex_act, htStar_den⟩

/-! ### Phase 1 Step Invariant and `DualGrowthOutput` Construction -/

private structure JVInv (costs : List (List ℚ)) (M : ℕ) (z maxCost : ℚ) (D₀ step : ℕ)
    (st : JVState) : Prop where
  alpha_len : st.alpha.length = costs.length
  active_len : st.active.length = costs.length
  isOpen_len : st.isOpen.length = M
  openTime_len : st.openTime.length = M
  witness_len : st.witness.length = costs.length
  witness_lt : ∀ j : Fin costs.length, st.witness.getD j.val 0 < M
  time_nonneg : 0 ≤ st.time
  time_le_max : st.time ≤ maxCost + z
  alpha_nonneg : ∀ j : Fin costs.length, 0 ≤ st.alpha.getD j.val 0
  alpha_le_time : ∀ j : Fin costs.length, st.alpha.getD j.val 0 ≤ st.time
  alpha_active : ∀ j : Fin costs.length, st.active.getD j.val false = true →
    st.alpha.getD j.val 0 = st.time
  dual_le : ∀ i : Fin M, facBudget costs st.alpha i.val ≤ z
  open_tight : ∀ i : Fin M, st.isOpen.getD i.val false = true →
    facBudget costs st.alpha i.val = z
  openTime_nonneg : ∀ i : Fin M, 0 ≤ st.openTime.getD i.val 0
  openTime_le_time : ∀ i : Fin M, st.openTime.getD i.val 0 ≤ st.time
  open_blocks_active : ∀ i : Fin M, st.isOpen.getD i.val false = true →
    ∀ j : Fin costs.length, st.active.getD j.val false = true →
    st.time < (costs[j]).getD i.val 0
  openTime_ge : ∀ i : Fin M, st.isOpen.getD i.val false = true →
    ∀ j : Fin costs.length, (costs[j]).getD i.val 0 < st.alpha.getD j.val 0 →
    st.alpha.getD j.val 0 ≤ st.openTime.getD i.val 0
  frozen_witness : ∀ j : Fin costs.length, st.active.getD j.val false = false →
    st.witness.getD j.val 0 < M ∧
    st.isOpen.getD (st.witness.getD j.val 0) false = true ∧
    (costs[j]).getD (st.witness.getD j.val 0) 0 ≤ st.alpha.getD j.val 0 ∧
    st.openTime.getD (st.witness.getD j.val 0) 0 ≤ st.alpha.getD j.val 0
  active_count_le :
    (Finset.univ.filter (fun j : Fin costs.length => st.active.getD j.val false = true)).card +
      step ≤ costs.length ∨
    (Finset.univ.filter (fun j : Fin costs.length => st.active.getD j.val false = true)).card = 0
  time_den : st.time.den ∣ D₀ * (Nat.factorial costs.length) ^ step
  alpha_den : ∀ j : Fin costs.length,
    (st.alpha.getD j.val 0).den ∣ D₀ * (Nat.factorial costs.length) ^ step
  openTime_den : ∀ i : Fin M,
    (st.openTime.getD i.val 0).den ∣ D₀ * (Nat.factorial costs.length) ^ step

private theorem jvInit_valid (costs : List (List ℚ)) (M : ℕ) (hM : 1 ≤ M)
    (z maxCost : ℚ) (D₀ : ℕ) (hz : 0 < z) (hmax : 0 ≤ maxCost)
    (hcosts_nn : ∀ j : Fin costs.length, ∀ i : Fin M, 0 ≤ (costs[j]).getD i.val 0) :
    JVInv costs M z maxCost D₀ 0 (jvInit costs.length M) where
  alpha_len := by simp [jvInit]
  active_len := by simp [jvInit]
  isOpen_len := by simp [jvInit]
  openTime_len := by simp [jvInit]
  witness_len := by simp [jvInit]
  witness_lt := fun j => by
    simp only [jvInit, List.getD_eq_getElem?_getD, List.getElem?_replicate, j.isLt, ↓reduceIte,
      Option.getD_some]
    omega
  time_nonneg := le_rfl
  time_le_max := by dsimp [jvInit]; linarith
  alpha_nonneg := fun j => by simp [jvInit, List.getD_eq_getElem?_getD, j.isLt]
  alpha_le_time := fun j => by simp [jvInit, List.getD_eq_getElem?_getD, j.isLt]
  alpha_active := fun j _ => by simp [jvInit, List.getD_eq_getElem?_getD, j.isLt]
  dual_le := fun i => by
    rw [facBudget_eq_sum _ _ (by simp [jvInit])]
    have h0 : ∑ j : Fin costs.length,
        max 0 ((List.replicate costs.length (0 : ℚ)).getD j.val 0 - (costs[j]).getD i.val 0) =
        0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hget : (List.replicate costs.length (0 : ℚ)).getD j.val 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, j.isLt]
      rw [hget, zero_sub, max_eq_left (by linarith [hcosts_nn j i])]
    dsimp only [jvInit]
    rw [h0]
    exact hz.le
  open_tight := fun i hi => by simp [jvInit, List.getD_eq_getElem?_getD, i.isLt] at hi
  openTime_nonneg := fun i => by simp [jvInit, List.getD_eq_getElem?_getD, i.isLt]
  openTime_le_time := fun i => by simp [jvInit, List.getD_eq_getElem?_getD, i.isLt]
  open_blocks_active := fun i hi => by simp [jvInit, List.getD_eq_getElem?_getD, i.isLt] at hi
  openTime_ge := fun i hi => by simp [jvInit, List.getD_eq_getElem?_getD, i.isLt] at hi
  frozen_witness := fun j hj => by simp [jvInit, List.getD_eq_getElem?_getD, j.isLt] at hj
  active_count_le := Or.inl (by
    have hle := Finset.card_le_univ (Finset.univ.filter
      (fun j : Fin costs.length => (jvInit costs.length M).active.getD j.val false = true))
    simpa using hle)
  time_den := by simp [jvInit]
  alpha_den := fun j => by simp [jvInit, List.getD_eq_getElem?_getD, j.isLt]
  openTime_den := fun i => by simp [jvInit, List.getD_eq_getElem?_getD, i.isLt]

private theorem jvStep_preserves_valid (costs : List (List ℚ)) (M : ℕ) (hM : 1 ≤ M)
    (z maxCost : ℚ) (D₀ step : ℕ) (st : JVState)
    (hz : 0 < z)
    (hcosts_le : ∀ j : Fin costs.length, ∀ i : Fin M, (costs[j]).getD i.val 0 ≤ maxCost)
    (hz_den : z.den ∣ D₀)
    (hcosts_den : ∀ j : Fin costs.length, ∀ i : Fin M, ((costs[j]).getD i.val 0).den ∣ D₀)
    (hinv : JVInv costs M z maxCost D₀ step st) :
    JVInv costs M z maxCost D₀ (step + 1) (jvStep costs M z st) := by
  classical
  have hfac_dvd : D₀ * (Nat.factorial costs.length) ^ step ∣
      D₀ * (Nat.factorial costs.length) ^ (step + 1) := by
    rw [pow_succ, ← mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hD0_dvd : D₀ ∣ D₀ * (Nat.factorial costs.length) ^ step := Nat.dvd_mul_right _ _
  unfold jvStep
  by_cases hany : st.active.any id = true
  · simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hex_act : ∃ j : Fin costs.length, st.active.getD j.val false = true := by
      obtain ⟨b, hb, hid⟩ := List.any_eq_true.mp hany
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hb
      have hk_c : k < costs.length := hinv.active_len ▸ hk
      refine ⟨⟨k, hk_c⟩, ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hget]
      exact hid
    have hcontrib_cur : ∀ i : ℕ,
        facContrib costs st.alpha st.active i st.time = facBudget costs st.alpha i := by
      intro i
      rw [facContrib_eq_sum _ _ _ hinv.alpha_len hinv.active_len,
        facBudget_eq_sum _ _ hinv.alpha_len]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : st.active.getD j.val false = true
      · simp only [hj, ↓reduceIte, hinv.alpha_active j hj]
      · simp only [hj, Bool.false_eq_true, ↓reduceIte]
    set tNext := nextEventTime costs M z st
    set closedTimes : List ℚ :=
      ((List.range M).filter (fun i => !(st.isOpen.getD i false))).map
        (fun i => facOpenTime costs z st i)
    set edgeTimes : List ℚ :=
      ((costs.zip st.active).filter (fun p => p.2)).flatMap fun p =>
        ((List.range M).filter
          (fun i => st.isOpen.getD i false && decide (st.time ≤ p.1.getD i 0))).map
          (fun i => p.1.getD i 0)
    have htNext_def : tNext = listMinRat (closedTimes ++ edgeTimes) st.time := rfl
    have hmem_edge : ∀ (i : Fin M) (j : Fin costs.length), st.isOpen.getD i.val false = true →
        st.active.getD j.val false = true → (costs[j]).getD i.val 0 ∈ edgeTimes := by
      intro i j hi hj
      refine List.mem_flatMap.mpr ⟨(costs[j], true), List.mem_filter.mpr ⟨?_, rfl⟩,
        List.mem_map.mpr ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, by
          simp only [hi, Bool.true_and, decide_eq_true_eq]
          exact (hinv.open_blocks_active i hi j hj).le⟩, rfl⟩⟩
      have hj_z : j.val < (costs.zip st.active).length := by simp [hinv.active_len]
      have hj_act : j.val < st.active.length := hinv.active_len.symm ▸ j.isLt
      have hget : (costs.zip st.active)[j.val]'hj_z = (costs[j], true) := by
        simp only [List.getElem_zip]; congr 1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_act] using hj
      rw [← hget]; exact List.getElem_mem hj_z
    have hcands_ne : closedTimes ++ edgeTimes ≠ [] := by
      by_cases hclosed : ∃ i : Fin M, st.isOpen.getD i.val false = false
      · obtain ⟨i, hi⟩ := hclosed
        intro hnil
        have hmem : facOpenTime costs z st i.val ∈ closedTimes ++ edgeTimes :=
          List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr
            ⟨List.mem_range.mpr i.isLt, by simp only [hi, Bool.not_false]⟩))
        rw [hnil] at hmem; cases hmem
      · push Not at hclosed
        obtain ⟨j₀, hj₀⟩ := hex_act
        let i₀ : Fin M := ⟨0, by omega⟩
        have hi₀ : st.isOpen.getD i₀.val false = true :=
          Bool.eq_true_of_not_eq_false (hclosed i₀)
        intro hnil
        have hmem := List.mem_append_right closedTimes (hmem_edge i₀ j₀ hi₀ hj₀)
        rw [hnil] at hmem; cases hmem
    have htNext_mem : tNext ∈ closedTimes ++ edgeTimes :=
      htNext_def ▸ listMinRat_mem hcands_ne st.time
    have htNext_le : ∀ t ∈ closedTimes ++ edgeTimes, tNext ≤ t := fun t ht =>
      htNext_def ▸ listMinRat_le ht st.time
    have hopen_spec : ∀ i : Fin M,
        st.time ≤ facOpenTime costs z st i.val ∧
        facContrib costs st.alpha st.active i.val (facOpenTime costs z st i.val) = z ∧
        facOpenTime costs z st i.val ≤ maxCost + z ∧
        (∃ j : Fin costs.length, st.active.getD j.val false = true ∧
          (costs[j]).getD i.val 0 ≤ facOpenTime costs z st i.val) ∧
        (facOpenTime costs z st i.val).den ∣
          (D₀ * (Nat.factorial costs.length) ^ step) * Nat.factorial costs.length := by
      intro i
      exact facOpenTime_spec costs z maxCost st i.val hinv.alpha_len hinv.active_len hex_act
        (hcontrib_cur i.val ▸ hinv.dual_le i) (fun j => hcosts_le j i)
        hinv.time_den (hz_den.trans hD0_dvd) hinv.alpha_den
        (fun j => (hcosts_den j i).trans hD0_dvd)
    have htNext_ge : st.time ≤ tNext := by
      rcases List.mem_append.mp htNext_mem with hc | he
      · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hc
        have hi_lt : i < M := List.mem_range.mp (List.mem_filter.mp hi).1
        rw [← heq]
        exact (hopen_spec ⟨i, hi_lt⟩).1
      · obtain ⟨p, _, hmap⟩ := List.mem_flatMap.mp he
        obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmap
        have hspec := (List.mem_filter.mp hi).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
        rw [← heq]
        exact hspec.2
    have htNext_le_max : tNext ≤ maxCost + z := by
      rcases List.mem_append.mp htNext_mem with hc | he
      · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hc
        have hi_lt : i < M := List.mem_range.mp (List.mem_filter.mp hi).1
        rw [← heq]
        exact (hopen_spec ⟨i, hi_lt⟩).2.2.1
      · obtain ⟨p, hp, hmap⟩ := List.mem_flatMap.mp he
        obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmap
        have hi_lt : i < M := List.mem_range.mp (List.mem_filter.mp hi).1
        have hp_zip := (List.mem_filter.mp hp).1
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hp_zip
        have hk_c : k < costs.length := by
          simpa only [List.length_zip, hinv.active_len, min_self] using hk
        have hp1 : p.1 = costs[k]'hk_c := by
          have := congrArg Prod.fst hget
          simpa [List.getElem_zip] using this.symm
        rw [← heq, hp1]
        have hcle := hcosts_le ⟨k, hk_c⟩ ⟨i, hi_lt⟩
        simp only [Fin.getElem_fin] at hcle
        linarith
    have htNext_den : tNext.den ∣ D₀ * (Nat.factorial costs.length) ^ (step + 1) := by
      rcases List.mem_append.mp htNext_mem with hc | he
      · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hc
        have hi_lt : i < M := List.mem_range.mp (List.mem_filter.mp hi).1
        rw [← heq, pow_succ, ← mul_assoc]
        exact (hopen_spec ⟨i, hi_lt⟩).2.2.2.2
      · obtain ⟨p, hp, hmap⟩ := List.mem_flatMap.mp he
        obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmap
        have hi_lt : i < M := List.mem_range.mp (List.mem_filter.mp hi).1
        have hp_zip := (List.mem_filter.mp hp).1
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hp_zip
        have hk_c : k < costs.length := by
          simpa only [List.length_zip, hinv.active_len, min_self] using hk
        have hp1 : p.1 = costs[k]'hk_c := by
          have := congrArg Prod.fst hget
          simpa [List.getElem_zip] using this.symm
        rw [← heq, hp1]
        exact (hcosts_den ⟨k, hk_c⟩ ⟨i, hi_lt⟩).trans (Nat.dvd_mul_right _ _)
    set alpha1 := (st.alpha.zip st.active).map (fun p => if p.2 then tNext else p.1)
    have hα1_len : alpha1.length = costs.length := by
      simp [alpha1, hinv.alpha_len, hinv.active_len]
    have hα1_get : ∀ j : Fin costs.length,
        alpha1.getD j.val 0 =
          if st.active.getD j.val false then tNext else st.alpha.getD j.val 0 := by
      intro j
      have hj1 : j.val < alpha1.length := hα1_len.symm ▸ j.isLt
      have hj_a : j.val < st.alpha.length := hinv.alpha_len.symm ▸ j.isLt
      have hj_act : j.val < st.active.length := hinv.active_len.symm ▸ j.isLt
      simp only [alpha1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
        List.getElem?_eq_getElem hj_a, List.getElem?_eq_getElem hj_act, Option.getD_some,
        List.getElem_map, List.getElem_zip]
    have hbudget1_eq : ∀ i : ℕ,
        facBudget costs alpha1 i = facContrib costs st.alpha st.active i tNext := by
      intro i
      rw [facBudget_eq_sum _ _ hα1_len, facContrib_eq_sum _ _ _ hinv.alpha_len hinv.active_len]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hα1_get j]
    have hopen_edge_ge : ∀ i : Fin M, st.isOpen.getD i.val false = true →
        ∀ j : Fin costs.length, st.active.getD j.val false = true →
        tNext ≤ (costs[j]).getD i.val 0 :=
      fun i hi j hj => htNext_le _ (List.mem_append_right _ (hmem_edge i j hi hj))
    have hbudget1_open : ∀ i : Fin M, st.isOpen.getD i.val false = true →
        facBudget costs alpha1 i.val = z := by
      intro i hi
      rw [← hinv.open_tight i hi, facBudget_eq_sum _ _ hα1_len,
        facBudget_eq_sum _ _ hinv.alpha_len]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hα1_get j]
      by_cases hj : st.active.getD j.val false = true
      · simp only [hj, ↓reduceIte]
        have hle1 := hopen_edge_ge i hi j hj
        have hlt0 := hinv.open_blocks_active i hi j hj
        rw [hinv.alpha_active j hj, max_eq_left (by linarith), max_eq_left (by linarith)]
      · simp only [hj, Bool.false_eq_true, ↓reduceIte]
    have hbudget1_le : ∀ i : Fin M, facBudget costs alpha1 i.val ≤ z := by
      intro i
      by_cases hi : st.isOpen.getD i.val false = true
      · exact (hbudget1_open i hi).le
      · have hnot : st.isOpen.getD i.val false = false := Bool.eq_false_iff.mpr hi
        have hle_open : tNext ≤ facOpenTime costs z st i.val := by
          apply htNext_le
          apply List.mem_append_left
          exact List.mem_map_of_mem
            (List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, by simp only [hnot, Bool.not_false]⟩)
        rw [hbudget1_eq i.val]
        exact (facContrib_mono costs st.alpha st.active hinv.alpha_len hinv.active_len i.val
          hle_open).trans (hopen_spec i).2.1.le
    set isOpen1 := (List.range M).map fun i =>
      st.isOpen.getD i false || decide (z ≤ facBudget costs alpha1 i)
    set openTime1 := (List.range M).map fun i =>
      if st.isOpen.getD i false then st.openTime.getD i 0
      else if decide (z ≤ facBudget costs alpha1 i) then tNext
      else 0
    have hisOpen1_get : ∀ i : Fin M,
        isOpen1.getD i.val false =
          (st.isOpen.getD i.val false || decide (z ≤ facBudget costs alpha1 i.val)) := by
      intro i
      have hi : i.val < isOpen1.length := by simp [isOpen1, i.isLt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      simp [isOpen1]
    have hopenTime1_get : ∀ i : Fin M,
        openTime1.getD i.val 0 =
          if st.isOpen.getD i.val false then st.openTime.getD i.val 0
          else if decide (z ≤ facBudget costs alpha1 i.val) then tNext
          else 0 := by
      intro i
      have hi : i.val < openTime1.length := by simp [openTime1, i.isLt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      simp [openTime1]
    let findWit (j : ℕ) : Option ℕ :=
      let row := costs.getD j []
      let a := alpha1.getD j 0
      (List.range M).find? (fun i => isOpen1.getD i false && decide (row.getD i 0 ≤ a))
    have hfindWit_some : ∀ j : Fin costs.length, ∀ i : ℕ, findWit j.val = some i →
        i < M ∧ isOpen1.getD i false = true ∧ (costs[j]).getD i 0 ≤ alpha1.getD j.val 0 := by
      intro j i hf
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      have hi_lt : i < M := List.mem_range.mp hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      have hrow : costs.getD j.val [] = costs[j] := by
        simp [List.getD_eq_getElem?_getD, j.isLt]
      rw [hrow] at hpred
      exact ⟨hi_lt, hpred.1, hpred.2⟩
    have hfindWit_none : ∀ j : Fin costs.length, findWit j.val = none →
        ∀ i : Fin M, isOpen1.getD i.val false = true →
        alpha1.getD j.val 0 < (costs[j]).getD i.val 0 := by
      intro j hf i hi
      have hfalse := List.find?_eq_none.mp hf i.val (List.mem_range.mpr i.isLt)
      have hrow : costs.getD j.val [] = costs[j] := by
        simp [List.getD_eq_getElem?_getD, j.isLt]
      rw [hrow] at hfalse
      by_contra hle
      push Not at hle
      apply hfalse
      simp only [hi, Bool.true_and, decide_eq_true_eq]
      exact hle
    have hex_freeze : ∃ j : Fin costs.length,
        st.active.getD j.val false = true ∧ (findWit j.val).isSome := by
      rcases List.mem_append.mp htNext_mem with hc | he
      · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hc
        have hi_lt : i < M := List.mem_range.mp (List.mem_filter.mp hi).1
        have hi_bud : facBudget costs alpha1 i = z := by
          rw [hbudget1_eq i, ← heq]
          exact (hopen_spec ⟨i, hi_lt⟩).2.1
        have hi_open1 : isOpen1.getD i false = true := by
          rw [hisOpen1_get ⟨i, hi_lt⟩]
          simp only [hi_bud, le_refl, decide_true, Bool.or_true]
        obtain ⟨j, hj_act, hj_le⟩ := (hopen_spec ⟨i, hi_lt⟩).2.2.2.1
        refine ⟨j, hj_act, ?_⟩
        cases hfw : findWit j.val with
        | some _ => rfl
        | none =>
          have hlt := hfindWit_none j hfw ⟨i, hi_lt⟩ hi_open1
          rw [hα1_get j] at hlt
          simp only [hj_act, ↓reduceIte] at hlt
          linarith
      · obtain ⟨p, hp, hmap⟩ := List.mem_flatMap.mp he
        obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmap
        have hi_lt : i < M := List.mem_range.mp (List.mem_filter.mp hi).1
        have hi_old : st.isOpen.getD i false = true := by
          have := (List.mem_filter.mp hi).2
          simp only [Bool.and_eq_true] at this
          exact this.1
        have hi_open1 : isOpen1.getD i false = true := by
          rw [hisOpen1_get ⟨i, hi_lt⟩]
          simp only [hi_old, Bool.true_or]
        have hp_zip := (List.mem_filter.mp hp).1
        have hp_act : p.2 = true := (List.mem_filter.mp hp).2
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hp_zip
        have hk_c : k < costs.length := by
          simpa only [List.length_zip, hinv.active_len, min_self] using hk
        have hk_act_len : k < st.active.length := hinv.active_len.symm ▸ hk_c
        have hp1 : p.1 = costs[k]'hk_c := by
          have := congrArg Prod.fst hget
          simpa [List.getElem_zip] using this.symm
        have hk_act : st.active.getD k false = true := by
          have h2' := congrArg Prod.snd hget
          simp only [List.getElem_zip] at h2'
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_act_len, Option.getD_some,
            h2', hp_act]
        refine ⟨⟨k, hk_c⟩, hk_act, ?_⟩
        cases hfw : findWit k with
        | some _ => rfl
        | none =>
          have hlt := hfindWit_none ⟨k, hk_c⟩ hfw ⟨i, hi_lt⟩ hi_open1
          rw [hα1_get ⟨k, hk_c⟩] at hlt
          simp only [hk_act, ↓reduceIte] at hlt
          rw [← heq, hp1] at hlt
          exact absurd hlt (lt_irrefl _)
    set active1 := (List.range costs.length).map fun j =>
      if !(st.active.getD j false) then false else (findWit j).isNone
    set witness1 := (List.range costs.length).map fun j =>
      if !(st.active.getD j false) then st.witness.getD j 0 else (findWit j).getD 0
    have hact1_get : ∀ j : Fin costs.length,
        active1.getD j.val false =
          if !(st.active.getD j.val false) then false else (findWit j.val).isNone := by
      intro j
      have hj : j.val < active1.length := by simp [active1, j.isLt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      simp [active1]
    have hwit1_get : ∀ j : Fin costs.length,
        witness1.getD j.val 0 =
          if !(st.active.getD j.val false) then st.witness.getD j.val 0
          else (findWit j.val).getD 0 := by
      intro j
      have hj : j.val < witness1.length := by simp [witness1, j.isLt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      simp [witness1]
    refine
      { alpha_len := hα1_len
        active_len := by simp [active1]
        isOpen_len := by simp [isOpen1]
        openTime_len := by simp [openTime1]
        witness_len := by simp [witness1]
        witness_lt := fun j => by
          rw [hwit1_get j]
          split_ifs
          · exact hinv.witness_lt j
          · cases hfw : findWit j.val with
            | none => dsimp only [Option.getD]; omega
            | some i => exact (hfindWit_some j i hfw).1
        time_nonneg := hinv.time_nonneg.trans htNext_ge
        time_le_max := htNext_le_max
        alpha_nonneg := fun j => by
          rw [hα1_get j]; split_ifs
          · exact hinv.time_nonneg.trans htNext_ge
          · exact hinv.alpha_nonneg j
        alpha_le_time := fun j => by
          rw [hα1_get j]; split_ifs
          · exact le_rfl
          · exact (hinv.alpha_le_time j).trans htNext_ge
        alpha_active := fun j hj => by
          rw [hact1_get j] at hj
          by_cases hold : st.active.getD j.val false = true
          · rw [hα1_get j]; simp only [hold, ↓reduceIte]
          · have hfalse := Bool.eq_false_iff.mpr hold
            simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hj
        dual_le := hbudget1_le
        open_tight := fun i hi => by
          rw [hisOpen1_get i, Bool.or_eq_true, decide_eq_true_eq] at hi
          rcases hi with hold | hge
          · exact hbudget1_open i hold
          · exact le_antisymm (hbudget1_le i) hge
        openTime_nonneg := fun i => by
          rw [hopenTime1_get i]; split_ifs
          · exact hinv.openTime_nonneg i
          · exact hinv.time_nonneg.trans htNext_ge
          · exact le_rfl
        openTime_le_time := fun i => by
          rw [hopenTime1_get i]; split_ifs
          · exact (hinv.openTime_le_time i).trans htNext_ge
          · exact le_rfl
          · exact hinv.time_nonneg.trans htNext_ge
        open_blocks_active := fun i hi j hj => by
          rw [hact1_get j] at hj
          by_cases hold : st.active.getD j.val false = true
          · simp only [hold, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hj
            have hnone : findWit j.val = none := Option.isNone_iff_eq_none.mp hj
            have hlt := hfindWit_none j hnone i hi
            rw [hα1_get j] at hlt
            simpa only [hold, ↓reduceIte] using hlt
          · have hfalse := Bool.eq_false_iff.mpr hold
            simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hj
        openTime_ge := fun i hi j hlt => by
          rw [hisOpen1_get i, Bool.or_eq_true, decide_eq_true_eq] at hi
          rw [hopenTime1_get i]
          by_cases hold : st.isOpen.getD i.val false = true
          · simp only [hold, ↓reduceIte]
            rw [hα1_get j] at hlt ⊢
            by_cases hj : st.active.getD j.val false = true
            · simp only [hj, ↓reduceIte] at hlt; linarith [hopen_edge_ge i hold j hj]
            · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
              exact hinv.openTime_ge i hold j hlt
          · have hge : z ≤ facBudget costs alpha1 i.val := hi.resolve_left hold
            simp only [hold, Bool.false_eq_true, ↓reduceIte, decide_eq_true hge]
            rw [hα1_get j]; split_ifs
            · exact le_rfl
            · exact (hinv.alpha_le_time j).trans htNext_ge
        frozen_witness := fun j hj => by
          rw [hact1_get j] at hj
          rw [hwit1_get j, hα1_get j]
          by_cases hold : st.active.getD j.val false = true
          · simp only [hold, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hj ⊢
            have hsome : (findWit j.val).isSome = true := by
              cases hfw : findWit j.val <;> simp [hfw] at hj ⊢
            obtain ⟨i, hfi⟩ := Option.isSome_iff_exists.mp hsome
            obtain ⟨hi_lt, hi_open1, hi_le⟩ := hfindWit_some j i hfi
            rw [hα1_get j] at hi_le
            simp only [hold, ↓reduceIte] at hi_le
            refine ⟨by simpa [hfi] using hi_lt, by simpa [hfi] using hi_open1,
              by simpa [hfi] using hi_le, ?_⟩
            simp only [hfi, Option.getD_some]
            rw [hopenTime1_get ⟨i, hi_lt⟩]
            split_ifs
            · exact (hinv.openTime_le_time ⟨i, hi_lt⟩).trans htNext_ge
            · exact le_rfl
            · exact hinv.time_nonneg.trans htNext_ge
          · have hfalse : st.active.getD j.val false = false := Bool.eq_false_iff.mpr hold
            simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            obtain ⟨hw_lt, hw_open, hw_dist, hw_time⟩ := hinv.frozen_witness j hfalse
            refine ⟨hw_lt, ?_, hw_dist, ?_⟩
            · rw [hisOpen1_get ⟨st.witness.getD j.val 0, hw_lt⟩]
              simp only [hw_open, Bool.true_or]
            · rw [hopenTime1_get ⟨st.witness.getD j.val 0, hw_lt⟩]
              simp only [hw_open, ↓reduceIte]
              exact hw_time
        active_count_le := by
          let S_old := Finset.univ.filter (fun j : Fin costs.length =>
            st.active.getD j.val false = true)
          let S_new := Finset.univ.filter (fun j : Fin costs.length =>
            active1.getD j.val false = true)
          have hss : S_new ⊂ S_old := by
            rw [Finset.ssubset_iff_of_subset]
            · obtain ⟨j₀, hj₀, hsome⟩ := hex_freeze
              refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩, ?_⟩
              intro hm
              have h1' := (Finset.mem_filter.mp hm).2
              rw [hact1_get j₀] at h1'
              simp only [hj₀, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1'
              cases hfw : findWit j₀.val <;> simp [hfw] at hsome h1'
            · intro j hj
              have h1' := (Finset.mem_filter.mp hj).2
              rw [hact1_get j] at h1'
              by_cases hold : st.active.getD j.val false = true
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hold⟩
              · have hfalse := Bool.eq_false_iff.mpr hold
                simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h1'
          have hlt : S_new.card < S_old.card := Finset.card_lt_card hss
          rcases hinv.active_count_le with hle | h0
          · left
            change S_new.card + (step + 1) ≤ costs.length
            change S_old.card + step ≤ costs.length at hle
            omega
          · exfalso
            change S_old.card = 0 at h0
            omega
        time_den := htNext_den
        alpha_den := fun j => by
          rw [hα1_get j]; split_ifs
          · exact htNext_den
          · exact (hinv.alpha_den j).trans hfac_dvd
        openTime_den := fun i => by
          rw [hopenTime1_get i]; split_ifs
          · exact (hinv.openTime_den i).trans hfac_dvd
          · exact htNext_den
          · simp }
  · simp only [hany, Bool.not_false, ↓reduceIte]
    have hnone_act : ∀ j : Fin costs.length, st.active.getD j.val false = false := by
      intro j
      have hj : j.val < st.active.length := hinv.active_len.symm ▸ j.isLt
      cases hb : st.active.getD j.val false
      · rfl
      · exfalso; apply hany
        refine List.any_eq_true.mpr ⟨true, ?_, rfl⟩
        have hget : st.active[j.val]'hj = true := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hb
        rw [← hget]
        exact List.getElem_mem hj
    have hcard0 : (Finset.univ.filter (fun j : Fin costs.length =>
        st.active.getD j.val false = true)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      rw [hnone_act j]
      decide
    exact { hinv with
      active_count_le := Or.inr hcard0
      time_den := hinv.time_den.trans hfac_dvd
      alpha_den := fun j => (hinv.alpha_den j).trans hfac_dvd
      openTime_den := fun i => (hinv.openTime_den i).trans hfac_dvd }

private theorem jvStep_iterate_valid (costs : List (List ℚ)) (M : ℕ) (hM : 1 ≤ M)
    (z maxCost : ℚ) (D₀ : ℕ) (hz : 0 < z) (hmax_nn : 0 ≤ maxCost)
    (hcosts_nn : ∀ j : Fin costs.length, ∀ i : Fin M, 0 ≤ (costs[j]).getD i.val 0)
    (hcosts_le : ∀ j : Fin costs.length, ∀ i : Fin M, (costs[j]).getD i.val 0 ≤ maxCost)
    (hz_den : z.den ∣ D₀)
    (hcosts_den : ∀ j : Fin costs.length, ∀ i : Fin M, ((costs[j]).getD i.val 0).den ∣ D₀) :
    ∀ step : ℕ, JVInv costs M z maxCost D₀ step ((jvStep costs M z)^[step] (jvInit costs.length M))
  | 0 => jvInit_valid costs M hM z maxCost D₀ hz hmax_nn hcosts_nn
  | step + 1 => by
      rw [Function.iterate_succ_apply']
      exact jvStep_preserves_valid costs M hM z maxCost D₀ step _ hz hcosts_le
        hz_den hcosts_den (jvStep_iterate_valid costs M hM z maxCost D₀ hz hmax_nn
          hcosts_nn hcosts_le hz_den hcosts_den step)

/-- Exact denominator and magnitude bounds at every step `step` of `jvDualGrowth`, used to
prove polynomial encoded state size for Turing-machine complexity. -/
public theorem jvDualGrowth_step_bounds (costs : List (List ℚ)) (M : ℕ) (hM : 1 ≤ M)
    (z maxCost : ℚ) (D₀ : ℕ) (hz : 0 < z) (hmax_nn : 0 ≤ maxCost)
    (hcosts_nn : ∀ j : Fin costs.length, ∀ i : Fin M, 0 ≤ (costs[j]).getD i.val 0)
    (hcosts_le : ∀ j : Fin costs.length, ∀ i : Fin M, (costs[j]).getD i.val 0 ≤ maxCost)
    (hz_den : z.den ∣ D₀)
    (hcosts_den : ∀ j : Fin costs.length, ∀ i : Fin M, ((costs[j]).getD i.val 0).den ∣ D₀)
    (step : ℕ) :
    let st := (jvStep costs M z)^[step] (jvInit costs.length M)
    st.alpha.length = costs.length ∧
    st.active.length = costs.length ∧
    st.isOpen.length = M ∧
    st.openTime.length = M ∧
    st.witness.length = costs.length ∧
    0 ≤ st.time ∧ st.time ≤ maxCost + z ∧
    st.time.den ∣ D₀ * (Nat.factorial costs.length) ^ step ∧
    (∀ q ∈ st.alpha, 0 ≤ q ∧ q ≤ maxCost + z ∧ q.den ∣ D₀ * (Nat.factorial costs.length) ^ step) ∧
    (∀ q ∈ st.openTime,
      0 ≤ q ∧ q ≤ maxCost + z ∧ q.den ∣ D₀ * (Nat.factorial costs.length) ^ step) ∧
    (∀ w ∈ st.witness, w < M) := by
  have hinv := jvStep_iterate_valid costs M hM z maxCost D₀ hz hmax_nn
    hcosts_nn hcosts_le hz_den hcosts_den step
  refine ⟨hinv.alpha_len, hinv.active_len, hinv.isOpen_len, hinv.openTime_len, hinv.witness_len,
    hinv.time_nonneg, hinv.time_le_max, hinv.time_den, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hget : ((jvStep costs M z)^[step] (jvInit costs.length M)).alpha.getD k 0 =
        ((jvStep costs M z)^[step] (jvInit costs.length M)).alpha[k]'hk := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [← hget]
    exact ⟨hinv.alpha_nonneg ⟨k, hinv.alpha_len ▸ hk⟩,
      (hinv.alpha_le_time ⟨k, hinv.alpha_len ▸ hk⟩).trans hinv.time_le_max,
      hinv.alpha_den ⟨k, hinv.alpha_len ▸ hk⟩⟩
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hget : ((jvStep costs M z)^[step] (jvInit costs.length M)).openTime.getD k 0 =
        ((jvStep costs M z)^[step] (jvInit costs.length M)).openTime[k]'hk := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [← hget]
    exact ⟨hinv.openTime_nonneg ⟨k, hinv.openTime_len ▸ hk⟩,
      (hinv.openTime_le_time ⟨k, hinv.openTime_len ▸ hk⟩).trans hinv.time_le_max,
      hinv.openTime_den ⟨k, hinv.openTime_len ▸ hk⟩⟩
  · intro w hw
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    have hget : ((jvStep costs M z)^[step] (jvInit costs.length M)).witness.getD k 0 =
        ((jvStep costs M z)^[step] (jvInit costs.length M)).witness[k]'hk := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [← hget]
    exact hinv.witness_lt ⟨k, hinv.witness_len ▸ hk⟩

/-- Main soundness theorem for exact-rational Phase 1 dual growth: on any well-formed rational
demand list `D` and nonempty facility list `F` (all of length `dim`) with `z > 0`, `jvDualGrowth`
yields a valid `DualGrowthOutput` on `EuclideanSpace ℝ (Fin dim)` whose duals, open facilities,
opening times, and witnesses coincide with the rational arrays of `jvDualGrowth`. -/
public noncomputable def jvDualGrowth_toOutput {dim : ℕ} (D F : List RatPoint)
    (hDlen : ∀ x ∈ D, x.length = dim) (hFne : F ≠ []) (hFlen : ∀ y ∈ F, y.length = dim)
    {z : ℚ} (hz : 0 < z) :
    DualGrowthOutput (Finset.univ : Finset (Fin F.length)) (Finset.univ : Finset (Fin D.length))
      (fun i => toEuclidean dim F[i]) (fun j => toEuclidean dim D[j]) (z : ℝ) := by
  let costs := costMatrix D F
  let M := F.length
  have hM : 1 ≤ M := List.length_pos_of_ne_nil hFne
  have hclen : costs.length = D.length := costMatrix_length D F
  have hrow_len : ∀ j : Fin costs.length, (costs[j]).length = M := costMatrix_row_length D F
  have hcost_get : ∀ (j : Fin costs.length) (i : Fin M),
      (costs[j]).getD i.val 0 = ratSqDist (D[j.val]'(hclen ▸ j.isLt)) F[i] := by
    intro j i
    have hi_len : i.val < (costs[j]).length := (hrow_len j).symm ▸ i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
    change (costs[j.val]'j.isLt)[i.val]'hi_len = _
    simp [costs, costMatrix]
  have hcost_real : ∀ (j : Fin D.length) (i : Fin F.length),
      (((costs[j.val]'(hclen.symm ▸ j.isLt)).getD i.val 0 : ℚ) : ℝ) =
        sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]) := by
    intro j i
    have h1 := hcost_get ⟨j.val, hclen.symm ▸ j.isLt⟩ i
    simp only [Fin.getElem_fin] at h1
    rw [h1]
    exact ratSqDist_eq_sqDist (hDlen _ (List.getElem_mem j.isLt))
      (hFlen _ (List.getElem_mem i.isLt))
  let maxCost : ℚ := (costs.flatten).foldl max 0
  have hmax_nn : 0 ≤ maxCost := foldl_max_ge_init _ 0
  have hcost_mem : ∀ j : Fin costs.length, ∀ i : Fin M,
    (costs[j]).getD i.val 0 ∈ costs.flatten := by
    intro j i
    have hi_len : i.val < (costs[j]).length := (hrow_len j).symm ▸ i.isLt
    rw [List.mem_flatten]
    refine ⟨costs[j], List.getElem_mem j.isLt, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
    exact List.getElem_mem hi_len
  have hcosts_le : ∀ j : Fin costs.length, ∀ i : Fin M, (costs[j]).getD i.val 0 ≤ maxCost :=
    fun j i => foldl_max_ge_mem _ 0 (hcost_mem j i)
  have hcosts_nn : ∀ j : Fin costs.length, ∀ i : Fin M, 0 ≤ (costs[j]).getD i.val 0 :=
    fun j i => costMatrix_getD_nonneg D F j i.val
  let D₀ : ℕ := z.den * ((costs.flatten).map Rat.den).prod
  have hz_den : z.den ∣ D₀ := Nat.dvd_mul_right _ _
  have hcosts_den : ∀ j : Fin costs.length, ∀ i : Fin M, ((costs[j]).getD i.val 0).den ∣ D₀ :=
    fun j i => (List.dvd_prod (List.mem_map_of_mem (hcost_mem j i))).trans (Nat.dvd_mul_left _ _)
  let st := jvDualGrowth costs M z
  have hinv : JVInv costs M z maxCost D₀ costs.length st :=
    jvStep_iterate_valid costs M hM z maxCost D₀ hz hmax_nn hcosts_nn hcosts_le
      hz_den hcosts_den costs.length
  have hall_frozen : ∀ j : Fin costs.length, st.active.getD j.val false = false := by
    have hcard0 : (Finset.univ.filter (fun j : Fin costs.length =>
        st.active.getD j.val false = true)).card = 0 := by
      rcases hinv.active_count_le with hle | h0
      · omega
      · exact h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
    intro j
    exact Bool.eq_false_iff.mpr (hcard0 (Finset.mem_univ j))
  have hbudget_real : ∀ i : Fin F.length,
      (facBudget costs st.alpha i.val : ℝ) =
        ∑ j : Fin D.length,
          max 0 (((st.alpha.getD j.val 0 : ℚ) : ℝ) -
            sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) := by
    intro i
    rw [facBudget_eq_sum _ _ hinv.alpha_len]
    push_cast
    refine Finset.sum_bij (fun (j : Fin costs.length) _ => ⟨j.val, hclen ▸ j.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin D.length → ℕ) h))
      (fun b _ => ⟨⟨b.val, hclen.symm ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => ?_)
    have hcr := hcost_real ⟨j.val, hclen ▸ j.isLt⟩ i
    simp only [Fin.getElem_fin] at hcr ⊢
    rw [hcr]
  refine
    { alpha := fun j => (st.alpha.getD j.val 0 : ℝ)
      alpha_nonneg := fun j _ => by
        exact_mod_cast hinv.alpha_nonneg ⟨j.val, hclen.symm ▸ j.isLt⟩
      dual_le := fun i _ => by
        rw [← hbudget_real i]
        exact_mod_cast hinv.dual_le i
      openF := Finset.univ.filter (fun i : Fin F.length => st.isOpen.getD i.val false = true)
      openF_subset := Finset.filter_subset _ _
      tight := fun i hi => by
        rw [← hbudget_real i]
        exact_mod_cast hinv.open_tight i (Finset.mem_filter.mp hi).2
      openTime := fun i => (st.openTime.getD i.val 0 : ℝ)
      openTime_nonneg := fun i _ => by exact_mod_cast hinv.openTime_nonneg i
      openTime_ge := fun i hi j _ hlt => by
        have hlt_q : (costs[j.val]'(hclen.symm ▸ j.isLt)).getD i.val 0 < st.alpha.getD j.val 0 := by
          rw [← hcost_real j i] at hlt
          exact_mod_cast hlt
        exact_mod_cast hinv.openTime_ge i (Finset.mem_filter.mp hi).2
          ⟨j.val, hclen.symm ▸ j.isLt⟩ hlt_q
      witness := fun j =>
        ⟨st.witness.getD j.val 0,
          (hinv.frozen_witness ⟨j.val, hclen.symm ▸ j.isLt⟩
            (hall_frozen ⟨j.val, hclen.symm ▸ j.isLt⟩)).1⟩
      witness_mem := fun j _ => by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hinv.frozen_witness ⟨j.val, hclen.symm ▸ j.isLt⟩
            (hall_frozen ⟨j.val, hclen.symm ▸ j.isLt⟩)).2.1⟩
      witness_dist := fun j _ => by
        have hw := hinv.frozen_witness ⟨j.val, hclen.symm ▸ j.isLt⟩
          (hall_frozen ⟨j.val, hclen.symm ▸ j.isLt⟩)
        rw [← hcost_real j ⟨st.witness.getD j.val 0, hw.1⟩]
        exact_mod_cast hw.2.2.1
      witness_time := fun j _ => by
        have hw := hinv.frozen_witness ⟨j.val, hclen.symm ▸ j.isLt⟩
          (hall_frozen ⟨j.val, hclen.symm ▸ j.isLt⟩)
        exact_mod_cast hw.2.2.2 }

/-- Exact correspondence between the data fields of `jvDualGrowth_toOutput` and `jvDualGrowth`. -/
public theorem jvDualGrowth_toOutput_fields {dim : ℕ} (D F : List RatPoint)
    (hDlen : ∀ x ∈ D, x.length = dim) (hFne : F ≠ []) (hFlen : ∀ y ∈ F, y.length = dim)
    {z : ℚ} (hz : 0 < z) :
    let out := jvDualGrowth_toOutput D F hDlen hFne hFlen hz
    let st := jvDualGrowth (costMatrix D F) F.length z
    (∀ j : Fin D.length, out.alpha j = (st.alpha.getD j.val 0 : ℝ)) ∧
    (∀ i : Fin F.length, i ∈ out.openF ↔ st.isOpen.getD i.val false = true) ∧
    (∀ i : Fin F.length, out.openTime i = (st.openTime.getD i.val 0 : ℝ)) := by
  refine ⟨fun _ => rfl, fun i => ?_, fun _ => rfl⟩
  simp [jvDualGrowth_toOutput]

end Papers.arxiv_2107_07358
