module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, Roderick Bloem,
   "Minimization and Synthesis of the Tail in Sequential Compositions of Mealy Machines",
   arXiv:2105.10292, https://arxiv.org/abs/2105.10292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10292.Complexity.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Bitmask Reachability and Product-Machine Checkers

This module provides reusable polynomial-time fixed-point bitmask reachability over
finite index sets `{0, ..., N - 1}` and applies it to build polynomial-time algorithms for:

* `finCascade`: concrete cascade composition `T ∘ H` of `FinMealy` machines;
* `mealyEquivCheck`: equivalence checking between two `FinMealy` machines via product
  reachability;
* `isImplCheck`: checking whether a `FinMealy` implements a `FinISMealy` via product
  reachability along defined transitions.

## Main definitions

* `Papers.arxiv_2105_10292.gridMap2`: row-major flattening of a 2D `n₁ × n₂` grid.
* `Papers.arxiv_2105_10292.reachMask`, `HasWalk`: fixed-point reachability bitmask and
  finite walks.
* `Papers.arxiv_2105_10292.finCascade`: polynomial-time cascade product of `FinMealy`s.
* `Papers.arxiv_2105_10292.mealyEquivCheck`: polynomial-time equivalence check.
* `Papers.arxiv_2105_10292.isImplCheck`: polynomial-time IS Mealy implementation check.

## Main results

* `Papers.arxiv_2105_10292.rowMajor_div`, `Papers.arxiv_2105_10292.rowMajor_mod`,
  `Papers.arxiv_2105_10292.rowMajor_inj`, `Papers.arxiv_2105_10292.rowMajor_lt`.
* `Papers.arxiv_2105_10292.reachMask_getD_iff`,
  `Papers.arxiv_2105_10292.computableInPolyTime_reachMask`.
* `Papers.arxiv_2105_10292.finCascade_equiv_cascade`,
  `Papers.arxiv_2105_10292.computableInPolyTime_finCascade`.
* `Papers.arxiv_2105_10292.mealyEquivCheck_eq_true_iff`,
  `Papers.arxiv_2105_10292.computableInPolyTime_mealyEquivCheck`.
* `Papers.arxiv_2105_10292.isImplCheck_eq_true_iff`,
  `Papers.arxiv_2105_10292.computableInPolyTime_isImplCheck`.
-/

public section

namespace Papers.arxiv_2105_10292

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Row-major pair arithmetic and 2D grids -/

/-- Row-major quotient recovery `(a * m + b) / m = a` when `b < m`. -/
theorem rowMajor_div {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a := by
  have hm : 0 < m := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]

/-- Row-major remainder recovery `(a * m + b) % m = b` when `b < m`. -/
theorem rowMajor_mod {a b m : ℕ} (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- Row-major injectivity when both remainders are `< m`. -/
theorem rowMajor_inj {a₁ b₁ a₂ b₂ m : ℕ} (hb₁ : b₁ < m) (hb₂ : b₂ < m)
    (h : a₁ * m + b₁ = a₂ * m + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hq := congrArg (· / m) h
  have hr := congrArg (· % m) h
  rw [rowMajor_div hb₁, rowMajor_div hb₂] at hq
  rw [rowMajor_mod hb₁, rowMajor_mod hb₂] at hr
  exact ⟨hq, hr⟩

/-- Row-major upper bound `a * m + b < n * m` when `a < n` and `b < m`. -/
theorem rowMajor_lt {a b n m : ℕ} (ha : a < n) (hb : b < m) : a * m + b < n * m := by
  calc a * m + b < a * m + m := Nat.add_lt_add_left hb _
    _ = (a + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ n * m := Nat.mul_le_mul_right m ha

/-- Flatten a 2D `n₁ × n₂` grid computed by `f` into row-major order. -/
@[expose]
def gridMap2 {α : Type*} (n₁ n₂ : ℕ) (f : ℕ → ℕ → α) : List α :=
  (List.range n₁).flatMap fun a => (List.range n₂).map fun b => f a b

/-- FlatMap representation of `gridMap2`. -/
theorem gridMap2_eq_flatMap {α : Type*} (n₁ n₂ : ℕ) (f : ℕ → ℕ → α) :
    gridMap2 n₁ n₂ f = (List.range n₁).flatMap fun a => (List.range n₂).map fun b => f a b := rfl

/-- Membership characterization for `gridMap2`. -/
theorem mem_gridMap2_iff {α : Type*} (n₁ n₂ : ℕ) (f : ℕ → ℕ → α) (x : α) :
    x ∈ gridMap2 n₁ n₂ f ↔ ∃ a < n₁, ∃ b < n₂, f a b = x := by
  simp [gridMap2]

theorem length_gridMap2 {α : Type*} (n₁ n₂ : ℕ) (f : ℕ → ℕ → α) :
    (gridMap2 n₁ n₂ f).length = n₁ * n₂ := by
  unfold gridMap2
  induction n₁ with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.add_mul]

theorem getD_gridMap2 {α : Type*} (n₁ n₂ : ℕ) (f : ℕ → ℕ → α) (d : α)
    {a b : ℕ} (ha : a < n₁) (hb : b < n₂) :
    (gridMap2 n₁ n₂ f).getD (a * n₂ + b) d = f a b := by
  unfold gridMap2
  induction n₁ generalizing a with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen : ((List.range k).flatMap fun i => (List.range n₂).map fun j => f i j).length =
        k * n₂ := length_gridMap2 k n₂ f
    by_cases hak : a < k
    · have hidx : a * n₂ + b <
          ((List.range k).flatMap fun i => (List.range n₂).map fun j => f i j).length := by
        rw [hlen]; exact rowMajor_lt hak hb
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_left hidx, ← List.getD_eq_getElem _ d hidx]
      exact ih hak
    · have haeq : a = k := by omega
      subst haeq
      have hle : ((List.range a).flatMap fun i => (List.range n₂).map fun j => f i j).length ≤
          a * n₂ + b := by omega
      have hlt : a * n₂ + b <
          (((List.range a).flatMap fun i => (List.range n₂).map fun j => f i j) ++
            ([a].flatMap fun i => (List.range n₂).map fun j => f i j)).length := by
        rw [List.length_append, hlen]
        simp [hb]
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hle]
      simp [hlen]

/-! ### Generic bitmask reachability -/

private theorem length_encList_bool (l : List Bool) :
    (encList encBool l).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb : (encBool b).length = 1 := by cases b <;> rfl
    simp only [encList_cons, List.length_append, length_frame, hb, ih, List.length_cons]
    omega

/-- Initial bitmask of length `N` with a single `true` entry at `initIdx`. -/
@[expose]
def initMask (N initIdx : ℕ) : List Bool :=
  (List.range N).map fun i => i == initIdx

theorem length_initMask (N initIdx : ℕ) : (initMask N initIdx).length = N := by
  simp [initMask]

theorem getD_initMask (N initIdx v : ℕ) (hv : v < N) :
    (initMask N initIdx).getD v false = decide (v = initIdx) := by
  simp only [initMask, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv,
    Option.map_some, Option.getD_some]
  exact Bool.eq_iff_iff.mpr (by simp)

/-- One breadth-first reachability step on a bitmask of length `N`. -/
@[expose]
def stepMask (N : ℕ) (hasInEdge : ℕ → List Bool → Bool) (mask : List Bool) : List Bool :=
  (List.range N).map fun v => mask.getD v false || hasInEdge v mask

theorem length_stepMask (N : ℕ) (hasInEdge : ℕ → List Bool → Bool) (mask : List Bool) :
    (stepMask N hasInEdge mask).length = N := by
  simp [stepMask]

theorem getD_stepMask (N : ℕ) (hasInEdge : ℕ → List Bool → Bool) (mask : List Bool)
    {v : ℕ} (hv : v < N) :
    (stepMask N hasInEdge mask).getD v false = (mask.getD v false || hasInEdge v mask) := by
  simp [stepMask, hv]

/-- Reachability bitmask obtained by iterating `stepMask` `N` times from `initMask`. -/
@[expose]
def reachMask (N initIdx : ℕ) (hasInEdge : ℕ → List Bool → Bool) : List Bool :=
  (stepMask N hasInEdge)^[N] (initMask N initIdx)

/-- Directed walk of exact length `k` under a relation `R : ℕ → ℕ → Prop`. -/
inductive HasWalk (R : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | zero (u : ℕ) : HasWalk R 0 u u
  | step {k u v w : ℕ} : HasWalk R k u v → R v w → HasWalk R (k + 1) u w

private theorem hasWalk_to_list {R : ℕ → ℕ → Prop} {k u v : ℕ} (h : HasWalk R k u v) :
    ∃ l : List ℕ, l.length = k + 1 ∧ l.head? = some u ∧ l.getLast? = some v ∧
      ∀ (i : ℕ) (hi : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'hi) := by
  induction h with
  | zero u =>
    refine ⟨[u], by simp, rfl, rfl, fun i hi => by simp at hi⟩
  | @step k u v w _ hr ih =>
    rcases ih with ⟨l, hlen, hhead, hlast, hstep⟩
    refine ⟨l ++ [w], by simp [hlen], ?_, by simp, ?_⟩
    · cases l with
      | nil => simp at hlen
      | cons a tl => simpa using hhead
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i + 1 < l.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
        exact hstep i hil
      · have hi_lt : i < l.length := by omega
        rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
        have hlast_eq : l[i]'hi_lt = v := by
          have hl : l.getLast? = l[l.length - 1]? := List.getLast?_eq_getElem?
          rw [hlast] at hl
          have hidx : l.length - 1 = i := by omega
          rw [hidx, List.getElem?_eq_getElem hi_lt] at hl
          exact Option.some.inj hl.symm
        have hsub : i + 1 - l.length = 0 := by omega
        simp [hlast_eq, hsub, hr]

private theorem hasWalk_of_list {R : ℕ → ℕ → Prop} {l : List ℕ} {u v : ℕ}
    (hhead : l.head? = some u) (hlast : l.getLast? = some v)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'hi)) :
    HasWalk R (l.length - 1) u v := by
  have hpos : 0 < l.length := by
    cases l with
    | nil => simp at hhead
    | cons _ _ => simp
  have haux : ∀ (m : ℕ) (hm : m < l.length), HasWalk R m u (l[m]'hm) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : l[0]'hm = u := by
        have hl : l.head? = l[0]? := List.head?_eq_getElem?
        rw [hhead, List.getElem?_eq_getElem hm] at hl
        exact Option.some.inj hl.symm
      rw [h0]; exact .zero u
    | succ m ihm =>
      intro hm
      exact .step (ihm (by omega)) (hstep m hm)
  have hlast_eq : l[l.length - 1]'(by omega) = v := by
    have hl : l.getLast? = l[l.length - 1]? := List.getLast?_eq_getElem?
    rw [hlast, List.getElem?_eq_getElem (by omega)] at hl
    exact Option.some.inj hl.symm
  rw [← hlast_eq]
  exact haux (l.length - 1) (by omega)

/-- Any walk in a relation on `{0 .. N - 1}` can be shortened to a walk of length `≤ N`. -/
private theorem exists_short_walk {N : ℕ} {R : ℕ → ℕ → Prop}
    (hR : ∀ u v, R u v → u < N ∧ v < N) {k u v : ℕ} (hu : u < N)
    (h : HasWalk R k u v) : ∃ m ≤ N, HasWalk R m u v := by
  induction k using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hk : k ≤ N
    · exact ⟨k, hk, h⟩
    · rcases hasWalk_to_list h with ⟨l, hlen, hhead, hlast, hstep⟩
      have hmem : ∀ x ∈ l, x < N := by
        intro x hx
        rw [List.mem_iff_getElem] at hx
        rcases hx with ⟨i, hi, rfl⟩
        rcases i with _ | i
        · have h0 : l[0]'hi = u := by
            have hl : l.head? = l[0]? := List.head?_eq_getElem?
            rw [hhead, List.getElem?_eq_getElem hi] at hl
            exact Option.some.inj hl.symm
          rwa [h0]
        · exact (hR _ _ (hstep i hi)).2
      have hnot_nodup : ¬ l.Nodup := by
        intro hnd
        have hsub : l.toFinset ⊆ Finset.range N := by
          intro x hx
          exact Finset.mem_range.mpr (hmem x (List.mem_toFinset.mp hx))
        have hcard : l.length ≤ N := by
          rw [← List.toFinset_card_of_nodup hnd]
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      rw [List.nodup_iff_injective_get] at hnot_nodup
      unfold Function.Injective at hnot_nodup
      push Not at hnot_nodup
      rcases hnot_nodup with ⟨i, j, hij_eq, hij_ne⟩
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this j i hij_eq.symm hij_ne.symm (by omega)
      let l' := l.take i.1 ++ l.drop j.1
      have hl'_len : l'.length = i.1 + (l.length - j.1) := by
        simp [l', i.2.le]
      have hl'_head : l'.head? = some u := by
        rcases hi0 : i.1 with _ | i'
        · have hjeq : l[j.1]'j.2 = u := by
            have hi_eq_u : l[0]'(by omega) = u := by
              have hl : l.head? = l[0]? := List.head?_eq_getElem?
              rw [hhead, List.getElem?_eq_getElem (by omega)] at hl
              exact Option.some.inj hl.symm
            have h1 : l[i.1]'i.2 = l[j.1]'j.2 := hij_eq
            simp only [hi0] at h1
            rw [← h1, hi_eq_u]
          simp [l', hi0, hjeq]
        · have hne : l.take i.1 ≠ [] := by
            simp only [ne_eq, List.take_eq_nil_iff, not_or]
            exact ⟨by omega, fun h => by simp [h] at hlen⟩
          rw [List.head?_append_of_ne_nil _ hne]
          have h0 : (l.take i.1)[0]'(by simp [hi0]; omega) = l[0]'(by omega) := by simp
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [hi0]; omega), h0]
          have hl : l.head? = l[0]? := List.head?_eq_getElem?
          rw [hhead, List.getElem?_eq_getElem (by omega)] at hl
          exact hl.symm
      have hl'_last : l'.getLast? = some v := by
        have hdrop_ne : l.drop j.1 ≠ [] := by
          simp only [ne_eq, List.drop_eq_nil_iff, not_le]
          exact j.2
        rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop,
          ite_eq_right (not_le.mpr j.2)]
        exact hlast
      have hl'_step : ∀ (p : ℕ) (hp : p + 1 < l'.length),
          R (l'[p]'(by omega)) (l'[p + 1]'hp) := by
        intro p hp
        have htlen : (l.take i.1).length = i.1 := by simp [i.2.le]
        by_cases hp1 : p + 1 < i.1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_take]
          exact hstep p (by omega)
        · by_cases hp2 : p < i.1
          · have hpeq : p + 1 = i.1 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_take, List.getElem_drop, htlen]
            have hje : l[j.1 + (p + 1 - i.1)]'(by omega) = l[i.1]'i.2 := by
              have : j.1 + (p + 1 - i.1) = j.1 := by omega
              simp only [this]
              exact hij_eq.symm
            rw [hje]
            have := hstep p (by omega)
            simpa [hpeq] using this
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_drop, htlen]
            have hidx : j.1 + (p + 1 - i.1) = (j.1 + (p - i.1)) + 1 := by omega
            simpa only [hidx] using hstep (j.1 + (p - i.1)) (by omega)
      have hw' : HasWalk R (l'.length - 1) u v := hasWalk_of_list hl'_head hl'_last hl'_step
      exact ih (l'.length - 1) (by omega) hw'

private theorem iterate_stepMask_getD_iff {N initIdx : ℕ} {R : ℕ → ℕ → Prop}
    {hasInEdge : ℕ → List Bool → Bool}
    (hinit : initIdx < N)
    (hR : ∀ u v, R u v → u < N ∧ v < N)
    (hedge : ∀ v < N, ∀ mask, mask.length = N →
      (hasInEdge v mask = true ↔ ∃ u < N, mask.getD u false = true ∧ R u v))
    (k : ℕ) :
    ((stepMask N hasInEdge)^[k] (initMask N initIdx)).length = N ∧
      ∀ v < N, ((stepMask N hasInEdge)^[k] (initMask N initIdx)).getD v false = true ↔
        ∃ m ≤ k, HasWalk R m initIdx v := by
  induction k with
  | zero =>
    refine ⟨length_initMask N initIdx, fun v hv => ?_⟩
    simp only [Function.iterate_zero, id_eq, getD_initMask N initIdx v hv, decide_eq_true_eq,
      Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, .zero _⟩
    · rintro ⟨_, rfl, hw⟩; cases hw; rfl
  | succ k ih =>
    rcases ih with ⟨hlen, hget⟩
    rw [Function.iterate_succ_apply']
    refine ⟨length_stepMask N hasInEdge _, fun v hv => ?_⟩
    rw [getD_stepMask N hasInEdge _ hv, Bool.or_eq_true, hget v hv, hedge v hv _ hlen]
    constructor
    · rintro (⟨m, hm, hw⟩ | ⟨u, hu, hmu, hruv⟩)
      · exact ⟨m, by omega, hw⟩
      · rcases (hget u hu).mp hmu with ⟨m, hm, hw⟩
        exact ⟨m + 1, by omega, .step hw hruv⟩
    · rintro ⟨m, hm, hw⟩
      by_cases hmk : m ≤ k
      · exact Or.inl ⟨m, hmk, hw⟩
      · cases hw with
        | zero => omega
        | @step m' _ u _ hw' hruv =>
          have hmeq : m' = k := by omega
          subst hmeq
          have huN : u < N := (hR u v hruv).1
          exact Or.inr ⟨u, huN, (hget u huN).mpr ⟨m', le_rfl, hw'⟩, hruv⟩

/-- `reachMask` characterizes existence of a directed walk of any length from `initIdx`. -/
theorem reachMask_getD_iff {N initIdx : ℕ} {R : ℕ → ℕ → Prop}
    {hasInEdge : ℕ → List Bool → Bool}
    (hinit : initIdx < N)
    (hR : ∀ u v, R u v → u < N ∧ v < N)
    (hedge : ∀ v < N, ∀ mask, mask.length = N →
      (hasInEdge v mask = true ↔ ∃ u < N, mask.getD u false = true ∧ R u v))
    {v : ℕ} (hv : v < N) :
    (reachMask N initIdx hasInEdge).getD v false = true ↔ ∃ k, HasWalk R k initIdx v := by
  have h := (iterate_stepMask_getD_iff hinit hR hedge N).2 v hv
  unfold reachMask
  rw [h]
  exact ⟨fun ⟨m, _, hw⟩ => ⟨m, hw⟩, fun ⟨k, hw⟩ => exists_short_walk hR hinit hw⟩

/-- Polynomial-time certificate for `reachMask`. -/
theorem computableInPolyTime_reachMask {γ : Type} {enc : γ ↪ List Bool}
    {N initIdx : γ → ℕ} {hasInEdge : γ → ℕ → List Bool → Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hinit : ComputableInPolyTime initIdx enc encUnary)
    (hedge : ComputableInPolyTime (fun p : (γ × List Bool) × ℕ => hasInEdge p.1.1 p.2 p.1.2)
      (encPair (encPair enc (encList encBool)) encUnary) encBool) :
    ComputableInPolyTime (fun x => reachMask (N x) (initIdx x) (hasInEdge x))
      enc (encList encBool) := by
  have hinitM : ComputableInPolyTime (fun x => initMask (N x) (initIdx x))
      enc (encList encBool) := by
    unfold initMask
    exact mapWithInput (range.comp hN) (unary_beq (snd _ _) (hinit.comp (fst _ _)))
  have hstep : ComputableInPolyTime
      (fun p : γ × List Bool => stepMask (N p.1) (hasInEdge p.1) p.2)
      (encPair enc (encList encBool)) (encList encBool) := by
    unfold stepMask
    refine mapWithInput (range.comp (hN.comp (fst _ _))) ?_
    have hget : ComputableInPolyTime
        (fun q : (γ × List Bool) × ℕ => q.1.2.getD q.2 false)
        (encPair (encPair enc (encList encBool)) encUnary) encBool :=
      listGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false
    exact bool_or' hget hedge
  have hsize : PolyBounded (fun x => (enc x).length) (fun x => 3 * N x) :=
    (unary_mul' (const 3) hN).polyBounded
  exact (iterateWith_spec id' hN hinitM hstep
    (fun x _ mask => mask.length = N x)
    (fun x => length_initMask (N x) (initIdx x))
    (fun x _ _ _ _ => length_stepMask (N x) (hasInEdge x) _)
    hsize
    (fun x _ mask _ hm => by rw [length_encList_bool, hm])).1

/-! ### Polynomial-time cascade product `finCascade` -/

/-- Concrete cascade product `T ∘ H` of finite Mealy machines `H` (with `kX` inputs) and `T`,
indexing product state `(sH, sT)` as `sH * T.rows.length + sT`. -/
def finCascade (kX : ℕ) (T H : FinMealy) : FinMealy where
  init := H.init * T.rows.length + T.init
  rows := gridMap2 H.rows.length T.rows.length fun sH sT =>
    (List.range kX).map fun x =>
      let eH := H.stepAt sH x
      let eT := T.stepAt sT eH.2
      (eH.1 * T.rows.length + eT.1, eT.2)

@[simp]
theorem finCascade_rows_length (kX : ℕ) (T H : FinMealy) :
    (finCascade kX T H).rows.length = H.rows.length * T.rows.length :=
  length_gridMap2 _ _ _

theorem finCascade_wellFormed {kX kY kZ : ℕ} {T H : FinMealy}
    (hH : H.WellFormed kX kY) (hT : T.WellFormed kY kZ) :
    (finCascade kX T H).WellFormed kX kZ := by
  have hlen : (finCascade kX T H).rows.length = H.rows.length * T.rows.length :=
    finCascade_rows_length kX T H
  refine ⟨?_, ?_, ?_⟩
  · rw [hlen]; exact Nat.mul_pos hH.1 hT.1
  · rw [hlen]; exact rowMajor_lt hH.2.1 hT.2.1
  · intro row hrow
    simp only [finCascade, gridMap2, List.mem_flatMap, List.mem_range, List.mem_map] at hrow
    rcases hrow with ⟨sH, hsH, sT, hsT, rfl⟩
    refine ⟨by simp, ?_⟩
    intro e he
    simp only [List.mem_map, List.mem_range] at he
    rcases he with ⟨x, hx, rfl⟩
    have hHstep := FinMealy.stepAt_lt hH hsH hx
    have hTstep := FinMealy.stepAt_lt hT hsT hHstep.2
    exact ⟨by rw [hlen]; exact rowMajor_lt hHstep.1 hTstep.1, hTstep.2⟩

theorem finCascade_stepAt {kX : ℕ} (T H : FinMealy)
    {sH sT x : ℕ} (hsH : sH < H.rows.length) (hsT : sT < T.rows.length) (hx : x < kX) :
    (finCascade kX T H).stepAt (sH * T.rows.length + sT) x =
      ((H.stepAt sH x).1 * T.rows.length + (T.stepAt sT (H.stepAt sH x).2).1,
        (T.stepAt sT (H.stepAt sH x).2).2) := by
  rw [FinMealy.stepAt_eq_getD]
  have hrow := getD_gridMap2 H.rows.length T.rows.length
    (fun a b => (List.range kX).map fun i =>
      let eH := H.stepAt a i
      let eT := T.stepAt b eH.2
      (eH.1 * T.rows.length + eT.1, eT.2)) [] hsH hsT
  change ((gridMap2 H.rows.length T.rows.length _).getD (sH * T.rows.length + sT) []).getD x
      (0, 0) = _
  rw [hrow]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx,
    Option.map_some, Option.getD_some]

/-- `finCascade kX T H` is semantically equivalent to the abstract cascade `T ∘ H`. -/
theorem finCascade_equiv_cascade {kX kY kZ : ℕ} {T H : FinMealy}
    (hH : H.WellFormed kX kY) (hT : T.WellFormed kY kZ) :
    ((finCascade kX T H).toMealyMachine kX kZ (finCascade_wellFormed hH hT)).Equiv
      ((T.toMealyMachine kY kZ hT).cascade (H.toMealyMachine kX kY hH)) := by
  have hfrom : ∀ (w : List (Fin kX)) (sH : Fin H.rows.length) (sT : Fin T.rows.length),
      let idx : Fin (finCascade kX T H).rows.length :=
        ⟨sH.1 * T.rows.length + sT.1, by rw [finCascade_rows_length]; exact rowMajor_lt sH.2 sT.2⟩
      ((finCascade kX T H).toMealyMachine kX kZ (finCascade_wellFormed hH hT)).evalLambdaFrom
          idx w =
        ((T.toMealyMachine kY kZ hT).cascade (H.toMealyMachine kX kY hH)).evalLambdaFrom
          (sH, sT) w := by
    intro w
    induction w with
    | nil => intros; rfl
    | cons x w ih =>
      intro sH sT
      simp only [MealyMachine.evalLambdaFrom_cons]
      have hst := finCascade_stepAt T H sH.2 sT.2 x.2
      let idx : Fin (finCascade kX T H).rows.length :=
        ⟨sH.1 * T.rows.length + sT.1, by rw [finCascade_rows_length]; exact rowMajor_lt sH.2 sT.2⟩
      have hlam : ((finCascade kX T H).toMealyMachine kX kZ (finCascade_wellFormed hH hT)).lambda
          idx x =
          ((T.toMealyMachine kY kZ hT).cascade (H.toMealyMachine kX kY hH)).lambda (sH, sT) x := by
        ext
        simp only [idx, MealyMachine.cascade_lambda, FinMealy.toMealyMachine_lambda, hst]
      let nextH := (H.toMealyMachine kX kY hH).delta sH x
      let nextT := (T.toMealyMachine kY kZ hT).delta sT ((H.toMealyMachine kX kY hH).lambda sH x)
      have hdel : ((finCascade kX T H).toMealyMachine kX kZ (finCascade_wellFormed hH hT)).delta
          idx x =
          ⟨nextH.1 * T.rows.length + nextT.1,
            by rw [finCascade_rows_length]; exact rowMajor_lt nextH.2 nextT.2⟩ := by
        ext
        simp only [idx, nextH, nextT, FinMealy.toMealyMachine_delta,
          FinMealy.toMealyMachine_lambda, hst]
      rw [hlam, hdel]
      exact congrArg (_ :: ·) (ih nextH nextT)
  intro w
  have h := hfrom w (H.toMealyMachine kX kY hH).init (T.toMealyMachine kY kZ hT).init
  have hinit_eq : ((finCascade kX T H).toMealyMachine kX kZ (finCascade_wellFormed hH hT)).init =
      ⟨((H.toMealyMachine kX kY hH).init).1 * T.rows.length +
        ((T.toMealyMachine kY kZ hT).init).1, by
        rw [finCascade_rows_length]; exact rowMajor_lt (H.toMealyMachine kX kY hH).init.2
          (T.toMealyMachine kY kZ hT).init.2⟩ := by
    ext
    dsimp only
    rw [FinMealy.toMealyMachine_init, FinMealy.toMealyMachine_init, FinMealy.toMealyMachine_init]
    rfl
  change ((finCascade kX T H).toMealyMachine kX kZ (finCascade_wellFormed hH hT)).evalLambdaFrom
      _ w = _
  rw [hinit_eq]
  exact h

/-- Building the cascade product `finCascade kX T H` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finCascade (kX : ℕ) :
    ComputableInPolyTime (fun p : FinMealy × FinMealy => finCascade kX p.1 p.2)
      (encPair encFinMealy encFinMealy) encFinMealy := by
  unfold finCascade gridMap2
  let encTH := encPair encFinMealy encFinMealy
  have hT : ComputableInPolyTime (fun p : FinMealy × FinMealy => p.1) encTH encFinMealy :=
    fst encFinMealy encFinMealy
  have hH : ComputableInPolyTime (fun p : FinMealy × FinMealy => p.2) encTH encFinMealy :=
    snd encFinMealy encFinMealy
  have hlenT : ComputableInPolyTime (fun p : FinMealy × FinMealy => p.1.rows.length)
      encTH encUnary := (length_list _).comp (encFinMealy_rows_polyTime hT)
  have hlenH : ComputableInPolyTime (fun p : FinMealy × FinMealy => p.2.rows.length)
      encTH encUnary := (length_list _).comp (encFinMealy_rows_polyTime hH)
  have hinit : ComputableInPolyTime (fun p : FinMealy × FinMealy =>
      p.2.init * p.1.rows.length + p.1.init) encTH encUnary :=
    unary_add' (unary_mul' (encFinMealy_init_polyTime hH) hlenT) (encFinMealy_init_polyTime hT)
  refine encFinMealy_mk_polyTime hinit ?_
  refine flatMapWithInput (range.comp hlenH) ?_
  let enc1 := encPair encTH encUnary
  refine mapWithInput (range.comp (hlenT.comp (fst encTH encUnary))) ?_
  let enc2 := encPair enc1 encUnary
  refine mapWithInput (const (encOut := encList encUnary) (List.range kX)) ?_
  let enc3 := encPair enc2 encUnary
  have hT3 : ComputableInPolyTime (fun q : (((FinMealy × FinMealy) × ℕ) × ℕ) × ℕ => q.1.1.1.1)
      enc3 encFinMealy :=
    hT.comp ((fst encTH encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary)))
  have hH3 : ComputableInPolyTime (fun q : (((FinMealy × FinMealy) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
      enc3 encFinMealy :=
    hH.comp ((fst encTH encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary)))
  have hsH3 : ComputableInPolyTime (fun q : (((FinMealy × FinMealy) × ℕ) × ℕ) × ℕ => q.1.1.2)
      enc3 encUnary := (snd encTH encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary))
  have hsT3 : ComputableInPolyTime (fun q : (((FinMealy × FinMealy) × ℕ) × ℕ) × ℕ => q.1.2)
      enc3 encUnary := (snd enc1 encUnary).comp (fst enc2 encUnary)
  have hx3 : ComputableInPolyTime (fun q : (((FinMealy × FinMealy) × ℕ) × ℕ) × ℕ => q.2)
      enc3 encUnary := snd enc2 encUnary
  have heH : ComputableInPolyTime
      (fun q : (((FinMealy × FinMealy) × ℕ) × ℕ) × ℕ => q.1.1.1.2.stepAt q.1.1.2 q.2)
      enc3 (encPair encUnary encUnary) :=
    FinMealy.computableInPolyTime_stepAt hH3 hsH3 hx3
  have heT : ComputableInPolyTime
      (fun q : (((FinMealy × FinMealy) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.1.stepAt q.1.2 (q.1.1.1.2.stepAt q.1.1.2 q.2).2)
      enc3 (encPair encUnary encUnary) :=
    FinMealy.computableInPolyTime_stepAt hT3 hsT3 heH.snd'
  have hlenT3 : ComputableInPolyTime
      (fun q : (((FinMealy × FinMealy) × ℕ) × ℕ) × ℕ => q.1.1.1.1.rows.length)
      enc3 encUnary := (length_list _).comp (encFinMealy_rows_polyTime hT3)
  exact (unary_add' (unary_mul' heH.fst' hlenT3) heT.fst').prod heT.snd'

/-! ### Polynomial-time Mealy equivalence checker `mealyEquivCheck` -/

/-- Incoming-edge predicate for product-machine reachability between `M₁` and `M₂`. -/
private def equivInEdge (kX : ℕ) (M₁ M₂ : FinMealy) (v : ℕ) (mask : List Bool) : Bool :=
  let n₁ := M₁.rows.length
  let n₂ := M₂.rows.length
  let t₁ := v / n₂
  let t₂ := v % n₂
  (List.range n₁).any fun s₁ =>
    (List.range n₂).any fun s₂ =>
      mask.getD (s₁ * n₂ + s₂) false &&
        (List.range kX).any fun x =>
          ((M₁.stepAt s₁ x).1 == t₁) && ((M₂.stepAt s₂ x).1 == t₂)

/-- Polynomial-time equivalence checker for two finite Mealy machines with input alphabet
size `kX`. -/
def mealyEquivCheck (kX : ℕ) (M₁ M₂ : FinMealy) : Bool :=
  let n₁ := M₁.rows.length
  let n₂ := M₂.rows.length
  let mask := reachMask (n₁ * n₂) (M₁.init * n₂ + M₂.init) (equivInEdge kX M₁ M₂)
  (List.range n₁).all fun s₁ =>
    (List.range n₂).all fun s₂ =>
      !(mask.getD (s₁ * n₂ + s₂) false) ||
        (List.range kX).all fun x => (M₁.stepAt s₁ x).2 == (M₂.stepAt s₂ x).2

/-- `mealyEquivCheck` is sound and complete for equivalence of well-formed `FinMealy`s. -/
theorem mealyEquivCheck_eq_true_iff {kX kZ : ℕ} {M₁ M₂ : FinMealy}
    (h₁ : M₁.WellFormed kX kZ) (h₂ : M₂.WellFormed kX kZ) :
    mealyEquivCheck kX M₁ M₂ = true ↔
      (M₁.toMealyMachine kX kZ h₁).Equiv (M₂.toMealyMachine kX kZ h₂) := by
  let n₁ := M₁.rows.length
  let n₂ := M₂.rows.length
  let N := n₁ * n₂
  have hn₂ : 0 < n₂ := h₂.1
  let A₁ := M₁.toMealyMachine kX kZ h₁
  let A₂ := M₂.toMealyMachine kX kZ h₂
  let R : ℕ → ℕ → Prop := fun u v =>
    ∃ (s₁ : Fin n₁) (s₂ : Fin n₂) (x : Fin kX),
      u = s₁.1 * n₂ + s₂.1 ∧ v = (A₁.delta s₁ x).1 * n₂ + (A₂.delta s₂ x).1
  have hinit : M₁.init * n₂ + M₂.init < N := rowMajor_lt h₁.2.1 h₂.2.1
  have hR : ∀ u v, R u v → u < N ∧ v < N := by
    rintro u v ⟨s₁, s₂, x, rfl, rfl⟩
    exact ⟨rowMajor_lt s₁.2 s₂.2, rowMajor_lt (A₁.delta s₁ x).2 (A₂.delta s₂ x).2⟩
  have hedge : ∀ v < N, ∀ mask, mask.length = N →
      (equivInEdge kX M₁ M₂ v mask = true ↔ ∃ u < N, mask.getD u false = true ∧ R u v) := by
    intro v hv mask _
    have hv_eq : (v / n₂) * n₂ + (v % n₂) = v := by
      have := Nat.div_add_mod v n₂
      linarith [Nat.mul_comm n₂ (v / n₂)]
    simp only [equivInEdge, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨s₁, hs₁, s₂, hs₂, hm, x, hx, hd₁, hd₂⟩
      refine ⟨s₁ * n₂ + s₂, rowMajor_lt hs₁ hs₂, hm, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, ⟨x, hx⟩, rfl, ?_⟩
      rw [FinMealy.toMealyMachine_delta, FinMealy.toMealyMachine_delta, hd₁, hd₂, hv_eq]
    · rintro ⟨u, _, hm, s₁, s₂, x, rfl, rfl⟩
      refine ⟨s₁.1, s₁.2, s₂.1, s₂.2, hm, x.1, x.2, ?_, ?_⟩
      · rw [rowMajor_div (A₂.delta s₂ x).2, FinMealy.toMealyMachine_delta]
      · rw [rowMajor_mod (A₂.delta s₂ x).2, FinMealy.toMealyMachine_delta]
  have hwalk_iff : ∀ (s₁ : Fin n₁) (s₂ : Fin n₂),
      (∃ k, HasWalk R k (M₁.init * n₂ + M₂.init) (s₁.1 * n₂ + s₂.1)) ↔
        ∃ w : List (Fin kX), A₁.evalDelta w = s₁ ∧ A₂.evalDelta w = s₂ := by
    have hlen_walk : ∀ (k : ℕ) (s₁ : Fin n₁) (s₂ : Fin n₂),
        HasWalk R k (M₁.init * n₂ + M₂.init) (s₁.1 * n₂ + s₂.1) ↔
          ∃ w : List (Fin kX), w.length = k ∧ A₁.evalDelta w = s₁ ∧ A₂.evalDelta w = s₂ := by
      intro k
      induction k with
      | zero =>
        intro s₁ s₂
        constructor
        · intro hw
          generalize hu0 : M₁.init * n₂ + M₂.init = u0 at hw
          generalize hv0 : s₁.1 * n₂ + s₂.1 = v0 at hw
          cases hw
          have heq : M₁.init * n₂ + M₂.init = s₁.1 * n₂ + s₂.1 := hu0.trans hv0.symm
          obtain ⟨e1, e2⟩ := rowMajor_inj h₂.2.1 s₂.2 heq
          refine ⟨[], rfl, Fin.ext ?_, Fin.ext ?_⟩
          · rw [MealyMachine.evalDelta_nil, FinMealy.toMealyMachine_init]; exact e1
          · rw [MealyMachine.evalDelta_nil, FinMealy.toMealyMachine_init]; exact e2
        · rintro ⟨w, hlen, h1, h2⟩
          cases w with
          | cons _ _ => simp at hlen
          | nil =>
            have hs1 : s₁.1 = M₁.init := by
              rw [← h1, MealyMachine.evalDelta_nil, FinMealy.toMealyMachine_init]
            have hs2 : s₂.1 = M₂.init := by
              rw [← h2, MealyMachine.evalDelta_nil, FinMealy.toMealyMachine_init]
            rw [hs1, hs2]; exact .zero _
      | succ k ih =>
        intro s₁ s₂
        constructor
        · intro hw
          generalize hv0 : s₁.1 * n₂ + s₂.1 = v0 at hw
          cases hw with
          | @step _ _ u _ hw' hruv =>
            rcases hruv with ⟨p₁, p₂, x, rfl, hv⟩
            rcases (ih p₁ p₂).mp hw' with ⟨w, hlen, hp1, hp2⟩
            obtain ⟨e1, e2⟩ := rowMajor_inj (A₂.delta p₂ x).2 s₂.2 (hv.symm.trans hv0.symm)
            refine ⟨w ++ [x], by simp [hlen], ?_, ?_⟩
            · rw [MealyMachine.evalDelta_append]
              change A₁.delta (A₁.evalDelta w) x = s₁
              rw [hp1]; exact Fin.ext e1
            · rw [MealyMachine.evalDelta_append]
              change A₂.delta (A₂.evalDelta w) x = s₂
              rw [hp2]; exact Fin.ext e2
        · rintro ⟨w, hlen, h1, h2⟩
          rcases List.eq_nil_or_concat w with rfl | ⟨w', x, rfl⟩
          · simp at hlen
          · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
              Nat.add_right_cancel_iff] at hlen
            rw [List.concat_eq_append] at h1 h2
            rw [MealyMachine.evalDelta_append] at h1 h2
            change A₁.delta (A₁.evalDelta w') x = s₁ at h1
            change A₂.delta (A₂.evalDelta w') x = s₂ at h2
            have hw' := (ih (A₁.evalDelta w') (A₂.evalDelta w')).mpr ⟨w', hlen, rfl, rfl⟩
            exact .step hw' ⟨A₁.evalDelta w', A₂.evalDelta w', x, rfl, by rw [h1, h2]⟩
    intro s₁ s₂
    constructor
    · rintro ⟨k, hw⟩
      rcases (hlen_walk k s₁ s₂).mp hw with ⟨w, _, h1, h2⟩
      exact ⟨w, h1, h2⟩
    · rintro ⟨w, h1, h2⟩
      exact ⟨w.length, (hlen_walk w.length s₁ s₂).mpr ⟨w, rfl, h1, h2⟩⟩
  unfold mealyEquivCheck
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro hcheck w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w x ih =>
      rw [MealyMachine.evalLambda_append, MealyMachine.evalLambda_append]
      change A₁.evalLambda w ++ [A₁.lambda (A₁.evalDelta w) x] =
        A₂.evalLambda w ++ [A₂.lambda (A₂.evalDelta w) x]
      rw [ih]
      congr 1; congr 1
      let s₁ := A₁.evalDelta w
      let s₂ := A₂.evalDelta w
      have hm : (reachMask N (M₁.init * n₂ + M₂.init) (equivInEdge kX M₁ M₂)).getD
          (s₁.1 * n₂ + s₂.1) false = true :=
        (reachMask_getD_iff hinit hR hedge (rowMajor_lt s₁.2 s₂.2)).mpr
          ((hwalk_iff s₁ s₂).mpr ⟨w, rfl, rfl⟩)
      rcases hcheck s₁.1 s₁.2 s₂.1 s₂.2 with hfalse | hall
      · rw [hm] at hfalse; cases hfalse
      · ext
        rw [FinMealy.toMealyMachine_lambda, FinMealy.toMealyMachine_lambda]
        exact hall x.1 x.2
  · intro hequiv s₁ hs₁ s₂ hs₂
    by_cases hm : (reachMask N (M₁.init * n₂ + M₂.init) (equivInEdge kX M₁ M₂)).getD
        (s₁ * n₂ + s₂) false = true
    · right
      intro x hx
      rcases (hwalk_iff ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩).mp
          ((reachMask_getD_iff hinit hR hedge (rowMajor_lt hs₁ hs₂)).mp hm) with ⟨w, h1, h2⟩
      have hw := hequiv (w ++ [⟨x, hx⟩])
      rw [MealyMachine.evalLambda_append, MealyMachine.evalLambda_append] at hw
      change A₁.evalLambda w ++ [A₁.lambda (A₁.evalDelta w) ⟨x, hx⟩] =
        A₂.evalLambda w ++ [A₂.lambda (A₂.evalDelta w) ⟨x, hx⟩] at hw
      rw [hequiv w] at hw
      have hlam : A₁.lambda ⟨s₁, hs₁⟩ ⟨x, hx⟩ = A₂.lambda ⟨s₂, hs₂⟩ ⟨x, hx⟩ := by
        rw [← h1, ← h2]
        exact (List.cons.inj (List.append_cancel_left hw)).1
      have hval := congrArg Fin.val hlam
      rwa [FinMealy.toMealyMachine_lambda, FinMealy.toMealyMachine_lambda] at hval
    · left; exact Bool.eq_false_iff.mpr hm

/-- Checking equivalence of two `FinMealy` machines is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_mealyEquivCheck (kX : ℕ) :
    ComputableInPolyTime (fun p : FinMealy × FinMealy => mealyEquivCheck kX p.1 p.2)
      (encPair encFinMealy encFinMealy) encBool := by
  let encP := encPair encFinMealy encFinMealy
  have hM1 : ComputableInPolyTime (fun p : FinMealy × FinMealy => p.1) encP encFinMealy :=
    fst _ _
  have hM2 : ComputableInPolyTime (fun p : FinMealy × FinMealy => p.2) encP encFinMealy :=
    snd _ _
  have hn1 : ComputableInPolyTime (fun p : FinMealy × FinMealy => p.1.rows.length) encP encUnary :=
    (length_list _).comp (encFinMealy_rows_polyTime hM1)
  have hn2 : ComputableInPolyTime (fun p : FinMealy × FinMealy => p.2.rows.length) encP encUnary :=
    (length_list _).comp (encFinMealy_rows_polyTime hM2)
  have hedge : ComputableInPolyTime
      (fun q : ((FinMealy × FinMealy) × List Bool) × ℕ =>
        equivInEdge kX q.1.1.1 q.1.1.2 q.2 q.1.2)
      (encPair (encPair encP (encList encBool)) encUnary) encBool := by
    unfold equivInEdge
    let enc0 := encPair (encPair encP (encList encBool)) encUnary
    have hp0 : ComputableInPolyTime
        (fun q : ((FinMealy × FinMealy) × List Bool) × ℕ => q.1.1) enc0 encP :=
      (fst encP (encList encBool)).comp (fst _ _)
    refine anyWithInput (range.comp (hn1.comp hp0)) ?_
    let enc1 := encPair enc0 encUnary
    refine anyWithInput (range.comp (hn2.comp (hp0.comp (fst enc0 encUnary)))) ?_
    let enc2 := encPair enc1 encUnary
    have hproj2 : ComputableInPolyTime
        (fun r : ((((FinMealy × FinMealy) × List Bool) × ℕ) × ℕ) × ℕ => r.1.1) enc2 enc0 :=
      (fst enc0 encUnary).comp (fst enc1 encUnary)
    have hmask2 : ComputableInPolyTime
        (fun r : ((((FinMealy × FinMealy) × List Bool) × ℕ) × ℕ) × ℕ => r.1.1.1.2)
        enc2 (encList encBool) := (snd encP (encList encBool)).comp ((fst _ _).comp hproj2)
    have hs1_2 : ComputableInPolyTime
        (fun r : ((((FinMealy × FinMealy) × List Bool) × ℕ) × ℕ) × ℕ => r.1.2) enc2 encUnary :=
      (snd enc0 encUnary).comp (fst enc1 encUnary)
    have hs2_2 : ComputableInPolyTime
        (fun r : ((((FinMealy × FinMealy) × List Bool) × ℕ) × ℕ) × ℕ => r.2) enc2 encUnary :=
      snd enc1 encUnary
    have hn2_2 : ComputableInPolyTime
        (fun r : ((((FinMealy × FinMealy) × List Bool) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2.rows.length)
        enc2 encUnary := hn2.comp (hp0.comp hproj2)
    have hbit : ComputableInPolyTime
        (fun r : ((((FinMealy × FinMealy) × List Bool) × ℕ) × ℕ) × ℕ =>
          r.1.1.1.2.getD (r.1.2 * r.1.1.1.1.2.rows.length + r.2) false) enc2 encBool :=
      listGetDWithInput hmask2 (unary_add' (unary_mul' hs1_2 hn2_2) hs2_2) false
    refine bool_and' hbit ?_
    refine anyWithInput (const (encOut := encList encUnary) (List.range kX)) ?_
    let enc3 := encPair enc2 encUnary
    have hproj3 : ComputableInPolyTime
        (fun r : (((((FinMealy × FinMealy) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1)
        enc3 enc0 := hproj2.comp (fst enc2 encUnary)
    have hp3 := hp0.comp hproj3
    have hv3 : ComputableInPolyTime
        (fun r : (((((FinMealy × FinMealy) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.2)
        enc3 encUnary := (snd _ _).comp hproj3
    have hn2_3 := hn2.comp hp3
    have hs1_3 := hs1_2.comp (fst enc2 encUnary)
    have hs2_3 := hs2_2.comp (fst enc2 encUnary)
    have hx3 : ComputableInPolyTime
        (fun r : (((((FinMealy × FinMealy) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => r.2)
        enc3 encUnary := snd enc2 encUnary
    have hd1 := (FinMealy.computableInPolyTime_stepAt (hM1.comp hp3) hs1_3 hx3).fst'
    have hd2 := (FinMealy.computableInPolyTime_stepAt (hM2.comp hp3) hs2_3 hx3).fst'
    exact bool_and' (unary_beq hd1 (unary_div' hv3 hn2_3)) (unary_beq hd2 (unary_mod' hv3 hn2_3))
  have hmask : ComputableInPolyTime
      (fun p : FinMealy × FinMealy =>
        reachMask (p.1.rows.length * p.2.rows.length)
          (p.1.init * p.2.rows.length + p.2.init) (equivInEdge kX p.1 p.2))
      encP (encList encBool) :=
    computableInPolyTime_reachMask (unary_mul' hn1 hn2)
      (unary_add' (unary_mul' (encFinMealy_init_polyTime hM1) hn2) (encFinMealy_init_polyTime hM2))
      hedge
  unfold mealyEquivCheck
  refine allWithInput (range.comp hn1) ?_
  let enc1 := encPair encP encUnary
  refine allWithInput (range.comp (hn2.comp (fst encP encUnary))) ?_
  let enc2 := encPair enc1 encUnary
  have hp2 : ComputableInPolyTime (fun r : ((FinMealy × FinMealy) × ℕ) × ℕ => r.1.1) enc2 encP :=
    (fst encP encUnary).comp (fst enc1 encUnary)
  have hs1_2 : ComputableInPolyTime (fun r : ((FinMealy × FinMealy) × ℕ) × ℕ => r.1.2)
      enc2 encUnary := (snd encP encUnary).comp (fst enc1 encUnary)
  have hs2_2 : ComputableInPolyTime (fun r : ((FinMealy × FinMealy) × ℕ) × ℕ => r.2)
      enc2 encUnary := snd enc1 encUnary
  have hnotbit : ComputableInPolyTime
      (fun r : ((FinMealy × FinMealy) × ℕ) × ℕ =>
        !((reachMask (r.1.1.1.rows.length * r.1.1.2.rows.length)
          (r.1.1.1.init * r.1.1.2.rows.length + r.1.1.2.init)
          (equivInEdge kX r.1.1.1 r.1.1.2)).getD (r.1.2 * r.1.1.2.rows.length + r.2) false))
      enc2 encBool :=
    bool_not.comp (listGetDWithInput (hmask.comp hp2)
      (unary_add' (unary_mul' hs1_2 (hn2.comp hp2)) hs2_2) false)
  refine bool_or' hnotbit ?_
  refine allWithInput (const (encOut := encList encUnary) (List.range kX)) ?_
  let enc3 := encPair enc2 encUnary
  have hp3 := hp2.comp (fst enc2 encUnary)
  have hs1_3 := hs1_2.comp (fst enc2 encUnary)
  have hs2_3 := hs2_2.comp (fst enc2 encUnary)
  have hx3 : ComputableInPolyTime (fun r : (((FinMealy × FinMealy) × ℕ) × ℕ) × ℕ => r.2)
      enc3 encUnary := snd enc2 encUnary
  exact unary_beq
    (FinMealy.computableInPolyTime_stepAt (hM1.comp hp3) hs1_3 hx3).snd'
    (FinMealy.computableInPolyTime_stepAt (hM2.comp hp3) hs2_3 hx3).snd'

/-! ### Polynomial-time IS Mealy implementation checker `isImplCheck` -/

/-- Incoming-edge predicate for product reachability between a candidate implementation `M`
and an IS Mealy machine `N` along transitions defined in `N`. -/
private def isImplInEdge (kY : ℕ) (M : FinMealy) (N : FinISMealy)
    (v : ℕ) (mask : List Bool) : Bool :=
  let nM := M.rows.length
  let nN := N.rows.length
  let tM := v / nN
  let tN := v % nN
  (List.range nM).any fun sM =>
    (List.range nN).any fun sN =>
      mask.getD (sM * nN + sN) false &&
        (List.range kY).any fun y =>
          (N.stepAt sN y).elim false fun e =>
            ((M.stepAt sM y).1 == tM) && (e.1 == tN)

/-- Polynomial-time checker deciding whether `M` implements the IS Mealy machine `N` over
input alphabet size `kY`. -/
def isImplCheck (kY : ℕ) (M : FinMealy) (N : FinISMealy) : Bool :=
  let nM := M.rows.length
  let nN := N.rows.length
  let mask := reachMask (nM * nN) (M.init * nN + N.init) (isImplInEdge kY M N)
  (List.range nM).all fun sM =>
    (List.range nN).all fun sN =>
      !(mask.getD (sM * nN + sN) false) ||
        (List.range kY).all fun y =>
          (N.stepAt sN y).elim true fun e => (M.stepAt sM y).2 == e.2

/-- `isImplCheck` is sound and complete for `ISMealyMachine.Implements`. -/
theorem isImplCheck_eq_true_iff {kY kZ : ℕ} {M : FinMealy} {N : FinISMealy}
    (hM : M.WellFormed kY kZ) (hN : N.WellFormed kY kZ) :
    isImplCheck kY M N = true ↔
      (N.toISMealyMachine kY kZ hN).Implements (M.toMealyMachine kY kZ hM) := by
  let nM := M.rows.length
  let nN := N.rows.length
  let Ntot := nM * nN
  let AM := M.toMealyMachine kY kZ hM
  let AN := N.toISMealyMachine kY kZ hN
  let R : ℕ → ℕ → Prop := fun u v =>
    ∃ (sM : Fin nM) (sN : Fin nN) (y : Fin kY) (tN : Fin nN) (z : Fin kZ),
      AN.step sN y = some (tN, z) ∧
        u = sM.1 * nN + sN.1 ∧ v = (AM.delta sM y).1 * nN + tN.1
  have hinit : M.init * nN + N.init < Ntot := rowMajor_lt hM.2.1 hN.2.1
  have hR : ∀ u v, R u v → u < Ntot ∧ v < Ntot := by
    rintro u v ⟨sM, sN, y, tN, _, _, rfl, rfl⟩
    exact ⟨rowMajor_lt sM.2 sN.2, rowMajor_lt (AM.delta sM y).2 tN.2⟩
  have hedge : ∀ v < Ntot, ∀ mask, mask.length = Ntot →
      (isImplInEdge kY M N v mask = true ↔ ∃ u < Ntot, mask.getD u false = true ∧ R u v) := by
    intro v hv mask _
    have hv_eq : (v / nN) * nN + (v % nN) = v := by
      have := Nat.div_add_mod v nN
      linarith [Nat.mul_comm nN (v / nN)]
    simp only [isImplInEdge, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨sM, hsM, sN, hsN, hm, y, hy, helim⟩
      cases hstep : N.stepAt sN y with
      | none => simp [hstep] at helim
      | some e =>
        simp only [hstep, Option.elim_some, Bool.and_eq_true, beq_iff_eq] at helim
        rcases helim with ⟨hdM, hdN⟩
        have hlt := FinISMealy.stepAt_lt hN hsN hy hstep
        refine ⟨sM * nN + sN, rowMajor_lt hsM hsN, hm,
          ⟨sM, hsM⟩, ⟨sN, hsN⟩, ⟨y, hy⟩, ⟨e.1, hlt.1⟩, ⟨e.2, hlt.2⟩, ?_, rfl, ?_⟩
        · exact (FinISMealy.toISMealyMachine_step_eq_some_iff kY kZ N hN _ _ _ _).mpr hstep
        · dsimp only [AM]; rw [FinMealy.toMealyMachine_delta, hdM, hdN, hv_eq]
    · rintro ⟨u, _, hm, sM, sN, y, tN, z, hstep, rfl, rfl⟩
      have hst := (FinISMealy.toISMealyMachine_step_eq_some_iff kY kZ N hN _ _ _ _).mp hstep
      refine ⟨sM.1, sM.2, sN.1, sN.2, hm, y.1, y.2, ?_⟩
      simp only [hst, Option.elim_some, Bool.and_eq_true, beq_iff_eq]
      exact ⟨by rw [rowMajor_div tN.2, FinMealy.toMealyMachine_delta],
        by rw [rowMajor_mod tN.2]⟩
  have heval_append : ∀ (s : Fin nN) (w : List (Fin kY)) (y : Fin kY) (t : Fin nN)
      (zs : List (Fin kZ)),
      AN.evalFrom s (w ++ [y]) = some (t, zs) ↔
        ∃ s' zs' z, AN.evalFrom s w = some (s', zs') ∧ AN.step s' y = some (t, z) ∧
          zs = zs' ++ [z] := by
    intro s w
    induction w generalizing s with
    | nil =>
      intro y t zs
      simp only [List.nil_append, ISMealyMachine.evalFrom_cons, ISMealyMachine.evalFrom_nil]
      cases hst : AN.step s y with
      | none => simp [hst]
      | some p =>
        rcases p with ⟨t', z'⟩
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨s, [], z', ⟨rfl, rfl⟩, hst, rfl⟩
        · rintro ⟨s', zs', z, ⟨rfl, rfl⟩, h2, rfl⟩
          rw [hst] at h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h2
          exact ⟨h2.1, by simp [h2.2]⟩
    | cons a w ih =>
      intro y t zs
      simp only [List.cons_append, ISMealyMachine.evalFrom_cons]
      cases hst : AN.step s a with
      | none => simp
      | some p =>
        rcases p with ⟨s1, z1⟩
        constructor
        · intro hev
          cases hrec : AN.evalFrom s1 (w ++ [y]) with
          | none => simp [hrec] at hev
          | some q =>
            rcases q with ⟨t', zs'⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            rcases (ih s1 y t' zs').mp hrec with ⟨s', zs'', z, hw, hsy, rfl⟩
            exact ⟨s', z1 :: zs'', z, by simp [hw], hsy, rfl⟩
        · rintro ⟨s', zs', z, hw, hsy, rfl⟩
          cases hrec : AN.evalFrom s1 w with
          | none => simp [hrec] at hw
          | some q =>
            rcases q with ⟨s'', zs''⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hw
            rcases hw with ⟨rfl, rfl⟩
            have hnext := (ih s1 y t (zs'' ++ [z])).mpr ⟨s'', zs'', z, hrec, hsy, rfl⟩
            simp [hnext]
  have hwalk_iff : ∀ (sM : Fin nM) (sN : Fin nN),
      (∃ k, HasWalk R k (M.init * nN + N.init) (sM.1 * nN + sN.1)) ↔
        ∃ (w : List (Fin kY)) (zs : List (Fin kZ)),
          AM.evalDelta w = sM ∧ AN.eval w = some (sN, zs) := by
    have hlen_walk : ∀ (k : ℕ) (sM : Fin nM) (sN : Fin nN),
        HasWalk R k (M.init * nN + N.init) (sM.1 * nN + sN.1) ↔
          ∃ (w : List (Fin kY)) (zs : List (Fin kZ)),
            w.length = k ∧ AM.evalDelta w = sM ∧ AN.eval w = some (sN, zs) := by
      intro k
      induction k with
      | zero =>
        intro sM sN
        constructor
        · intro hw
          generalize hu0 : M.init * nN + N.init = u0 at hw
          generalize hv0 : sM.1 * nN + sN.1 = v0 at hw
          cases hw
          obtain ⟨e1, e2⟩ := rowMajor_inj hN.2.1 sN.2 (hu0.trans hv0.symm)
          have h1 : AM.evalDelta [] = sM := Fin.ext (by
            rw [MealyMachine.evalDelta_nil, FinMealy.toMealyMachine_init]; exact e1)
          have h2 : AN.init = sN := Fin.ext (by rw [FinISMealy.toISMealyMachine_init]; exact e2)
          exact ⟨[], [], rfl, h1, by
            simp [ISMealyMachine.eval_eq_evalFrom, ISMealyMachine.evalFrom_nil, h2]⟩
        · rintro ⟨w, zs, hlen, h1, h2⟩
          cases w with
          | cons _ _ => simp at hlen
          | nil =>
            simp only [ISMealyMachine.eval_eq_evalFrom, ISMealyMachine.evalFrom_nil,
              Option.some.injEq, Prod.mk.injEq] at h2
            have hsM : sM.1 = M.init := by
              rw [← h1, MealyMachine.evalDelta_nil, FinMealy.toMealyMachine_init]
            have hsN : sN.1 = N.init := by
              rw [← h2.1, FinISMealy.toISMealyMachine_init]
            rw [hsM, hsN]; exact .zero _
      | succ k ih =>
        intro sM sN
        constructor
        · intro hw
          generalize hv0 : sM.1 * nN + sN.1 = v0 at hw
          cases hw with
          | @step _ _ u _ hw' hruv =>
            rcases hruv with ⟨pM, pN, y, tN, z, hstep, rfl, hv⟩
            rcases (ih pM pN).mp hw' with ⟨w, zs, hlen, hpM, hpN⟩
            obtain ⟨e1, e2⟩ := rowMajor_inj tN.2 sN.2 (hv.symm.trans hv0.symm)
            have htN : tN = sN := Fin.ext e2
            subst htN
            refine ⟨w ++ [y], zs ++ [z], by simp [hlen], ?_, ?_⟩
            · rw [MealyMachine.evalDelta_append]
              change AM.delta (AM.evalDelta w) y = sM
              rw [hpM]; exact Fin.ext e1
            · exact (heval_append AN.init w y tN (zs ++ [z])).mpr ⟨pN, zs, z, hpN, hstep, rfl⟩
        · rintro ⟨w, zs, hlen, h1, h2⟩
          rcases List.eq_nil_or_concat w with rfl | ⟨w', y, rfl⟩
          · simp at hlen
          · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
              Nat.add_right_cancel_iff] at hlen
            rw [List.concat_eq_append] at h1 h2
            rw [MealyMachine.evalDelta_append] at h1
            change AM.delta (AM.evalDelta w') y = sM at h1
            rcases (heval_append AN.init w' y sN zs).mp h2 with ⟨pN, zs', z, hpN, hstep, _⟩
            have hw' := (ih (AM.evalDelta w') pN).mpr ⟨w', zs', hlen, rfl, hpN⟩
            exact .step hw' ⟨AM.evalDelta w', pN, y, sN, z, hstep, rfl, by rw [h1]⟩
    intro sM sN
    exact ⟨fun ⟨k, hw⟩ => by
        rcases (hlen_walk k sM sN).mp hw with ⟨w, zs, _, h1, h2⟩; exact ⟨w, zs, h1, h2⟩,
      fun ⟨w, zs, h1, h2⟩ => ⟨w.length, (hlen_walk w.length sM sN).mpr ⟨w, zs, rfl, h1, h2⟩⟩⟩
  unfold isImplCheck
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro hcheck w tN zs heval
    induction w using List.reverseRecOn generalizing tN zs with
    | nil =>
      simp only [ISMealyMachine.eval_eq_evalFrom, ISMealyMachine.evalFrom_nil, Option.some.injEq,
        Prod.mk.injEq] at heval
      rw [← heval.2]; rfl
    | append_singleton w y ih =>
      rcases (heval_append AN.init w y tN zs).mp heval with ⟨pN, zs', z, hpN, hstep, rfl⟩
      rw [MealyMachine.evalLambda_append]
      change AM.evalLambda w ++ [AM.lambda (AM.evalDelta w) y] = zs' ++ [z]
      rw [ih pN zs' hpN]
      congr 1; congr 1
      let sM := AM.evalDelta w
      have hm : (reachMask Ntot (M.init * nN + N.init) (isImplInEdge kY M N)).getD
          (sM.1 * nN + pN.1) false = true :=
        (reachMask_getD_iff hinit hR hedge (rowMajor_lt sM.2 pN.2)).mpr
          ((hwalk_iff sM pN).mpr ⟨w, zs', rfl, hpN⟩)
      rcases hcheck sM.1 sM.2 pN.1 pN.2 with hfalse | hall
      · rw [hm] at hfalse; cases hfalse
      · have hst := (FinISMealy.toISMealyMachine_step_eq_some_iff kY kZ N hN _ _ _ _).mp hstep
        have hy := hall y.1 y.2
        simp only [hst, Option.elim_some, beq_iff_eq] at hy
        ext
        rw [FinMealy.toMealyMachine_lambda]
        exact hy
  · intro himpl sM hsM sN hsN
    by_cases hm : (reachMask Ntot (M.init * nN + N.init) (isImplInEdge kY M N)).getD
        (sM * nN + sN) false = true
    · right
      intro y hy
      rcases (hwalk_iff ⟨sM, hsM⟩ ⟨sN, hsN⟩).mp
          ((reachMask_getD_iff hinit hR hedge (rowMajor_lt hsM hsN)).mp hm) with ⟨w, zs, h1, h2⟩
      cases hst : N.stepAt sN y with
      | none => simp
      | some e =>
        simp only [Option.elim_some, beq_iff_eq]
        have hlt := FinISMealy.stepAt_lt hN hsN hy hst
        have hstep : AN.step ⟨sN, hsN⟩ ⟨y, hy⟩ = some (⟨e.1, hlt.1⟩, ⟨e.2, hlt.2⟩) :=
          (FinISMealy.toISMealyMachine_step_eq_some_iff kY kZ N hN _ _ _ _).mpr hst
        have hev : AN.eval (w ++ [⟨y, hy⟩]) = some (⟨e.1, hlt.1⟩, zs ++ [⟨e.2, hlt.2⟩]) := by
          change AN.evalFrom AN.init (w ++ [⟨y, hy⟩]) = some (⟨e.1, hlt.1⟩, zs ++ [⟨e.2, hlt.2⟩])
          exact (heval_append AN.init w ⟨y, hy⟩ ⟨e.1, hlt.1⟩ (zs ++ [⟨e.2, hlt.2⟩])).mpr
            ⟨⟨sN, hsN⟩, zs, ⟨e.2, hlt.2⟩, h2, hstep, rfl⟩
        have hw1 := himpl w ⟨sN, hsN⟩ zs h2
        have hw2 := himpl (w ++ [⟨y, hy⟩]) ⟨e.1, hlt.1⟩ (zs ++ [⟨e.2, hlt.2⟩]) hev
        rw [MealyMachine.evalLambda_append] at hw2
        change AM.evalLambda w ++ [AM.lambda (AM.evalDelta w) ⟨y, hy⟩] = zs ++ [⟨e.2, hlt.2⟩] at hw2
        rw [hw1] at hw2
        have hlam : AM.lambda ⟨sM, hsM⟩ ⟨y, hy⟩ = ⟨e.2, hlt.2⟩ := by
          rw [← h1]
          exact (List.cons.inj (List.append_cancel_left hw2)).1
        have hval := congrArg Fin.val hlam
        dsimp only [AM] at hval
        rwa [FinMealy.toMealyMachine_lambda] at hval
    · left; exact Bool.eq_false_iff.mpr hm

/-- Checking whether `M` implements `N` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isImplCheck (kY : ℕ) :
    ComputableInPolyTime (fun p : FinMealy × FinISMealy => isImplCheck kY p.1 p.2)
      (encPair encFinMealy encFinISMealy) encBool := by
  let encP := encPair encFinMealy encFinISMealy
  have hM : ComputableInPolyTime (fun p : FinMealy × FinISMealy => p.1) encP encFinMealy :=
    fst _ _
  have hN : ComputableInPolyTime (fun p : FinMealy × FinISMealy => p.2) encP encFinISMealy :=
    snd _ _
  have hnM : ComputableInPolyTime (fun p : FinMealy × FinISMealy => p.1.rows.length)
      encP encUnary := (length_list _).comp (encFinMealy_rows_polyTime hM)
  have hnN : ComputableInPolyTime (fun p : FinMealy × FinISMealy => p.2.rows.length)
      encP encUnary := (length_list _).comp (encFinISMealy_rows_polyTime hN)
  have hedge : ComputableInPolyTime
      (fun q : ((FinMealy × FinISMealy) × List Bool) × ℕ =>
        isImplInEdge kY q.1.1.1 q.1.1.2 q.2 q.1.2)
      (encPair (encPair encP (encList encBool)) encUnary) encBool := by
    unfold isImplInEdge
    let enc0 := encPair (encPair encP (encList encBool)) encUnary
    have hp0 : ComputableInPolyTime
        (fun q : ((FinMealy × FinISMealy) × List Bool) × ℕ => q.1.1) enc0 encP :=
      (fst encP (encList encBool)).comp (fst _ _)
    refine anyWithInput (range.comp (hnM.comp hp0)) ?_
    let enc1 := encPair enc0 encUnary
    refine anyWithInput (range.comp (hnN.comp (hp0.comp (fst enc0 encUnary)))) ?_
    let enc2 := encPair enc1 encUnary
    have hproj2 : ComputableInPolyTime
        (fun r : ((((FinMealy × FinISMealy) × List Bool) × ℕ) × ℕ) × ℕ => r.1.1) enc2 enc0 :=
      (fst enc0 encUnary).comp (fst enc1 encUnary)
    have hmask2 : ComputableInPolyTime
        (fun r : ((((FinMealy × FinISMealy) × List Bool) × ℕ) × ℕ) × ℕ => r.1.1.1.2)
        enc2 (encList encBool) := (snd encP (encList encBool)).comp ((fst _ _).comp hproj2)
    have hsM2 : ComputableInPolyTime
        (fun r : ((((FinMealy × FinISMealy) × List Bool) × ℕ) × ℕ) × ℕ => r.1.2) enc2 encUnary :=
      (snd enc0 encUnary).comp (fst enc1 encUnary)
    have hsN2 : ComputableInPolyTime
        (fun r : ((((FinMealy × FinISMealy) × List Bool) × ℕ) × ℕ) × ℕ => r.2) enc2 encUnary :=
      snd enc1 encUnary
    have hnN2 := hnN.comp (hp0.comp hproj2)
    have hbit := listGetDWithInput hmask2 (unary_add' (unary_mul' hsM2 hnN2) hsN2) false
    refine bool_and' hbit ?_
    refine anyWithInput (const (encOut := encList encUnary) (List.range kY)) ?_
    let enc3 := encPair enc2 encUnary
    have hproj3 := hproj2.comp (fst enc2 encUnary)
    have hp3 := hp0.comp hproj3
    have hv3 : ComputableInPolyTime
        (fun r : (((((FinMealy × FinISMealy) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.2)
        enc3 encUnary := (snd _ _).comp hproj3
    have hnN3 := hnN.comp hp3
    have hsM3 := hsM2.comp (fst enc2 encUnary)
    have hsN3 := hsN2.comp (fst enc2 encUnary)
    have hy3 : ComputableInPolyTime
        (fun r : (((((FinMealy × FinISMealy) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => r.2)
        enc3 encUnary := snd enc2 encUnary
    have hstepN := FinISMealy.computableInPolyTime_stepAt (hN.comp hp3) hsN3 hy3
    have hdM := (FinMealy.computableInPolyTime_stepAt (hM.comp hp3) hsM3 hy3).fst'
    have hdiv := unary_div' hv3 hnN3
    have hmod := unary_mod' hv3 hnN3
    refine optionElimWithInput hstepN (const false) ?_
    exact bool_and' (unary_beq (hdM.comp (fst _ _)) (hdiv.comp (fst _ _)))
      (unary_beq (snd _ _).fst' (hmod.comp (fst _ _)))
  have hmask : ComputableInPolyTime
      (fun p : FinMealy × FinISMealy =>
        reachMask (p.1.rows.length * p.2.rows.length)
          (p.1.init * p.2.rows.length + p.2.init) (isImplInEdge kY p.1 p.2))
      encP (encList encBool) :=
    computableInPolyTime_reachMask (unary_mul' hnM hnN)
      (unary_add' (unary_mul' (encFinMealy_init_polyTime hM) hnN)
        (encFinISMealy_init_polyTime hN)) hedge
  unfold isImplCheck
  refine allWithInput (range.comp hnM) ?_
  let enc1 := encPair encP encUnary
  refine allWithInput (range.comp (hnN.comp (fst encP encUnary))) ?_
  let enc2 := encPair enc1 encUnary
  have hp2 : ComputableInPolyTime (fun r : ((FinMealy × FinISMealy) × ℕ) × ℕ => r.1.1) enc2 encP :=
    (fst encP encUnary).comp (fst enc1 encUnary)
  have hsM2 : ComputableInPolyTime (fun r : ((FinMealy × FinISMealy) × ℕ) × ℕ => r.1.2)
      enc2 encUnary := (snd encP encUnary).comp (fst enc1 encUnary)
  have hsN2 : ComputableInPolyTime (fun r : ((FinMealy × FinISMealy) × ℕ) × ℕ => r.2)
      enc2 encUnary := snd enc1 encUnary
  have hnotbit := bool_not.comp (listGetDWithInput (hmask.comp hp2)
    (unary_add' (unary_mul' hsM2 (hnN.comp hp2)) hsN2) false)
  refine bool_or' hnotbit ?_
  refine allWithInput (const (encOut := encList encUnary) (List.range kY)) ?_
  let enc3 := encPair enc2 encUnary
  have hp3 := hp2.comp (fst enc2 encUnary)
  have hsM3 := hsM2.comp (fst enc2 encUnary)
  have hsN3 := hsN2.comp (fst enc2 encUnary)
  have hy3 : ComputableInPolyTime (fun r : (((FinMealy × FinISMealy) × ℕ) × ℕ) × ℕ => r.2)
      enc3 encUnary := snd enc2 encUnary
  have hstepN := FinISMealy.computableInPolyTime_stepAt (hN.comp hp3) hsN3 hy3
  have houtM := (FinMealy.computableInPolyTime_stepAt (hM.comp hp3) hsM3 hy3).snd'
  refine optionElimWithInput hstepN (const true) ?_
  exact unary_beq (houtM.comp (fst _ _)) (snd _ _).snd'

end Papers.arxiv_2105_10292
