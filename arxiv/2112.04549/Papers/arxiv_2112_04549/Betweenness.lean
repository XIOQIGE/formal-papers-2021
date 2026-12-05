module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.BetweennessBase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Las Vegas All-Distances Simulation via Betweenness Queries (Section 4.3)

Self-contained Lean 4 proof (under standard Lean axioms) of the betweenness-to-all-distances
simulation cited in Section 4.3 of Mathieu and Zhou (`arXiv:2112.04549`, `main.tex:755`,
Abrahamsen et al. 2016 Lemma 16):

* `BetSampleStep`, `BetTape`, `betSampleCount`: finite uniform sample space for randomized
  divide-and-conquer betweenness simulation.
* `betweennessAllDistAlgo`: a Las Vegas `Cslib.FreeM (BetweennessQuery (Fin n)) (Fin n → ℕ)`
  algorithm computing exact shortest-path distances `G.dist r` from any root `r` on any connected
  graph `G` of maximum degree at most `Δ`.
* `betweennessAllDistAlgo_eval`: exact deterministic correctness for EVERY random tape `ω`.
* `betweennessAllDistAlgo_expected_queries` and `betweennessAllDistAlgo_expected_queries_le_log2`:
  expected query complexity `O(Δ² · n · (log₂ n)²)` (`Õ(Δ² · n)`).
-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2112_04549

section BetweennessAlgorithm

/-- One recursive node's uniform random draws for every possible subproblem size `m ∈ [1, n]`. -/
abbrev BetSampleStep (n t : ℕ) : Type := (m : Fin n) → Fin t → Fin (m.1 + 1)

/-- Full finite uniform random tape indexed by `2 * n` disjoint recursion-tree slots. -/
abbrev BetTape (n t : ℕ) : Type := Fin (2 * n) → BetSampleStep n t

/-- Number of random witnesses sampled per divide-and-conquer node:
`t = ⌈1200 * Δ * (log n + 1)⌉₊`. -/
noncomputable def betSampleCount (Δ n : ℕ) : ℕ :=
  ⌈1200 * (Δ : ℝ) * (Real.log (n : ℝ) + 1)⌉₊

/-- Exact `O(|U|²)` fallback computing `G.dist r` on `U` using all-pairs betweenness queries. -/
def betweennessFallback {n : ℕ} (r : Fin n) (U : Finset (Fin n)) :
    Cslib.FreeM (BetweennessQuery (Fin n)) (Fin n → ℕ) :=
  let uList : List (Fin n) := U.sort (· ≤ ·)
  let qs : List (Fin n × Fin n × Fin n) :=
    uList.flatMap fun y ↦ uList.map fun x ↦ (r, y, x)
  do
    let bs ← askBetweenList qs
    let tab : List ((Fin n × Fin n) × Bool) :=
      (uList.flatMap fun y ↦ uList.map fun x ↦ (y, x)).zip bs
    let prec : Fin n → Fin n → Bool := fun y x ↦
      match tab.find? fun e ↦ e.1 == (y, x) with
      | some e => e.2
      | none => false
    pure (distFromTable U prec U.card)

private theorem find?_zip_map {α β : Type*} [BEq α] [LawfulBEq α] (l : List α) (f : α → β)
    (hl : l.Nodup) {a : α} (ha : a ∈ l) :
    (l.zip (l.map f)).find? (fun e ↦ e.1 == a) = some (a, f a) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [hbeq]
      have hnd := List.nodup_cons.mp hl
      have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      exact ih hnd.2 ha'

private theorem nodup_flatMap_pair {α : Type*} (l : List α) (hl : l.Nodup) :
    (l.flatMap fun y ↦ l.map fun x ↦ (y, x)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun y _ ↦ hl.map fun x₁ x₂ h ↦ (Prod.mk.inj h).2, ?_⟩
  refine hl.imp fun {y₁ y₂} hne ↦ ?_
  intro p hp1 hp2
  obtain ⟨x₁, _, rfl⟩ := List.mem_map.mp hp1
  obtain ⟨x₂, _, hEq⟩ := List.mem_map.mp hp2
  exact hne (Prod.mk.inj hEq).1.symm

private theorem eval_betweennessFallback {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {r : Fin n} {U : Finset (Fin n)} (hDC : DownClosed G r U) :
    ∀ x ∈ U, (betweennessFallback r U).eval (BetweennessQuery.oracleOf G) x = G.dist r x := by
  intro x hx
  set uList := U.sort (· ≤ ·)
  have hu_nd : uList.Nodup := Finset.sort_nodup U (· ≤ ·)
  have hu_mem : ∀ z : Fin n, z ∈ uList ↔ z ∈ U := fun z ↦ Finset.mem_sort (· ≤ ·)
  set pairs := uList.flatMap fun y ↦ uList.map fun x ↦ (y, x)
  have hpairs_nd : pairs.Nodup := nodup_flatMap_pair uList hu_nd
  have hqs_eq : (uList.flatMap fun y ↦ uList.map fun x ↦ (r, y, x)) =
      pairs.map fun p ↦ (r, p.1, p.2) := by
    simp only [pairs, List.map_flatMap, List.map_map, Function.comp_def]
  have hval : (betweennessFallback r U).eval (BetweennessQuery.oracleOf G) x =
      distFromTable U (fun y z ↦
        match (pairs.zip (pairs.map fun p ↦
            BetweennessQuery.oracleOf G (.between r p.1 p.2))).find? fun e ↦ e.1 == (y, z) with
        | some e => e.2
        | none => false) U.card x := by
    simp only [betweennessFallback, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
      eval_askBetweenList]
    change distFromTable U (fun y z ↦
      match (pairs.zip ((uList.flatMap fun y ↦ uList.map fun x ↦ (r, y, x)).map
          fun q ↦ BetweennessQuery.oracleOf G (.between q.1 q.2.1 q.2.2))).find?
          fun e ↦ e.1 == (y, z) with
      | some e => e.2
      | none => false) U.card x = _
    rw [hqs_eq, List.map_map]
    rfl
  rw [hval]
  refine distFromTable_eq_dist hconn hDC _ ?_ U.card x hx
    (dist_lt_card_of_downClosed hconn hDC x hx).le
  intro y hy z hz
  have hmem : (y, z) ∈ pairs :=
    List.mem_flatMap.mpr ⟨y, (hu_mem y).mpr hy, List.mem_map.mpr ⟨z, (hu_mem z).mpr hz, rfl⟩⟩
  rw [find?_zip_map pairs (fun p : Fin n × Fin n ↦
      BetweennessQuery.oracleOf G (.between r p.1 p.2)) hpairs_nd hmem]
  simp [BetweennessQuery.oracleOf_between]

private theorem countQueries_betweennessFallback {n : ℕ}
    (oracle : {ι : Type} → BetweennessQuery (Fin n) ι → ι) (r : Fin n) (U : Finset (Fin n)) :
    (betweennessFallback r U).countQueries oracle = U.card ^ 2 := by
  simp only [betweennessFallback, Cslib.FreeM.countQueries_bind, countQueries_askBetweenList,
    Cslib.FreeM.countQueries_pure, add_zero, List.length_flatMap, List.length_map,
    Finset.length_sort]
  rw [List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_sort, sq]

/-- Count hits `|{j | bs[j] = true}|` using `askBetweenList` for one candidate `y`. -/
def countHitsForCandidate {n : ℕ} (r y : Fin n) (samples : List (Fin n)) :
    Cslib.FreeM (BetweennessQuery (Fin n)) ℕ := do
  let bs ← askBetweenList (samples.map fun w ↦ (r, y, w))
  pure (bs.countP id)

private theorem eval_countHitsForCandidate {n : ℕ}
    (oracle : {ι : Type} → BetweennessQuery (Fin n) ι → ι) (r y : Fin n)
    (samples : List (Fin n)) :
    (countHitsForCandidate r y samples).eval oracle =
      samples.countP fun w ↦ oracle (.between r y w) := by
  simp only [countHitsForCandidate, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
    eval_askBetweenList, List.map_map, List.countP_map]
  rfl

private theorem countQueries_countHitsForCandidate {n : ℕ}
    (oracle : {ι : Type} → BetweennessQuery (Fin n) ι → ι) (r y : Fin n)
    (samples : List (Fin n)) :
    (countHitsForCandidate r y samples).countQueries oracle = samples.length := by
  simp [countHitsForCandidate, countQueries_askBetweenList]

/-- Evaluate `countHitsForCandidate` for every `y ∈ ys` and return the first `y` whose empirical
hit count `c` lies in `[7 / (24 * Δ), 5 / 8]`. -/
def findEmpiricalPivot {n Δ t : ℕ} (r : Fin n) (samples : List (Fin n)) :
    List (Fin n) → Cslib.FreeM (BetweennessQuery (Fin n)) (Option (Fin n))
  | [] => pure none
  | y :: ys => do
    let c ← countHitsForCandidate r y samples
    let rest ← findEmpiricalPivot (Δ := Δ) (t := t) r samples ys
    if 7 * t ≤ 24 * Δ * c ∧ 8 * c ≤ 5 * t then pure (some y) else pure rest

private theorem countQueries_findEmpiricalPivot {n Δ t : ℕ}
    (oracle : {ι : Type} → BetweennessQuery (Fin n) ι → ι) (r : Fin n) (samples : List (Fin n)) :
    ∀ ys : List (Fin n),
      (findEmpiricalPivot (Δ := Δ) (t := t) r samples ys).countQueries oracle =
        ys.length * samples.length
  | [] => by simp [findEmpiricalPivot]
  | y :: ys => by
    simp only [findEmpiricalPivot, Cslib.FreeM.countQueries_bind,
      countQueries_countHitsForCandidate, countQueries_findEmpiricalPivot oracle r samples ys,
      List.length_cons]
    split_ifs <;> simp [Nat.add_mul, Nat.add_comm]

private theorem eval_findEmpiricalPivot_mem {n Δ t : ℕ}
    (oracle : {ι : Type} → BetweennessQuery (Fin n) ι → ι) (r : Fin n) (samples : List (Fin n)) :
    ∀ ys : List (Fin n),
      (∀ p : Fin n, (findEmpiricalPivot (Δ := Δ) (t := t) r samples ys).eval oracle = some p →
        p ∈ ys ∧
        7 * t ≤ 24 * Δ * (samples.countP fun w ↦ oracle (.between r p w)) ∧
        8 * (samples.countP fun w ↦ oracle (.between r p w)) ≤ 5 * t) ∧
      ((findEmpiricalPivot (Δ := Δ) (t := t) r samples ys).eval oracle = none →
        ∀ y ∈ ys, ¬ (7 * t ≤ 24 * Δ * (samples.countP fun w ↦ oracle (.between r y w)) ∧
          8 * (samples.countP fun w ↦ oracle (.between r y w)) ≤ 5 * t))
  | [] => ⟨fun _ h ↦ by simp [findEmpiricalPivot] at h, fun _ _ h ↦ by cases h⟩
  | y :: ys => by
    have ih := eval_findEmpiricalPivot_mem (Δ := Δ) (t := t) oracle r samples ys
    simp only [findEmpiricalPivot, Cslib.FreeM.eval_bind, eval_countHitsForCandidate]
    split_ifs with hcond
    · constructor
      · intro p hp
        simp only [Cslib.FreeM.eval_pure, Option.some.injEq] at hp
        subst hp
        exact ⟨List.mem_cons_self, hcond.1, hcond.2⟩
      · intro hnone; simp at hnone
    · constructor
      · intro p hp
        simp only [Cslib.FreeM.eval_pure] at hp
        obtain ⟨hp_mem, h1, h2⟩ := ih.1 p hp
        exact ⟨List.mem_cons_of_mem y hp_mem, h1, h2⟩
      · intro hnone z hz
        simp only [Cslib.FreeM.eval_pure] at hnone
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hcond
        · exact ih.2 hnone z hz'

/-- Recursive Las Vegas betweenness-to-all-distances procedure on `(r, U)` with tape slot `idx`. -/
def betweennessRec {n : ℕ} (Δ t idx : ℕ) (r : Fin n) (U : Finset (Fin n))
    (ω : BetTape n t) : Cslib.FreeM (BetweennessQuery (Fin n)) (Fin n → ℕ) :=
  if hsmall : U.card ≤ 6 * Δ ∨ 2 * n ≤ idx ∨ U.card = 0 then
    betweennessFallback r U
  else
    let uList : List (Fin n) := U.sort (· ≤ ·)
    have hlen : uList.length = U.card := Finset.length_sort (· ≤ ·)
    have hUpos : 0 < U.card := by omega
    have hUle : U.card ≤ n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
    have hidx : idx < 2 * n := by omega
    let mIdx : Fin n := ⟨U.card - 1, by omega⟩
    have hmIdx_len : mIdx.1 + 1 = uList.length := by dsimp only [mIdx]; omega
    let samples : List (Fin n) :=
      (List.finRange t).map fun j ↦ uList.get (Fin.cast hmIdx_len (ω ⟨idx, hidx⟩ mIdx j))
    do
      let optP ← findEmpiricalPivot (Δ := Δ) (t := t) r samples uList
      match optP with
      | none => betweennessFallback r U
      | some p => do
        let aList ← filterByBetween r p uList
        let A : Finset (Fin n) := aList.toFinset
        let B : Finset (Fin n) := U \ A
        if hbal : U.card ≤ 4 * Δ * A.card ∧ 4 * A.card ≤ 3 * U.card ∧
            A ⊆ U ∧ A.card < U.card ∧ B.card < U.card then do
          let bList : List (Fin n) := B.sort (· ≤ ·)
          let predList ← filterBetweenLeft r p bList
          let dA ← betweennessRec Δ t (idx + 1) p A ω
          let dB ← betweennessRec Δ t (idx + 2 * A.card) r B ω
          let distRP : ℕ := 1 + predList.toFinset.sup dB
          pure fun x ↦ if x ∈ A then distRP + dA x else dB x
        else
          betweennessFallback r U
termination_by U.card
decreasing_by
  · exact hbal.2.2.2.1
  · exact hbal.2.2.2.2

/-- Top-level Las Vegas all-distances simulator using betweenness queries (`main.tex:755`). -/
noncomputable def betweennessAllDistAlgo {n : ℕ} (Δ : ℕ) (r : Fin n)
    (ω : BetTape n (betSampleCount Δ n)) : Cslib.FreeM (BetweennessQuery (Fin n)) (Fin n → ℕ) :=
  betweennessRec Δ (betSampleCount Δ n) 0 r Finset.univ ω

/-! ### Exact Las Vegas correctness (`eval = G.dist r` for every random tape `ω`) -/

private theorem eval_betweennessRec {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (Δ t : ℕ) :
    ∀ (m : ℕ) (U : Finset (Fin n)), U.card = m → ∀ (idx : ℕ) (r : Fin n),
      DownClosed G r U → ∀ (ω : BetTape n t) (x : Fin n), x ∈ U →
        (betweennessRec Δ t idx r U ω).eval (BetweennessQuery.oracleOf G) x = G.dist r x := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hUm idx r hDC ω x hx
    unfold betweennessRec
    split_ifs with hsmall
    · exact eval_betweennessFallback hconn hDC x hx
    · simp only [Cslib.FreeM.eval_bind]
      rcases hopt : (findEmpiricalPivot (Δ := Δ) (t := t) r _ (U.sort (· ≤ ·))).eval
          (BetweennessQuery.oracleOf G) with _ | p
      · exact eval_betweennessFallback hconn hDC x hx
      · simp only [Cslib.FreeM.eval_bind]
        set aList := (filterByBetween r p (U.sort (· ≤ ·))).eval (BetweennessQuery.oracleOf G)
        have haList_eq : aList = (U.sort (· ≤ ·)).filter fun z ↦
            BetweennessQuery.oracleOf G (.between r p z) :=
          eval_filterByBetween (BetweennessQuery.oracleOf G) r p (U.sort (· ≤ ·))
        have hA_eq : aList.toFinset = descSet G r U p := by
          classical
          ext z
          simp only [haList_eq, List.mem_toFinset, List.mem_filter, Finset.mem_sort,
            BetweennessQuery.oracleOf_between, decide_eq_true_eq, mem_descSet]
        split_ifs with hbal
        · simp only [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
          have hp_mem : p ∈ U := by
            have h1 := (eval_findEmpiricalPivot_mem (Δ := Δ) (t := t)
              (BetweennessQuery.oracleOf G) r _ (U.sort (· ≤ ·))).1 p hopt
            exact (Finset.mem_sort (· ≤ ·)).mp h1.1
          have hp_ne_r : p ≠ r := by
            intro hpr
            have hAr : descSet G r U r = U := by ext z; simp [mem_descSet]
            have hAcard : aList.toFinset.card = U.card := by rw [hA_eq, hpr, hAr]
            omega
          have hDC_A : DownClosed G p aList.toFinset := by
            rw [hA_eq]; exact downClosed_descSet hconn hDC hp_mem
          have hDC_B : DownClosed G r (U \ aList.toFinset) := by
            rw [hA_eq]; exact downClosed_sdiff_descSet hconn hDC hp_ne_r
          have hdA : ∀ z ∈ aList.toFinset,
              (betweennessRec Δ t (idx + 1) p aList.toFinset ω).eval
                (BetweennessQuery.oracleOf G) z = G.dist p z :=
            ih aList.toFinset.card (hUm ▸ hbal.2.2.2.1) aList.toFinset rfl (idx + 1) p hDC_A ω
          have hdB : ∀ z ∈ U \ aList.toFinset,
              (betweennessRec Δ t (idx + 2 * aList.toFinset.card) r (U \ aList.toFinset) ω).eval
                (BetweennessQuery.oracleOf G) z = G.dist r z :=
            ih (U \ aList.toFinset).card (hUm ▸ hbal.2.2.2.2) (U \ aList.toFinset) rfl
              (idx + 2 * aList.toFinset.card) r hDC_B ω
          set predList := (filterBetweenLeft r p ((U \ aList.toFinset).sort (· ≤ ·))).eval
            (BetweennessQuery.oracleOf G)
          have hpred_mem : ∀ y : Fin n, y ∈ predList.toFinset ↔
              y ∈ U \ aList.toFinset ∧ G.dist r y + G.dist y p = G.dist r p := by
            intro y
            have hev := eval_filterBetweenLeft (BetweennessQuery.oracleOf G) r p
              ((U \ aList.toFinset).sort (· ≤ ·))
            change y ∈ predList.toFinset ↔ _
            simp only [predList, hev, List.mem_toFinset, List.mem_filter, Finset.mem_sort,
              BetweennessQuery.oracleOf_between, decide_eq_true_eq]
          have hdistRP : 1 + predList.toFinset.sup
              ((betweennessRec Δ t (idx + 2 * aList.toFinset.card) r (U \ aList.toFinset) ω).eval
                (BetweennessQuery.oracleOf G)) = G.dist r p := by
            have hle : predList.toFinset.sup
                ((betweennessRec Δ t (idx + 2 * aList.toFinset.card) r (U \ aList.toFinset) ω).eval
                  (BetweennessQuery.oracleOf G)) ≤ G.dist r p - 1 := by
              refine Finset.sup_le fun y hy ↦ ?_
              obtain ⟨hyB, hsum⟩ := (hpred_mem y).mp hy
              rw [hdB y hyB]
              have hy_ne_p : y ≠ p := by
                intro hyp
                have hpA : p ∈ aList.toFinset := by
                  rw [hA_eq]; exact mem_descSet.mpr ⟨hp_mem, by simp⟩
                exact (Finset.mem_sdiff.mp hyB).2 (hyp ▸ hpA)
              have hpos : 0 < G.dist y p := Nat.pos_of_ne_zero fun h0 ↦
                hy_ne_p ((dist_eq_zero_iff_of_connected hconn).mp h0)
              omega
            obtain ⟨y, hyU, _, hy1, hsum⟩ := exists_pred_in_downClosed hconn hDC hp_mem hp_ne_r
            have hyB : y ∈ U \ aList.toFinset := by
              refine Finset.mem_sdiff.mpr ⟨hyU, fun hyA ↦ ?_⟩
              rw [hA_eq] at hyA
              have := (mem_descSet.mp hyA).2
              omega
            have hy_mem : y ∈ predList.toFinset := (hpred_mem y).mpr ⟨hyB, hsum⟩
            have hge := Finset.le_sup (f := (betweennessRec Δ t (idx + 2 * aList.toFinset.card)
              r (U \ aList.toFinset) ω).eval (BetweennessQuery.oracleOf G)) hy_mem
            rw [hdB y hyB] at hge
            omega
          split_ifs with hxA
          · rw [hdistRP, hdA x hxA]
            rw [hA_eq] at hxA
            exact (mem_descSet.mp hxA).2
          · exact hdB x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
        · exact eval_betweennessFallback hconn hDC x hx

/-- **Exact Las Vegas correctness**: for EVERY connected graph `G`, root `r`, and random tape `ω`,
`betweennessAllDistAlgo Δ r ω` evaluates to `G.dist r`. -/
theorem betweennessAllDistAlgo_eval {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (Δ : ℕ) (r : Fin n) (ω : BetTape n (betSampleCount Δ n)) :
    (betweennessAllDistAlgo Δ r ω).eval (BetweennessQuery.oracleOf G) = G.dist r := by
  funext x
  exact eval_betweennessRec hconn Δ (betSampleCount Δ n) n Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]) 0 r
    (downClosed_iff.mpr ⟨Finset.mem_univ r, fun _ _ _ _ ↦ Finset.mem_univ _⟩)
    ω x (Finset.mem_univ x)

/-! ### Tape-slot locality and expected query complexity `O(Δ² · n · log² n)` -/

/-- `betweennessRec Δ t idx r U ω` depends ONLY on tape slots `j ∈ [idx, idx + 2 * U.card - 1)`. -/
private theorem betweennessRec_eq_of_eq_on_range {n : ℕ} (Δ t : ℕ) :
    ∀ (m : ℕ) (U : Finset (Fin n)), U.card = m → ∀ (idx : ℕ) (r : Fin n)
      (ω₁ ω₂ : BetTape n t),
      (∀ j : Fin (2 * n), idx ≤ j.1 → j.1 + 1 < idx + 2 * U.card → ω₁ j = ω₂ j) →
      betweennessRec Δ t idx r U ω₁ = betweennessRec Δ t idx r U ω₂ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hUm idx r ω₁ ω₂ hEq
    unfold betweennessRec
    split_ifs with hsmall
    · rfl
    · have hidx_eq : ω₁ ⟨idx, by omega⟩ = ω₂ ⟨idx, by omega⟩ :=
        hEq ⟨idx, by omega⟩ (show idx ≤ (⟨idx, by omega⟩ : Fin (2 * n)).1 from le_rfl)
          (show (⟨idx, by omega⟩ : Fin (2 * n)).1 + 1 < idx + 2 * U.card by dsimp only; omega)
      simp only [hidx_eq]
      congr 1; funext optP
      cases optP with
      | none => rfl
      | some p =>
        dsimp only
        congr 1; funext aList
        split_ifs with hbal
        · congr 1; funext predList
          have hA_eq : betweennessRec Δ t (idx + 1) p aList.toFinset ω₁ =
              betweennessRec Δ t (idx + 1) p aList.toFinset ω₂ := by
            refine ih aList.toFinset.card (hUm ▸ hbal.2.2.2.1) aList.toFinset rfl (idx + 1) p
              ω₁ ω₂ fun j hj1 hj2 ↦ hEq j (by omega) ?_
            have hle : aList.toFinset.card ≤ U.card := Finset.card_le_card hbal.2.2.1
            omega
          have hB_eq :
              betweennessRec Δ t (idx + 2 * aList.toFinset.card) r (U \ aList.toFinset) ω₁ =
              betweennessRec Δ t (idx + 2 * aList.toFinset.card) r (U \ aList.toFinset) ω₂ := by
            refine ih (U \ aList.toFinset).card (hUm ▸ hbal.2.2.2.2) (U \ aList.toFinset) rfl
              (idx + 2 * aList.toFinset.card) r ω₁ ω₂ fun j hj1 hj2 ↦ hEq j (by omega) ?_
            have hadd := Finset.card_sdiff_add_card_eq_card hbal.2.2.1
            omega
          rw [hA_eq, hB_eq]
        · rfl

/-- Single-step failure probability bound: for `U` with `6 * Δ < |U|` and `t = betSampleCount Δ n`,
the probability over `s : BetSampleStep n t` that sampling fails to produce a balanced split
`(1 / (4Δ)) |U| ≤ |A| ≤ (3/4) |U|` is at most `1 / n^2`. -/
private theorem bet_step_fail_prob_le {n Δ : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    [DecidableRel G.Adj] (hΔ : 1 ≤ Δ) (hdeg : ∀ v : Fin n, G.degree v ≤ Δ)
    (hn : 2 ≤ n) {r : Fin n} {U : Finset (Fin n)} (hDC : DownClosed G r U) (hbig : 6 * Δ < U.card) :
    let t := betSampleCount Δ n
    have hUpos : 0 < U.card := by omega
    have hUle : U.card ≤ n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
    let mIdx : Fin n := ⟨U.card - 1, by omega⟩
    let uList : List (Fin n) := U.sort (· ≤ ·)
    have hlen : uList.length = U.card := Finset.length_sort (· ≤ ·)
    have hmIdx_len : mIdx.1 + 1 = uList.length := by dsimp only [mIdx]; omega
    let goodStep : BetSampleStep n t → Prop := fun s ↦
      let samples : List (Fin n) :=
        (List.finRange t).map fun j ↦ uList.get (Fin.cast hmIdx_len (s mIdx j))
      ∃ p ∈ U,
        (findEmpiricalPivot (Δ := Δ) (t := t) r samples uList).eval
          (BetweennessQuery.oracleOf G) = some p ∧
        U.card ≤ 4 * Δ * (descSet G r U p).card ∧ 4 * (descSet G r U p).card ≤ 3 * U.card
    ((Finset.univ.filter fun s : BetSampleStep n t ↦ ¬ goodStep s).card : ℝ) /
      (Fintype.card (BetSampleStep n t) : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
  classical
  intro t hUpos hUle mIdx uList hlen hmIdx_len goodStep
  set m : ℕ := U.card
  have hm_eq : mIdx.1 + 1 = m := by dsimp only [mIdx, m]; omega
  let uAt : Fin (mIdx.1 + 1) → Fin n := fun i ↦ uList.get (Fin.cast hmIdx_len i)
  have huAt_inj : Function.Injective uAt := fun i₁ i₂ hEq ↦ by
    have hnd : uList.Nodup := Finset.sort_nodup U (· ≤ ·)
    have h1 := (List.nodup_iff_injective_get.mp hnd) hEq
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have huAt_mem : ∀ i, uAt i ∈ U := fun i ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem uList _)
  have hS_card : ∀ (y : Fin n),
      (Finset.univ.filter fun i : Fin (mIdx.1 + 1) ↦ uAt i ∈ descSet G r U y).card =
        (descSet G r U y).card := by
    intro y
    have himg : (Finset.univ.filter fun i : Fin (mIdx.1 + 1) ↦ uAt i ∈ descSet G r U y).image uAt =
        descSet G r U y := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hz
        have hzU : z ∈ U := (mem_descSet.mp hz).1
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hzU)
        have hk' : uAt (Fin.cast hmIdx_len.symm k) = z := by
          dsimp only [uAt]
          simpa using hk
        exact ⟨Fin.cast hmIdx_len.symm k, hk'.symm ▸ hz, hk'⟩
    calc (Finset.univ.filter fun i : Fin (mIdx.1 + 1) ↦ uAt i ∈ descSet G r U y).card
        = ((Finset.univ.filter fun i : Fin (mIdx.1 + 1) ↦
            uAt i ∈ descSet G r U y).image uAt).card :=
          (Finset.card_image_of_injective _ huAt_inj).symm
      _ = (descSet G r U y).card := congrArg Finset.card himg
  have hcount_eq : ∀ (w : Fin t → Fin (mIdx.1 + 1)) (y : Fin n),
      ((List.finRange t).map fun j ↦ uAt (w j)).countP
        (fun z ↦ BetweennessQuery.oracleOf G (.between r y z)) =
      (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card := by
    intro w y
    rw [List.countP_map, List.countP_eq_length_filter]
    have h1 : ((List.finRange t).filter fun j ↦
        BetweennessQuery.oracleOf G (.between r y (uAt (w j)))).toFinset =
        Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y := by
      ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Finset.mem_filter, Finset.mem_univ, BetweennessQuery.oracleOf_between, decide_eq_true_eq,
        mem_descSet, huAt_mem (w j)]
    have h2 := List.toFinset_card_of_nodup ((List.nodup_finRange t).filter
      (fun j ↦ BetweennessQuery.oracleOf G (.between r y (uAt (w j)))))
    rw [h1] at h2
    exact h2.symm
  obtain ⟨pStar, hpStarU, hpStar_lo, hpStar_hi⟩ :=
    exists_balanced_descendant hconn hΔ hdeg hDC hbig
  let badW : Finset (Fin t → Fin (mIdx.1 + 1)) :=
    Finset.univ.filter fun w ↦
      ¬ (7 * t ≤ 24 * Δ *
          (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card ∧
         8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card ≤ 5 * t) ∨
      ∃ y ∈ U,
        (4 * Δ * (descSet G r U y).card < m ∧
          7 * t ≤ 24 * Δ * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card) ∨
        (3 * m < 4 * (descSet G r U y).card ∧
          8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card ≤ 5 * t)
  have hgood_of_not_bad : ∀ s : BetSampleStep n t, s mIdx ∉ badW → goodStep s := by
    intro s hnb
    simp only [badW, Finset.mem_filter, Finset.mem_univ, true_and, not_or, Classical.not_not,
      not_exists] at hnb
    obtain ⟨⟨hp1, hp2⟩, hno_bad⟩ := hnb
    set samples := (List.finRange t).map fun j ↦ uAt (s mIdx j)
    have hfp := eval_findEmpiricalPivot_mem (Δ := Δ) (t := t)
      (BetweennessQuery.oracleOf G) r samples uList
    rcases hopt : (findEmpiricalPivot (Δ := Δ) (t := t) r samples uList).eval
        (BetweennessQuery.oracleOf G) with _ | p
    · exfalso
      have hbad := hfp.2 hopt pStar ((Finset.mem_sort (· ≤ ·)).mpr hpStarU)
      rw [hcount_eq (s mIdx) pStar] at hbad
      exact hbad ⟨hp1, hp2⟩
    · obtain ⟨hp_sort, hc1, hc2⟩ := hfp.1 p hopt
      have hpU : p ∈ U := (Finset.mem_sort (· ≤ ·)).mp hp_sort
      rw [hcount_eq (s mIdx) p] at hc1 hc2
      have hnb_p : ¬ ((4 * Δ * (descSet G r U p).card < m ∧
          7 * t ≤ 24 * Δ *
            (Finset.univ.filter fun j : Fin t ↦ uAt (s mIdx j) ∈ descSet G r U p).card) ∨
        (3 * m < 4 * (descSet G r U p).card ∧
          8 * (Finset.univ.filter fun j : Fin t ↦ uAt (s mIdx j) ∈ descSet G r U p).card ≤
            5 * t)) :=
        fun h ↦ hno_bad p ⟨hpU, h⟩
      have hlo : m ≤ 4 * Δ * (descSet G r U p).card := by
        by_contra hlt; push Not at hlt; exact hnb_p (Or.inl ⟨hlt, hc1⟩)
      have hhi : 4 * (descSet G r U p).card ≤ 3 * m := by
        by_contra hlt; push Not at hlt; exact hnb_p (Or.inr ⟨hlt, hc2⟩)
      exact ⟨p, hpU, hopt, hlo, hhi⟩
  have hproj : ((Finset.univ.filter fun s : BetSampleStep n t ↦ ¬ goodStep s).card : ℝ) /
      (Fintype.card (BetSampleStep n t) : ℝ) ≤
      (badW.card : ℝ) / (Fintype.card (Fin t → Fin (mIdx.1 + 1)) : ℝ) := by
    have hsub : (Finset.univ.filter fun s : BetSampleStep n t ↦ ¬ goodStep s) ⊆
        Finset.univ.filter fun s : BetSampleStep n t ↦ s mIdx ∈ badW := by
      intro s hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hnb
      exact (Finset.mem_filter.mp hs).2 (hgood_of_not_bad s hnb)
    have hcard_eq : ((Finset.univ.filter fun s : BetSampleStep n t ↦ s mIdx ∈ badW).card : ℝ) /
        (Fintype.card (BetSampleStep n t) : ℝ) =
        (badW.card : ℝ) / (Fintype.card (Fin t → Fin (mIdx.1 + 1)) : ℝ) := by
      let RestTy := (k : {k : Fin n // k ≠ mIdx}) → Fin t → Fin (k.1.1 + 1)
      have hRest_ne : Nonempty RestTy := ⟨fun k _ ↦ ⟨0, Nat.succ_pos _⟩⟩
      let e : BetSampleStep n t ≃ (Fin t → Fin (mIdx.1 + 1)) × RestTy :=
        { toFun := fun s ↦ (s mIdx, fun k ↦ s k.1)
          invFun := fun p k ↦ if h : k = mIdx then h ▸ p.1 else p.2 ⟨k, h⟩
          left_inv := fun s ↦ by
            funext k
            by_cases h : k = mIdx
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨w, r'⟩ ↦ by
            ext1
            · simp
            · funext ⟨k, hk⟩; simp [hk] }
      have hcard_tot : Fintype.card (BetSampleStep n t) =
          Fintype.card (Fin t → Fin (mIdx.1 + 1)) * Fintype.card RestTy := by
        rw [Fintype.card_congr e, Fintype.card_prod]
      have hcard_filt : (Finset.univ.filter fun s : BetSampleStep n t ↦ s mIdx ∈ badW).card =
          badW.card * Fintype.card RestTy := by
        have hbij : (Finset.univ.filter fun s : BetSampleStep n t ↦ s mIdx ∈ badW).card =
            (badW ×ˢ (Finset.univ : Finset RestTy)).card := by
          refine Finset.card_bij (fun s _ ↦ e s) ?_ ?_ ?_
          · intro s hs
            exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hs).2, Finset.mem_univ _⟩
          · intro s₁ _ s₂ _ hEq; exact e.injective hEq
          · intro p hp
            refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
            have h1 : (e (e.symm p)).1 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
            simpa [e] using h1.symm ▸ (Finset.mem_product.mp hp).1
        rw [hbij, Finset.card_product, Finset.card_univ]
      rw [hcard_filt, hcard_tot, Nat.cast_mul, Nat.cast_mul]
      have hpos_r : (0 : ℝ) < (Fintype.card RestTy : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      exact mul_div_mul_right _ _ hpos_r.ne'
    calc _ ≤ ((Finset.univ.filter fun s : BetSampleStep n t ↦ s mIdx ∈ badW).card : ℝ) /
              (Fintype.card (BetSampleStep n t) : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
      _ = (badW.card : ℝ) / (Fintype.card (Fin t → Fin (mIdx.1 + 1)) : ℝ) := hcard_eq
  refine hproj.trans ?_
  set N : ℝ := (Fintype.card (Fin t → Fin (mIdx.1 + 1)) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hUpos
  set Etail : ℝ := Real.exp (-((t : ℝ) / (400 * (Δ : ℝ))))
  have hT1 : ((Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
      ¬ (7 * t ≤ 24 * Δ *
          (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card)).card : ℝ) /
      N ≤ Etail := by
    let S : Finset (Fin (mIdx.1 + 1)) := Finset.univ.filter fun i ↦ uAt i ∈ descSet G r U pStar
    have hSc : (S.card : ℝ) = ((descSet G r U pStar).card : ℝ) := by exact_mod_cast hS_card pStar
    have hsub : (Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
        ¬ (7 * t ≤ 24 * Δ *
            (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card)) ⊆
        Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
          ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ) ≤
            (7 / (24 * (Δ : ℝ))) * (t : ℝ) := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hlt : 24 * Δ *
          (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card <
          7 * t := Nat.lt_of_not_ge (Finset.mem_filter.mp hw).2
      have hEq : (Finset.univ.filter fun j : Fin t ↦ w j ∈ S) =
          Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar := by ext j; simp [S]
      rw [hEq]
      have hltR : (24 * (Δ : ℝ)) *
          ((Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card : ℝ) ≤
          7 * (t : ℝ) := by exact_mod_cast hlt.le
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 24 * (Δ : ℝ))]
      linarith
    refine (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub)) hN_pos.le).trans ?_
    refine (chernoff_lower (Nat.succ_pos mIdx.1) S (lam := 1 / 3) (q := 7 / (24 * (Δ : ℝ)))
      (by norm_num)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    rw [hSc, show ((mIdx.1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast hm_eq]
    have hp_ge : (5 / (12 * (Δ : ℝ))) ≤ ((descSet G r U pStar).card : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have : (5 / (12 * (Δ : ℝ))) * (m : ℝ) = (5 / 12 : ℝ) * (m : ℝ) / (Δ : ℝ) := by ring
      rw [this]; exact hpStar_lo
    have hexp_le : Real.exp (-(1 / 3 : ℝ)) - 1 ≤ -(26 / 100 : ℝ) := by linarith [exp_neg_third_le]
    have hneg_prod : ((descSet G r U pStar).card : ℝ) / (m : ℝ) * (Real.exp (-(1 / 3 : ℝ)) - 1) ≤
        (5 / (12 * (Δ : ℝ))) * (-(26 / 100 : ℝ)) := by
      calc ((descSet G r U pStar).card : ℝ) / (m : ℝ) * (Real.exp (-(1 / 3 : ℝ)) - 1)
          ≤ ((descSet G r U pStar).card : ℝ) / (m : ℝ) * (-(26 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ (5 / (12 * (Δ : ℝ))) * (-(26 / 100 : ℝ)) := by nlinarith
    have hcoeff : (5 / (12 * (Δ : ℝ))) * (-(26 / 100 : ℝ)) + (1 / 3 : ℝ) * (7 / (24 * (Δ : ℝ))) ≤
        -(1 / (400 * (Δ : ℝ))) := by
      have : (5 / (12 * (Δ : ℝ))) * (-(26 / 100 : ℝ)) + (1 / 3 : ℝ) * (7 / (24 * (Δ : ℝ))) +
          1 / (400 * (Δ : ℝ)) = -(31 / 3600) / (Δ : ℝ) := by field_simp [hΔ_pos.ne']; ring
      have hneg : -(31 / 3600 : ℝ) / (Δ : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) hΔ_pos.le
      linarith
    have hinner : ((descSet G r U pStar).card : ℝ) / (m : ℝ) * (Real.exp (-(1 / 3 : ℝ)) - 1) +
        (1 / 3 : ℝ) * (7 / (24 * (Δ : ℝ))) ≤ -(1 / (400 * (Δ : ℝ))) := by linarith
    calc (t : ℝ) * (((descSet G r U pStar).card : ℝ) / (m : ℝ) * (Real.exp (-(1 / 3 : ℝ)) - 1) +
            (1 / 3 : ℝ) * (7 / (24 * (Δ : ℝ))))
        ≤ (t : ℝ) * (-(1 / (400 * (Δ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg t)
      _ = -((t : ℝ) / (400 * (Δ : ℝ))) := by ring
  have hT2 : ((Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
      ¬ (8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card ≤
          5 * t)).card : ℝ) / N ≤ Etail := by
    let S : Finset (Fin (mIdx.1 + 1)) := Finset.univ.filter fun i ↦ uAt i ∈ descSet G r U pStar
    have hSc : (S.card : ℝ) = ((descSet G r U pStar).card : ℝ) := by exact_mod_cast hS_card pStar
    have hsub : (Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
        ¬ (8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card ≤
            5 * t)) ⊆
        Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
          (5 / 8 : ℝ) * (t : ℝ) ≤ ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ) := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hgt :
          5 * t < 8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card :=
        Nat.lt_of_not_ge (Finset.mem_filter.mp hw).2
      have hEq : (Finset.univ.filter fun j : Fin t ↦ w j ∈ S) =
          Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar := by ext j; simp [S]
      rw [hEq]
      have hgtR : 5 * (t : ℝ) ≤
          8 * ((Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card : ℝ) := by
        exact_mod_cast hgt.le
      linarith
    refine (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub)) hN_pos.le).trans ?_
    refine (chernoff_upper (Nat.succ_pos mIdx.1) S (lam := 1 / 4) (q := 5 / 8)
      (by norm_num)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    rw [hSc, show ((mIdx.1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast hm_eq]
    have hp_le : ((descSet G r U pStar).card : ℝ) / (m : ℝ) ≤ 1 / 2 :=
      (div_le_iff₀ hm_pos).mpr hpStar_hi
    have hexp_nn : 0 ≤ Real.exp (1 / 4 : ℝ) - 1 := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have hexp_le : Real.exp (1 / 4 : ℝ) - 1 ≤ 29 / 100 := by linarith [exp_quarter_le]
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have h400 : 1 / (400 * (Δ : ℝ)) ≤ 1 / 400 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hinner : ((descSet G r U pStar).card : ℝ) / (m : ℝ) * (Real.exp (1 / 4 : ℝ) - 1) -
        (1 / 4 : ℝ) * (5 / 8 : ℝ) ≤ -(1 / (400 * (Δ : ℝ))) := by nlinarith
    calc (t : ℝ) * (((descSet G r U pStar).card : ℝ) / (m : ℝ) * (Real.exp (1 / 4 : ℝ) - 1) -
            (1 / 4 : ℝ) * (5 / 8 : ℝ))
        ≤ (t : ℝ) * (-(1 / (400 * (Δ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg t)
      _ = -((t : ℝ) / (400 * (Δ : ℝ))) := by ring
  have hTy : ∀ y ∈ U,
      ((Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
        (4 * Δ * (descSet G r U y).card < m ∧
          7 * t ≤ 24 * Δ *
            (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card) ∨
        (3 * m < 4 * (descSet G r U y).card ∧
          8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card ≤
            5 * t)).card : ℝ) /
      N ≤ Etail := by
    intro y _
    let S : Finset (Fin (mIdx.1 + 1)) := Finset.univ.filter fun i ↦ uAt i ∈ descSet G r U y
    have hSc : (S.card : ℝ) = ((descSet G r U y).card : ℝ) := by exact_mod_cast hS_card y
    by_cases hsmall_y : 4 * Δ * (descSet G r U y).card < m
    · have hnot_big : ¬ (3 * m < 4 * (descSet G r U y).card) := by nlinarith
      have hsub : (Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
          (4 * Δ * (descSet G r U y).card < m ∧
            7 * t ≤ 24 * Δ *
              (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card) ∨
          (3 * m < 4 * (descSet G r U y).card ∧
            8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card ≤ 5 * t)) ⊆
          Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
            (7 / (24 * (Δ : ℝ))) * (t : ℝ) ≤
              ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ) := by
        intro w hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (Finset.mem_filter.mp hw).2 with ⟨_, hc⟩ | ⟨hbad, _⟩
        · have hEq : (Finset.univ.filter fun j : Fin t ↦ w j ∈ S) =
              Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y := by ext j; simp [S]
          rw [hEq, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 24 * (Δ : ℝ))]
          have hcR : 7 * (t : ℝ) ≤ (24 * (Δ : ℝ)) *
              ((Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card : ℝ) := by
            exact_mod_cast hc
          linarith
        · exact absurd hbad hnot_big
      refine (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card hsub)) hN_pos.le).trans ?_
      refine (chernoff_upper (Nat.succ_pos mIdx.1) S (lam := 1 / 8) (q := 7 / (24 * (Δ : ℝ)))
        (by norm_num)).trans ?_
      refine Real.exp_le_exp.mpr ?_
      rw [hSc, show ((mIdx.1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast hm_eq]
      have hp_le : ((descSet G r U y).card : ℝ) / (m : ℝ) ≤ 1 / (4 * (Δ : ℝ)) := by
        rw [div_le_div_iff₀ hm_pos (by positivity)]
        have : (4 * (Δ : ℝ)) * ((descSet G r U y).card : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hsmall_y.le
        linarith
      have hexp_nn : 0 ≤ Real.exp (1 / 8 : ℝ) - 1 := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
      have hexp_le : Real.exp (1 / 8 : ℝ) - 1 ≤ 134 / 1000 := by linarith [exp_eighth_le]
      have hprod_le : ((descSet G r U y).card : ℝ) / (m : ℝ) * (Real.exp (1 / 8 : ℝ) - 1) ≤
          (1 / (4 * (Δ : ℝ))) * (134 / 1000 : ℝ) := by
        calc _ ≤ (1 / (4 * (Δ : ℝ))) * (Real.exp (1 / 8 : ℝ) - 1) :=
              mul_le_mul_of_nonneg_right hp_le hexp_nn
          _ ≤ (1 / (4 * (Δ : ℝ))) * (134 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hcoeff : (1 / (4 * (Δ : ℝ))) * (134 / 1000 : ℝ) - (1 / 8 : ℝ) * (7 / (24 * (Δ : ℝ))) ≤
          -(1 / (400 * (Δ : ℝ))) := by
        have : (1 / (4 * (Δ : ℝ))) * (134 / 1000 : ℝ) - (1 / 8 : ℝ) * (7 / (24 * (Δ : ℝ))) +
            1 / (400 * (Δ : ℝ)) = -(11 / 24000 : ℝ) / (Δ : ℝ) := by field_simp [hΔ_pos.ne']; ring
        have hneg : -(11 / 24000 : ℝ) / (Δ : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) hΔ_pos.le
        linarith
      have hinner : ((descSet G r U y).card : ℝ) / (m : ℝ) * (Real.exp (1 / 8 : ℝ) - 1) -
          (1 / 8 : ℝ) * (7 / (24 * (Δ : ℝ))) ≤ -(1 / (400 * (Δ : ℝ))) := by linarith
      calc (t : ℝ) * (((descSet G r U y).card : ℝ) / (m : ℝ) * (Real.exp (1 / 8 : ℝ) - 1) -
              (1 / 8 : ℝ) * (7 / (24 * (Δ : ℝ))))
          ≤ (t : ℝ) * (-(1 / (400 * (Δ : ℝ)))) :=
            mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg t)
        _ = -((t : ℝ) / (400 * (Δ : ℝ))) := by ring
    · by_cases hbig_y : 3 * m < 4 * (descSet G r U y).card
      · have hsub : (Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
            (4 * Δ * (descSet G r U y).card < m ∧
              7 * t ≤ 24 * Δ *
                (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card) ∨
            (3 * m < 4 * (descSet G r U y).card ∧
              8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card ≤
                5 * t)) ⊆
            Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
              (3 / 8 : ℝ) * (t : ℝ) ≤
                ((Finset.univ.filter fun j : Fin t ↦ w j ∈ Sᶜ).card : ℝ) := by
          intro w hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases (Finset.mem_filter.mp hw).2 with ⟨hbad, _⟩ | ⟨_, hc⟩
          · exact absurd hbad hsmall_y
          · have hcomp : (Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card +
                (Finset.univ.filter fun j : Fin t ↦ w j ∈ Sᶜ).card = t := by
              have hdisj : Disjoint (Finset.univ.filter fun j : Fin t ↦ w j ∈ S)
                  (Finset.univ.filter fun j : Fin t ↦ w j ∈ Sᶜ) :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (Finset.mem_compl.mp h2) h1
              have hunion : (Finset.univ.filter fun j : Fin t ↦ w j ∈ S) ∪
                  (Finset.univ.filter fun j : Fin t ↦ w j ∈ Sᶜ) = Finset.univ := by
                ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                  Finset.mem_compl, true_and, iff_true]; exact em _
              rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
            have hEq : (Finset.univ.filter fun j : Fin t ↦ w j ∈ S) =
                Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y := by ext j; simp [S]
            rw [hEq] at hcomp
            have hge : 3 * t ≤ 8 * (Finset.univ.filter fun j : Fin t ↦ w j ∈ Sᶜ).card := by omega
            have hgeR : 3 * (t : ℝ) ≤
                8 * ((Finset.univ.filter fun j : Fin t ↦ w j ∈ Sᶜ).card : ℝ) := by
              exact_mod_cast hge
            linarith
        refine (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card hsub)) hN_pos.le).trans ?_
        refine (chernoff_upper (Nat.succ_pos mIdx.1) Sᶜ (lam := 1 / 4) (q := 3 / 8)
          (by norm_num)).trans ?_
        refine Real.exp_le_exp.mpr ?_
        have hSc_comp : (Sᶜ.card : ℝ) = (m : ℝ) - ((descSet G r U y).card : ℝ) := by
          rw [Finset.card_compl, Fintype.card_fin,
            Nat.cast_sub ((Finset.card_le_univ S).trans_eq (Fintype.card_fin _)), hSc]
          congr 1; exact_mod_cast hm_eq
        rw [hSc_comp, show ((mIdx.1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast hm_eq]
        have hp'_le : ((m : ℝ) - ((descSet G r U y).card : ℝ)) / (m : ℝ) ≤ 1 / 4 := by
          rw [div_le_iff₀ hm_pos]
          have : 3 * (m : ℝ) ≤ 4 * ((descSet G r U y).card : ℝ) := by exact_mod_cast hbig_y.le
          linarith
        have hexp_nn : 0 ≤ Real.exp (1 / 4 : ℝ) - 1 := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        have hexp_le : Real.exp (1 / 4 : ℝ) - 1 ≤ 29 / 100 := by linarith [exp_quarter_le]
        have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
        have h400 : 1 / (400 * (Δ : ℝ)) ≤ 1 / 400 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have hinner : ((m : ℝ) - ((descSet G r U y).card : ℝ)) / (m : ℝ) *
            (Real.exp (1 / 4 : ℝ) - 1) - (1 / 4 : ℝ) * (3 / 8 : ℝ) ≤ -(1 / (400 * (Δ : ℝ))) := by
          nlinarith
        calc (t : ℝ) * (((m : ℝ) - ((descSet G r U y).card : ℝ)) / (m : ℝ) *
                (Real.exp (1 / 4 : ℝ) - 1) - (1 / 4 : ℝ) * (3 / 8 : ℝ))
            ≤ (t : ℝ) * (-(1 / (400 * (Δ : ℝ)))) :=
              mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg t)
          _ = -((t : ℝ) / (400 * (Δ : ℝ))) := by ring
      · have hemp : (Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
            (4 * Δ * (descSet G r U y).card < m ∧
              7 * t ≤ 24 * Δ *
                (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card) ∨
            (3 * m < 4 * (descSet G r U y).card ∧
              8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card ≤
                5 * t)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _; rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact hsmall_y h1
          · exact hbig_y h2
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        exact (Real.exp_pos _).le
  have hbad_sub : badW ⊆
      (Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
        ¬ (7 * t ≤ 24 * Δ *
            (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card)) ∪
      ((Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
        ¬ (8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card ≤
            5 * t)) ∪
      U.biUnion fun y ↦ Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
        (4 * Δ * (descSet G r U y).card < m ∧
          7 * t ≤ 24 * Δ * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card) ∨
        (3 * m < 4 * (descSet G r U y).card ∧
          8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card ≤ 5 * t)) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with hnot | ⟨y, hy, hbad_y⟩
    · rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_y⟩⟩))
  have hbad_card : (badW.card : ℝ) / N ≤ ((m + 2 : ℕ) : ℝ) * Etail := by
    have h1 := (Finset.card_le_card hbad_sub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _)) _))
    have h1R : (badW.card : ℝ) / N ≤
        ((Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
          ¬ (7 * t ≤ 24 * Δ *
              (Finset.univ.filter fun j : Fin t ↦
                uAt (w j) ∈ descSet G r U pStar).card)).card : ℝ) / N +
        (((Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
          ¬ (8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U pStar).card ≤
              5 * t)).card : ℝ) / N +
        ∑ y ∈ U, ((Finset.univ.filter fun w : Fin t → Fin (mIdx.1 + 1) ↦
          (4 * Δ * (descSet G r U y).card < m ∧
            7 * t ≤ 24 * Δ *
              (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card) ∨
          (3 * m < 4 * (descSet G r U y).card ∧
            8 * (Finset.univ.filter fun j : Fin t ↦ uAt (w j) ∈ descSet G r U y).card ≤
              5 * t)).card : ℝ) / N) := by
      rw [← Finset.sum_div, ← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      exact_mod_cast h1
    calc (badW.card : ℝ) / N
        ≤ Etail + (Etail + ∑ _y ∈ U, Etail) :=
          h1R.trans (add_le_add hT1 (add_le_add hT2 (Finset.sum_le_sum hTy)))
      _ = ((m + 2 : ℕ) : ℝ) * Etail := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  refine hbad_card.trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_ge : 1200 * (Δ : ℝ) * (Real.log (n : ℝ) + 1) ≤ (t : ℝ) := Nat.le_ceil _
  have hEtail_le : Etail ≤ Real.exp (-3) / (n : ℝ) ^ 3 := by
    dsimp only [Etail]
    have hexp_le : -((t : ℝ) / (400 * (Δ : ℝ))) ≤ -(3 * Real.log (n : ℝ) + 3) := by
      have : 3 * (Real.log (n : ℝ) + 1) ≤ (t : ℝ) / (400 * (Δ : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 400 * (Δ : ℝ))]
        linarith
      linarith
    calc Real.exp (-((t : ℝ) / (400 * (Δ : ℝ))))
        ≤ Real.exp (-(3 * Real.log (n : ℝ) + 3)) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (-3) * Real.exp (-(3 * Real.log (n : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (-3) / (n : ℝ) ^ 3 := by
          rw [Real.exp_neg (3 * Real.log (n : ℝ)), ← div_eq_mul_inv,
            show 3 * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hn_pos]
  have hexp_neg3 : Real.exp (-3) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
    linarith [Real.add_one_le_exp (3 : ℝ)]
  have hm2_le : ((m + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : m + 2 ≤ 2 * n := by omega
    exact_mod_cast this
  calc ((m + 2 : ℕ) : ℝ) * Etail
      ≤ (2 * (n : ℝ)) * (Real.exp (-3) / (n : ℝ) ^ 3) :=
        mul_le_mul hm2_le hEtail_le (Real.exp_pos _).le (by positivity)
    _ ≤ (2 * (n : ℝ)) * ((1 / 2 : ℝ) / (n : ℝ) ^ 3) := by gcongr
    _ = 1 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']

/-- Pure real arithmetic core for the good-split recursion step in
`betweennessRec_expected_queries_le`. -/
private theorem bet_rec_good_arith {Δ m a b t : ℕ} (hΔ : 1 ≤ Δ) (hm_pos : 0 < m)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hsum : b + a = m)
    (hlo : m ≤ 4 * Δ * a) (hhi : 4 * a ≤ 3 * m)
    {eA eB : ℝ}
    (hIHA : eA ≤ 4 * (Δ : ℝ) * ((t : ℝ) + 3) * (a : ℝ) * Real.log (a : ℝ) +
      6 * (Δ : ℝ) * (a : ℝ))
    (hIHB : eB ≤ 4 * (Δ : ℝ) * ((t : ℝ) + 3) * (b : ℝ) * Real.log (b : ℝ) +
      6 * (Δ : ℝ) * (b : ℝ)) :
    ((m : ℝ) * (t : ℝ) + (m : ℝ) + (b : ℝ)) + (eA + eB) ≤
      (4 * (Δ : ℝ) * ((t : ℝ) + 3) * (m : ℝ) * Real.log (m : ℝ) + 6 * (Δ : ℝ) * (m : ℝ)) -
        (m : ℝ) := by
  set K : ℝ := (t : ℝ) + 3
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hK_nn : (0 : ℝ) ≤ K := by positivity
  have h14 : 1 / (4 * (Δ : ℝ)) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hpos_f : (0 : ℝ) < 1 - 1 / (4 * (Δ : ℝ)) := by linarith
  have hlog_sub : Real.log (1 - 1 / (4 * (Δ : ℝ))) ≤ -(1 / (4 * (Δ : ℝ))) := by
    linarith [Real.log_le_sub_one_of_pos hpos_f]
  have hsumR : (a : ℝ) + (b : ℝ) = (m : ℝ) := by
    have : (b : ℝ) + (a : ℝ) = (m : ℝ) := by exact_mod_cast hsum
    linarith
  have hA_le_frac : (a : ℝ) ≤ (1 - 1 / (4 * (Δ : ℝ))) * (m : ℝ) := by
    have h1 : (a : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) := by
      have : 4 * (a : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hhi
      linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h34 : (3 / 4 : ℝ) ≤ 1 - 1 / (4 * (Δ : ℝ)) := by linarith
    calc (a : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) := h1
      _ ≤ (1 - 1 / (4 * (Δ : ℝ))) * (m : ℝ) := mul_le_mul_of_nonneg_right h34 hm_nn
  have hB_le_frac : (b : ℝ) ≤ (1 - 1 / (4 * (Δ : ℝ))) * (m : ℝ) := by
    have h1 : (m : ℝ) / (4 * (Δ : ℝ)) ≤ (a : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (Δ : ℝ))]
      have hR : (m : ℝ) ≤ 4 * (Δ : ℝ) * (a : ℝ) := by exact_mod_cast hlo
      linarith
    have h2 : (1 - 1 / (4 * (Δ : ℝ))) * (m : ℝ) = (m : ℝ) - (m : ℝ) / (4 * (Δ : ℝ)) := by ring
    linarith
  have hlogA : Real.log (a : ℝ) ≤ Real.log (m : ℝ) - 1 / (4 * (Δ : ℝ)) := by
    calc Real.log (a : ℝ)
        ≤ Real.log ((1 - 1 / (4 * (Δ : ℝ))) * (m : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.mpr ha_pos) hA_le_frac
      _ = Real.log (1 - 1 / (4 * (Δ : ℝ))) + Real.log (m : ℝ) :=
          Real.log_mul hpos_f.ne' (Nat.cast_pos.mpr hm_pos).ne'
      _ ≤ Real.log (m : ℝ) - 1 / (4 * (Δ : ℝ)) := by linarith
  have hlogB : Real.log (b : ℝ) ≤ Real.log (m : ℝ) - 1 / (4 * (Δ : ℝ)) := by
    calc Real.log (b : ℝ)
        ≤ Real.log ((1 - 1 / (4 * (Δ : ℝ))) * (m : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.mpr hb_pos) hB_le_frac
      _ = Real.log (1 - 1 / (4 * (Δ : ℝ))) + Real.log (m : ℝ) :=
          Real.log_mul hpos_f.ne' (Nat.cast_pos.mpr hm_pos).ne'
      _ ≤ Real.log (m : ℝ) - 1 / (4 * (Δ : ℝ)) := by linarith
  have h1 : 4 * (Δ : ℝ) * K * (a : ℝ) * Real.log (a : ℝ) ≤
      4 * (Δ : ℝ) * K * (a : ℝ) * (Real.log (m : ℝ) - 1 / (4 * (Δ : ℝ))) :=
    mul_le_mul_of_nonneg_left hlogA (by positivity)
  have h2 : 4 * (Δ : ℝ) * K * (b : ℝ) * Real.log (b : ℝ) ≤
      4 * (Δ : ℝ) * K * (b : ℝ) * (Real.log (m : ℝ) - 1 / (4 * (Δ : ℝ))) :=
    mul_le_mul_of_nonneg_left hlogB (by positivity)
  have h3 : 4 * (Δ : ℝ) * K * (a : ℝ) * (Real.log (m : ℝ) - 1 / (4 * (Δ : ℝ))) +
      4 * (Δ : ℝ) * K * (b : ℝ) * (Real.log (m : ℝ) - 1 / (4 * (Δ : ℝ))) =
      4 * (Δ : ℝ) * K * (m : ℝ) * Real.log (m : ℝ) - K * (m : ℝ) := by
    calc _ = 4 * (Δ : ℝ) * K * ((a : ℝ) + (b : ℝ)) * (Real.log (m : ℝ) - 1 / (4 * (Δ : ℝ))) := by
          ring
      _ = 4 * (Δ : ℝ) * K * (m : ℝ) * (Real.log (m : ℝ) - 1 / (4 * (Δ : ℝ))) := by rw [hsumR]
      _ = 4 * (Δ : ℝ) * K * (m : ℝ) * Real.log (m : ℝ) - K * (m : ℝ) := by
          field_simp [hΔ_pos.ne']
  have hB_le_m : (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : b ≤ m)
  have hlin6 : 6 * (Δ : ℝ) * (a : ℝ) + 6 * (Δ : ℝ) * (b : ℝ) = 6 * (Δ : ℝ) * (m : ℝ) := by
    calc 6 * (Δ : ℝ) * (a : ℝ) + 6 * (Δ : ℝ) * (b : ℝ)
        = 6 * (Δ : ℝ) * ((a : ℝ) + (b : ℝ)) := by ring
      _ = 6 * (Δ : ℝ) * (m : ℝ) := by rw [hsumR]
  have hKm : K * (m : ℝ) = (m : ℝ) * (t : ℝ) + 3 * (m : ℝ) := by dsimp only [K]; ring
  linarith

/-- **Inductive expected query bound** for `betweennessRec Δ (betSampleCount Δ n) idx r U`:
`E_ω[countQueries] ≤ 4 * Δ * (t + 3) * |U| * log |U| + 6 * Δ * |U|`. -/
private theorem betweennessRec_expected_queries_le {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) [DecidableRel G.Adj] (hΔ : 1 ≤ Δ) (hdeg : ∀ v : Fin n, G.degree v ≤ Δ)
    (hn : 2 ≤ n) :
    let t := betSampleCount Δ n
    let K : ℝ := (t : ℝ) + 3
    ∀ (m : ℕ) (U : Finset (Fin n)), U.card = m → ∀ (idx : ℕ) (r : Fin n),
      idx + 2 * U.card ≤ 2 * n + 1 → DownClosed G r U →
      (∑ ω : BetTape n t,
        ((betweennessRec Δ t idx r U ω).countQueries (BetweennessQuery.oracleOf G) : ℝ)) /
        (Fintype.card (BetTape n t) : ℝ) ≤
      4 * (Δ : ℝ) * K * (m : ℝ) * Real.log (m : ℝ) + 6 * (Δ : ℝ) * (m : ℝ) := by
  classical
  intro t K m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hUm idx r hidx_le hDC
    have hΩ_pos : (0 : ℝ) < (Fintype.card (BetTape n t) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    by_cases hsmall : U.card ≤ 6 * Δ
    · have hq : ∀ ω : BetTape n t,
          ((betweennessRec Δ t idx r U ω).countQueries (BetweennessQuery.oracleOf G) : ℝ) =
            (m : ℝ) ^ 2 := by
        intro ω
        unfold betweennessRec
        simp only [Or.inl hsmall, ↓reduceDIte]
        rw [countQueries_betweennessFallback, hUm, Nat.cast_pow]
      simp_rw [hq]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hΩ_pos.ne']
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp
        · exact Real.log_nonneg (by exact_mod_cast hpos)
      have hsq : (m : ℝ) ^ 2 ≤ 6 * (Δ : ℝ) * (m : ℝ) := by
        have h1 : (m : ℝ) ≤ 6 * (Δ : ℝ) := by exact_mod_cast (hUm ▸ hsmall)
        nlinarith
      have hterm_nn : 0 ≤ 4 * (Δ : ℝ) * K * (m : ℝ) * Real.log (m : ℝ) := by positivity
      linarith
    · push Not at hsmall
      have hm_pos : 0 < m := by omega
      have hm_le_n : m ≤ n := hUm ▸ (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
      have hidx_lt : idx < 2 * n := by omega
      have hnot_small : ¬ (U.card ≤ 6 * Δ ∨ 2 * n ≤ idx ∨ U.card = 0) := by omega
      let kIdx : Fin (2 * n) := ⟨idx, hidx_lt⟩
      let mIdx : Fin n := ⟨U.card - 1, by omega⟩
      let uList : List (Fin n) := U.sort (· ≤ ·)
      have hmIdx_len : mIdx.1 + 1 = uList.length := by
        dsimp only [mIdx, uList]; rw [Finset.length_sort]; omega
      let samplesOf : BetSampleStep n t → List (Fin n) := fun s ↦
        (List.finRange t).map fun j ↦ uList.get (Fin.cast hmIdx_len (s mIdx j))
      let hStep : BetSampleStep n t → ℝ := fun s ↦
        match (findEmpiricalPivot (Δ := Δ) (t := t) r (samplesOf s) uList).eval
            (BetweennessQuery.oracleOf G) with
        | none => (m : ℝ) * (t : ℝ) + (m : ℝ) ^ 2
        | some p =>
          let A := descSet G r U p
          let B := U \ A
          if U.card ≤ 4 * Δ * A.card ∧ 4 * A.card ≤ 3 * U.card ∧
              A ⊆ U ∧ A.card < U.card ∧ B.card < U.card then
            (m : ℝ) * (t : ℝ) + (m : ℝ) + (B.card : ℝ)
          else
            (m : ℝ) * (t : ℝ) + (m : ℝ) + (m : ℝ) ^ 2
      let gRec : BetSampleStep n t → BetTape n t → ℝ := fun s ω ↦
        match (findEmpiricalPivot (Δ := Δ) (t := t) r (samplesOf s) uList).eval
            (BetweennessQuery.oracleOf G) with
        | none => 0
        | some p =>
          let A := descSet G r U p
          let B := U \ A
          if U.card ≤ 4 * Δ * A.card ∧ 4 * A.card ≤ 3 * U.card ∧
              A ⊆ U ∧ A.card < U.card ∧ B.card < U.card then
            ((betweennessRec Δ t (idx + 1) p A ω).countQueries (BetweennessQuery.oracleOf G) : ℝ) +
            ((betweennessRec Δ t (idx + 2 * A.card) r B ω).countQueries
              (BetweennessQuery.oracleOf G) : ℝ)
          else 0
      have hdecomp : ∀ ω : BetTape n t,
          ((betweennessRec Δ t idx r U ω).countQueries (BetweennessQuery.oracleOf G) : ℝ) =
            hStep (ω kIdx) + gRec (ω kIdx) ω := by
        intro ω
        have hstep_eq : betweennessRec Δ t idx r U ω = (do
          let optP ← findEmpiricalPivot (Δ := Δ) (t := t) r (samplesOf (ω kIdx)) uList
          match optP with
          | none => betweennessFallback r U
          | some p => do
            let aList ← filterByBetween r p uList
            let A : Finset (Fin n) := aList.toFinset
            let B : Finset (Fin n) := U \ A
            if U.card ≤ 4 * Δ * A.card ∧ 4 * A.card ≤ 3 * U.card ∧
                A ⊆ U ∧ A.card < U.card ∧ B.card < U.card then do
              let bList : List (Fin n) := B.sort (· ≤ ·)
              let predList ← filterBetweenLeft r p bList
              let dA ← betweennessRec Δ t (idx + 1) p A ω
              let dB ← betweennessRec Δ t (idx + 2 * A.card) r B ω
              let distRP : ℕ := 1 + predList.toFinset.sup dB
              pure fun x ↦ if x ∈ A then distRP + dA x else dB x
            else
              betweennessFallback r U) := by
          conv_lhs => unfold betweennessRec
          simp only [hnot_small, ↓reduceDIte]
          rfl
        rw [hstep_eq, Cslib.FreeM.countQueries_bind, countQueries_findEmpiricalPivot]
        have hlen_u : uList.length = m := by dsimp only [uList]; rw [Finset.length_sort, hUm]
        have hlen_s : (samplesOf (ω kIdx)).length = t := by simp [samplesOf]
        rw [hlen_u, hlen_s]
        dsimp only [hStep, gRec]
        rcases hopt : (findEmpiricalPivot (Δ := Δ) (t := t) r (samplesOf (ω kIdx)) uList).eval
            (BetweennessQuery.oracleOf G) with _ | p
        · simp [countQueries_betweennessFallback, hUm]
        · dsimp only
          rw [Cslib.FreeM.countQueries_bind, countQueries_filterByBetween, hlen_u]
          set aList := (filterByBetween r p uList).eval (BetweennessQuery.oracleOf G)
          have hA_eq : aList.toFinset = descSet G r U p := by
            ext z
            simp only [aList, eval_filterByBetween, List.mem_toFinset, List.mem_filter, uList,
              Finset.mem_sort, BetweennessQuery.oracleOf_between, decide_eq_true_eq, mem_descSet]
          simp only [hA_eq]
          split_ifs with hbal
          · simp only [Cslib.FreeM.countQueries_bind, countQueries_filterBetweenLeft,
              Cslib.FreeM.countQueries_pure, Finset.length_sort, add_zero]
            push_cast; ring
          · simp only [countQueries_betweennessFallback, hUm]
            push_cast; ring
      have hindep : ∀ s : BetSampleStep n t, ∀ ω₁ ω₂ : BetTape n t,
          (∀ j ≠ kIdx, ω₁ j = ω₂ j) → gRec s ω₁ = gRec s ω₂ := by
        intro s ω₁ ω₂ hne
        dsimp only [gRec]
        rcases hopt : (findEmpiricalPivot (Δ := Δ) (t := t) r (samplesOf s) uList).eval
            (BetweennessQuery.oracleOf G) with _ | p
        · rfl
        · dsimp only
          split_ifs with hbal
          · have h1 := betweennessRec_eq_of_eq_on_range Δ t (descSet G r U p).card
              (descSet G r U p) rfl (idx + 1) p ω₁ ω₂ fun j hj1 _ ↦
                hne j (fun heq ↦ by rw [heq] at hj1; dsimp only [kIdx] at hj1; omega)
            have h2 := betweennessRec_eq_of_eq_on_range Δ t (U \ descSet G r U p).card
              (U \ descSet G r U p) rfl (idx + 2 * (descSet G r U p).card) r ω₁ ω₂ fun j hj1 _ ↦
                hne j (fun heq ↦ by
                  rw [heq] at hj1
                  have hkval : kIdx.1 = idx := rfl
                  rw [hkval] at hj1
                  have hApos : 0 < (descSet G r U p).card := by
                    by_contra h0
                    have h0' : (descSet G r U p).card = 0 := by omega
                    have h1 := hbal.1
                    rw [h0', mul_zero] at h1
                    omega
                  omega)
            rw [h1, h2]
          · rfl
      simp_rw [hdecomp]
      rw [avg_split_coord kIdx hStep gRec hindep]
      let goodStep : BetSampleStep n t → Prop := fun s ↦
        ∃ p ∈ U,
          (findEmpiricalPivot (Δ := Δ) (t := t) r (samplesOf s) uList).eval
            (BetweennessQuery.oracleOf G) = some p ∧
          U.card ≤ 4 * Δ * (descSet G r U p).card ∧ 4 * (descSet G r U p).card ≤ 3 * U.card
      set Φ : ℝ := 4 * (Δ : ℝ) * K * (m : ℝ) * Real.log (m : ℝ) + 6 * (Δ : ℝ) * (m : ℝ)
      have hterm_good : ∀ s : BetSampleStep n t, goodStep s →
          hStep s + (∑ ω : BetTape n t, gRec s ω) / (Fintype.card (BetTape n t) : ℝ) ≤
            Φ - (m : ℝ) := by
        rintro s ⟨p, hpU, hopt, hlo, hhi⟩
        set A := descSet G r U p
        set B := U \ A
        have hAsub : A ⊆ U := fun x hx ↦ (mem_descSet.mp hx).1
        have hA_lt : A.card < U.card := by omega
        have hA_pos : 0 < A.card := by
          by_contra h0; have h0' : A.card = 0 := by omega
          rw [h0', mul_zero] at hlo; omega
        have hB_card : B.card + A.card = m := by
          rw [← hUm]; exact Finset.card_sdiff_add_card_eq_card hAsub
        have hB_lt : B.card < U.card := by omega
        have hB_pos : 0 < B.card := by omega
        have hbal : U.card ≤ 4 * Δ * A.card ∧ 4 * A.card ≤ 3 * U.card ∧
            A ⊆ U ∧ A.card < U.card ∧ B.card < U.card :=
          ⟨hlo, hhi, hAsub, hA_lt, hB_lt⟩
        have hp_ne_r : p ≠ r := by
          intro hpr
          have hAr : descSet G r U r = U := by ext z; simp [mem_descSet]
          have hAeq : A = U := by dsimp only [A]; rw [hpr, hAr]
          rw [hAeq] at hA_lt; omega
        have hDC_A : DownClosed G p A := downClosed_descSet hconn hDC hpU
        have hDC_B : DownClosed G r B := downClosed_sdiff_descSet hconn hDC hp_ne_r
        have hIH_A := ih A.card (hUm ▸ hA_lt) A rfl (idx + 1) p (by omega) hDC_A
        have hIH_B := ih B.card (hUm ▸ hB_lt) B rfl (idx + 2 * A.card) r (by omega) hDC_B
        dsimp only [hStep, gRec]
        simp only [hopt]
        have hbal' : U.card ≤ 4 * Δ * (descSet G r U p).card ∧
            4 * (descSet G r U p).card ≤ 3 * U.card ∧
            descSet G r U p ⊆ U ∧ (descSet G r U p).card < U.card ∧
            (U \ descSet G r U p).card < U.card := hbal
        simp only [hbal', and_self, ↓reduceIte]
        rw [Finset.sum_add_distrib, add_div]
        exact bet_rec_good_arith hΔ hm_pos hA_pos hB_pos hB_card (hUm ▸ hlo) (hUm ▸ hhi)
          hIH_A hIH_B
      have hterm_bad : ∀ s : BetSampleStep n t, ¬ goodStep s →
          hStep s + (∑ ω : BetTape n t, gRec s ω) / (Fintype.card (BetTape n t) : ℝ) ≤
            Φ - (m : ℝ) + (m : ℝ) ^ 2 := by
        intro s hns
        have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
          have hm7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 7 ≤ m)
          have he : Real.exp 1 ≤ (m : ℝ) := by linarith [Real.exp_one_lt_d9]
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) he
        have hKm : K * (m : ℝ) ≤ 4 * (Δ : ℝ) * K * (m : ℝ) * Real.log (m : ℝ) := by
          have h1 : (1 : ℝ) ≤ 4 * (Δ : ℝ) * Real.log (m : ℝ) := by nlinarith
          have hKm_nn : 0 ≤ K * (m : ℝ) := by positivity
          calc K * (m : ℝ) = 1 * (K * (m : ℝ)) := (one_mul _).symm
            _ ≤ (4 * (Δ : ℝ) * Real.log (m : ℝ)) * (K * (m : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 hKm_nn
            _ = 4 * (Δ : ℝ) * K * (m : ℝ) * Real.log (m : ℝ) := by ring
        have hfail_bound :
            hStep s + (∑ ω : BetTape n t, gRec s ω) / (Fintype.card (BetTape n t) : ℝ) ≤
              (m : ℝ) * (t : ℝ) + (m : ℝ) + (m : ℝ) ^ 2 := by
          dsimp only [hStep, gRec]
          rcases hopt : (findEmpiricalPivot (Δ := Δ) (t := t) r (samplesOf s) uList).eval
              (BetweennessQuery.oracleOf G) with _ | p
          · simp only [Finset.sum_const_zero, zero_div, add_zero]
            linarith
          · have hnot_bal : ¬ (U.card ≤ 4 * Δ * (descSet G r U p).card ∧
                4 * (descSet G r U p).card ≤ 3 * U.card ∧
                descSet G r U p ⊆ U ∧ (descSet G r U p).card < U.card ∧
                (U \ descSet G r U p).card < U.card) := by
              intro hbal
              have hp_mem : p ∈ U := by
                have h1 := (eval_findEmpiricalPivot_mem (Δ := Δ) (t := t)
                  (BetweennessQuery.oracleOf G) r (samplesOf s) uList).1 p hopt
                exact (Finset.mem_sort (· ≤ ·)).mp h1.1
              exact hns ⟨p, hp_mem, hopt, hbal.1, hbal.2.1⟩
            dsimp only
            simp only [hnot_bal, ↓reduceIte, Finset.sum_const_zero, zero_div, add_zero, le_refl]
        dsimp only [Φ, K] at hKm ⊢
        nlinarith
      set BadS := Finset.univ.filter fun s : BetSampleStep n t ↦ ¬ goodStep s
      set GoodS := Finset.univ.filter fun s : BetSampleStep n t ↦ goodStep s
      have hpart : (Finset.univ : Finset (BetSampleStep n t)) = GoodS ∪ BadS := by
        ext s; simp only [GoodS, BadS, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]; exact em _
      have hdisj : Disjoint GoodS BadS := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hStep_pos : (0 : ℝ) < (Fintype.card (BetSampleStep n t) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hfail_prob := bet_step_fail_prob_le hconn hΔ hdeg hn hDC hsmall
      have hsum_le :
          (∑ s : BetSampleStep n t,
            (hStep s + (∑ ω : BetTape n t, gRec s ω) / (Fintype.card (BetTape n t) : ℝ))) /
            (Fintype.card (BetSampleStep n t) : ℝ) ≤
          (Φ - (m : ℝ)) +
            (BadS.card : ℝ) / (Fintype.card (BetSampleStep n t) : ℝ) * (m : ℝ) ^ 2 := by
        have hcard_add : (GoodS.card : ℝ) + (BadS.card : ℝ) =
            (Fintype.card (BetSampleStep n t) : ℝ) := by
          have := Finset.card_union_of_disjoint hdisj
          rw [← hpart, Finset.card_univ] at this
          exact_mod_cast this.symm
        calc (∑ s : BetSampleStep n t,
                (hStep s + (∑ ω : BetTape n t, gRec s ω) / (Fintype.card (BetTape n t) : ℝ))) /
                (Fintype.card (BetSampleStep n t) : ℝ)
            = ((∑ s ∈ GoodS, (hStep s + (∑ ω : BetTape n t, gRec s ω) /
                  (Fintype.card (BetTape n t) : ℝ))) +
               (∑ s ∈ BadS, (hStep s + (∑ ω : BetTape n t, gRec s ω) /
                  (Fintype.card (BetTape n t) : ℝ)))) /
                (Fintype.card (BetSampleStep n t) : ℝ) := by
              rw [hpart, Finset.sum_union hdisj]
          _ ≤ ((∑ _s ∈ GoodS, (Φ - (m : ℝ))) +
               (∑ _s ∈ BadS, (Φ - (m : ℝ) + (m : ℝ) ^ 2))) /
                (Fintype.card (BetSampleStep n t) : ℝ) := by
              refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hStep_pos.le
              · exact Finset.sum_le_sum fun s hs ↦ hterm_good s (Finset.mem_filter.mp hs).2
              · exact Finset.sum_le_sum fun s hs ↦ hterm_bad s (Finset.mem_filter.mp hs).2
          _ = ((GoodS.card : ℝ) * (Φ - (m : ℝ)) +
               (BadS.card : ℝ) * (Φ - (m : ℝ) + (m : ℝ) ^ 2)) /
                (Fintype.card (BetSampleStep n t) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
          _ = (Φ - (m : ℝ)) +
                (BadS.card : ℝ) / (Fintype.card (BetSampleStep n t) : ℝ) * (m : ℝ) ^ 2 := by
              have hnum : (GoodS.card : ℝ) * (Φ - (m : ℝ)) +
                  (BadS.card : ℝ) * (Φ - (m : ℝ) + (m : ℝ) ^ 2) =
                  ((GoodS.card : ℝ) + (BadS.card : ℝ)) * (Φ - (m : ℝ)) +
                    (BadS.card : ℝ) * (m : ℝ) ^ 2 := by ring
              rw [hnum, hcard_add, add_div, mul_div_cancel_left₀ _ hStep_pos.ne',
                mul_div_right_comm]
      have hm_le_nR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
      have hfail_m2 :
          (BadS.card : ℝ) / (Fintype.card (BetSampleStep n t) : ℝ) * (m : ℝ) ^ 2 ≤ 1 := by
        calc (BadS.card : ℝ) / (Fintype.card (BetSampleStep n t) : ℝ) * (m : ℝ) ^ 2
            ≤ (1 / (n : ℝ) ^ 2) * (m : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hfail_prob (by positivity)
          _ ≤ (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by gcongr
          _ = 1 := by field_simp [show (n : ℝ) ≠ 0 by positivity]
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith

/-- **Expected betweenness query complexity (Abrahamsen et al. Lemma 16, `main.tex:755`)**:
on any connected graph `G` on `Fin n` (`n ≥ 2`) of max degree `≤ Δ` (`Δ ≥ 1`), the Las Vegas
algorithm `betweennessAllDistAlgo Δ r` computes `G.dist r` exactly using at most
`4 * Δ * (betSampleCount Δ n + 3) * n * log n + 6 * Δ * n = O(Δ² · n · log² n)`
expected betweenness queries. -/
theorem betweennessAllDistAlgo_expected_queries {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) [DecidableRel G.Adj] (hΔ : 1 ≤ Δ) (hdeg : ∀ v : Fin n, G.degree v ≤ Δ)
    (hn : 2 ≤ n) (r : Fin n) :
    (∑ ω : BetTape n (betSampleCount Δ n),
      ((betweennessAllDistAlgo Δ r ω).countQueries (BetweennessQuery.oracleOf G) : ℝ)) /
      (Fintype.card (BetTape n (betSampleCount Δ n)) : ℝ) ≤
    4 * (Δ : ℝ) * ((betSampleCount Δ n : ℝ) + 3) * (n : ℝ) * Real.log (n : ℝ) +
      6 * (Δ : ℝ) * (n : ℝ) := by
  exact betweennessRec_expected_queries_le hconn hΔ hdeg hn n Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]) 0 r
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    (downClosed_iff.mpr ⟨Finset.mem_univ r, fun _ _ _ _ ↦ Finset.mem_univ _⟩)

/-- Asymptotic form: for fixed `Δ ≥ 1`, `betweennessAllDistAlgo` uses `O(Δ² · n · (log₂ n)²)`
expected betweenness queries uniformly over all connected graphs of max degree `≤ Δ` and roots
`r`. -/
theorem betweennessAllDistAlgo_expected_queries_le_log2 {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) [DecidableRel G.Adj] (hΔ : 1 ≤ Δ) (hdeg : ∀ v : Fin n, G.degree v ≤ Δ)
    (hn : 2 ≤ n) (r : Fin n) :
    (∑ ω : BetTape n (betSampleCount Δ n),
      ((betweennessAllDistAlgo Δ r ω).countQueries (BetweennessQuery.oracleOf G) : ℝ)) /
      (Fintype.card (BetTape n (betSampleCount Δ n)) : ℝ) ≤
    12000 * (Δ : ℝ) ^ 2 * (n : ℝ) * (log2 (n : ℝ)) ^ 2 := by
  refine (betweennessAllDistAlgo_expected_queries hconn hΔ hdeg hn r).trans ?_
  have hlog2_ge1 : (1 : ℝ) ≤ log2 (n : ℝ) := by
    rw [← log2_two_rpow 1, Real.rpow_one]
    exact log2_le_log2 (by norm_num) (by exact_mod_cast hn)
  have hlog_eq : Real.log (n : ℝ) = Real.log 2 * log2 (n : ℝ) := by
    rw [log2_eq_div_log]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog_le : Real.log (n : ℝ) ≤ log2 (n : ℝ) := by rw [hlog_eq]; nlinarith
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have ht_le : (betSampleCount Δ n : ℝ) ≤ 2401 * (Δ : ℝ) * log2 (n : ℝ) := by
    unfold betSampleCount
    have hnn : 0 ≤ 1200 * (Δ : ℝ) * (Real.log (n : ℝ) + 1) := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    have hlt := Nat.ceil_lt_add_one hnn
    nlinarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : 4 * (Δ : ℝ) * ((betSampleCount Δ n : ℝ) + 3) * (n : ℝ) * Real.log (n : ℝ) ≤
      4 * (Δ : ℝ) * (2404 * (Δ : ℝ) * log2 (n : ℝ)) * (n : ℝ) * log2 (n : ℝ) := by
    have hbt : (betSampleCount Δ n : ℝ) + 3 ≤ 2404 * (Δ : ℝ) * log2 (n : ℝ) := by nlinarith
    have ha : 4 * (Δ : ℝ) * ((betSampleCount Δ n : ℝ) + 3) * (n : ℝ) ≤
        4 * (Δ : ℝ) * (2404 * (Δ : ℝ) * log2 (n : ℝ)) * (n : ℝ) := by gcongr
    exact mul_le_mul ha hlog_le hlog_nn (by positivity)
  have h2 : 6 * (Δ : ℝ) * (n : ℝ) ≤ 6 * (Δ : ℝ) ^ 2 * (n : ℝ) * (log2 (n : ℝ)) ^ 2 := by
    have hsq : (1 : ℝ) ≤ (log2 (n : ℝ)) ^ 2 := by nlinarith
    have hΔsq : (Δ : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith
    calc 6 * (Δ : ℝ) * (n : ℝ)
        = (6 * (Δ : ℝ) * (n : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (6 * (Δ : ℝ) ^ 2 * (n : ℝ)) * (log2 (n : ℝ)) ^ 2 := by gcongr
  nlinarith

end BetweennessAlgorithm

end Papers.arxiv_2112_04549
