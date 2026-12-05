module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2104_01777.AdditiveTheorems
public import Papers.arxiv_2104_01777.BridgesAndCones

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5: Algorithm 1 — $O(n)$ Stack Heuristic for Additive Polygon Triangulation

Formalization of Algorithm 1 (`main.tex:696-718`) in `Cslib.Algorithms.Lean.TimeM ℕ`:

1. **Literal pseudocode omission witness (`algorithm_1_literal_omission_witness`)**: On the 5-gon
   `w = ![1, 2, 100, 3, 4]`, the literal `IF` without `while`/`stack.push(v)` drops vertex `3`
   after popping `2` and produces only `1 < 5 - 3` internal diagonal.
2. **Corrected $O(n)$ stack heuristic (`heuristicOptimumPolygon`)**: Finds a minimum-weight vertex
   in `n` ticks, runs the `while`-pop / `push` stack pass and final fan pass in `≤ 2 * n` ticks
   (total `≤ 3 * n` ticks, `O(n)` via `heuristicOptimumPolygon_time_isBigO`), and returns a valid
   `Triangulation n` whose diagonal set matches the stack heuristic output
   (`heuristicOptimumPolygon_diags_eq`).
3. **Reduced-polygon decomposition & small-polygon exactness**:
   - `heuristicOptimumPolygon_decomp`: decomposes any `P(n, w)` into popped ears (with
     non-negative `earCost` when `w ≥ 0`, exact in every optimal triangulation by repaired
     Theorem 5.2) plus an ear-free reduced `m`-gon triangulated by `fan m` satisfying the
     non-popping invariant `w_red 0 + w_red k ≤ w_red (k - 1) + w_red (k + 1)` for `2 ≤ k ≤ m - 2`.
   - `heuristicOptimumPolygon_optimal_three`, `heuristicOptimumPolygon_optimal_four`: exact
     optimality on all triangles and quadrilaterals (`main.tex:721`).
-/

public section

namespace Papers.arxiv_2104_01777

open Cslib.Algorithms.Lean

/-! ### Section 1: Algorithm 1 Literal Omission Witness (`main.tex:704-709`) -/

/-- Literal single-step translation of Algorithm 1 lines 700–716 (`IF` without `while` or
re-pushing `v` when the condition holds), assuming `0` is the minimum-weight vertex. -/
noncomputable def algorithm1LiteralDiags {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) :
    Finset (Sym2 (Fin n)) :=
  let initStack : List (Fin n) := [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]
  let afterFor := (List.range (n - 3)).foldl
    (fun (st : List (Fin n) × Finset (Sym2 (Fin n))) (idx : ℕ) ↦
      if hlt : idx + 3 < n then
        let v : Fin n := ⟨idx + 3, hlt⟩
        match st.1 with
        | x :: y :: rest =>
          if 2 ≤ (y :: rest).length ∧ w y + w v < w ⟨0, by omega⟩ + w x then
            (y :: rest, insert s(v, y) st.2)
          else
            (v :: x :: y :: rest, st.2)
        | _ => st
      else st)
    (initStack, ∅)
  let rec fanLoop : List (Fin n) → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))
    | _ :: y :: z :: rest, acc => fanLoop (y :: z :: rest) (insert s(⟨0, by omega⟩, y) acc)
    | _, acc => acc
  fanLoop afterFor.1 afterFor.2

/-- **Witness to Algorithm 1 literal pseudocode omission (`main.tex:704-709`)**:
On the 5-gon with weights `w = ![1, 2, 100, 3, 4]`, the literal `IF` without `stack.push(v)` drops
vertex `3` after popping `2`, leaving only 1 internal diagonal `s(3, 1)` (plus the boundary edge
`s(0, 1)` added in the final loop), failing to produce a valid triangulation (`5 - 3 = 2`). -/
theorem algorithm_1_literal_omission_witness :
    let w : Fin 5 → ℝ := ![1, 2, 100, 3, 4]
    (∀ i, 0 < w i) ∧ Function.Injective w ∧ IsMinVert w 0 ∧
    (algorithm1LiteralDiags (by omega) w).filter IsInternalEdge = {s(3, 1)} ∧
    ((algorithm1LiteralDiags (by omega) w).filter IsInternalEdge).card < 5 - 3 := by
  let w : Fin 5 → ℝ := ![1, 2, 100, 3, 4]
  have hfilt : (algorithm1LiteralDiags (by omega) w).filter IsInternalEdge = {s(3, 1)} := by
    have heval : algorithm1LiteralDiags (by omega) w = {s(0, 1), s(3, 1)} := by
      unfold algorithm1LiteralDiags
      have h1 : w 1 + w 3 < w 0 + w 2 := by norm_num [w]
      simp [List.range_succ, h1, algorithm1LiteralDiags.fanLoop, Finset.pair_comm]
    rw [heval]
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hint⟩
      · rw [isInternalEdge_mk_iff] at hint
        have : cwDist (0 : Fin 5) 1 = 1 := by decide
        omega
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, isInternalEdge_mk_iff.mpr ⟨by decide, by decide, by decide⟩⟩
  refine ⟨?_, ?_, ?_, hfilt, by rw [hfilt]; simp⟩
  · intro i; fin_cases i <;> norm_num [w]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [w]
  · exact isMinVert_iff.mpr fun x hx ↦ by fin_cases x <;> simp_all [w]

/-! ### Section 2: Corrected $O(n)$ Stack Heuristic in `Cslib.Algorithms.Lean.TimeM ℕ` -/

/-- `while` pop loop for one incoming vertex `v` in the corrected Algorithm 1 (1 tick per pop). -/
noncomputable def stackPopLoop {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) (v : Fin n) :
    List (Fin n) → Finset (Sym2 (Fin n)) → TimeM ℕ (List (Fin n) × Finset (Sym2 (Fin n)))
  | x :: y :: z :: rest, acc =>
    if w y + w v < w ⟨0, by omega⟩ + w x then
      TimeM.tick 1 >>= fun _ ↦
        stackPopLoop hn w v (y :: z :: rest) (insert s(y, v) acc)
    else
      pure (x :: y :: z :: rest, acc)
  | st, acc => pure (st, acc)

/-- Outer `for` loop (`k = 3, ..., n - 1`) of the corrected Algorithm 1 (1 tick per push). -/
noncomputable def stackForLoop {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) :
    (k : ℕ) → k ≤ n → List (Fin n) → Finset (Sym2 (Fin n)) →
      TimeM ℕ (List (Fin n) × Finset (Sym2 (Fin n)))
  | k, hk, st, acc =>
    if hlt : k < n then
      let v : Fin n := ⟨k, hlt⟩
      stackPopLoop hn w v st acc >>= fun res ↦
        TimeM.tick 1 >>= fun _ ↦
          stackForLoop hn w (k + 1) (by omega) (v :: res.1) res.2
    else
      pure (st, acc)
termination_by k => n - k

/-- Final fan loop of Algorithm 1: connects `0` to every interior stack vertex (1 tick each). -/
noncomputable def stackFanLoop {n : ℕ} (hn : 3 ≤ n) :
    List (Fin n) → Finset (Sym2 (Fin n)) → TimeM ℕ (Finset (Sym2 (Fin n)))
  | _ :: y :: z :: rest, acc =>
    TimeM.tick 1 >>= fun _ ↦
      if y.val ≠ 0 ∧ z.val ≠ 0 then
        stackFanLoop hn (y :: z :: rest) (insert s(⟨0, by omega⟩, y) acc)
      else if z.val = 0 then
        pure acc
      else
        stackFanLoop hn (y :: z :: rest) (insert s(⟨0, by omega⟩, y) acc)
  | _, acc => pure acc

/-- Linear-time scan to find a minimum-weight vertex index (`n - 1` ticks). -/
noncomputable def findMinVertLoop {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    (k : ℕ) → k ≤ n → Fin n → TimeM ℕ (Fin n)
  | k, hk, best =>
    if hlt : k < n then
      let cur : Fin n := ⟨k, hlt⟩
      let best' := if w cur < w best then cur else best
      TimeM.tick 1 >>= fun _ ↦ findMinVertLoop hn w (k + 1) (by omega) best'
    else
      pure best
termination_by k => n - k

/-- Complete corrected $O(n)$ stack heuristic (returning diagonals and final stack in `TimeM`)
when the minimum-weight vertex is already at `0`. -/
noncomputable def heuristicAtZeroM {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) :
    TimeM ℕ (Finset (Sym2 (Fin n)) × List (Fin n)) :=
  let initStack : List (Fin n) := [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]
  stackForLoop hn w 3 hn initStack ∅ >>= fun res ↦
    stackFanLoop hn res.1 res.2 >>= fun diags ↦
      pure (diags, res.1)

/-- Time bound for `stackPopLoop`: amortized potential `time + st'.length = st.length`. -/
private theorem stackPopLoop_potential {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) (v : Fin n)
    (st : List (Fin n)) (acc : Finset (Sym2 (Fin n))) :
    (stackPopLoop hn w v st acc).time + (stackPopLoop hn w v st acc).ret.1.length = st.length := by
  induction st generalizing acc with
  | nil => simp [stackPopLoop]
  | cons x tl ih =>
    cases tl with
    | nil => simp [stackPopLoop]
    | cons y tl2 =>
      cases tl2 with
      | nil => simp [stackPopLoop]
      | cons z rest =>
        unfold stackPopLoop
        split_ifs
        · simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
          have h := ih (insert s(y, v) acc)
          simp only [List.length_cons] at h ⊢
          omega
        · simp

/-- Time bound for `stackForLoop`: `time + st'.length = st.length + 2 * (n - k)`. -/
private theorem stackForLoop_potential {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    (k : ℕ) (hk : k ≤ n) (st : List (Fin n)) (acc : Finset (Sym2 (Fin n))) :
    (stackForLoop hn w k hk st acc).time + (stackForLoop hn w k hk st acc).ret.1.length =
      st.length + 2 * (n - k) := by
  induction hd : n - k generalizing k st acc with
  | zero =>
    have hge : ¬ k < n := by omega
    unfold stackForLoop
    simp [hge]
  | succ d ih =>
    have hlt : k < n := by omega
    unfold stackForLoop
    simp only [hlt, ↓reduceDIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    have hpop := stackPopLoop_potential hn w ⟨k, hlt⟩ st acc
    have hrec := ih (k + 1) (by omega) (⟨k, hlt⟩ :: (stackPopLoop hn w ⟨k, hlt⟩ st acc).ret.1)
      (stackPopLoop hn w ⟨k, hlt⟩ st acc).ret.2 (by omega)
    simp only [List.length_cons] at hrec
    omega

/-- Time bound for `stackFanLoop`: `time ≤ st.length`. -/
private theorem stackFanLoop_time_le {n : ℕ} (hn : 3 ≤ n)
    (st : List (Fin n)) (acc : Finset (Sym2 (Fin n))) :
    (stackFanLoop hn st acc).time ≤ st.length := by
  induction st generalizing acc with
  | nil => simp [stackFanLoop]
  | cons x tl ih =>
    cases tl with
    | nil => simp [stackFanLoop]
    | cons y tl2 =>
      cases tl2 with
      | nil => simp [stackFanLoop]
      | cons z rest =>
        unfold stackFanLoop
        simp only [TimeM.time_bind, TimeM.time_tick]
        split_ifs
        · have h := ih (insert s(⟨0, by omega⟩, y) acc)
          simp only [List.length_cons] at h ⊢; omega
        · simp
        · have h := ih (insert s(⟨0, by omega⟩, y) acc)
          simp only [List.length_cons] at h ⊢; omega

/-- Time and correctness specification for `findMinVertLoop`. -/
private theorem findMinVertLoop_spec {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ)
    (k : ℕ) (hk : k ≤ n) (best : Fin n)
    (hbest : ∀ i : Fin n, i.val < k → w best ≤ w i) :
    (∀ i : Fin n, w (findMinVertLoop hn w k hk best).ret ≤ w i) ∧
    (findMinVertLoop hn w k hk best).time = n - k := by
  induction hd : n - k generalizing k best with
  | zero =>
    have hge : ¬ k < n := by omega
    unfold findMinVertLoop
    simp only [hge, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨fun i ↦ hbest i (by have := i.isLt; omega), trivial⟩
  | succ d ih =>
    have hlt : k < n := by omega
    unfold findMinVertLoop
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    let cur : Fin n := ⟨k, hlt⟩
    let best' := if w cur < w best then cur else best
    have hbest' : ∀ i : Fin n, i.val < k + 1 → w best' ≤ w i := by
      intro i hi
      by_cases hik : i.val = k
      · have hieq : i = cur := Fin.ext hik
        rw [hieq]; dsimp [best']; split_ifs with hlt'
        · exact le_rfl
        · exact le_of_not_gt hlt'
      · have hle := hbest i (by omega)
        dsimp [best']; split_ifs with hlt'
        · linarith
        · exact hle
    obtain ⟨h1, h2⟩ := ih (k + 1) (by omega) best' hbest' (by omega)
    dsimp only [cur, best'] at h1 h2
    exact ⟨h1, by omega⟩

/-! ### Section 3: Structural Invariant, Valid `Triangulation n`, and Decomposition -/

/-- The un-popped vertex set at step `k`: vertices currently on `st` together with `{u | k ≤ u}`. -/
private def activeSet {n : ℕ} (k : ℕ) (st : List (Fin n)) : Finset (Fin n) :=
  st.toFinset ∪ Finset.univ.filter fun u : Fin n ↦ k ≤ u.val

/-- Non-popping invariant on a strictly decreasing stack `st` ending with `0`:
for every consecutive quadruple `a :: b :: c :: d :: rest` in `st`, `w 0 + w b ≤ w c + w a`. -/
private def StackNonPop {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) : List (Fin n) → Prop
  | a :: b :: c :: d :: rest =>
    w ⟨0, by omega⟩ + w b ≤ w c + w a ∧ StackNonPop hn w (b :: c :: d :: rest)
  | _ => True

/-- Structural invariant maintained throughout `stackForLoop` and `stackPopLoop`. -/
private structure LoopInv {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) (k : ℕ)
    (st : List (Fin n)) (acc : Finset (Sym2 (Fin n))) : Prop where
  st_sorted : st.Pairwise (· > ·)
  st_lt : ∀ x ∈ st, x.val < k
  st_len : 2 ≤ st.length
  st_last : st.getLast (by intro h; simp [h] at st_len) = ⟨0, by omega⟩
  nonPop : StackNonPop hn w st
  card_ge : 3 ≤ (activeSet k st).card
  decomp : ∃ (glue : Triangulation (activeSet k st).card → Triangulation n) (earCost : ℝ),
    ((∀ u, 0 ≤ w u) → 0 ≤ earCost) ∧
    (∀ T_R : Triangulation (activeSet k st).card,
      (glue T_R).diags =
        T_R.diags.image (Sym2.map (subEmb (activeSet k st))) ∪ acc) ∧
    (∀ T_R : Triangulation (activeSet k st).card,
      triangulationWeight additiveWeight w (glue T_R) =
        earCost + triangulationWeight additiveWeight (subWeight w (activeSet k st)) T_R) ∧
    optWeight additiveWeight w hn =
      earCost + optWeight additiveWeight (subWeight w (activeSet k st)) card_ge

/-- Surjectivity of `subEmb R` onto `R`. -/
private theorem subEmb_surj {n : ℕ} {R : Finset (Fin n)} {x : Fin n} (hx : x ∈ R) :
    ∃ i : Fin R.card, subEmb R i = x := by
  have himg : Finset.univ.image (subEmb R) = R := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact subEmb_mem R i)
    (by rw [Finset.card_image_of_injective _ (subEmb R).injective, Finset.card_univ,
      Fintype.card_fin])
  rcases Finset.mem_image.mp (himg.symm ▸ hx) with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Helper: transporting `T.diags` along a cardinality equality `h : m = n`. -/
private theorem cast_triangulation_diags {m n : ℕ} (h : m = n) (T : Triangulation m) :
    (h ▸ T : Triangulation n).diags = T.diags.image (Sym2.map (Fin.cast h)) := by
  subst h; simp

/-- Helper: transporting `optWeight` along a cardinality equality `h : m = n`. -/
private theorem optWeight_cast {m n : ℕ} (h : m = n) (hm : 3 ≤ m) (w : Fin n → ℝ) :
    optWeight additiveWeight w (h ▸ hm) =
      optWeight additiveWeight (fun i ↦ w (Fin.cast h i)) hm := by
  subst h; rfl

/-- Helper: transporting `subEmb` across a finset equality. -/
private theorem subEmb_eq_cast_of_eq {n : ℕ} {A B : Finset (Fin n)} (h : A = B) (i : Fin B.card) :
    subEmb A (Fin.cast (by rw [h]) i) = subEmb B i := by
  subst h; rfl

/-- Helper: transporting the decomposition payload of `LoopInv` across a finset equality. -/
private theorem loopInv_decomp_of_eq {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    (acc : Finset (Sym2 (Fin n))) {A B : Finset (Fin n)} (hAB : A = B)
    (hA : 3 ≤ A.card) (hB : 3 ≤ B.card)
    (h : ∃ (glue : Triangulation A.card → Triangulation n) (earCost : ℝ),
      ((∀ u, 0 ≤ w u) → 0 ≤ earCost) ∧
      (∀ T_R, (glue T_R).diags = T_R.diags.image (Sym2.map (subEmb A)) ∪ acc) ∧
      (∀ T_R, triangulationWeight additiveWeight w (glue T_R) =
        earCost + triangulationWeight additiveWeight (subWeight w A) T_R) ∧
      optWeight additiveWeight w hn = earCost + optWeight additiveWeight (subWeight w A) hA) :
    ∃ (glue : Triangulation B.card → Triangulation n) (earCost : ℝ),
      ((∀ u, 0 ≤ w u) → 0 ≤ earCost) ∧
      (∀ T_R, (glue T_R).diags = T_R.diags.image (Sym2.map (subEmb B)) ∪ acc) ∧
      (∀ T_R, triangulationWeight additiveWeight w (glue T_R) =
        earCost + triangulationWeight additiveWeight (subWeight w B) T_R) ∧
      optWeight additiveWeight w hn = earCost + optWeight additiveWeight (subWeight w B) hB := by
  subst hAB; exact h

/-- Helper: `subEmb (R.erase x) = subEmb R ∘ idx_x.succAbove` when `subEmb R idx_x = x`. -/
private theorem subEmb_erase_eq_comp_succAbove {n : ℕ} (R : Finset (Fin n)) {x : Fin n}
    (hx : x ∈ R) {m : ℕ} (hcard : R.card = m + 1) (idx : Fin (m + 1))
    (hidx : subEmb R (Fin.cast hcard.symm idx) = x) :
    ∀ i : Fin m, subEmb (R.erase x) (Fin.cast (by rw [Finset.card_erase_of_mem hx, hcard]; rfl) i) =
      subEmb R (Fin.cast hcard.symm (idx.succAbove i)) := by
  have hecard : (R.erase x).card = m := by rw [Finset.card_erase_of_mem hx, hcard]; simp
  let f1 : Fin m ↪o Fin n :=
    (Fin.castOrderIso hecard.symm).toOrderEmbedding.trans (subEmb (R.erase x))
  let f2 : Fin m ↪o Fin n :=
    (Fin.succAboveOrderEmb idx).trans
      ((Fin.castOrderIso hcard.symm).toOrderEmbedding.trans (subEmb R))
  have hrange : Set.range f1 = Set.range f2 := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      have hy : f1 i ∈ R.erase x := subEmb_mem (R.erase x) _
      rcases Finset.mem_erase.mp hy with ⟨hyx, hyR⟩
      obtain ⟨j, hj⟩ := subEmb_surj hyR
      have hj_ne : Fin.cast hcard j ≠ idx := fun h ↦ hyx (by rw [← hj, ← hidx, ← h]; rfl)
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hj_ne
      exact ⟨i', by dsimp [f2]; rw [hi']; exact hj⟩
    · rintro ⟨i, rfl⟩
      have hyR : f2 i ∈ R := subEmb_mem R _
      have hyx : f2 i ≠ x := fun h ↦ by
        have h1 : Fin.cast hcard.symm (idx.succAbove i) = Fin.cast hcard.symm idx :=
          (subEmb R).injective (h.trans hidx.symm)
        have h2 : idx.succAbove i = idx := Fin.cast_injective hcard.symm h1
        exact Fin.succAbove_ne idx i h2
      obtain ⟨j, hj⟩ := subEmb_surj (Finset.mem_erase.mpr ⟨hyx, hyR⟩)
      exact ⟨Fin.cast hecard j, by dsimp [f1]; simpa using hj⟩
  have hfeq : f1 = f2 := OrderEmbedding.eq_of_range_eq hrange
  intro i
  exact congrArg (fun f : Fin m ↪o Fin n ↦ f i) hfeq

/-- Helper: `cwPrev` and `cwNext` of `idx` in `R` when `y < x < v` are consecutive in `R`. -/
private theorem subEmb_cwPrev_cwNext_of_gap {n : ℕ} (R : Finset (Fin n)) (_hR3 : 3 ≤ R.card)
    {y x v : Fin n} (hy : y ∈ R) (_hx : x ∈ R) (hv : v ∈ R)
    (hyx : y < x) (hxv : x < v)
    (hgap1 : ∀ u ∈ R, y < u → x ≤ u) (hgap2 : ∀ u ∈ R, x < u → v ≤ u)
    {idx : Fin R.card} (hidx : subEmb R idx = x) :
    subEmb R (cwPrev idx) = y ∧ subEmb R (cwNext idx) = v := by
  obtain ⟨iy, hiy⟩ := subEmb_surj hy
  obtain ⟨iv, hiv⟩ := subEmb_surj hv
  have hiy_lt : iy < idx := (subEmb R).lt_iff_lt.mp (by rw [hiy, hidx]; exact hyx)
  have hiv_gt : idx < iv := (subEmb R).lt_iff_lt.mp (by rw [hiv, hidx]; exact hxv)
  have hiy_eq : iy.val + 1 = idx.val := by
    by_contra hne
    let im : Fin R.card := ⟨iy.val + 1, by omega⟩
    have hm_gt : y < subEmb R im := by
      rw [← hiy]; exact (subEmb R).strictMono (Fin.lt_def.mpr (by dsimp [im]; omega))
    have hm_lt : subEmb R im < x := by
      rw [← hidx]; exact (subEmb R).strictMono (Fin.lt_def.mpr (by dsimp [im]; omega))
    exact not_lt_of_ge (hgap1 _ (subEmb_mem R im) hm_gt) hm_lt
  have hiv_eq : idx.val + 1 = iv.val := by
    by_contra hne
    let im : Fin R.card := ⟨idx.val + 1, by omega⟩
    have hm_gt : x < subEmb R im := by
      rw [← hidx]; exact (subEmb R).strictMono (Fin.lt_def.mpr (by dsimp [im]; omega))
    have hm_lt : subEmb R im < v := by
      rw [← hiv]; exact (subEmb R).strictMono (Fin.lt_def.mpr (by dsimp [im]; omega))
    exact not_lt_of_ge (hgap2 _ (subEmb_mem R im) hm_gt) hm_lt
  have hprev : cwPrev idx = iy := by
    have h1 : idx.val + R.card - 1 = iy.val + R.card := by omega
    ext; rw [cwPrev_val, h1, Nat.add_mod_right, Nat.mod_eq_of_lt iy.isLt]
  have hnext : cwNext idx = iv := by
    ext; rw [cwNext_val, Nat.mod_eq_of_lt (by omega : idx.val + 1 < R.card)]; omega
  exact ⟨by rw [hprev, hiy], by rw [hnext, hiv]⟩

/-- One step of `stackPopLoop` preserves `LoopInv`! -/
private theorem stackPopLoop_preserves {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hmin0 : ∀ u : Fin n, w ⟨0, by omega⟩ ≤ w u)
    {k : ℕ} (hk : k < n) (st : List (Fin n)) (acc : Finset (Sym2 (Fin n)))
    (hinv : LoopInv hn w k st acc) :
    LoopInv hn w k (stackPopLoop hn w ⟨k, hk⟩ st acc).ret.1
      (stackPopLoop hn w ⟨k, hk⟩ st acc).ret.2 ∧
    (∀ x y z rest, (stackPopLoop hn w ⟨k, hk⟩ st acc).ret.1 = x :: y :: z :: rest →
      w ⟨0, by omega⟩ + w x ≤ w y + w ⟨k, hk⟩) := by
  induction st generalizing acc with
  | nil => exact absurd hinv.st_len (by simp)
  | cons x tl ih =>
    cases tl with
    | nil => exact absurd hinv.st_len (by simp)
    | cons y tl2 =>
      cases tl2 with
      | nil =>
        unfold stackPopLoop
        exact ⟨hinv, fun _ _ _ _ h ↦ by cases h⟩
      | cons z rest =>
        unfold stackPopLoop
        by_cases hcond : w y + w ⟨k, hk⟩ < w ⟨0, by omega⟩ + w x
        · simp only [hcond, ↓reduceIte, TimeM.ret_bind]
          have hpair := List.pairwise_cons.mp hinv.st_sorted
          have hy_lt_x : y < x := hpair.1 y List.mem_cons_self
          have hx_lt_k : x < ⟨k, hk⟩ := Fin.lt_def.mpr (hinv.st_lt x List.mem_cons_self)
          have hx_not_tl : x ∉ (y :: z :: rest) := fun hx' ↦ lt_irrefl x (hpair.1 x hx')
          have hR'_eq : activeSet k (y :: z :: rest) =
              (activeSet k (x :: y :: z :: rest)).erase x := by
            ext u
            simp only [activeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase, List.mem_toFinset]
            constructor
            · rintro (hu | hu)
              · exact ⟨fun h ↦ hx_not_tl (h ▸ hu), Or.inl (List.mem_cons_of_mem _ hu)⟩
              · refine ⟨fun h ↦ ?_, Or.inr hu⟩
                have hxv : x.val < k := hx_lt_k
                have := congrArg Fin.val h; omega
            · rintro ⟨hux, hu | hu⟩
              · rcases List.mem_cons.mp hu with rfl | hu'
                · exact absurd rfl hux
                · exact Or.inl hu'
              · exact Or.inr hu
          have hx_mem : x ∈ activeSet k (x :: y :: z :: rest) := Finset.mem_union_left _ (by simp)
          have hy_mem : y ∈ activeSet k (x :: y :: z :: rest) := Finset.mem_union_left _ (by simp)
          have hv_mem : (⟨k, hk⟩ : Fin n) ∈ activeSet k (x :: y :: z :: rest) :=
            Finset.mem_union_right _ (by simp)
          have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ activeSet k (x :: y :: z :: rest) := by
            refine Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)
            rw [← hinv.st_last]; exact List.getLast_mem _
          have hR4 : 4 ≤ (activeSet k (x :: y :: z :: rest)).card := by
            have hsub : ({⟨0, by omega⟩, y, x, ⟨k, hk⟩} : Finset (Fin n)) ⊆
                activeSet k (x :: y :: z :: rest) := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl
              · exact h0_mem
              · exact hy_mem
              · exact hx_mem
              · exact hv_mem
            have h0_lt_y : (⟨0, by omega⟩ : Fin n) < y := by
              have hpair2 := List.pairwise_cons.mp hpair.2
              have hz_lt_y : z < y := hpair2.1 z List.mem_cons_self
              have h0_in_zr : (⟨0, by omega⟩ : Fin n) ∈ z :: rest := by
                have := hinv.st_last
                rw [List.getLast_cons (by simp), List.getLast_cons (by simp)] at this
                rw [← this]; exact List.getLast_mem _
              rcases List.mem_cons.mp h0_in_zr with h0z | h0r
              · rw [h0z]; exact hz_lt_y
              · exact lt_trans ((List.pairwise_cons.mp hpair2.2).1 _ h0r) hz_lt_y
            have hc4 : ({⟨0, by omega⟩, y, x, ⟨k, hk⟩} : Finset (Fin n)).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [ne_of_lt h0_lt_y,
                    ne_of_lt (lt_trans h0_lt_y hy_lt_x),
                    ne_of_lt (lt_trans (lt_trans h0_lt_y hy_lt_x) hx_lt_k)]),
                Finset.card_insert_of_notMem (by simp [ne_of_lt hy_lt_x,
                  ne_of_lt (lt_trans hy_lt_x hx_lt_k)]),
                Finset.card_insert_of_notMem (by simp [ne_of_lt hx_lt_k]),
                Finset.card_singleton]
            calc 4 = ({⟨0, by omega⟩, y, x, ⟨k, hk⟩} : Finset (Fin n)).card := hc4.symm
              _ ≤ (activeSet k (x :: y :: z :: rest)).card := Finset.card_le_card hsub
          have hR'3 : 3 ≤ (activeSet k (y :: z :: rest)).card := by
            rw [hR'_eq, Finset.card_erase_of_mem hx_mem]; omega
          set R := activeSet k (x :: y :: z :: rest)
          set R' := activeSet k (y :: z :: rest)
          have hcard : R.card = R'.card + 1 := by
            rw [show R' = R.erase x from hR'_eq, Finset.card_erase_of_mem hx_mem]; omega
          obtain ⟨idx_x, hidx_x⟩ := subEmb_surj hx_mem
          obtain ⟨idx_0, hidx_0⟩ := subEmb_surj h0_mem
          have hgap1 : ∀ u ∈ R, y < u → x ≤ u := by
            intro u hu hyu
            rcases Finset.mem_union.mp hu with hust | huk
            · rcases List.mem_cons.mp (List.mem_toFinset.mp hust) with hux | hu2
              · rw [hux]
              · rcases List.mem_cons.mp hu2 with huy | hu3
                · rw [huy] at hyu; exact absurd hyu (lt_irrefl y)
                · exact absurd
                    (lt_trans hyu ((List.pairwise_cons.mp hpair.2).1 u hu3)) (lt_irrefl y)
            · have := (Finset.mem_filter.mp huk).2
              exact le_of_lt (lt_of_lt_of_le hx_lt_k (Fin.le_def.mpr this))
          have hgap2 : ∀ u ∈ R, x < u → ⟨k, hk⟩ ≤ u := by
            intro u hu hxu
            rcases Finset.mem_union.mp hu with hust | huk
            · rcases List.mem_cons.mp (List.mem_toFinset.mp hust) with hux | hu2
              · rw [hux] at hxu; exact absurd hxu (lt_irrefl x)
              · exact absurd (lt_trans hxu (hpair.1 u hu2)) (lt_irrefl x)
            · exact Fin.le_def.mpr (Finset.mem_filter.mp huk).2
          obtain ⟨hprev_x, hnext_x⟩ :=
            subEmb_cwPrev_cwNext_of_gap R (by omega) hy_mem hx_mem hv_mem hy_lt_x hx_lt_k
              hgap1 hgap2 hidx_x
          have hmin_R : ∀ i : Fin R.card, subWeight w R idx_0 ≤ subWeight w R i := fun i ↦ by
            rw [subWeight_apply, subWeight_apply, hidx_0]; exact hmin0 _
          have hlt_R : subWeight w R (cwPrev idx_x) + subWeight w R (cwNext idx_x) <
              subWeight w R idx_0 + subWeight w R idx_x := by
            simp only [subWeight_apply, hprev_x, hnext_x, hidx_0, hidx_x]; exact hcond
          obtain ⟨glue, earCost, hear_nn, hglue_diags, hglue_wt, hglue_opt⟩ := hinv.decomp
          let idx_x' : Fin (R'.card + 1) := Fin.cast hcard idx_x
          have hsub_cast : ∀ i : Fin R'.card,
              subEmb R (Fin.cast hcard.symm (idx_x'.succAbove i)) = subEmb R' i := by
            intro i
            have h1 := subEmb_erase_eq_comp_succAbove R hx_mem hcard idx_x'
              (by simp [idx_x', hidx_x]) i
            rw [← h1]
            exact subEmb_eq_cast_of_eq hR'_eq.symm i
          let glue' : Triangulation R'.card → Triangulation n := fun T_R' ↦
            glue (hcard.symm ▸ Triangulation.glueEar T_R' idx_x' hR'3)
          let earCost' : ℝ := earCost + (w y + w x + w ⟨k, hk⟩)
          have hcast_wt : ∀ T_R' : Triangulation R'.card,
              triangulationWeight additiveWeight (subWeight w R)
                (hcard.symm ▸ Triangulation.glueEar T_R' idx_x' hR'3) =
              triangulationWeight additiveWeight (subWeight w R') T_R' +
                (w y + w x + w ⟨k, hk⟩) := by
            intro T_R'
            rw [triangulationWeight_cast hcard.symm, Triangulation.triangulationWeight_glueEar]
            have hfn : (subWeight w R ∘ Fin.cast hcard.symm) ∘
                idx_x'.succAbove = subWeight w R' := funext fun i ↦ by
              dsimp only [Function.comp_apply]
              rw [subWeight_apply, subWeight_apply, hsub_cast i]
            rw [hfn]
            have hprev_eq : Fin.cast hcard.symm (cwPrev idx_x') = cwPrev idx_x := by
              ext; simp [idx_x', cwPrev_val, hcard]
            have hnext_eq : Fin.cast hcard.symm (cwNext idx_x') = cwNext idx_x := by
              ext; simp [idx_x', cwNext_val, hcard]
            have hself_eq : Fin.cast hcard.symm idx_x' = idx_x := by
              ext; simp [idx_x']
            simp only [Function.comp_apply, additiveWeight_val, hprev_eq, hnext_eq, hself_eq,
              subWeight_apply, hprev_x, hnext_x, hidx_x]
          have hglue'_diags : ∀ T_R' : Triangulation R'.card,
              (glue' T_R').diags =
                T_R'.diags.image (Sym2.map (subEmb R')) ∪ insert s(y, ⟨k, hk⟩) acc := by
            intro T_R'
            dsimp only [glue']
            rw [hglue_diags]
            have hdiags_cast : ∀ {a b : ℕ} (h : a = b) (S : Triangulation a) (f : Fin b → Fin n),
                (h ▸ S : Triangulation b).diags.image (Sym2.map f) =
                  S.diags.image (Sym2.map (f ∘ Fin.cast h)) := by
              intro a b h S f; subst h; rfl
            have hdiags_glue :
                (hcard.symm ▸ Triangulation.glueEar T_R' idx_x' hR'3 :
                    Triangulation R.card).diags.image (Sym2.map (subEmb R)) =
                insert s(y, ⟨k, hk⟩) (T_R'.diags.image (Sym2.map (subEmb R'))) := by
              rw [hdiags_cast hcard.symm, Triangulation.diags_glueEar, Finset.image_insert,
                Finset.image_image]
              congr 1
              · rw [Sym2.map_mk]
                have hp : subEmb R (Fin.cast hcard.symm (cwPrev idx_x')) = y := by
                  have : Fin.cast hcard.symm (cwPrev idx_x') = cwPrev idx_x := by
                    ext; simp [idx_x', cwPrev_val, hcard]
                  rw [this, hprev_x]
                have hn' : subEmb R (Fin.cast hcard.symm (cwNext idx_x')) = ⟨k, hk⟩ := by
                  have : Fin.cast hcard.symm (cwNext idx_x') = cwNext idx_x := by
                    ext; simp [idx_x', cwNext_val, hcard]
                  rw [this, hnext_x]
                dsimp only [Function.comp_apply]
                rw [hp, hn']
              · ext e
                simp only [Finset.mem_image, Function.comp_apply, Sym2.map_map]
                have hcomp : (fun i ↦ subEmb R (Fin.cast hcard.symm (idx_x'.succAbove i))) =
                    subEmb R' := funext hsub_cast
                rw [hcomp]
            rw [hdiags_glue]
            ext e; simp [or_comm, or_left_comm]
          have hopt_R : optWeight additiveWeight (subWeight w R) hinv.card_ge =
              (w y + w x + w ⟨k, hk⟩) + optWeight additiveWeight (subWeight w R') hR'3 := by
            obtain ⟨T_opt, hT_opt⟩ := exists_isOptimal additiveWeight (subWeight w R) hinv.card_ge
            have hT_opt_eq :=
              (isOptimal_iff_weight_eq additiveWeight (subWeight w R) hinv.card_ge T_opt).mp hT_opt
            have hx_ext : T_opt.IsExternal idx_x :=
              isExternal_of_theorem_5_2_repaired hR4 hmin_R hlt_R hT_opt
            have hrem_cast : ∀ {a b : ℕ} (h : a = b + 1) (S : Triangulation a) (u : Fin a)
                (hu : S.IsExternal u) (hb : 3 ≤ b),
                let S' : Triangulation b :=
                  (h ▸ S : Triangulation (b + 1)).removeEar (Fin.cast h u) (by subst h; exact hu) hb
                (h.symm ▸ Triangulation.glueEar S' (Fin.cast h u) hb : Triangulation a) = S := by
              intro a b h S u hu hb; subst h
              exact Triangulation.glueEar_removeEar S u hu hb
            let T_opt' : Triangulation R'.card :=
              (hcard ▸ T_opt : Triangulation (R'.card + 1)).removeEar idx_x'
                (by
                  have h1 : ∀ {a b : ℕ} (h : a = b + 1) (S : Triangulation a) (u : Fin a),
                      S.IsExternal u → (h ▸ S : Triangulation (b + 1)).IsExternal (Fin.cast h u) :=
                    fun h S u hu ↦ by subst h; exact hu
                  exact h1 hcard T_opt idx_x hx_ext) hR'3
            have h_rem_wt : triangulationWeight additiveWeight (subWeight w R) T_opt =
                triangulationWeight additiveWeight (subWeight w R') T_opt' +
                  (w y + w x + w ⟨k, hk⟩) := by
              have hglue_back := hrem_cast hcard T_opt idx_x hx_ext hR'3
              rw [← hcast_wt T_opt', hglue_back]
            have hopt'_le : optWeight additiveWeight (subWeight w R') hR'3 ≤
                triangulationWeight additiveWeight (subWeight w R') T_opt' :=
              optWeight_le additiveWeight (subWeight w R') hR'3 T_opt'
            obtain ⟨T_sub_opt, hT_sub_opt⟩ := exists_isOptimal additiveWeight (subWeight w R') hR'3
            have hsub_eq :=
              (isOptimal_iff_weight_eq additiveWeight (subWeight w R') hR'3 T_sub_opt).mp hT_sub_opt
            have h_le2 := optWeight_le additiveWeight (subWeight w R) hinv.card_ge
              (hcard.symm ▸ Triangulation.glueEar T_sub_opt idx_x' hR'3)
            rw [hcast_wt T_sub_opt, hsub_eq] at h_le2
            linarith
          have hinv' : LoopInv hn w k (y :: z :: rest) (insert s(y, ⟨k, hk⟩) acc) :=
            { st_sorted := hpair.2
              st_lt := fun u hu ↦ hinv.st_lt u (List.mem_cons_of_mem _ hu)
              st_len := by simp
              st_last := by
                have := hinv.st_last
                rwa [List.getLast_cons (by simp)] at this
              nonPop := by
                cases rest with
                | nil => trivial
                | cons a as => exact hinv.nonPop.2
              card_ge := hR'3
              decomp := ⟨glue', earCost',
                fun hnn ↦ by
                  have h1 := hear_nn hnn
                  linarith [hnn y, hnn x, hnn ⟨k, hk⟩],
                hglue'_diags,
                fun T_R' ↦ by
                  dsimp only [glue', earCost']
                  rw [hglue_wt, hcast_wt]; ring,
                by dsimp only [earCost']; linarith [hglue_opt, hopt_R]⟩ }
          exact ih (insert s(y, ⟨k, hk⟩) acc) hinv'
        · simp only [hcond, ↓reduceIte, TimeM.ret_pure]
          refine ⟨hinv, fun x' y' z' rest' heq ↦ ?_⟩
          cases heq; linarith

/-- `stackForLoop` preserves `LoopInv` all the way to `k = n`! -/
private theorem stackForLoop_preserves {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hmin0 : ∀ u : Fin n, w ⟨0, by omega⟩ ≤ w u)
    (k : ℕ) (hk : k ≤ n) (st : List (Fin n)) (acc : Finset (Sym2 (Fin n)))
    (hinv : LoopInv hn w k st acc) :
    LoopInv hn w n (stackForLoop hn w k hk st acc).ret.1
      (stackForLoop hn w k hk st acc).ret.2 := by
  induction hd : n - k generalizing k st acc with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    unfold stackForLoop
    simp only [lt_irrefl, ↓reduceDIte, TimeM.ret_pure]
    exact hinv
  | succ d ih =>
    have hlt : k < n := by omega
    unfold stackForLoop
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
    obtain ⟨hinv_pop, hcond_stop⟩ := stackPopLoop_preserves hn hmin0 hlt st acc hinv
    set st1 := (stackPopLoop hn w ⟨k, hlt⟩ st acc).ret.1
    set acc1 := (stackPopLoop hn w ⟨k, hlt⟩ st acc).ret.2
    have hact_eq : activeSet (k + 1) (⟨k, hlt⟩ :: st1) = activeSet k st1 := by
      ext u
      simp only [activeSet, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ((rfl | hu) | hu)
        · exact Or.inr le_rfl
        · exact Or.inl hu
        · exact Or.inr (by omega)
      · rintro (hu | hu)
        · exact Or.inl (Or.inr hu)
        · by_cases huk : u.val = k
          · exact Or.inl (Or.inl (Fin.ext huk))
          · exact Or.inr (by omega)
    have hinv_push : LoopInv hn w (k + 1) (⟨k, hlt⟩ :: st1) acc1 :=
      { st_sorted := List.pairwise_cons.mpr ⟨fun u hu ↦ Fin.lt_def.mpr (hinv_pop.st_lt u hu),
          hinv_pop.st_sorted⟩
        st_lt := fun u hu ↦ by
          rcases List.mem_cons.mp hu with rfl | hu'
          · dsimp; omega
          · exact Nat.lt_succ_of_lt (hinv_pop.st_lt u hu')
        st_len := by have := hinv_pop.st_len; simp; omega
        st_last := by
          have hne : st1 ≠ [] := fun h ↦ by have := hinv_pop.st_len; simp [h] at this
          rw [List.getLast_cons hne]; exact hinv_pop.st_last
        nonPop := by
          cases hst1 : st1 with
          | nil => trivial
          | cons a tl =>
            cases tl with
            | nil => trivial
            | cons b tl2 =>
              cases tl2 with
              | nil => trivial
              | cons c rest =>
                exact ⟨hcond_stop a b c rest hst1, by rw [← hst1]; exact hinv_pop.nonPop⟩
        card_ge := by rw [hact_eq]; exact hinv_pop.card_ge
        decomp := loopInv_decomp_of_eq hn w acc1 hact_eq.symm hinv_pop.card_ge
          (by rw [hact_eq]; exact hinv_pop.card_ge) hinv_pop.decomp }
    exact ih (k + 1) (by omega) (⟨k, hlt⟩ :: st1) acc1 hinv_push (by omega)

/-- `stackFanLoop` adds `s(0, y)` for every vertex `y ∈ st.tail.dropLast.dropLast`, which equals
`(Triangulation.fan st.toFinset.card _).diags.image (Sym2.map (subEmb st.toFinset))`. -/
private theorem stackFanLoop_ret_eq_fan {n : ℕ} (hn : 3 ≤ n) (st : List (Fin n))
    (hsorted : st.Pairwise (· > ·)) (hlen : 3 ≤ st.length)
    (hlast : st.getLast (by intro h; simp [h] at hlen) = ⟨0, by omega⟩)
    (acc : Finset (Sym2 (Fin n))) :
    (stackFanLoop hn st acc).ret =
      (Triangulation.fan st.toFinset.card (by
        rw [List.toFinset_card_of_nodup (hsorted.imp fun h ↦ ne_of_gt h)]; exact hlen)).diags.image
          (Sym2.map (subEmb st.toFinset)) ∪ acc := by
  have hloop : ∀ (l : List (Fin n)) (a : Finset (Sym2 (Fin n))),
      l.Pairwise (· > ·) → (hl : 2 ≤ l.length) →
      l.getLast (by intro h; simp [h] at hl) = ⟨0, by omega⟩ →
      (stackFanLoop hn l a).ret =
        (l.tail.dropLast.dropLast.toFinset).image (fun y ↦ s(⟨0, by omega⟩, y)) ∪ a := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons x tl ih =>
      intro a hp hl hlast'
      cases tl with
      | nil => simp at hl
      | cons y tl2 =>
        cases tl2 with
        | nil => simp [stackFanLoop]
        | cons z rest =>
          unfold stackFanLoop
          simp only [TimeM.ret_bind]
          have hpair := List.pairwise_cons.mp hp
          have hpair2 := List.pairwise_cons.mp hpair.2
          have hlast2 : (y :: z :: rest).getLast (by simp) = ⟨0, by omega⟩ := by
            simpa [List.getLast_cons] using hlast'
          have hy_ne0 : y.val ≠ 0 := by
            have hz_lt_y : z < y := hpair2.1 z List.mem_cons_self
            intro hy0; have : y = ⟨0, by omega⟩ := Fin.ext hy0
            rw [this] at hz_lt_y; exact not_lt_of_ge (Nat.zero_le z.val) hz_lt_y
          cases rest with
          | nil =>
            have hz0 : z.val = 0 := by
              have : z = ⟨0, by omega⟩ := by simpa using hlast2
              rw [this]
            simp [hy_ne0, hz0]
          | cons w' rest' =>
            have hpair3 := List.pairwise_cons.mp hpair2.2
            have hz_ne0 : z.val ≠ 0 := by
              have hw_lt_z : w' < z := hpair3.1 w' List.mem_cons_self
              intro hz0; have : z = ⟨0, by omega⟩ := Fin.ext hz0
              rw [this] at hw_lt_z; exact not_lt_of_ge (Nat.zero_le w'.val) hw_lt_z
            have hcond_yz : y.val ≠ 0 ∧ z.val ≠ 0 := ⟨hy_ne0, hz_ne0⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond_yz h)]
            rw [ih (insert s(⟨0, by omega⟩, y) a) hpair.2 (by simp) hlast2]
            have hdl : (y :: z :: w' :: rest').dropLast.dropLast =
                y :: (z :: w' :: rest').dropLast.dropLast := by
              simp [List.dropLast_cons_of_ne_nil]
            simp only [List.tail_cons, hdl, List.toFinset_cons, Finset.image_insert]
            ext e; simp [or_comm, or_left_comm]
  rw [hloop st acc hsorted (by omega) hlast]
  congr 1
  set R := st.toFinset
  have hnodup : st.Nodup := hsorted.imp fun h ↦ ne_of_gt h
  have hcard : R.card = st.length := List.toFinset_card_of_nodup hnodup
  have hrev_sorted : st.reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]; exact hsorted
  have hrev_len : st.reverse.length = R.card := by rw [List.length_reverse, hcard]
  have hsub_eq : ∀ i : Fin R.card,
      subEmb R i = st.reverse[i.val]'(by omega) := by
    let f : Fin R.card ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun i : Fin R.card ↦ st.reverse[i.val]'(by omega))
        (fun a b hab ↦
          List.pairwise_iff_getElem.mp hrev_sorted a.val b.val (by omega) (by omega) hab)
    have hrange : Set.range (subEmb R) = Set.range f := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        have hu : subEmb R i ∈ st.reverse :=
          List.mem_reverse.mpr (List.mem_toFinset.mp (subEmb_mem R i))
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hu
        exact ⟨⟨k, by omega⟩, hkeq⟩
      · rintro ⟨i, rfl⟩
        have hu : st.reverse[i.val]'(by omega) ∈ R :=
          List.mem_toFinset.mpr (List.mem_reverse.mp (List.getElem_mem _))
        obtain ⟨j, hj⟩ := subEmb_surj hu
        exact ⟨j, hj⟩
    have heq := OrderEmbedding.eq_of_range_eq hrange
    intro i; exact congrArg (fun g : Fin R.card ↪o Fin n ↦ g i) heq
  have hsub0 : subEmb R ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    rw [hsub_eq]
    have hne : st ≠ [] := fun h ↦ by simp [h] at hlen
    have hget0 : st.reverse[0]'(by rw [List.length_reverse]; omega) = st.getLast hne := by
      rw [List.getElem_reverse]; simp [List.getLast_eq_getElem]
    rw [hget0, hlast]
  ext e
  rw [Triangulation.diags_fan]
  simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hy
    have hlen_td : st.tail.dropLast.dropLast.length = st.length - 3 := by simp; omega
    have hj_lt' : j < st.length - 3 := by omega
    have hy_rev : y = st.reverse[st.length - 2 - j]'(by omega) := by
      rw [List.getElem_reverse]
      have h1 : st.length - 1 - (st.length - 2 - j) = j + 1 := by omega
      simp only [h1]
      rw [← hj_eq, List.getElem_dropLast, List.getElem_dropLast, List.getElem_tail]
    let k : Fin R.card := ⟨st.length - 2 - j, by omega⟩
    have hR0 : 0 < R.card := by omega
    have hk1 : 2 ≤ k.val := by dsimp [k]; omega
    have hk2 : k.val + 1 < R.card := by dsimp [k]; omega
    refine ⟨s(⟨0, hR0⟩, k), ⟨k, ⟨hk1, hk2⟩, rfl⟩, ?_⟩
    rw [Sym2.map_mk, hsub0, hsub_eq k, ← hy_rev]
  · rintro ⟨_, ⟨k, ⟨hk1, hk2⟩, rfl⟩, rfl⟩
    rw [Sym2.map_mk, hsub0]
    refine ⟨subEmb R k, ?_, rfl⟩
    rw [hsub_eq k, List.getElem_reverse]
    have hst_len : st.length = st.toFinset.card := hcard.symm
    have hk2' : k.val + 1 < st.toFinset.card := hk2
    have hj_lt : st.length - 2 - k.val < st.tail.dropLast.dropLast.length := by
      simp only [List.length_dropLast, List.length_tail]; omega
    have heq_el : st.tail.dropLast.dropLast[st.length - 2 - k.val]'hj_lt =
        st[st.length - 1 - k.val]'(by omega) := by
      rw [List.getElem_dropLast, List.getElem_dropLast, List.getElem_tail]
      congr 1; omega
    rw [← heq_el]
    exact List.getElem_mem hj_lt

/-- Initial state `k = 3`, `st = [2, 1, 0]`, `acc = ∅` satisfies `LoopInv`. -/
private theorem loopInv_init {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) :
    LoopInv hn w 3 [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ∅ := by
  have hact : activeSet 3 ([⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] : List (Fin n)) =
      Finset.univ := by
    ext u
    simp only [activeSet, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
      Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases h3 : 3 ≤ u.val
    · exact Or.inr h3
    · left
      have : u.val = 2 ∨ u.val = 1 ∨ u.val = 0 := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
  have hcard : (activeSet 3 ([⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] : List (Fin n))).card =
      n := by rw [hact, Finset.card_univ, Fintype.card_fin]
  have hsub_id : ∀ i : Fin (activeSet 3 ([⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] :
      List (Fin n))).card, subEmb _ i = Fin.cast hcard i := by
    let f : Fin (activeSet 3 ([⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] :
        List (Fin n))).card ↪o Fin n := (Fin.castOrderIso hcard).toOrderEmbedding
    have hrange : Set.range (subEmb (activeSet 3 ([⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] :
        List (Fin n)))) = Set.range f := by
      ext u
      constructor
      · intro _; exact ⟨Fin.cast hcard.symm u, by simp [f]⟩
      · intro _
        obtain ⟨j, hj⟩ := subEmb_surj
          (R := activeSet 3 ([⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] : List (Fin n)))
          (by rw [hact]; exact Finset.mem_univ u)
        exact ⟨j, hj⟩
    have heq := OrderEmbedding.eq_of_range_eq hrange
    intro i; exact congrArg (fun g ↦ g i) heq
  refine
    { st_sorted := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, false_implies, gt_iff_lt, Fin.mk_lt_mk,
          List.Pairwise.nil, and_true]
        exact ⟨⟨by decide, by decide⟩, by decide, fun _ ↦ trivial⟩
      st_lt := fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> dsimp <;> omega
      st_len := by simp
      st_last := by simp
      nonPop := trivial
      card_ge := by omega
      decomp := ⟨fun T ↦ hcard ▸ T, 0, fun _ ↦ le_rfl, ?_, ?_, ?_⟩ }
  · intro T
    simp only [Finset.union_empty, cast_triangulation_diags hcard T]
    have hfn : subEmb (activeSet 3 ([⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] :
        List (Fin n))) = Fin.cast hcard := funext hsub_id
    rw [hfn]
  · intro T
    rw [zero_add]
    have hfn : subWeight w (activeSet 3 ([⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] :
        List (Fin n))) = fun i ↦ w (Fin.cast hcard i) := funext fun i ↦ by
      rw [subWeight_apply, hsub_id i]
    rw [hfn]
    exact triangulationWeight_cast hcard additiveWeight w T
  · rw [zero_add]
    have hfn : subWeight w (activeSet 3 ([⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] :
        List (Fin n))) = fun i ↦ w (Fin.cast hcard i) := funext fun i ↦ by
      rw [subWeight_apply, hsub_id i]
    rw [hfn]
    exact optWeight_cast hcard (by rw [hcard]; exact hn) w

/-- Auxiliary: extract the valid `Triangulation n` produced when minimum vertex is at `0`. -/
private theorem heuristicAtZeroM_valid {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hmin0 : ∀ u : Fin n, w ⟨0, by omega⟩ ≤ w u) :
    let res := (heuristicAtZeroM hn w).ret
    let R := res.2.toFinset
    ∃ (T : Triangulation n) (hR3 : 3 ≤ R.card) (earCost : ℝ),
      T.diags = res.1 ∧
      ((∀ u, 0 ≤ w u) → 0 ≤ earCost) ∧
      triangulationWeight additiveWeight w T =
        earCost +
          triangulationWeight additiveWeight (subWeight w R) (Triangulation.fan R.card hR3) ∧
      optWeight additiveWeight w hn =
        earCost + optWeight additiveWeight (subWeight w R) hR3 ∧
      subWeight w R ⟨0, by omega⟩ = w ⟨0, by omega⟩ ∧
      (∀ i : Fin R.card, subWeight w R ⟨0, by omega⟩ ≤ subWeight w R i) ∧
      (∀ k : ℕ, 2 ≤ k → (hk : k + 1 < R.card) →
        subWeight w R ⟨0, by omega⟩ + subWeight w R ⟨k, by omega⟩ ≤
          subWeight w R ⟨k - 1, by omega⟩ + subWeight w R ⟨k + 1, hk⟩) := by
  have hinv := stackForLoop_preserves hn hmin0 3 hn _ ∅ (loopInv_init hn w)
  set forRes := (stackForLoop hn w 3 hn [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ∅).ret
  have hact_n : activeSet n forRes.1 = forRes.1.toFinset := by
    ext u
    simp only [activeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      or_iff_left_iff_imp]
    intro h; exact absurd h (not_le.mpr u.isLt)
  set R := forRes.1.toFinset
  have hR3 : 3 ≤ R.card := by rw [← hact_n]; exact hinv.card_ge
  have hnodup : forRes.1.Nodup := hinv.st_sorted.imp fun h ↦ ne_of_gt h
  have hlen3 : 3 ≤ forRes.1.length := by rwa [← List.toFinset_card_of_nodup hnodup]
  obtain ⟨glue, earCost, hear_nn, hglue_diags, hglue_wt, hglue_opt⟩ :=
    loopInv_decomp_of_eq hn w forRes.2 hact_n hinv.card_ge hR3 hinv.decomp
  let T : Triangulation n := glue (Triangulation.fan R.card hR3)
  have hres1 : (heuristicAtZeroM hn w).ret.1 = (stackFanLoop hn forRes.1 forRes.2).ret := by
    simp [heuristicAtZeroM, forRes]
  have hres2 : (heuristicAtZeroM hn w).ret.2 = forRes.1 := by
    simp [heuristicAtZeroM, forRes]
  have hT_diags : T.diags = (heuristicAtZeroM hn w).ret.1 := by
    rw [hres1, stackFanLoop_ret_eq_fan hn forRes.1 hinv.st_sorted hlen3 hinv.st_last forRes.2]
    dsimp only [T]
    rw [hglue_diags]
  have hrev_sorted : forRes.1.reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]; exact hinv.st_sorted
  have hrev_len : forRes.1.reverse.length = R.card := by
    rw [List.length_reverse, List.toFinset_card_of_nodup hnodup]
  have hsub_eq : ∀ i : Fin R.card,
      subEmb R i = forRes.1.reverse[i.val]'(by omega) := by
    let f : Fin R.card ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun i : Fin R.card ↦ forRes.1.reverse[i.val]'(by omega))
        (fun a b hab ↦
          List.pairwise_iff_getElem.mp hrev_sorted a.val b.val (by omega) (by omega) hab)
    have hrange : Set.range (subEmb R) = Set.range f := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        have hu : subEmb R i ∈ forRes.1.reverse :=
          List.mem_reverse.mpr (List.mem_toFinset.mp (subEmb_mem R i))
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hu
        exact ⟨⟨k, by omega⟩, hkeq⟩
      · rintro ⟨i, rfl⟩
        have hu : forRes.1.reverse[i.val]'(by omega) ∈ R :=
          List.mem_toFinset.mpr (List.mem_reverse.mp (List.getElem_mem _))
        obtain ⟨j, hj⟩ := subEmb_surj hu
        exact ⟨j, hj⟩
    have heq := OrderEmbedding.eq_of_range_eq hrange
    intro i; exact congrArg (fun g : Fin R.card ↪o Fin n ↦ g i) heq
  have hsub0 : subEmb R ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    rw [hsub_eq]
    have hne : forRes.1 ≠ [] := fun h ↦ by simp [h] at hlen3
    have hget0 : forRes.1.reverse[0]'(by rw [List.length_reverse]; omega) =
        forRes.1.getLast hne := by
      rw [List.getElem_reverse]; simp [List.getLast_eq_getElem]
    rw [hget0, hinv.st_last]
  have hnonpop_get : ∀ (l : List (Fin n)), StackNonPop hn w l →
      ∀ (j : ℕ) (hj : j + 3 < l.length),
        w ⟨0, by omega⟩ + w (l[j + 1]'(by omega)) ≤
          w (l[j + 2]'(by omega)) + w (l[j]'(by omega)) := by
    intro l
    induction l with
    | nil => intro _ j hj; simp at hj
    | cons a tl ih =>
      cases tl with
      | nil => intro _ j hj; simp at hj
      | cons b tl2 =>
        cases tl2 with
        | nil => intro _ j hj; simp at hj
        | cons c tl3 =>
          cases tl3 with
          | nil => intro _ j hj; simp at hj
          | cons d rest =>
            intro hnp j hj
            cases j with
            | zero => exact hnp.1
            | succ j' => exact ih hnp.2 j' (by simp at hj ⊢; omega)
  have hgoal_R : ∃ (T' : Triangulation n) (hR3' : 3 ≤ R.card) (earCost' : ℝ),
      T'.diags = (heuristicAtZeroM hn w).ret.1 ∧
      ((∀ u, 0 ≤ w u) → 0 ≤ earCost') ∧
      triangulationWeight additiveWeight w T' =
        earCost' +
          triangulationWeight additiveWeight (subWeight w R) (Triangulation.fan R.card hR3') ∧
      optWeight additiveWeight w hn =
        earCost' + optWeight additiveWeight (subWeight w R) hR3' ∧
      subWeight w R ⟨0, by omega⟩ = w ⟨0, by omega⟩ ∧
      (∀ i : Fin R.card, subWeight w R ⟨0, by omega⟩ ≤ subWeight w R i) ∧
      (∀ k : ℕ, 2 ≤ k → (hk : k + 1 < R.card) →
        subWeight w R ⟨0, by omega⟩ + subWeight w R ⟨k, by omega⟩ ≤
          subWeight w R ⟨k - 1, by omega⟩ + subWeight w R ⟨k + 1, hk⟩) := by
    refine ⟨T, hR3, earCost, hT_diags, hear_nn, hglue_wt _, hglue_opt, ?_, ?_, ?_⟩
    · rw [subWeight_apply, hsub0]
    · intro i; rw [subWeight_apply, subWeight_apply, hsub0]; exact hmin0 _
    · intro k hk2 hk
      have hlen_st : forRes.1.length = R.card := (List.toFinset_card_of_nodup hnodup).symm
      rw [subWeight_apply, subWeight_apply, subWeight_apply, subWeight_apply, hsub0,
        hsub_eq ⟨k, by omega⟩, hsub_eq ⟨k - 1, by omega⟩, hsub_eq ⟨k + 1, hk⟩]
      simp only [List.getElem_reverse]
      let j := R.card - 2 - k
      have hj : j + 3 < forRes.1.length := by dsimp [j]; omega
      have hnp := hnonpop_get forRes.1 hinv.nonPop j hj
      have h1 : forRes.1.length - 1 - k = j + 1 := by dsimp [j]; omega
      have h2 : forRes.1.length - 1 - (k - 1) = j + 2 := by dsimp [j]; omega
      have h3 : forRes.1.length - 1 - (k + 1) = j := by dsimp [j]; omega
      simp only [h1, h2, h3]
      exact hnp
  have hR_eq : R = (heuristicAtZeroM hn w).ret.2.toFinset := (congrArg List.toFinset hres2).symm
  have htrans : ∀ (A B : Finset (Fin n)), A = B →
      (∃ (T' : Triangulation n) (hA3 : 3 ≤ A.card) (earCost' : ℝ),
        T'.diags = (heuristicAtZeroM hn w).ret.1 ∧
        ((∀ u, 0 ≤ w u) → 0 ≤ earCost') ∧
        triangulationWeight additiveWeight w T' =
          earCost' +
            triangulationWeight additiveWeight (subWeight w A) (Triangulation.fan A.card hA3) ∧
        optWeight additiveWeight w hn =
          earCost' + optWeight additiveWeight (subWeight w A) hA3 ∧
        subWeight w A ⟨0, by omega⟩ = w ⟨0, by omega⟩ ∧
        (∀ i : Fin A.card, subWeight w A ⟨0, by omega⟩ ≤ subWeight w A i) ∧
        (∀ k : ℕ, 2 ≤ k → (hk : k + 1 < A.card) →
          subWeight w A ⟨0, by omega⟩ + subWeight w A ⟨k, by omega⟩ ≤
            subWeight w A ⟨k - 1, by omega⟩ + subWeight w A ⟨k + 1, hk⟩)) →
      (∃ (T' : Triangulation n) (hB3 : 3 ≤ B.card) (earCost' : ℝ),
        T'.diags = (heuristicAtZeroM hn w).ret.1 ∧
        ((∀ u, 0 ≤ w u) → 0 ≤ earCost') ∧
        triangulationWeight additiveWeight w T' =
          earCost' +
            triangulationWeight additiveWeight (subWeight w B) (Triangulation.fan B.card hB3) ∧
        optWeight additiveWeight w hn =
          earCost' + optWeight additiveWeight (subWeight w B) hB3 ∧
        subWeight w B ⟨0, by omega⟩ = w ⟨0, by omega⟩ ∧
        (∀ i : Fin B.card, subWeight w B ⟨0, by omega⟩ ≤ subWeight w B i) ∧
        (∀ k : ℕ, 2 ≤ k → (hk : k + 1 < B.card) →
          subWeight w B ⟨0, by omega⟩ + subWeight w B ⟨k, by omega⟩ ≤
            subWeight w B ⟨k - 1, by omega⟩ + subWeight w B ⟨k + 1, hk⟩)) := by
    rintro A B rfl h; exact h
  exact htrans R _ hR_eq hgoal_R

/-! ### Section 4: Top-Level `heuristicOptimumPolygon` API -/

/-- Helper: rotating `w` by the index found by `findMinVertLoop` puts a minimum vertex at `0`. -/
private theorem heuristicOptimumPolygon_min_rot {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) :
    let v₁ := (findMinVertLoop (by omega) w 1 (by omega) ⟨0, by omega⟩).ret
    ∀ u : Fin n, (w ∘ cwShift v₁.val) ⟨0, by omega⟩ ≤ (w ∘ cwShift v₁.val) u := by
  intro v₁ u
  have hspec := (findMinVertLoop_spec (by omega) w 1 (by omega) ⟨0, by omega⟩
    (fun i hi ↦ by have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this])).1
  dsimp only [Function.comp_apply]
  have h0s : cwShift v₁.val ⟨0, by omega⟩ = v₁ := by
    ext; simp [cwShift_val, Nat.mod_eq_of_lt v₁.isLt]
  rw [h0s]
  exact hspec (cwShift v₁.val u)

/-- **Corrected $O(n)$ Stack Heuristic (`Algorithm 1`, `main.tex:696-718`)** in
`Cslib.Algorithms.Lean.TimeM ℕ`:
1. Finds a minimum-weight vertex `v₁` in `n - 1` ticks (`findMinVertLoop`).
2. Rotates `v₁` to `0`, runs the stack ear-popping loop (`stackForLoop` + `stackPopLoop`) and
   final fan loop (`stackFanLoop`) in `≤ 2 * n` ticks.
3. Rotates the resulting valid `Triangulation n` back to the original vertex indexing. -/
noncomputable def heuristicOptimumPolygon {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) :
    TimeM ℕ (Triangulation n) :=
  let m1 := findMinVertLoop (by omega) w 1 (by omega) ⟨0, by omega⟩
  m1 >>= fun _ ↦
    let v₁ := m1.ret
    let k := v₁.val
    let w_rot : Fin n → ℝ := w ∘ cwShift k
    heuristicAtZeroM hn w_rot >>= fun _ ↦
      let T_rot : Triangulation n :=
        Classical.choose (heuristicAtZeroM_valid hn (heuristicOptimumPolygon_min_rot hn w))
      pure (T_rot.rotate k)

/-- Exact diagonal-set faithfulness: the triangulation returned by `heuristicOptimumPolygon` has
the exact diagonal set computed by the stack heuristic (after rotating back from `v₁`). -/
theorem heuristicOptimumPolygon_diags_eq {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) :
    let v₁ := (findMinVertLoop (by omega) w 1 (by omega) ⟨0, by omega⟩).ret
    (heuristicOptimumPolygon hn w).ret.diags =
      (heuristicAtZeroM hn (w ∘ cwShift v₁.val)).ret.1.image (Sym2.map (cwShift v₁.val)) := by
  unfold heuristicOptimumPolygon
  simp only [TimeM.ret_bind, TimeM.ret_pure, Triangulation.diags_rotate]
  congr 1
  obtain ⟨_, _, hdiags, _⟩ :=
    Classical.choose_spec (heuristicAtZeroM_valid hn (heuristicOptimumPolygon_min_rot hn w))
  exact hdiags

/-- **Exact Linear Time Bound (`≤ 3 * n` ticks)** for `heuristicOptimumPolygon`. -/
theorem heuristicOptimumPolygon_time_le {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) :
    (heuristicOptimumPolygon hn w).time ≤ 3 * n := by
  unfold heuristicOptimumPolygon heuristicAtZeroM
  simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, add_zero]
  have h1 := (findMinVertLoop_spec (by omega) w 1 (by omega) ⟨0, by omega⟩
    (fun i hi ↦ by have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this])).2
  set v₁ := (findMinVertLoop (by omega) w 1 (by omega) ⟨0, by omega⟩).ret
  let initSt : List (Fin n) := [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]
  have h2 := stackForLoop_potential hn (w ∘ cwShift v₁.val) 3 hn initSt ∅
  have h3 := stackFanLoop_time_le hn
    (stackForLoop hn (w ∘ cwShift v₁.val) 3 hn initSt ∅).ret.1
    (stackForLoop hn (w ∘ cwShift v₁.val) 3 hn initSt ∅).ret.2
  dsimp only [initSt] at h2 h3
  simp only [List.length_cons, List.length_nil] at h2
  omega

/-- **Asymptotic `O(n)` Time Bound** for `heuristicOptimumPolygon` (`main.tex:668-673`). -/
theorem heuristicOptimumPolygon_time_isBigO (f_w : (n : ℕ) → Fin n → ℝ) :
    (fun n : ℕ ↦ if hn : 3 ≤ n then ((heuristicOptimumPolygon hn (f_w n)).time : ℝ) else 0)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
  simp only [hn, ↓reduceDIte, Real.norm_natCast]
  exact_mod_cast heuristicOptimumPolygon_time_le hn (f_w n)

/-- **Reduced-Polygon Decomposition Theorem for `heuristicOptimumPolygon`**:
For every `n ≥ 3` and `w : Fin n → ℝ`, there exists an ear-free reduced `m`-gon (`3 ≤ m ≤ n`,
`w_red : Fin m → ℝ`) and `earCost : ℝ` such that:
1. every weight of `w_red` lies in `Set.range w`, and `w_red 0 ≤ w i` for all `i`,
2. `earCost ≥ 0` whenever `w ≥ 0`,
3. `W(T_heur) = earCost + W(fan m, w_red)` and `optWeight(w) = earCost + optWeight(w_red)`, and
4. `w_red` satisfies the non-popping invariant
   `w_red 0 + w_red k ≤ w_red (k - 1) + w_red (k + 1)` for all `2 ≤ k` with `k + 1 < m`. -/
theorem heuristicOptimumPolygon_decomp {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) :
    ∃ (m : ℕ) (hm : 3 ≤ m), m ≤ n ∧ ∃ (w_red : Fin m → ℝ) (earCost : ℝ),
      (∀ i : Fin m, ∃ j : Fin n, w_red i = w j) ∧
      (∀ i : Fin n, w_red ⟨0, by omega⟩ ≤ w i) ∧
      ((∀ u, 0 ≤ w u) → 0 ≤ earCost) ∧
      triangulationWeight additiveWeight w (heuristicOptimumPolygon hn w).ret =
        earCost + triangulationWeight additiveWeight w_red (Triangulation.fan m hm) ∧
      optWeight additiveWeight w hn =
        earCost + optWeight additiveWeight w_red hm ∧
      (∀ k : ℕ, 2 ≤ k → (hk : k + 1 < m) →
        w_red ⟨0, by omega⟩ + w_red ⟨k, by omega⟩ ≤
          w_red ⟨k - 1, by omega⟩ + w_red ⟨k + 1, hk⟩) ∧
      ((∀ i : Fin n, w ⟨0, by omega⟩ ≤ w i) → (heq : m = n) →
        ∀ i : Fin m, w_red i = w (Fin.cast heq i)) := by
  unfold heuristicOptimumPolygon
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set v₁ := (findMinVertLoop (by omega) w 1 (by omega) ⟨0, by omega⟩).ret
  set k := v₁.val
  set w_rot : Fin n → ℝ := w ∘ cwShift k
  have hmin_all : ∀ i : Fin n, w v₁ ≤ w i :=
    (findMinVertLoop_spec (by omega) w 1 (by omega) ⟨0, by omega⟩
      (fun i hi ↦ by have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this])).1
  have h0s : cwShift k ⟨0, by omega⟩ = v₁ := by
    ext; simp [cwShift_val, k, Nat.mod_eq_of_lt v₁.isLt]
  set T_rot := Classical.choose (heuristicAtZeroM_valid hn (heuristicOptimumPolygon_min_rot hn w))
  obtain ⟨hR3, earCost, _, hear_nn, hwt_rot, hopt_rot, h0_eq, _, hnonpop⟩ :=
    Classical.choose_spec (heuristicAtZeroM_valid hn (heuristicOptimumPolygon_min_rot hn w))
  set R := (heuristicAtZeroM hn w_rot).ret.2.toFinset
  have hRm : R.card ≤ n := by
    calc R.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hwt_back : triangulationWeight additiveWeight w (T_rot.rotate k) =
      triangulationWeight additiveWeight w_rot T_rot :=
    Triangulation.triangulationWeight_rotate additiveWeight w k T_rot
  have hopt_back : optWeight additiveWeight w hn = optWeight additiveWeight w_rot hn := by
    obtain ⟨T_o, hT_o⟩ := exists_isOptimal additiveWeight w hn
    have h1 := (isOptimal_iff_weight_eq additiveWeight w hn T_o).mp hT_o
    have h2 := (isOptimal_iff_weight_eq additiveWeight w_rot hn (T_o.rotate (n - k % n))).mp
      (Triangulation.IsOptimal.rotate hT_o k)
    have h3 : triangulationWeight additiveWeight w_rot (T_o.rotate (n - k % n)) =
        triangulationWeight additiveWeight w T_o := by
      have h := Triangulation.triangulationWeight_rotate additiveWeight w k
        (T_o.rotate (n - k % n))
      rw [rotate_rotate_inv (by omega) T_o k] at h; exact h.symm
    linarith
  have hfull : (∀ i : Fin n, w ⟨0, by omega⟩ ≤ w i) → (heq : R.card = n) →
      ∀ i : Fin R.card, subWeight w_rot R i = w (Fin.cast heq i) := by
    intro h0min heq i
    have hv1_0 : v₁ = ⟨0, by omega⟩ := by
      have hloop : ∀ (j : ℕ) (hj : j ≤ n),
          (findMinVertLoop (by omega) w j hj ⟨0, by omega⟩).ret = ⟨0, by omega⟩ := by
        intro j hj
        induction hd : n - j generalizing j with
        | zero =>
          have hge : ¬ j < n := by omega
          unfold findMinVertLoop; simp [hge]
        | succ d ih =>
          have hlt : j < n := by omega
          unfold findMinVertLoop
          have hnot : ¬ w ⟨j, hlt⟩ < w ⟨0, by omega⟩ := not_lt.mpr (h0min _)
          simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte, TimeM.ret_bind]
          exact ih (j + 1) (by omega) (by omega)
      exact hloop 1 (by omega)
    have hk0 : k = 0 := congrArg Fin.val hv1_0
    have hRuniv : R = Finset.univ := Finset.eq_univ_of_card R (by rw [Fintype.card_fin]; exact heq)
    have hsub_eq : subEmb R i = Fin.cast heq i := by
      let f : Fin R.card ↪o Fin n := (Fin.castOrderIso heq).toOrderEmbedding
      have hrange : Set.range (subEmb R) = Set.range f := by
        ext u
        constructor
        · intro _; exact ⟨Fin.cast heq.symm u, by simp [f]⟩
        · intro _; obtain ⟨j, hj⟩ := subEmb_surj (R := R) (by rw [hRuniv]; exact Finset.mem_univ u)
          exact ⟨j, hj⟩
      exact congrArg (fun g : Fin R.card ↪o Fin n ↦ g i) (OrderEmbedding.eq_of_range_eq hrange)
    rw [subWeight_apply, hsub_eq]
    dsimp only [w_rot, Function.comp_apply]
    congr 1; ext; simp only [cwShift_val, hk0, add_zero, Fin.val_cast]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨R.card, hR3, hRm, subWeight w_rot R, earCost,
    fun i ↦ ⟨cwShift k (subEmb R i), subWeight_apply w_rot R i⟩,
    fun i ↦ by rw [h0_eq]; dsimp [w_rot]; rw [h0s]; exact hmin_all i,
    fun hnn ↦ hear_nn (fun u ↦ hnn (cwShift k u)),
    by rw [hwt_back]; exact hwt_rot,
    by rw [hopt_back]; exact hopt_rot,
    hnonpop, hfull⟩

/-- **Exactness on Triangles (`n = 3`)**: `heuristicOptimumPolygon` is optimal for `n = 3`. -/
theorem heuristicOptimumPolygon_optimal_three (w : Fin 3 → ℝ) :
    IsOptimal additiveWeight w (heuristicOptimumPolygon (by omega) w).ret := by
  rw [isOptimal_iff]
  intro T'
  have h1 : (heuristicOptimumPolygon (by omega) w).ret = Triangulation.fan 3 (by omega) := by
    ext d
    rw [Triangulation.diags_eq_empty_three, Triangulation.diags_eq_empty_three]
  have h2 : T' = Triangulation.fan 3 (by omega) := by
    ext d
    rw [Triangulation.diags_eq_empty_three, Triangulation.diags_eq_empty_three]
  rw [h1, h2]

/-- **Exactness on Quadrilaterals (`n = 4`, `main.tex:721`)**: `heuristicOptimumPolygon` ALWAYS
finds an optimal additive triangulation for every 4-gon! -/
theorem heuristicOptimumPolygon_optimal_four (w : Fin 4 → ℝ) :
    IsOptimal additiveWeight w (heuristicOptimumPolygon (by omega) w).ret := by
  rw [isOptimal_iff_weight_eq additiveWeight w (by omega)]
  obtain ⟨m, hm, hmn, w_red, earCost, _, _, _, hwt, hopt, hnp, _⟩ :=
    heuristicOptimumPolygon_decomp (by omega) w
  have hcases : m = 3 ∨ m = 4 := by omega
  rcases hcases with rfl | rfl
  · have hopt3 : optWeight additiveWeight w_red (by omega) =
        triangulationWeight additiveWeight w_red (Triangulation.fan 3 (by omega)) := by
      symm
      rw [← isOptimal_iff_weight_eq additiveWeight w_red (by omega)]
      rw [isOptimal_iff]; intro T'
      have huniq : T' = Triangulation.fan 3 (by omega) := by
        ext d
        rw [Triangulation.diags_eq_empty_three, Triangulation.diags_eq_empty_three]
      rw [huniq]
    linarith
  · -- Reduced 4-gon: non-popping at `k = 2` gives `w_red 0 + w_red 2 ≤ w_red 1 + w_red 3`.
    have hle : w_red 0 + w_red 2 ≤ w_red 1 + w_red 3 := hnp 2 le_rfl (by omega)
    have hopt4 : IsOptimal additiveWeight w_red (Triangulation.fan 4 (by omega)) := by
      rw [isOptimal_iff]; intro T'
      rcases triangulation_four_cases T' with rfl | rfl
      · exact le_rfl
      · rw [additiveWeight_fan_four, additiveWeight_fan_four_rot1]; linarith
    have hopt4_eq := (isOptimal_iff_weight_eq additiveWeight w_red (by omega) _).mp hopt4
    linarith

/-- Helper: descending list `[k - 1, ..., 0]` in `Fin n`. -/
private def descFinList {n : ℕ} : (k : ℕ) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk => ⟨k, by omega⟩ :: descFinList k (by omega)

/-- **No-Pop Characterization (`Triangulation.fan`)**: If vertex `0` is a global minimum of `w`
and `w` satisfies the non-popping inequality `w 0 + w k ≤ w (k - 1) + w (k + 1)` for all
`2 ≤ k` with `k + 1 < n`, then `heuristicOptimumPolygon` pops zero ears and returns
`Triangulation.fan n hn`. -/
theorem heuristicOptimumPolygon_eq_fan_of_nonPop {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hmin0 : ∀ i : Fin n, w ⟨0, by omega⟩ ≤ w i)
    (hnp : ∀ k : ℕ, 2 ≤ k → (hk : k + 1 < n) →
      w ⟨0, by omega⟩ + w ⟨k, by omega⟩ ≤ w ⟨k - 1, by omega⟩ + w ⟨k + 1, hk⟩) :
    (heuristicOptimumPolygon hn w).ret = Triangulation.fan n hn := by
  have hfind0 : ∀ (k : ℕ) (hk : k ≤ n),
      (findMinVertLoop (by omega) w k hk ⟨0, by omega⟩).ret = ⟨0, by omega⟩ := by
    intro k hk
    induction hd : n - k generalizing k with
    | zero =>
      have hge : ¬ k < n := by omega
      unfold findMinVertLoop; simp [hge]
    | succ d ih =>
      have hlt : k < n := by omega
      unfold findMinVertLoop
      have hnot : ¬ w ⟨k, hlt⟩ < w ⟨0, by omega⟩ := not_lt.mpr (hmin0 _)
      simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte, TimeM.ret_bind]
      exact ih (k + 1) (by omega) (by omega)
  have hv1 : (findMinVertLoop (by omega) w 1 (by omega) ⟨0, by omega⟩).ret = ⟨0, by omega⟩ :=
    hfind0 1 (by omega)
  have hshift : w ∘ cwShift (⟨0, by omega⟩ : Fin n).val = w := funext fun i ↦ by
    dsimp only [Function.comp_apply]
    congr 1; exact cwShift_zero i
  have hdesc_three : descFinList 3 hn = [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] := rfl
  have hfor_nopop : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ n),
      (stackForLoop hn w k hk (descFinList k hk) ∅).ret = (descFinList n le_rfl, ∅) := by
    intro k hk3 hk
    induction hd : n - k generalizing k with
    | zero =>
      have hkn : k = n := by omega
      subst hkn
      unfold stackForLoop; simp
    | succ d ih =>
      have hlt : k < n := by omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      unfold stackForLoop
      have hnop : ¬ w ⟨k' + 1, by omega⟩ + w ⟨k' + 3, hlt⟩ <
          w ⟨0, by omega⟩ + w ⟨k' + 2, by omega⟩ :=
        not_lt.mpr (hnp (k' + 2) (by omega) (by omega))
      simp only [hlt, ↓reduceDIte, descFinList, stackPopLoop, hnop, ↓reduceIte,
        TimeM.ret_bind, TimeM.ret_pure]
      exact ih (k' + 4) (by omega) (by omega) (by omega)
  have hfan_diags : ∀ (k : ℕ) (hk : k ≤ n) (acc : Finset (Sym2 (Fin n))), 2 ≤ k →
      (stackFanLoop hn (descFinList k hk) acc).ret =
        (Finset.univ.filter (fun u : Fin n ↦ 2 ≤ u.val ∧ u.val + 1 < k)).image
          (fun u ↦ s(⟨0, by omega⟩, u)) ∪ acc := by
    intro k hk acc hk2
    induction k generalizing acc with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          simp only [descFinList, stackFanLoop, TimeM.ret_pure]
          have hemp : Finset.univ.filter (fun u : Fin n ↦ 2 ≤ u.val ∧ u.val + 1 < 2) = ∅ := by
            ext u; simp; omega
          rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, hemp, Finset.image_empty, Finset.empty_union]
        | succ k'' =>
          cases k'' with
          | zero =>
            simp only [descFinList, stackFanLoop, TimeM.ret_bind]
            have hcond : ¬ ((1 : ℕ) ≠ 0 ∧ (0 : ℕ) ≠ 0) := by decide
            simp only [hcond, ↓reduceIte, TimeM.ret_pure]
            have hemp : Finset.univ.filter (fun u : Fin n ↦ 2 ≤ u.val ∧ u.val + 1 < 3) = ∅ := by
              ext u; simp
            rw [show (0 + 1 + 1 + 1 : ℕ) = 3 by rfl, hemp, Finset.image_empty, Finset.empty_union]
          | succ m' =>
            have hstep : (stackFanLoop hn (descFinList (m' + 4) hk) acc).ret =
                (stackFanLoop hn (descFinList (m' + 3) (by omega))
                  (insert s(⟨0, by omega⟩, ⟨m' + 2, by omega⟩) acc)).ret := by
              conv_lhs => rw [descFinList, descFinList, descFinList]; unfold stackFanLoop
              simp only [TimeM.ret_bind]
              have hcond : m' + 2 ≠ 0 ∧ m' + 1 ≠ 0 := by omega
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
              rfl
            rw [hstep, ih (by omega) (insert s(⟨0, by omega⟩, ⟨m' + 2, by omega⟩) acc) (by omega)]
            ext e
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert]
            constructor
            · rintro (⟨u, ⟨hu1, hu2⟩, rfl⟩ | rfl | ha)
              · exact Or.inl ⟨u, ⟨hu1, by omega⟩, rfl⟩
              · exact Or.inl ⟨⟨m' + 2, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
              · exact Or.inr ha
            · rintro (⟨u, ⟨hu1, hu2⟩, rfl⟩ | ha)
              · by_cases hum : u.val = m' + 2
                · right; left; congr 1; exact Fin.ext hum
                · left; exact ⟨u, ⟨hu1, by omega⟩, rfl⟩
              · exact Or.inr (Or.inr ha)
  have hdiags : (heuristicOptimumPolygon hn w).ret.diags = (Triangulation.fan n hn).diags := by
    rw [heuristicOptimumPolygon_diags_eq hn w]
    rw [hv1, hshift]
    have h0val : (⟨0, by omega⟩ : Fin n).val = 0 := rfl
    rw [h0val]
    have hid : cwShift (n := n) 0 = id := funext fun i ↦ cwShift_zero i
    rw [hid, Sym2.map_id, Finset.image_id]
    unfold heuristicAtZeroM
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    rw [← hdesc_three, hfor_nopop 3 le_rfl hn, hfan_diags n le_rfl ∅ (by omega),
      Finset.union_empty, Triangulation.diags_fan]
    congr 1
  exact Triangulation.ext hdiags

/-- Non-vacuity witness for Section 5: demonstrates `heuristicOptimumPolygon` on `![1,2,100,3,4]`,
confirming valid triangulation output, linear tick bound `≤ 15`, and ear-pop diagonal `s(1, 3)`. -/
theorem additive_heuristic_nonvacuity_witness :
    ∃ (w : Fin 5 → ℝ) (T_h : Triangulation 5),
      (∀ i, 0 < w i) ∧ Function.Injective w ∧
      T_h = (heuristicOptimumPolygon (by omega) w).ret ∧
      (heuristicOptimumPolygon (by omega) w).time ≤ 15 ∧
      s((1 : Fin 5), 3) ∈ T_h.diags := by
  let w : Fin 5 → ℝ := ![1, 2, 100, 3, 4]
  refine ⟨w, (heuristicOptimumPolygon (by omega) w).ret, ?_, ?_, rfl,
    heuristicOptimumPolygon_time_le (by omega) w, ?_⟩
  · intro i; fin_cases i <;> norm_num [w]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [w]
  · rw [heuristicOptimumPolygon_diags_eq]
    have hv1 : (findMinVertLoop (by omega) w 1 (by omega) ⟨0, by omega⟩).ret = 0 := by
      have hmin := (findMinVertLoop_spec (by omega) w 1 (by omega) ⟨0, by omega⟩
        (fun i hi ↦ by have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this])).1 0
      generalize (findMinVertLoop (by omega) w 1 (by omega) ⟨0, by omega⟩).ret = v at hmin ⊢
      fin_cases v
      · rfl
      all_goals norm_num [w] at hmin
    rw [hv1]
    have hshift : w ∘ cwShift (0 : Fin 5).val = w := funext fun i ↦ by
      change w (cwShift 0 i) = w i; rw [cwShift_zero]
    rw [hshift]
    have h13 : s((1 : Fin 5), 3) ∈ (heuristicAtZeroM (by omega) w).ret.1 := by
      unfold heuristicAtZeroM
      have hcond1 : w 1 + w 3 < w 0 + w 2 := by norm_num [w]
      have hcond2 : ¬ (w 1 + w 4 < w 0 + w 3) := by norm_num [w]
      have hstep3 : (stackForLoop (by omega) w 3 (by omega)
          [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ∅).ret =
          (stackForLoop (by omega) w 4 (by omega) [3, 1, 0] {s(1, 3)}).ret := by
        conv_lhs => unfold stackForLoop
        simp [stackPopLoop, hcond1]
      have hstep4 : (stackForLoop (by omega) w 4 (by omega) [3, 1, 0] {s(1, 3)}).ret =
          (stackForLoop (by omega) w 5 (by omega) [4, 3, 1, 0] {s(1, 3)}).ret := by
        conv_lhs => unfold stackForLoop
        simp [stackPopLoop, hcond2]
      have hstep5 : (stackForLoop (by omega) w 5 (by omega) [4, 3, 1, 0] {s(1, 3)}).ret =
          ([4, 3, 1, 0], {s(1, 3)}) := by
        conv_lhs => unfold stackForLoop
        simp
      simp only [TimeM.ret_bind, TimeM.ret_pure, hstep3, hstep4, hstep5, stackFanLoop]
      simp
    refine Finset.mem_image.mpr ⟨s(1, 3), h13, ?_⟩
    rw [Sym2.map_mk]; rfl

end Papers.arxiv_2104_01777
