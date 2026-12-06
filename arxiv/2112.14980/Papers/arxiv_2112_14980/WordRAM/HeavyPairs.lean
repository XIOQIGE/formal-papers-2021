module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.FlatRuns

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize

/-!
# Zero-Waste Heavy-Flat Pair Streaming (`genHeavyPairsProg`)

This module provides the fixed-step batch pair generator streaming pairs `(ord[i], ord[j])`
where `j ∈ [flatEnd i, gEnd i)` is a heavy-flat representative, advancing directly via the
precomputed `nextHeavy` jump table in `O(n + cap)` Word-RAM operations (`main.tex:294–296`).

## Main definitions

* `heavyPairsFromRow`, `allHeavyPairsFrom`: pure specification lists of heavy-flat pairs.
* `GenHeavyPairsArgs`, `GenHeavyPairsValid`, `genHeavyPairsProg`: certified `(n + cap)`-step
  streaming pair generator emitting up to `cap` pairs into `(qU, qW)`.

## Main results

* `allHeavyPairsFrom_zero`, `allHeavyPairsFrom_step_cons`, `allHeavyPairsFrom_step_row`
* `genHeavyPairsProg_spec`, `genHeavyPairsProg_realizesBounded`
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Pure Heavy-Flat Pair Lists -/

/-- Pure list of heavy-flat pairs in row `i` starting at `j` up to `gEnd i`. -/
@[expose] def heavyPairsFromRow (ord isRep gEnd : ℕ → ℕ) (i j : ℕ) : List (ℕ × ℕ) :=
  (((List.range (gEnd i - j)).map (fun t ↦ j + t)).filter (fun u ↦ decide (isRep u = 1))).map
    (fun u ↦ (ord i, ord u))

theorem heavyPairsFromRow_eq_map (ord isRep gEnd : ℕ → ℕ) (i j : ℕ) :
    heavyPairsFromRow ord isRep gEnd i j =
      (((List.range (gEnd i - j)).map (fun t ↦ j + t)).filter
        (fun u ↦ decide (isRep u = 1))).map (fun u ↦ (ord i, ord u)) := rfl

/-- Pure list of all remaining heavy-flat pairs across rows `i..n-1` starting at `(i, j)`. -/
@[expose] def allHeavyPairsFrom (ord flatEnd gEnd isRep : ℕ → ℕ) (n i j : ℕ) : List (ℕ × ℕ) :=
  if i < n then
    heavyPairsFromRow ord isRep gEnd i j ++
      (List.range (n - (i + 1))).flatMap (fun d ↦
        heavyPairsFromRow ord isRep gEnd (i + 1 + d) (flatEnd (i + 1 + d)))
  else []

theorem allHeavyPairsFrom_eq_ite (ord flatEnd gEnd isRep : ℕ → ℕ) (n i j : ℕ) :
    allHeavyPairsFrom ord flatEnd gEnd isRep n i j =
      if i < n then
        heavyPairsFromRow ord isRep gEnd i j ++
          (List.range (n - (i + 1))).flatMap (fun d ↦
            heavyPairsFromRow ord isRep gEnd (i + 1 + d) (flatEnd (i + 1 + d)))
      else [] := rfl

theorem allHeavyPairsFrom_eq_nil_of_ge {ord flatEnd gEnd isRep : ℕ → ℕ} {n i j : ℕ}
    (hi : n ≤ i) : allHeavyPairsFrom ord flatEnd gEnd isRep n i j = [] := by
  simp [allHeavyPairsFrom, show ¬ i < n by omega]

theorem heavyPairsFromRow_eq_nil {ord isRep gEnd : ℕ → ℕ} {i j : ℕ} (hj : gEnd i ≤ j) :
    heavyPairsFromRow ord isRep gEnd i j = [] := by
  simp [heavyPairsFromRow, Nat.sub_eq_zero_of_le hj]

theorem heavyPairsFromRow_skip {ord isRep gEnd : ℕ → ℕ} {i j j' : ℕ}
    (hle : j ≤ j') (hskip : ∀ u, j ≤ u → u < j' → isRep u ≠ 1) :
    heavyPairsFromRow ord isRep gEnd i j = heavyPairsFromRow ord isRep gEnd i j' := by
  unfold heavyPairsFromRow
  congr 1
  by_cases hge : gEnd i ≤ j'
  · rw [Nat.sub_eq_zero_of_le hge, List.range_zero, List.map_nil, List.filter_nil]
    rw [List.filter_eq_nil_iff]
    intro u hu
    rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    simp [hskip (j + t) (by omega) (by omega)]
  · have hsub : gEnd i - j = (j' - j) + (gEnd i - j') := by omega
    rw [hsub, List.range_add, List.map_append, List.filter_append]
    have hpref : (((List.range (j' - j)).map (fun t ↦ j + t)).filter
        (fun u ↦ decide (isRep u = 1))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
      rw [List.mem_range] at ht
      simp [hskip (j + t) (by omega) (by omega)]
    rw [hpref, List.nil_append]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro t _; simp only [Function.comp_def]; omega

theorem heavyPairsFromRow_step_cons {ord isRep gEnd : ℕ → ℕ} {n i j : ℕ}
    (hj : j < gEnd i) (hge_n : gEnd i ≤ n) (hrep : isRep j = 1) :
    heavyPairsFromRow ord isRep gEnd i j =
      (ord i, ord j) ::
        heavyPairsFromRow ord isRep gEnd i (nextHeavyFn isRep n (n - (j + 1)) (j + 1)) := by
  have h1 : heavyPairsFromRow ord isRep gEnd i j =
      (ord i, ord j) :: heavyPairsFromRow ord isRep gEnd i (j + 1) := by
    unfold heavyPairsFromRow
    rw [show gEnd i - j = (gEnd i - (j + 1)) + 1 by omega,
      List.range_succ_eq_map, List.map_cons, List.filter_cons]
    simp only [Nat.add_zero, hrep, decide_true, ↓reduceIte, List.map_cons, List.map_map]
    congr 2
    congr 1
    apply List.map_congr_left
    intro t _; simp only [Function.comp_def]; omega
  rw [h1]
  have hsp := nextHeavyFn_spec isRep n (n - (j + 1)) (j + 1) (by omega) le_rfl
  rw [heavyPairsFromRow_skip hsp.1 hsp.2.2.2]

theorem allHeavyPairsFrom_step_cons {ord flatEnd gEnd isRep : ℕ → ℕ} {n i j : ℕ}
    (hi : i < n) (hj : j < gEnd i) (hge_n : gEnd i ≤ n) (hrep : isRep j = 1) :
    allHeavyPairsFrom ord flatEnd gEnd isRep n i j =
      (ord i, ord j) ::
        allHeavyPairsFrom ord flatEnd gEnd isRep n i
          (nextHeavyFn isRep n (n - (j + 1)) (j + 1)) := by
  simp only [allHeavyPairsFrom, hi, ↓reduceIte,
    heavyPairsFromRow_step_cons hj hge_n hrep, List.cons_append]

theorem allHeavyPairsFrom_step_row {ord flatEnd gEnd isRep : ℕ → ℕ} {n i j : ℕ}
    (hi : i < n) (hj : gEnd i ≤ j)
    (hfe : i + 1 < n → flatEnd (i + 1) ≤ n) :
    allHeavyPairsFrom ord flatEnd gEnd isRep n i j =
      allHeavyPairsFrom ord flatEnd gEnd isRep n (i + 1)
        (if i + 1 < n then nextHeavyFn isRep n (n - flatEnd (i + 1)) (flatEnd (i + 1)) else n) := by
  simp only [allHeavyPairsFrom, hi, ↓reduceIte, heavyPairsFromRow_eq_nil hj, List.nil_append]
  by_cases hi1 : i + 1 < n
  · simp only [hi1, ↓reduceIte]
    have hsp := nextHeavyFn_spec isRep n (n - flatEnd (i + 1)) (flatEnd (i + 1)) (hfe hi1) le_rfl
    rw [show n - (i + 1) = (n - (i + 2)) + 1 by omega,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_zero,
      heavyPairsFromRow_skip hsp.1 hsp.2.2.2]
    congr 1
    apply List.flatMap_congr
    intro d _
    change heavyPairsFromRow ord isRep gEnd (i + 1 + (d + 1)) (flatEnd (i + 1 + (d + 1))) = _
    rw [show i + 1 + (d + 1) = i + 1 + 1 + d by omega]
  · simp only [hi1, ↓reduceIte, show n - (i + 1) = 0 by omega, List.range_zero, List.flatMap_nil]

theorem allHeavyPairsFrom_zero {ord flatEnd gEnd isRep : ℕ → ℕ} {n : ℕ}
    (hfe : 0 < n → flatEnd 0 ≤ n) :
    allHeavyPairsFrom ord flatEnd gEnd isRep n 0
        (if 0 < n then nextHeavyFn isRep n (n - flatEnd 0) (flatEnd 0) else n) =
      (List.range n).flatMap (fun i ↦ heavyPairsFromRow ord isRep gEnd i (flatEnd i)) := by
  by_cases hn : 0 < n
  · simp only [allHeavyPairsFrom, hn, ↓reduceIte]
    have hsp := nextHeavyFn_spec isRep n (n - flatEnd 0) (flatEnd 0) (hfe hn) le_rfl
    rw [← heavyPairsFromRow_skip hsp.1 hsp.2.2.2,
      show n = (n - 1) + 1 by omega, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro d _
    simp only [Nat.zero_add]
    rw [show 1 + d = d + 1 by omega]
  · simp [allHeavyPairsFrom, show n = 0 by omega]

/-! ### Zero-Waste Heavy-Flat Pair Generator (`genHeavyPairsProg`) -/

/-- Arguments for `genHeavyPairsProg`. -/
structure GenHeavyPairsArgs where
  /-- Sorted point-index array base address. -/ ord : ℕ
  /-- `k`-flat run-end array base address. -/ flatEnd : ℕ
  /-- `(k + 1)`-flat group-end array base address. -/ gEnd : ℕ
  /-- Next-heavy representative index table base address. -/ nextHeavy : ℕ
  /-- Output buffer for anchor point indices `u`. -/ qU : ℕ
  /-- Output buffer for heavy-representative indices `w`. -/ qW : ℕ
  /-- Number of points `n`. -/ n : ℕ
  /-- Batch capacity `cap`. -/ cap : ℕ
  /-- Current outer cursor `idxI ≤ n`. -/ idxI : ℕ
  /-- Current inner cursor `idxJ ≤ n`. -/ idxJ : ℕ

/-- Word-encoding equivalence for `GenHeavyPairsArgs`. -/
@[expose] def GenHeavyPairsArgs.equiv :
    GenHeavyPairsArgs ≃ ((((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a :=
    (((((((((a.ord, a.flatEnd), a.gEnd), a.nextHeavy), a.qU), a.qW), a.n), a.cap), a.idxI), a.idxJ)
  invFun := fun (((((((((o, f), g), nh), u), w), n), c), i), j) ↦ ⟨o, f, g, nh, u, w, n, c, i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding GenHeavyPairsArgs := .ofEquiv GenHeavyPairsArgs.equiv

private def genHeavyPairStep (env : GenHeavyPairsArgs × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let _ ← Memory.read 0
  let i := env.2.1
  let j := env.2.2.1
  let q := env.2.2.2
  if i < env.1.n then
    if q < env.1.cap then
      let ge ← Memory.read (env.1.gEnd + i)
      if j < ge then
        let u ← Memory.read (env.1.ord + i)
        let wH ← Memory.read (env.1.ord + j)
        Memory.write (env.1.qU + q) u
        Memory.write (env.1.qW + q) wH
        let jNext ← Memory.read (env.1.nextHeavy + (j + 1))
        pure (i, (jNext, q + 1))
      else if i + 1 < env.1.n then
        let fe ← Memory.read (env.1.flatEnd + (i + 1))
        let jNext ← Memory.read (env.1.nextHeavy + fe)
        pure (i + 1, (jNext, q))
      else
        pure (env.1.n, (env.1.n, q))
    else
      pure (i, (j, q))
  else
    pure (i, (j, q))

/-- Emit up to `args.cap` heavy-flat pairs `(ord[i], ord[j])` starting at cursor
`(args.idxI, args.idxJ)` in `O(n + cap)` operations, returning `(nextI, (nextJ, q))`. -/
def genHeavyPairsProg (args : GenHeavyPairsArgs) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  iterate genHeavyPairStep args (args.n + args.cap) (args.idxI, (args.idxJ, 0))

/-- Entry preconditions for `genHeavyPairsProg`. -/
@[expose] def GenHeavyPairsValid (args : GenHeavyPairsArgs) (isRep : ℕ → ℕ) (s : Memory.State) :
    Prop :=
  0 < s.frontier ∧
  args.idxI ≤ args.n ∧
  args.idxJ ≤ args.n ∧
  (args.idxJ < args.n → isRep args.idxJ = 1) ∧
  args.ord + args.n ≤ s.frontier ∧
  args.flatEnd + args.n ≤ s.frontier ∧
  args.gEnd + args.n ≤ s.frontier ∧
  args.nextHeavy + (args.n + 1) ≤ s.frontier ∧
  args.qU + args.cap ≤ s.frontier ∧
  args.qW + args.cap ≤ s.frontier ∧
  (args.ord + args.n ≤ args.qU ∨ args.qU + args.cap ≤ args.ord) ∧
  (args.ord + args.n ≤ args.qW ∨ args.qW + args.cap ≤ args.ord) ∧
  (args.flatEnd + args.n ≤ args.qU ∨ args.qU + args.cap ≤ args.flatEnd) ∧
  (args.flatEnd + args.n ≤ args.qW ∨ args.qW + args.cap ≤ args.flatEnd) ∧
  (args.gEnd + args.n ≤ args.qU ∨ args.qU + args.cap ≤ args.gEnd) ∧
  (args.gEnd + args.n ≤ args.qW ∨ args.qW + args.cap ≤ args.gEnd) ∧
  (args.nextHeavy + (args.n + 1) ≤ args.qU ∨ args.qU + args.cap ≤ args.nextHeavy) ∧
  (args.nextHeavy + (args.n + 1) ≤ args.qW ∨ args.qW + args.cap ≤ args.nextHeavy) ∧
  (args.qU + args.cap ≤ args.qW ∨ args.qW + args.cap ≤ args.qU) ∧
  (∀ i < args.n, s.mem (args.flatEnd + i) ≤ args.n ∧ s.mem (args.gEnd + i) ≤ args.n) ∧
  (∀ t ≤ args.n, s.mem (args.nextHeavy + t) = nextHeavyFn isRep args.n (args.n - t) t)

theorem genHeavyPairsProg_spec {w : ℕ} (args : GenHeavyPairsArgs) {isRep : ℕ → ℕ}
    {s : Memory.State} (hv : GenHeavyPairsValid args isRep s) (hwf : Memory.WellFormed w s) :
    let ordFn : ℕ → ℕ := fun i ↦ s.mem (args.ord + i)
    let feFn : ℕ → ℕ := fun i ↦ s.mem (args.flatEnd + i)
    let geFn : ℕ → ℕ := fun i ↦ s.mem (args.gEnd + i)
    let res := (Memory.spec 0).clientResult s (genHeavyPairsProg args)
    let s' := (Memory.spec 0).clientState s (genHeavyPairsProg args)
    let emitted :=
      List.ofFn (fun t : Fin res.2.2 ↦ (s'.mem (args.qU + t.1), s'.mem (args.qW + t.1)))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (genHeavyPairsProg args)) ∧
    ModifiesTwoRanges args.qU args.cap args.qW args.cap s s' ∧
    res.1 ≤ args.n ∧
    res.2.1 ≤ args.n ∧
    (res.2.1 < args.n → isRep res.2.1 = 1) ∧
    res.2.2 ≤ args.cap ∧
    (res.1 = args.n ∨ res.2.2 = args.cap) ∧
    allHeavyPairsFrom ordFn feFn geFn isRep args.n args.idxI args.idxJ =
      emitted ++ allHeavyPairsFrom ordFn feFn geFn isRep args.n res.1 res.2.1 ∧
    memoryCost (genHeavyPairsProg args) s ≤ 7 * (args.n + args.cap) := by
  intro ordFn feFn geFn
  obtain ⟨hfr0, hi0, hj0, hrep0, hord_fr, hfe_fr, hge_fr, hnh_fr, hqu_fr, hqw_fr,
    hou, how, hfu, hfw, hgu, hgw, hnhu, hnhw, huw, hfg_b, hnh_v⟩ := hv
  have hloop : ∀ k i j q t,
      i ≤ args.n → j ≤ args.n → (j < args.n → isRep j = 1) → q ≤ args.cap →
      ModifiesTwoRanges args.qU args.cap args.qW args.cap s t →
      let res := (Memory.spec 0).clientResult t (iterate genHeavyPairStep args k (i, (j, q)))
      let t' := (Memory.spec 0).clientState t (iterate genHeavyPairStep args k (i, (j, q)))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate genHeavyPairStep args k (i, (j, q)))) ∧
      ModifiesTwoRanges args.qU args.cap args.qW args.cap s t' ∧
      res.1 ≤ args.n ∧
      res.2.1 ≤ args.n ∧
      (res.2.1 < args.n → isRep res.2.1 = 1) ∧
      q ≤ res.2.2 ∧
      res.2.2 ≤ args.cap ∧
      (∀ u < q, t'.mem (args.qU + u) = t.mem (args.qU + u) ∧
        t'.mem (args.qW + u) = t.mem (args.qW + u)) ∧
      (res.1 = args.n ∨ res.2.2 = args.cap ∨ res.1 + res.2.2 = i + q + k) ∧
      allHeavyPairsFrom ordFn feFn geFn isRep args.n i j =
        (List.ofFn (fun u : Fin (res.2.2 - q) ↦
          (t'.mem (args.qU + (q + u.1)), t'.mem (args.qW + (q + u.1))))) ++
          allHeavyPairsFrom ordFn feFn geFn isRep args.n res.1 res.2.1 ∧
      memoryCost (iterate genHeavyPairStep args k (i, (j, q))) t ≤ 7 * k := by
    intro k; induction k with
    | zero =>
      intro i j q t hi hj hrep hq hm
      exact ⟨validHistory_pure w t _, hm, hi, hj, hrep, le_rfl, hq,
        fun _ _ ↦ ⟨rfl, rfl⟩,
        Or.inr (Or.inr (by simp [iterate, StateTransitionSpec.clientResult_pure])),
        by simp [iterate, StateTransitionSpec.clientResult_pure], by simp [iterate]⟩
    | succ k ih =>
      intro i j q t hi hj hrep hq hm
      have ht_ord : ∀ x < args.n, t.mem (args.ord + x) = ordFn x := fun x hx ↦
        hm.2 _ (by rcases hou with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          (by rcases how with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      have ht_fe : ∀ x < args.n, t.mem (args.flatEnd + x) = feFn x := fun x hx ↦
        hm.2 _ (by rcases hfu with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          (by rcases hfw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      have ht_ge : ∀ x < args.n, t.mem (args.gEnd + x) = geFn x := fun x hx ↦
        hm.2 _ (by rcases hgu with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          (by rcases hgw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      have ht_nh : ∀ x ≤ args.n, t.mem (args.nextHeavy + x) =
          nextHeavyFn isRep args.n (args.n - x) x := fun x hx ↦ by
        rw [hm.2 _ (by
            rcases hnhu with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          (by rcases hnhw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        exact hnh_v x hx
      by_cases hi_lt : i < args.n
      · by_cases hq_lt : q < args.cap
        · have hge_le : geFn i ≤ args.n := (hfg_b i hi_lt).2
          by_cases hj_lt : j < geFn i
          · have hjn : j < args.n := by omega
            let jN := nextHeavyFn isRep args.n (args.n - (j + 1)) (j + 1)
            have hsp_jN :=
              nextHeavyFn_spec isRep args.n (args.n - (j + 1)) (j + 1) (by omega) le_rfl
            let t₁ : Memory.State :=
              ⟨Function.update (Function.update t.mem (args.qU + q) (ordFn i))
                (args.qW + q) (ordFn j), t.frontier⟩
            have hv1 : (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t (genHeavyPairStep (args, (i, (j, q))))) := by
              unfold genHeavyPairStep; dsimp only
              refine validHistory_read_bind (by rw [hm.1]; exact hfr0) ?_
              simp only [hi_lt, hq_lt, ↓reduceIte]
              refine validHistory_read_bind (by rw [hm.1]; omega) ?_
              rw [ht_ge i hi_lt]; simp only [hj_lt, ↓reduceIte]
              refine validHistory_read_bind (by rw [hm.1]; omega) ?_
              rw [ht_ord i hi_lt]
              refine validHistory_read_bind (by rw [hm.1]; omega) ?_
              rw [ht_ord j hjn]
              refine validHistory_write_bind (by rw [hm.1]; omega) (hwf.2 _) ?_
              refine validHistory_write_bind (by dsimp only; rw [hm.1]; omega) (hwf.2 _) ?_
              exact validHistory_read_bind (by dsimp only; rw [hm.1]; omega)
                (validHistory_pure w _ _)
            have hst1 : (Memory.spec 0).clientState t
                (genHeavyPairStep (args, (i, (j, q)))) = t₁ := by
              unfold genHeavyPairStep; dsimp only
              rw [clientState_bind_read]
              simp only [hi_lt, hq_lt, ↓reduceIte]
              rw [clientState_bind_read, ht_ge i hi_lt]
              simp only [hj_lt, ↓reduceIte]
              rw [clientState_bind_read, ht_ord i hi_lt, clientState_bind_read, ht_ord j hjn,
                clientState_bind_write, clientState_bind_write, clientState_bind_read,
                StateTransitionSpec.clientState_pure]
            have hres1 : (Memory.spec 0).clientResult t
                (genHeavyPairStep (args, (i, (j, q)))) = (i, (jN, q + 1)) := by
              unfold genHeavyPairStep; dsimp only
              rw [clientResult_bind_read]
              simp only [hi_lt, hq_lt, ↓reduceIte]
              rw [clientResult_bind_read, ht_ge i hi_lt]
              simp only [hj_lt, ↓reduceIte]
              rw [clientResult_bind_read, ht_ord i hi_lt, clientResult_bind_read, ht_ord j hjn,
                clientResult_bind_write, clientResult_bind_write, clientResult_bind_read,
                StateTransitionSpec.clientResult_pure]
              have ht1_nh : t₁.mem (args.nextHeavy + (j + 1)) = jN := by
                have h1 : args.nextHeavy + (j + 1) ≠ args.qW + q := by
                  rcases hnhw with h | h <;> omega
                have h2 : args.nextHeavy + (j + 1) ≠ args.qU + q := by
                  rcases hnhu with h | h <;> omega
                dsimp only [t₁]
                rw [Function.update_of_ne h1, Function.update_of_ne h2]
                exact ht_nh (j + 1) (by omega)
              dsimp only [t₁] at ht1_nh ⊢
              rw [ht1_nh]
            have hc1 : memoryCost (genHeavyPairStep (args, (i, (j, q)))) t = 7 := by
              unfold genHeavyPairStep; dsimp only
              rw [memoryCost_bind', memoryCost_read, clientState_read]
              simp only [hi_lt, hq_lt, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                ht_ge i hi_lt]
              simp only [hj_lt, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                memoryCost_bind', memoryCost_write, clientState_write,
                memoryCost_bind', memoryCost_write, clientState_write,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                memoryCost_pure]
            have hm1 : ModifiesTwoRanges args.qU args.cap args.qW args.cap s t₁ :=
              hm.trans ((ModifiesRange.write (by omega) (by omega)).toTwoLeft.trans
                (ModifiesRange.write (by omega) (by omega)).toTwoRight)
            obtain ⟨hv2, hm2, hr1, hr2, hr2_rep, hq_le, hq_cap, hpres, hdone_or, hpairs, hc2⟩ :=
              ih i jN (q + 1) t₁ hi hsp_jN.2.1 hsp_jN.2.2.1 (by omega) hm1
            refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
                rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
              by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
              by rw [clientResult_iterate_succ, hres1, hst1]; exact hr1,
              by rw [clientResult_iterate_succ, hres1, hst1]; exact hr2,
              by rw [clientResult_iterate_succ, hres1, hst1]; exact hr2_rep,
              by rw [clientResult_iterate_succ, hres1, hst1]; omega,
              by rw [clientResult_iterate_succ, hres1, hst1]; exact hq_cap, ?_, ?_, ?_, ?_⟩
            · intro u hu
              rw [clientState_iterate_succ, hres1, hst1]
              have hpu := hpres u (by omega)
              have hne_uw : args.qU + u ≠ args.qW + q := by rcases huw with h | h <;> omega
              have hne_wu : args.qW + u ≠ args.qU + q := by rcases huw with h | h <;> omega
              rw [hpu.1, hpu.2]
              exact ⟨by
                  dsimp only [t₁]
                  rw [Function.update_of_ne hne_uw,
                    Function.update_of_ne (by omega : args.qU + u ≠ args.qU + q)],
                by
                  dsimp only [t₁]
                  rw [Function.update_of_ne (by omega : args.qW + u ≠ args.qW + q),
                    Function.update_of_ne hne_wu]⟩
            · rw [clientResult_iterate_succ, hres1, hst1]
              rcases hdone_or with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by omega))
            · rw [clientResult_iterate_succ, clientState_iterate_succ, hres1, hst1]
              rw [allHeavyPairsFrom_step_cons hi_lt hj_lt hge_le (hrep hjn), hpairs]
              set res2 := (Memory.spec 0).clientResult t₁
                (iterate genHeavyPairStep args k (i, (jN, q + 1)))
              set t2 := (Memory.spec 0).clientState t₁
                (iterate genHeavyPairStep args k (i, (jN, q + 1)))
              have hhead : (t2.mem (args.qU + q), t2.mem (args.qW + q)) = (ordFn i, ordFn j) := by
                have hq_pres := hpres q (by omega)
                have hne_uw : args.qU + q ≠ args.qW + q := by rcases huw with h | h <;> omega
                rw [hq_pres.1, hq_pres.2]
                dsimp only [t₁]
                rw [Function.update_of_ne hne_uw, Function.update_self, Function.update_self]
              rw [← List.cons_append]
              congr 1
              apply List.ext_getElem (by simp; omega)
              intro u hu1 _
              cases u with
              | zero => simp [hhead]
              | succ u =>
                simp only [List.getElem_cons_succ, List.getElem_ofFn]
                have harg : q + (u + 1) = q + 1 + u := by omega
                rw [harg]
            · rw [show iterate genHeavyPairStep args (k + 1) (i, (j, q)) =
                  (genHeavyPairStep (args, (i, (j, q)))).bind (iterate genHeavyPairStep args k)
                  from rfl,
                memoryCost_bind, hres1, hst1]
              omega
          · let jN := if i + 1 < args.n then
              nextHeavyFn isRep args.n (args.n - feFn (i + 1)) (feFn (i + 1)) else args.n
            have hjN_le : jN ≤ args.n := by
              dsimp only [jN]; split_ifs with hi1
              · exact (nextHeavyFn_spec isRep args.n _ _ (hfg_b (i + 1) hi1).1 le_rfl).2.1
              · exact le_rfl
            have hjN_rep : jN < args.n → isRep jN = 1 := by
              dsimp only [jN]; split_ifs with hi1
              · exact (nextHeavyFn_spec isRep args.n _ _ (hfg_b (i + 1) hi1).1 le_rfl).2.2.1
              · intro h; omega
            have hv1 : (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t (genHeavyPairStep (args, (i, (j, q))))) := by
              unfold genHeavyPairStep; dsimp only
              refine validHistory_read_bind (by rw [hm.1]; exact hfr0) ?_
              simp only [hi_lt, hq_lt, ↓reduceIte]
              refine validHistory_read_bind (by rw [hm.1]; omega) ?_
              rw [ht_ge i hi_lt]; simp only [hj_lt, ↓reduceIte]
              split_ifs with hi1
              · refine validHistory_read_bind (by rw [hm.1]; omega) ?_
                rw [ht_fe (i + 1) hi1]
                have hfe1 := (hfg_b (i + 1) hi1).1
                dsimp only [feFn] at hfe1 ⊢
                exact validHistory_read_bind (by rw [hm.1]; omega) (validHistory_pure w _ _)
              · exact validHistory_pure w _ _
            have hst1 : (Memory.spec 0).clientState t
                (genHeavyPairStep (args, (i, (j, q)))) = t := by
              unfold genHeavyPairStep; dsimp only
              rw [clientState_bind_read]
              simp only [hi_lt, hq_lt, ↓reduceIte]
              rw [clientState_bind_read, ht_ge i hi_lt]
              simp only [hj_lt, ↓reduceIte]
              split_ifs
              · rw [clientState_bind_read, clientState_bind_read,
                  StateTransitionSpec.clientState_pure]
              · rfl
            have hres1 : (Memory.spec 0).clientResult t
                (genHeavyPairStep (args, (i, (j, q)))) = (i + 1, (jN, q)) := by
              unfold genHeavyPairStep; dsimp only
              rw [clientResult_bind_read]
              simp only [hi_lt, hq_lt, ↓reduceIte]
              rw [clientResult_bind_read, ht_ge i hi_lt]
              simp only [hj_lt, ↓reduceIte]
              by_cases hi1 : i + 1 < args.n
              · simp only [hi1, ↓reduceIte]
                rw [clientResult_bind_read, ht_fe (i + 1) hi1, clientResult_bind_read,
                  ht_nh (feFn (i + 1)) (hfg_b (i + 1) hi1).1,
                  StateTransitionSpec.clientResult_pure]
                simp [jN, hi1]
              · simp only [hi1, ↓reduceIte, StateTransitionSpec.clientResult_pure]
                have heq : i + 1 = args.n := by omega
                simp [jN, heq]
            have hc1 : memoryCost (genHeavyPairStep (args, (i, (j, q)))) t ≤ 4 := by
              unfold genHeavyPairStep; dsimp only
              rw [memoryCost_bind', memoryCost_read, clientState_read]
              simp only [hi_lt, hq_lt, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                ht_ge i hi_lt]
              simp only [hj_lt, ↓reduceIte]
              split_ifs
              · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                  memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                  memoryCost_pure]
              · rw [memoryCost_pure]; omega
            obtain ⟨hv2, hm2, hr1, hr2, hr2_rep, hq_le, hq_cap, hpres, hdone_or, hpairs, hc2⟩ :=
              ih (i + 1) jN q t (by omega) hjN_le hjN_rep hq hm
            refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
                rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
              by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
              by rw [clientResult_iterate_succ, hres1, hst1]; exact hr1,
              by rw [clientResult_iterate_succ, hres1, hst1]; exact hr2,
              by rw [clientResult_iterate_succ, hres1, hst1]; exact hr2_rep,
              by rw [clientResult_iterate_succ, hres1, hst1]; exact hq_le,
              by rw [clientResult_iterate_succ, hres1, hst1]; exact hq_cap,
              by intro u hu; rw [clientState_iterate_succ, hres1, hst1]; exact hpres u hu,
              ?_, ?_, ?_⟩
            · rw [clientResult_iterate_succ, hres1, hst1]
              rcases hdone_or with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by omega))
            · rw [clientResult_iterate_succ, clientState_iterate_succ, hres1, hst1]
              rw [allHeavyPairsFrom_step_row hi_lt (not_lt.mp hj_lt)
                (fun hi1 ↦ (hfg_b (i + 1) hi1).1)]
              exact hpairs
            · rw [show iterate genHeavyPairStep args (k + 1) (i, (j, q)) =
                  (genHeavyPairStep (args, (i, (j, q)))).bind (iterate genHeavyPairStep args k)
                  from rfl,
                memoryCost_bind, hres1, hst1]
              omega
        · have hv1 : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (genHeavyPairStep (args, (i, (j, q))))) := by
            unfold genHeavyPairStep; dsimp only
            refine validHistory_read_bind (by rw [hm.1]; exact hfr0) ?_
            simp only [hi_lt, hq_lt, ↓reduceIte]; exact validHistory_pure w _ _
          have hst1 : (Memory.spec 0).clientState t
              (genHeavyPairStep (args, (i, (j, q)))) = t := by
            unfold genHeavyPairStep; dsimp only
            rw [clientState_bind_read]
            simp only [hi_lt, hq_lt, ↓reduceIte]; rfl
          have hres1 : (Memory.spec 0).clientResult t
              (genHeavyPairStep (args, (i, (j, q)))) = (i, (j, q)) := by
            unfold genHeavyPairStep; dsimp only
            rw [clientResult_bind_read]
            simp only [hi_lt, hq_lt, ↓reduceIte]; rfl
          have hc1 : memoryCost (genHeavyPairStep (args, (i, (j, q)))) t = 1 := by
            unfold genHeavyPairStep; dsimp only
            rw [memoryCost_bind', memoryCost_read, clientState_read]
            simp only [hi_lt, hq_lt, ↓reduceIte, memoryCost_pure]
          obtain ⟨hv2, hm2, hr1, hr2, hr2_rep, hq_le, hq_cap, hpres, _, hpairs, hc2⟩ :=
            ih i j q t hi hj hrep hq hm
          refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
              rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
            by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
            by rw [clientResult_iterate_succ, hres1, hst1]; exact hr1,
            by rw [clientResult_iterate_succ, hres1, hst1]; exact hr2,
            by rw [clientResult_iterate_succ, hres1, hst1]; exact hr2_rep,
            by rw [clientResult_iterate_succ, hres1, hst1]; exact hq_le,
            by rw [clientResult_iterate_succ, hres1, hst1]; exact hq_cap,
            by intro u hu; rw [clientState_iterate_succ, hres1, hst1]; exact hpres u hu,
            Or.inr (Or.inl (by rw [clientResult_iterate_succ, hres1, hst1]; omega)),
            by rw [clientResult_iterate_succ, clientState_iterate_succ, hres1, hst1]; exact hpairs,
            ?_⟩
          rw [show iterate genHeavyPairStep args (k + 1) (i, (j, q)) =
              (genHeavyPairStep (args, (i, (j,
                q)))).bind (iterate genHeavyPairStep args k) from rfl,
            memoryCost_bind, hres1, hst1]
          omega
      · have hv1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (genHeavyPairStep (args, (i, (j, q))))) := by
          unfold genHeavyPairStep; dsimp only
          refine validHistory_read_bind (by rw [hm.1]; exact hfr0) ?_
          simp only [hi_lt, ↓reduceIte]; exact validHistory_pure w _ _
        have hst1 : (Memory.spec 0).clientState t
            (genHeavyPairStep (args, (i, (j, q)))) = t := by
          unfold genHeavyPairStep; dsimp only
          rw [clientState_bind_read]
          simp only [hi_lt, ↓reduceIte]; rfl
        have hres1 : (Memory.spec 0).clientResult t
            (genHeavyPairStep (args, (i, (j, q)))) = (i, (j, q)) := by
          unfold genHeavyPairStep; dsimp only
          rw [clientResult_bind_read]
          simp only [hi_lt, ↓reduceIte]; rfl
        have hc1 : memoryCost (genHeavyPairStep (args, (i, (j, q)))) t = 1 := by
          unfold genHeavyPairStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientState_read]
          simp only [hi_lt, ↓reduceIte, memoryCost_pure]
        obtain ⟨hv2, hm2, hr1, hr2, hr2_rep, hq_le, hq_cap, hpres, hdone_or, hpairs, hc2⟩ :=
          ih i j q t hi hj hrep hq hm
        refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
            rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
          by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
          by rw [clientResult_iterate_succ, hres1, hst1]; exact hr1,
          by rw [clientResult_iterate_succ, hres1, hst1]; exact hr2,
          by rw [clientResult_iterate_succ, hres1, hst1]; exact hr2_rep,
          by rw [clientResult_iterate_succ, hres1, hst1]; exact hq_le,
          by rw [clientResult_iterate_succ, hres1, hst1]; exact hq_cap,
          by intro u hu; rw [clientState_iterate_succ, hres1, hst1]; exact hpres u hu, ?_,
          by rw [clientResult_iterate_succ, clientState_iterate_succ, hres1, hst1]; exact hpairs,
          ?_⟩
        · rw [clientResult_iterate_succ, hres1, hst1]
          have hi_eq : i = args.n := by omega
          have hloop_eq : (Memory.spec 0).clientResult t
              (iterate genHeavyPairStep args k (args.n, (j, q))) = (args.n, (j, q)) := by
            clear ih hv2 hm2 hr1 hr2 hr2_rep hq_le hq_cap hpres hdone_or hpairs hc2
            induction k with
            | zero => rfl
            | succ k' ihk =>
              rw [clientResult_iterate_succ]
              have hstep_n : genHeavyPairStep (args, (args.n, (j, q))) =
                  (Memory.read 0 >>= fun _ ↦ pure (args.n, (j, q))) := by
                unfold genHeavyPairStep; simp
              rw [hstep_n, clientResult_bind_read, clientState_bind_read]
              change (Memory.spec 0).clientResult t
                (iterate genHeavyPairStep args k' (args.n, (j, q))) = (args.n, (j, q))
              exact ihk
          rw [hi_eq, hloop_eq]; exact Or.inl rfl
        · rw [show iterate genHeavyPairStep args (k + 1) (i, (j, q)) =
              (genHeavyPairStep (args, (i, (j,
                q)))).bind (iterate genHeavyPairStep args k) from rfl,
            memoryCost_bind, hres1, hst1]
          omega
  obtain ⟨hv_all, hm_all, hr1, hr2, hr2_rep, _, hq_cap, _, hdone_or, hpairs, hc_all⟩ :=
    hloop (args.n + args.cap) args.idxI args.idxJ 0 s hi0 hj0 hrep0 (Nat.zero_le _)
      (ModifiesRange.refl _ _ _).toTwoLeft
  unfold genHeavyPairsProg
  refine ⟨hv_all, hm_all, hr1, hr2, hr2_rep, hq_cap, ?_, ?_, hc_all⟩
  · rcases hdone_or with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · by_cases h1 : ((Memory.spec 0).clientResult s
          (iterate genHeavyPairStep args (args.n + args.cap) (args.idxI, (args.idxJ, 0)))).1 =
            args.n
      · exact Or.inl h1
      · exact Or.inr (by omega)
  · simpa only [Nat.sub_zero, Nat.zero_add] using hpairs

/-- Named precondition bundle for `genHeavyPairsProg_realizesBounded`. -/
@[expose] def GenHeavyPairsPre (w : ℕ) (args : GenHeavyPairsArgs) (s : Memory.State) : Prop :=
  Fits w (args.n + args.cap) ∧
  Fits w (args.ord + args.n) ∧
  Fits w (args.flatEnd + args.n) ∧
  Fits w (args.gEnd + args.n) ∧
  Fits w (args.nextHeavy + (args.n + 1)) ∧
  Fits w (args.qU + args.cap) ∧
  Fits w (args.qW + args.cap) ∧
  (∃ isRep : ℕ → ℕ, GenHeavyPairsValid args isRep s)

theorem genHeavyPairsProg_realizesBounded :
    RealizesBounded .exact genHeavyPairsProg WordEncoding.encode WordEncoding.encode
      GenHeavyPairsPre (fun _ _ ↦ 0) := by
  unfold genHeavyPairsProg
  realize
  · exact h.1
  · obtain ⟨hncF, hordF, hfeF, hgeF, hnhF, hquF, hqwF, isRep, hv⟩ := h
    obtain ⟨_, hi0, hj0, _, _, _, _, _, _, _, _, _, hfu, hfw, hgu, hgw, hnhu, hnhw, _,
      hfg_b, hnh_v⟩ := hv
    refine iterationSafe_of_stepInv _ _ w _
      (fun _ st t ↦ st.1 ≤ d.n ∧ st.2.1 ≤ d.n ∧ st.2.2 ≤ d.cap ∧
        ModifiesTwoRanges d.qU d.cap d.qW d.cap s t)
      (fun _ st t ⟨hi, hj, hq, hm⟩ ↦ ?_)
      ⟨hi0, hj0, Nat.zero_le _, (ModifiesRange.refl _ _ _).toTwoLeft⟩
    have ht_fe : ∀ x < d.n, t.mem (d.flatEnd + x) ≤ d.n := fun x hx ↦ by
      rw [hm.2 _ (by rcases hfu with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases hfw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
      exact (hfg_b x hx).1
    have ht_ge : ∀ x < d.n, t.mem (d.gEnd + x) ≤ d.n := fun x hx ↦ by
      rw [hm.2 _ (by rcases hgu with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases hgw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
      exact (hfg_b x hx).2
    have ht_nh : ∀ x ≤ d.n, t.mem (d.nextHeavy + x) ≤ d.n := fun x hx ↦ by
      rw [hm.2 _ (by rcases hnhu with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases hnhw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
      rw [hnh_v x hx]
      exact (nextHeavyFn_spec isRep d.n (d.n - x) x hx le_rfl).2.1
    dsimp only [genHeavyPairStep]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_cases h1 : st.1 < d.n
      · simp only [h1]
        by_cases h2 : st.2.2 < d.cap
        · simp only [h2, ↓reduceIte]
          refine ⟨hgeF.of_le (by omega), ?_⟩
          by_cases h3 : st.2.1 < t.mem (d.gEnd + st.1)
          · simp only [h3, ↓reduceIte]
            have hge_le := ht_ge st.1 h1
            exact ⟨hordF.of_le (by omega), hordF.of_le (by omega), hquF.of_le (by omega),
              hqwF.of_le (by omega), hnhF.of_le (by omega), hncF.of_le (by omega)⟩
          · simp only [h3, ↓reduceIte]
            refine ⟨hnhF.of_le (by omega), ?_⟩
            by_cases h4 : st.1 + 1 < d.n
            · simp only [h4, ↓reduceIte]
              have hfe_le := ht_fe (st.1 + 1) h4
              exact ⟨hfeF.of_le (by omega), hnhF.of_le (by omega), hnhF.of_le (by omega)⟩
            · simp only [h4, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
      · simp only [h1]; trivial
    · rw [clientResult_bind_read]
      by_cases h1 : st.1 < d.n
      · simp only [h1, ↓reduceIte]
        by_cases h2 : st.2.2 < d.cap
        · simp only [h2, ↓reduceIte]
          rw [clientResult_bind_read]
          by_cases h3 : st.2.1 < t.mem (d.gEnd + st.1)
          · simp only [h3, ↓reduceIte]
            rw [clientResult_bind_read, clientResult_bind_read,
              clientResult_bind_write, clientResult_bind_write, clientResult_bind_read,
              StateTransitionSpec.clientResult_pure]; dsimp only; omega
          · simp only [h3, ↓reduceIte]
            by_cases h4 : st.1 + 1 < d.n
            · simp only [h4, ↓reduceIte]
              rw [clientResult_bind_read, clientResult_bind_read,
                StateTransitionSpec.clientResult_pure]; dsimp only; omega
            · simp only [h4, ↓reduceIte]
              rw [StateTransitionSpec.clientResult_pure]
        · simp only [h2, ↓reduceIte, StateTransitionSpec.clientResult_pure]; exact hi
      · simp only [h1, ↓reduceIte, StateTransitionSpec.clientResult_pure]; exact hi
    · rw [clientResult_bind_read]
      by_cases h1 : st.1 < d.n
      · simp only [h1, ↓reduceIte]
        by_cases h2 : st.2.2 < d.cap
        · simp only [h2, ↓reduceIte]
          rw [clientResult_bind_read]
          by_cases h3 : st.2.1 < t.mem (d.gEnd + st.1)
          · simp only [h3, ↓reduceIte]
            have hge_le := ht_ge st.1 h1
            rw [clientResult_bind_read, clientResult_bind_read,
              clientResult_bind_write, clientResult_bind_write, clientResult_bind_read,
              StateTransitionSpec.clientResult_pure]
            have hne1 : d.nextHeavy + (st.2.1 + 1) ≠ d.qW + st.2.2 := by
              rcases hnhw with h | h <;> omega
            have hne2 : d.nextHeavy + (st.2.1 + 1) ≠ d.qU + st.2.2 := by
              rcases hnhu with h | h <;> omega
            dsimp only
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
            exact ht_nh (st.2.1 + 1) (by omega)
          · simp only [h3, ↓reduceIte]
            by_cases h4 : st.1 + 1 < d.n
            · simp only [h4, ↓reduceIte]
              have hfe_le := ht_fe (st.1 + 1) h4
              rw [clientResult_bind_read, clientResult_bind_read,
                StateTransitionSpec.clientResult_pure]
              exact ht_nh _ hfe_le
            · simp only [h4, ↓reduceIte, StateTransitionSpec.clientResult_pure]; exact le_rfl
        · simp only [h2, ↓reduceIte, StateTransitionSpec.clientResult_pure]; exact hj
      · simp only [h1, ↓reduceIte, StateTransitionSpec.clientResult_pure]; exact hj
    · rw [clientResult_bind_read]
      by_cases h1 : st.1 < d.n
      · simp only [h1, ↓reduceIte]
        by_cases h2 : st.2.2 < d.cap
        · simp only [h2, ↓reduceIte]
          rw [clientResult_bind_read]
          by_cases h3 : st.2.1 < t.mem (d.gEnd + st.1)
          · simp only [h3, ↓reduceIte]
            rw [clientResult_bind_read, clientResult_bind_read,
              clientResult_bind_write, clientResult_bind_write, clientResult_bind_read,
              StateTransitionSpec.clientResult_pure]; dsimp only; omega
          · simp only [h3, ↓reduceIte]
            by_cases h4 : st.1 + 1 < d.n
            · simp only [h4, ↓reduceIte]
              rw [clientResult_bind_read, clientResult_bind_read,
                StateTransitionSpec.clientResult_pure]; exact hq
            · simp only [h4, ↓reduceIte, StateTransitionSpec.clientResult_pure]; exact hq
        · simp only [h2, ↓reduceIte, StateTransitionSpec.clientResult_pure]; exact hq
      · simp only [h1, ↓reduceIte, StateTransitionSpec.clientResult_pure]; exact hq
    · rw [clientState_bind_read]
      by_cases h1 : st.1 < d.n
      · simp only [h1, ↓reduceIte]
        by_cases h2 : st.2.2 < d.cap
        · simp only [h2, ↓reduceIte]
          rw [clientState_bind_read]
          by_cases h3 : st.2.1 < t.mem (d.gEnd + st.1)
          · simp only [h3, ↓reduceIte]
            rw [clientState_bind_read, clientState_bind_read,
              clientState_bind_write, clientState_bind_write, clientState_bind_read,
              StateTransitionSpec.clientState_pure]
            exact hm.trans ((ModifiesRange.write (by omega) (by omega)).toTwoLeft.trans
              (ModifiesRange.write (by omega) (by omega)).toTwoRight)
          · simp only [h3, ↓reduceIte]
            by_cases h4 : st.1 + 1 < d.n
            · simp only [h4, ↓reduceIte]
              rw [clientState_bind_read, clientState_bind_read,
                StateTransitionSpec.clientState_pure]; exact hm
            · simp only [h4, ↓reduceIte]; exact hm
        · simp only [h2, ↓reduceIte]; exact hm
      · simp only [h1, ↓reduceIte]; exact hm

end Papers.arxiv_2112_14980
