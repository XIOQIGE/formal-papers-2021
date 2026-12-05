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

public import Papers.arxiv_2106_05638.BatchRange
public import Papers.arxiv_2106_05638.CKDTree
public import Papers.arxiv_2106_05638.DirectPart
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_05638.Conform
import Papers.arxiv_2106_05638.Geometry

/-!
# Algorithm 1 and Theorem `thm:main_algo` (`main.tex:374-420`)

Formalizes:
- Fixed-depth alternating kd-tree partitioner `partitionKDDepthM` with exact leaf-size bound
  `⌈|Q| / 2^depth⌉` and line-crossing bound `≤ 2^((depth + 1) / 2)`.
- Abstract preprocessed box-safety oracle `BoxSafetyOracle` answering safety queries on any
  conforming subset `S' ⊆ S` in `O(n^{1-α})` steps plus a constant number of batch orthogonal
  range-emptiness queries.
- Algorithm 1 (`mainAlgoM`, `alg:main`, `main.tex:374-390`) and Theorem `thm:main_algo`
  (`theorem_main_algo`, `main.tex:393-420`): reporting all participating points in
  `O(n (H(S) + 1))` comparisons.
-/

namespace Papers.arxiv_2106_05638

open Cslib

public section

/-! ### Fixed-depth alternating kd-tree partitioner -/

/-- Flips `.x` to `.y` and `.y` to `.x`. -/
@[expose] def flipAxis : Axis → Axis
  | .x => .y
  | .y => .x

/-- Partitions `xs` by a fixed-depth alternating kd-tree of depth `depth`, returning nonempty
leaf subsets paired with their tight `PointBox`es (`main.tex:380`). -/
@[expose] def partitionKDDepthM {n : ℕ} (d : Fin n) :
    ℕ → Axis → List (Fin n) → FreeM (CompOp n) (List (List (Fin n) × PointBox n))
  | _, _, [] => pure []
  | 0, _, xs => do
      let bb ← computePointBoxM xs d
      pure [(xs, bb)]
  | depth + 1, ax, xs =>
      if xs.length ≤ 1 then do
        let bb ← computePointBoxM xs d
        pure [(xs, bb)]
      else do
        let (_, left, right) ← partitionMedianM ax xs d
        let ls ← partitionKDDepthM d depth (flipAxis ax) left
        let rs ← partitionKDDepthM d depth (flipAxis ax) right
        pure (ls ++ rs)

/-- A subset of indices `pts` crosses the axis-aligned line `coord ax = v` if it has points on
both closed sides of `v`. -/
private def listCrossesLine {n : ℕ} (σ : Fin n → ColoredPoint) (ax : Axis) (v : ℝ)
    (pts : List (Fin n)) : Prop :=
  (∃ i ∈ pts, (σ i).coord ax ≤ v) ∧ (∃ j ∈ pts, v ≤ (σ j).coord ax)

private theorem ceil_div_pow2_half {m d : ℕ} :
    let K := (m + 2 ^ (d + 1) - 1) / 2 ^ (d + 1)
    (m / 2 + 2 ^ d - 1) / 2 ^ d ≤ K ∧ (m - m / 2 + 2 ^ d - 1) / 2 ^ d ≤ K := by
  dsimp only
  set p := 2 ^ d
  have hp : 0 < p := Nat.two_pow_pos d
  have hp2 : 2 ^ (d + 1) = 2 * p := by rw [pow_succ]; ring
  rw [hp2]
  set K := (m + 2 * p - 1) / (2 * p)
  have hdiv : 2 * p * K + (m + 2 * p - 1) % (2 * p) = m + 2 * p - 1 :=
    Nat.div_add_mod (m + 2 * p - 1) (2 * p)
  have hmod : (m + 2 * p - 1) % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
  have hassoc : 2 * p * K = 2 * (K * p) := by ring
  have hm_le : m ≤ 2 * (K * p) := by omega
  have h1 : m / 2 ≤ K * p := by omega
  have h2 : m - m / 2 ≤ K * p := by omega
  constructor
  · have hnum : m / 2 + p - 1 < (K + 1) * p := by
      have : (K + 1) * p = K * p + p := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul hp).mpr hnum
    omega
  · have hnum : m - m / 2 + p - 1 < (K + 1) * p := by
      have : (K + 1) * p = K * p + p := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul hp).mpr hnum
    omega

private theorem partitionKDDepthM_spec {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    (d : Fin n) :
    ∀ (depth : ℕ) (curAx : Axis) (xs : List (Fin n)), xs.Nodup →
      let L := (partitionKDDepthM d depth curAx xs).eval (compOracle σ)
      (∀ p ∈ L, p.1 ≠ [] ∧ p.1.Nodup ∧ p.2.IsTightFor σ p.1 ∧
        p.1.length ≤ (xs.length + 2 ^ depth - 1) / 2 ^ depth) ∧
      (L.flatMap Prod.fst).Nodup ∧
      (∀ i : Fin n, i ∈ L.flatMap Prod.fst ↔ i ∈ xs) ∧
      L.length ≤ 2 ^ depth ∧
      (∀ (ax : Axis) (v : ℝ),
        (L.filter (fun p ↦ by classical exact decide (listCrossesLine σ ax v p.1))).length ≤
          2 ^ (if curAx = ax then depth / 2 else (depth + 1) / 2)) := by
  classical
  intro depth
  induction depth with
  | zero =>
    intro curAx xs hnd
    cases xs with
    | nil => simp [partitionKDDepthM]
    | cons a rest =>
      have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
      have hbt := computePointBoxM_spec σ hne d
      dsimp only
      simp only [partitionKDDepthM, FreeM.eval_bind, FreeM.eval_pure, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_singleton, pow_zero, Nat.add_sub_cancel,
        Nat.div_one, List.mem_singleton]
      refine ⟨fun p hp ↦ by rw [hp]; exact ⟨hne, hnd, hbt, le_rfl⟩, hnd, fun _ ↦ trivial, le_rfl,
        fun ax v ↦ ?_⟩
      have hle : ([(a :: rest, (computePointBoxM (a :: rest) d).eval (compOracle σ))].filter
          (fun p ↦ decide (listCrossesLine σ ax v p.1))).length ≤ 1 := by
        simpa using List.length_filter_le
          (fun p : List (Fin n) × PointBox n ↦ decide (listCrossesLine σ ax v p.1))
          [(a :: rest, (computePointBoxM (a :: rest) d).eval (compOracle σ))]
      have hpow : 1 ≤ 2 ^ (if curAx = ax then 0 / 2 else (0 + 1) / 2) := Nat.one_le_two_pow
      omega
  | succ depth ih =>
    intro curAx xs hnd
    cases xs with
    | nil => simp [partitionKDDepthM]
    | cons a rest =>
      have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
      dsimp only
      by_cases hle1 : (a :: rest).length ≤ 1
      · have hbt := computePointBoxM_spec σ hne d
        simp only [partitionKDDepthM, hle1, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton,
          List.mem_singleton]
        have hlen1 : (a :: rest).length = 1 := by simp only [List.length_cons] at hle1 ⊢; omega
        have hceil1 : 1 ≤ ((a :: rest).length + 2 ^ (depth + 1) - 1) / 2 ^ (depth + 1) := by
          rw [hlen1, Nat.add_comm 1, Nat.add_sub_cancel, Nat.div_self (Nat.two_pow_pos _)]
        refine ⟨fun p hp ↦ by rw [hp]; dsimp only; exact ⟨hne, hnd, hbt, by omega⟩, hnd,
          fun _ ↦ trivial, Nat.one_le_two_pow, fun ax v ↦ ?_⟩
        have hle : ([(a :: rest, (computePointBoxM (a :: rest) d).eval (compOracle σ))].filter
            (fun p ↦ decide (listCrossesLine σ ax v p.1))).length ≤ 1 := by
          simpa using List.length_filter_le
            (fun p : List (Fin n) × PointBox n ↦ decide (listCrossesLine σ ax v p.1))
            [(a :: rest, (computePointBoxM (a :: rest) d).eval (compOracle σ))]
        have hpow : 1 ≤ 2 ^ (if curAx = ax then (depth + 1) / 2 else (depth + 1 + 1) / 2) :=
          Nat.one_le_two_pow
        omega
      · simp only [partitionKDDepthM, hle1, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
        have hpm := partitionMedianM_spec curAx hgp hperm hne hnd d
        dsimp only at hpm
        set res := (partitionMedianM curAx (a :: rest) d).eval (compOracle σ)
        have hnd_app : (res.2.1 ++ res.2.2).Nodup := hpm.2.1.nodup_iff.mpr hnd
        have hndL : res.2.1.Nodup := (List.nodup_append.mp hnd_app).1
        have hndR : res.2.2.Nodup := (List.nodup_append.mp hnd_app).2.1
        have hdisj : ∀ i ∈ res.2.1, i ∉ res.2.2 := fun i hi1 hi2 ↦
          (List.nodup_append.mp hnd_app).2.2 i hi1 i hi2 rfl
        have hL := ih (flipAxis curAx) res.2.1 hndL
        have hR := ih (flipAxis curAx) res.2.2 hndR
        dsimp only at hL hR
        set ls := (partitionKDDepthM d depth (flipAxis curAx) res.2.1).eval (compOracle σ)
        set rs := (partitionKDDepthM d depth (flipAxis curAx) res.2.2).eval (compOracle σ)
        have hceil := ceil_div_pow2_half (m := (a :: rest).length) (d := depth)
        dsimp only at hceil
        have hlenL : res.2.1.length = (a :: rest).length / 2 := hpm.2.2.1
        have hlenR : res.2.2.length = (a :: rest).length - (a :: rest).length / 2 := hpm.2.2.2.1
        refine ⟨fun p hp ↦ ?_, ?_, fun i ↦ ?_, ?_, fun ax v ↦ ?_⟩
        · rcases List.mem_append.mp hp with hpL | hpR
          · obtain ⟨h1, h2, h3, h4⟩ := hL.1 p hpL
            exact ⟨h1, h2, h3, le_trans h4 (hlenL ▸ hceil.1)⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hR.1 p hpR
            exact ⟨h1, h2, h3, le_trans h4 (hlenR ▸ hceil.2)⟩
        · rw [List.flatMap_append, List.nodup_append]
          refine ⟨hL.2.1, hR.2.1, fun i hiL j hiR hEq ↦ by
            subst hEq; exact hdisj i ((hL.2.2.1 i).mp hiL) ((hR.2.2.1 i).mp hiR)⟩
        · rw [List.flatMap_append, List.mem_append, hL.2.2.1 i, hR.2.2.1 i,
            ← List.mem_append, hpm.2.1.mem_iff]
        · rw [List.length_append, pow_succ]
          omega
        · rw [List.filter_append, List.length_append]
          have hCL := hL.2.2.2.2 ax v
          have hCR := hR.2.2.2.2 ax v
          by_cases hax : curAx = ax
          · subst hax
            have hoth : flipAxis curAx ≠ curAx := by cases curAx <;> decide
            simp only [↓reduceIte]
            simp only [hoth, ↓reduceIte] at hCL hCR
            by_cases hv : v < (σ res.1).coord curAx
            · have hR0 : (rs.filter (fun p ↦ decide (listCrossesLine σ curAx v p.1))).length =
                  0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                intro p hp hdec
                obtain ⟨⟨i, hi, hiv⟩, _⟩ := of_decide_eq_true hdec
                have hiR : i ∈ res.2.2 := (hR.2.2.1 i).mp (List.mem_flatMap.mpr ⟨p, hp, hi⟩)
                linarith [hpm.2.2.2.2.2.1 i hiR]
              rw [hR0, add_zero]
              exact hCL
            · push Not at hv
              have hL0 : (ls.filter (fun p ↦ decide (listCrossesLine σ curAx v p.1))).length =
                  0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                intro p hp hdec
                obtain ⟨_, ⟨j, hj, hvj⟩⟩ := of_decide_eq_true hdec
                have hjL : j ∈ res.2.1 := (hL.2.2.1 j).mp (List.mem_flatMap.mpr ⟨p, hp, hj⟩)
                linarith [hpm.2.2.2.2.1 j hjL]
              rw [hL0, zero_add]
              exact hCR
          · have hoth : flipAxis curAx = ax := by cases curAx <;> cases ax <;> simp_all [flipAxis]
            simp only [hax, ↓reduceIte]
            simp only [hoth, ↓reduceIte] at hCL hCR
            have hexp : (depth + 1 + 1) / 2 = depth / 2 + 1 := by omega
            rw [hexp, pow_succ]
            omega

private theorem partitionKDDepthM_countQueries_le {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    (d : Fin n) :
    ∀ (depth : ℕ) (curAx : Axis) (xs : List (Fin n)), xs.Nodup →
      (partitionKDDepthM d depth curAx xs).countQueries (compOracle σ) ≤
        122 * xs.length * depth + 4 * xs.length := by
  intro depth
  induction depth with
  | zero =>
    intro curAx xs _
    cases xs with
    | nil => simp [partitionKDDepthM]
    | cons a rest =>
      simp only [partitionKDDepthM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
        Nat.mul_zero, zero_add]
      exact computePointBoxM_countQueries_le σ (a :: rest) d
  | succ depth ih =>
    intro curAx xs hnd
    cases xs with
    | nil => simp [partitionKDDepthM]
    | cons a rest =>
      have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
      by_cases hle1 : (a :: rest).length ≤ 1
      · simp only [partitionKDDepthM, hle1, ↓reduceIte, FreeM.countQueries_bind,
          FreeM.countQueries_pure, add_zero]
        have hbb := computePointBoxM_countQueries_le σ (a :: rest) d
        omega
      · simp only [partitionKDDepthM, hle1, ↓reduceIte, FreeM.countQueries_bind,
          FreeM.countQueries_pure, add_zero]
        have hpm := partitionMedianM_spec curAx hgp hperm hne hnd d
        dsimp only at hpm
        set res := (partitionMedianM curAx (a :: rest) d).eval (compOracle σ)
        have hpmQ := partitionMedianM_countQueries_le curAx σ (a :: rest) d
        have hnd_app : (res.2.1 ++ res.2.2).Nodup := hpm.2.1.nodup_iff.mpr hnd
        have hqL := ih (flipAxis curAx) res.2.1 (List.nodup_append.mp hnd_app).1
        have hqR := ih (flipAxis curAx) res.2.2 (List.nodup_append.mp hnd_app).2.1
        have hsum : res.2.1.length + res.2.2.length = (a :: rest).length := by
          rw [hpm.2.2.1, hpm.2.2.2.1]; omega
        have hring : 122 * (a :: rest).length * (depth + 1) + 4 * (a :: rest).length =
            122 * (a :: rest).length +
            (122 * res.2.1.length * depth + 4 * res.2.1.length) +
            (122 * res.2.2.length * depth + 4 * res.2.2.length) := by
          rw [← hsum]; ring
        have htot : (partitionMedianM curAx (a :: rest) d).countQueries (compOracle σ) +
            (partitionKDDepthM d depth (flipAxis curAx) res.2.1).countQueries (compOracle σ) +
            (partitionKDDepthM d depth (flipAxis curAx) res.2.2).countQueries (compOracle σ) ≤
            122 * (a :: rest).length * (depth + 1) + 4 * (a :: rest).length := by linarith
        simpa only [add_assoc] using htot

/-! ### Abstract preprocessed box-safety oracle and Algorithm 1 (`main.tex:374-420`) -/

/-- Interface for a preprocessed data structure supporting box-safety testing in two phases:
`phase1` emits `numQueries` orthogonal range-emptiness queries, and `phase2` combines their
boolean answers to decide box safety (`Theorem thm:main_algo`, `main.tex:393-397`). -/
@[ext] structure BoxSafetyOracle (n : ℕ) : Type 1 where
  /-- Constant number of range-emptiness queries emitted per box test. -/
  numQueries : ℕ
  /-- Phase 1: generates `numQueries` orthogonal range-emptiness queries for box `b`. -/
  phase1 : PointBox n → FreeM (CompOp n) (List (CompBoxQuery n))
  /-- Phase 2: decides safety of `b` from the boolean range-emptiness answers. -/
  phase2 : PointBox n → List Bool → FreeM (CompOp n) Bool

/-- Validity of a `BoxSafetyOracle` on `(σ, S)` with sublinear time `C₁ * n^{1 - α}`
(`Theorem thm:main_algo`, `main.tex:393-397`). -/
@[expose] def BoxSafetyOracle.IsValid {n : ℕ} (oracle : BoxSafetyOracle n)
    (σ : Fin n → ColoredPoint) (S : Finset ColoredPoint) (α C₁ : ℝ) : Prop :=
  (∀ b : PointBox n, ((oracle.phase1 b).eval (compOracle σ)).length = oracle.numQueries) ∧
  (∀ (S' : Finset ColoredPoint), ConformsWith S' S →
    ∀ b : PointBox n,
      (σ b.xMinIdx).x ≤ (σ b.xMaxIdx).x ∧ (σ b.yMinIdx).y ≤ (σ b.yMaxIdx).y →
      (∃ p ∈ S', (b.toBox σ).mem p) →
      let qs := (oracle.phase1 b).eval (compOracle σ)
      let ans := qs.map (fun q ↦ by classical exact decide (∃ i : Fin n, σ i ∈ S' ∧ q.contains σ i))
      (oracle.phase2 b ans).eval (compOracle σ) = true ↔ IsSafe S' (b.toBox σ)) ∧
  (∀ b ans,
    ((oracle.phase1 b).countQueries (compOracle σ) +
     (oracle.phase2 b ans).countQueries (compOracle σ) : ℝ) ≤ C₁ * (n : ℝ) ^ (1 - α))

/-- Collects all Phase-1 range-emptiness queries across a list of leaf `(pts, bb)` pairs. -/
@[expose] def collectPhase1M {n : ℕ} (oracle : BoxSafetyOracle n) :
    List (List (Fin n) × PointBox n) → FreeM (CompOp n) (List (CompBoxQuery n))
  | [] => pure []
  | (_, bb) :: rest => do
      let qs ← oracle.phase1 bb
      let rqs ← collectPhase1M oracle rest
      pure (qs ++ rqs)

/-- Runs Phase 2 on each leaf `(pts, bb)` using its chunk of `oracle.numQueries` answers,
retaining only leaves not reported safe. -/
@[expose] def pruneLeavesM {n : ℕ} (oracle : BoxSafetyOracle n) :
    List (List (Fin n) × PointBox n) → List Bool → FreeM (CompOp n) (List (Fin n))
  | [], _ => pure []
  | (pts, bb) :: rest, ans => do
      let safe ← oracle.phase2 bb (ans.take oracle.numQueries)
      let rem ← pruneLeavesM oracle rest (ans.drop oracle.numQueries)
      pure (if safe then rem else pts ++ rem)

/-- One round of Algorithm 1 (`main.tex:380-385`) at kd-tree depth `depth = 2^j`. -/
@[expose] def mainAlgoRoundM {n : ℕ} (colors : Fin n → Color) (oracle : BoxSafetyOracle n)
    (d : Fin n) (depth : ℕ) (Q : List (Fin n)) : FreeM (CompOp n) (List (Fin n)) := do
  let leaves ← partitionKDDepthM d depth .x Q
  let allQs ← collectPhase1M oracle leaves
  let allAns ← batchRangeEmptinessM colors Q allQs
  pruneLeavesM oracle leaves allAns

/-- Number of outer-loop rounds executed by Algorithm 1 for exponent denominator `D`
(ensuring `r_j^D = (2^(2^j))^D ≤ n` for every round `j < numRounds D n`, corresponding to
`j = 0, ..., ⌊log₂(δ log₂ n)⌋` with `δ = 1 / D` in `main.tex:379`). -/
@[expose] def numRounds (D n : ℕ) : ℕ :=
  if Nat.log 2 n < D then 0 else Nat.log 2 (Nat.log 2 n / D) + 1

/-- Executes rounds `0, 1, ..., k - 1` of Algorithm 1 starting from `Q`. -/
@[expose] def mainAlgoLoopM {n : ℕ} (colors : Fin n → Color) (oracle : BoxSafetyOracle n)
    (d : Fin n) : ℕ → List (Fin n) → FreeM (CompOp n) (List (Fin n))
  | 0, Q => pure Q
  | k + 1, Q => do
      let Qprev ← mainAlgoLoopM colors oracle d k Q
      mainAlgoRoundM colors oracle d (2 ^ k) Qprev

/-- **Algorithm 1 (`alg:main`, `main.tex:374-390`)**: iterative kd-tree pruning using a
preprocessed `BoxSafetyOracle` (with exponent denominator `D`, `δ = 1 / D`), followed by
`directParticipatingM` on the remaining points. -/
@[expose] def mainAlgoM {n : ℕ} (hn : 0 < n) (colors : Fin n → Color)
    (oracle : BoxSafetyOracle n) (D : ℕ) : FreeM (CompOp n) (Finset (Fin n)) := do
  let Qfinal ← mainAlgoLoopM colors oracle ⟨0, hn⟩ (numRounds D n) (List.finRange n)
  directParticipatingM colors Qfinal

/-! ### Per-round correctness and complexity of Algorithm 1 -/

private theorem collectPhase1M_eval {n : ℕ} (σ : Fin n → ColoredPoint)
    (oracle : BoxSafetyOracle n) (K : ℕ)
    (hlen : ∀ b, ((oracle.phase1 b).eval (compOracle σ)).length = K) :
    ∀ L : List (List (Fin n) × PointBox n),
      (collectPhase1M oracle L).eval (compOracle σ) =
        L.flatMap (fun p ↦ (oracle.phase1 p.2).eval (compOracle σ)) ∧
      ((collectPhase1M oracle L).eval (compOracle σ)).length = L.length * K := by
  intro L
  induction L with
  | nil => simp [collectPhase1M]
  | cons hd rest ih =>
    rcases hd with ⟨pts, bb⟩
    refine ⟨?_, ?_⟩
    · simp only [collectPhase1M, FreeM.eval_bind, FreeM.eval_pure, List.flatMap_cons, ih.1]
    · simp only [collectPhase1M, FreeM.eval_bind, FreeM.eval_pure, List.length_append,
        List.length_cons, hlen bb, ih.2]
      ring

private theorem pruneLeavesM_spec {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S)
    {oracle : BoxSafetyOracle n} {α C₁ : ℝ} (hval : oracle.IsValid σ S α C₁)
    {Q : List (Fin n)} (hconf : ConformsWith (listPts σ Q) S) :
    ∀ (L : List (List (Fin n) × PointBox n)),
      (∀ p ∈ L, p.1 ≠ [] ∧ p.1.Nodup ∧ p.2.IsTightFor σ p.1) →
      (L.flatMap Prod.fst).Nodup →
      (∀ i ∈ L.flatMap Prod.fst, i ∈ Q) →
      let allQs := L.flatMap (fun p ↦ (oracle.phase1 p.2).eval (compOracle σ))
      let f : CompBoxQuery n → Bool :=
        fun q ↦ by classical exact decide (∃ i : Fin n, σ i ∈ listPts σ Q ∧ q.contains σ i)
      let res := (pruneLeavesM oracle L (allQs.map f)).eval (compOracle σ)
      res.Nodup ∧
      (∀ i, i ∈ res ↔ ∃ p ∈ L, i ∈ p.1 ∧ ¬IsSafe S (p.2.toBox σ)) := by
  classical
  intro L
  induction L with
  | nil =>
    intro _ _ _
    simp [pruneLeavesM]
  | cons hd rest ih =>
    rcases hd with ⟨pts, bb⟩
    intro hL hnd hsub
    have hhd := hL (pts, bb) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 ≠ [] ∧ p.1.Nodup ∧ p.2.IsTightFor σ p.1 :=
      fun p hp ↦ hL p (List.mem_cons_of_mem _ hp)
    rw [List.flatMap_cons, List.nodup_append] at hnd
    have hsubR : ∀ i ∈ rest.flatMap Prod.fst, i ∈ Q := fun i hi ↦
      hsub i (List.mem_append_right _ hi)
    obtain ⟨ihNd, ihMem⟩ := ih hrest hnd.2.1 hsubR
    set qs := (oracle.phase1 bb).eval (compOracle σ)
    set rqs := rest.flatMap (fun p ↦ (oracle.phase1 p.2).eval (compOracle σ))
    set f : CompBoxQuery n → Bool :=
      fun q ↦ decide (∃ i : Fin n, σ i ∈ listPts σ Q ∧ q.contains σ i)
    have hqLen : (qs.map f).length = oracle.numQueries := by rw [List.length_map, hval.1 bb]
    have htake : ((qs ++ rqs).map f).take oracle.numQueries = qs.map f := by
      rw [List.map_append, List.take_append_of_le_length (le_of_eq hqLen.symm),
        ← hqLen, List.take_length]
    have hdrop : ((qs ++ rqs).map f).drop oracle.numQueries = rqs.map f := by
      rw [List.map_append, List.drop_append_of_le_length (le_of_eq hqLen.symm),
        ← hqLen, List.drop_length, List.nil_append]
    obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil pts hhd.1
    have hbValid : (σ bb.xMinIdx).x ≤ (σ bb.xMaxIdx).x ∧ (σ bb.yMinIdx).y ≤ (σ bb.yMaxIdx).y := by
      have haB := hhd.2.2.2.2.2.2 a0 ha0
      exact ⟨le_trans haB.1 haB.2.1, le_trans haB.2.2.1 haB.2.2.2⟩
    have hBne : ∃ p ∈ listPts σ Q, (bb.toBox σ).mem p :=
      ⟨σ a0, (mem_listPts σ Q _).mpr ⟨a0, hsub a0 (List.mem_append_left _ ha0), rfl⟩,
        (PointBox.mem_toBox_iff hhd.2.2 _).mpr (hhd.2.2.2.2.2.2 a0 ha0)⟩
    have hsafeIff : (oracle.phase2 bb (qs.map f)).eval (compOracle σ) = true ↔
        IsSafe S (bb.toBox σ) := by
      have hv := hval.2.1 (listPts σ Q) hconf bb hbValid hBne
      dsimp only at hv
      rw [hv, obs_conform_safe hgp hconf]
    dsimp only
    simp only [pruneLeavesM, FreeM.eval_bind, FreeM.eval_pure, List.flatMap_cons]
    change (if (oracle.phase2 bb (((qs ++ rqs).map f).take oracle.numQueries)).eval (compOracle σ)
          = true then
        (pruneLeavesM oracle rest (((qs ++ rqs).map f).drop oracle.numQueries)).eval (compOracle σ)
      else pts ++ (pruneLeavesM oracle rest (((qs ++ rqs).map f).drop oracle.numQueries)).eval
          (compOracle σ)).Nodup ∧ _
    rw [htake, hdrop]
    cases hs : (oracle.phase2 bb (qs.map f)).eval (compOracle σ) with
    | true =>
      have hBsafe : IsSafe S (bb.toBox σ) := hsafeIff.mp hs
      simp only [↓reduceIte]
      refine ⟨ihNd, fun i ↦ ?_⟩
      rw [ihMem i]
      constructor
      · rintro ⟨p, hp, hi, hns⟩; exact ⟨p, List.mem_cons_of_mem _ hp, hi, hns⟩
      · rintro ⟨p, hp, hi, hns⟩
        rcases List.mem_cons.mp hp with rfl | hpR
        · exact absurd hBsafe hns
        · exact ⟨p, hpR, hi, hns⟩
    | false =>
      have hBns : ¬IsSafe S (bb.toBox σ) :=
        fun h ↦ Bool.false_ne_true (hs.symm.trans (hsafeIff.mpr h))
      simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_append, List.mem_append]
      refine ⟨⟨hhd.2.1, ihNd, fun i hi j hrem hEq ↦ ?_⟩, fun i ↦ ?_⟩
      · subst hEq
        obtain ⟨p, hp, hip, _⟩ := (ihMem i).mp hrem
        exact hnd.2.2 i hi i (List.mem_flatMap.mpr ⟨p, hp, hip⟩) rfl
      · rw [ihMem i]
        constructor
        · rintro (hi | ⟨p, hp, hi, hns⟩)
          · exact ⟨(pts, bb), List.mem_cons_self, hi, hBns⟩
          · exact ⟨p, List.mem_cons_of_mem _ hp, hi, hns⟩
        · rintro ⟨p, hp, hi, hns⟩
          rcases List.mem_cons.mp hp with rfl | hpR
          · exact Or.inl hi
          · exact Or.inr ⟨p, hpR, hi, hns⟩

private theorem collect_and_prune_countQueries_le {n : ℕ} (σ : Fin n → ColoredPoint)
    (oracle : BoxSafetyOracle n) (α C₁ : ℝ)
    (hcost : ∀ b ans,
      ((oracle.phase1 b).countQueries (compOracle σ) +
       (oracle.phase2 b ans).countQueries (compOracle σ) : ℝ) ≤ C₁ * (n : ℝ) ^ (1 - α)) :
    ∀ (L : List (List (Fin n) × PointBox n)) (ans : List Bool),
      (((collectPhase1M oracle L).countQueries (compOracle σ) +
        (pruneLeavesM oracle L ans).countQueries (compOracle σ) : ℕ) : ℝ) ≤
        (L.length : ℝ) * (C₁ * (n : ℝ) ^ (1 - α)) := by
  intro L
  induction L with
  | nil => intro ans; simp [collectPhase1M, pruneLeavesM]
  | cons hd rest ih =>
    intro ans
    rcases hd with ⟨pts, bb⟩
    simp only [collectPhase1M, pruneLeavesM, FreeM.countQueries_bind, FreeM.countQueries_pure,
      add_zero, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := hcost bb (ans.take oracle.numQueries)
    have h2 := ih (ans.drop oracle.numQueries)
    push_cast at h2 ⊢
    linarith

private theorem box_subbox_of_all_mem {n : ℕ} {σ : Fin n → ColoredPoint} {pts : List (Fin n)}
    {bb : PointBox n} (hbt : bb.IsTightFor σ pts) {B : Box} (hall : ∀ i ∈ pts, B.mem (σ i)) :
    (bb.toBox σ).Subbox B := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := PointBox.toBox_coords hbt
  exact ⟨hx1.symm ▸ (hall _ hbt.1).1, hx2.symm ▸ (hall _ hbt.2.1).2.1,
    hy1.symm ▸ (hall _ hbt.2.2.1).2.2.1, hy2.symm ▸ (hall _ hbt.2.2.2.1).2.2.2⟩

private theorem crosses_boundary_of_in_and_out {n : ℕ} {σ : Fin n → ColoredPoint}
    {pts : List (Fin n)} {B : Box} {a b : Fin n} (ha : a ∈ pts) (hb : b ∈ pts)
    (haIn : B.mem (σ a)) (hbOut : ¬B.mem (σ b)) :
    listCrossesLine σ .x B.xMin pts ∨ listCrossesLine σ .x B.xMax pts ∨
    listCrossesLine σ .y B.yMin pts ∨ listCrossesLine σ .y B.yMax pts := by
  simp only [Box.mem_iff, not_and_or, not_le] at haIn hbOut
  rcases hbOut with hx1 | hx2 | hy1 | hy2
  · left; exact ⟨⟨b, hb, hx1.le⟩, ⟨a, ha, haIn.1⟩⟩
  · right; left; exact ⟨⟨a, ha, haIn.2.1⟩, ⟨b, hb, hx2.le⟩⟩
  · right; right; left; exact ⟨⟨b, hb, hy1.le⟩, ⟨a, ha, haIn.2.2.1⟩⟩
  · right; right; right; exact ⟨⟨a, ha, haIn.2.2.2⟩, ⟨b, hb, hy2.le⟩⟩

private theorem mainAlgoRoundM_spec {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {oracle : BoxSafetyOracle n} {α C₁ : ℝ} (hval : oracle.IsValid σ S α C₁)
    (d : Fin n) (depth : ℕ) {Q : List (Fin n)} (hnd : Q.Nodup)
    (hconf : ConformsWith (listPts σ Q) S) :
    let prog := mainAlgoRoundM (fun i ↦ (σ i).color) oracle d depth Q
    let Q' := prog.eval (compOracle σ)
    Q'.Nodup ∧
    ConformsWith (listPts σ Q') S ∧
    (∀ i, i ∈ Q' → i ∈ Q) ∧
    (∀ (A : Finset ColoredPoint) (B : Box), (∀ p ∈ A, B.mem p) → IsSafe S B →
      (Q'.filter (fun i ↦ by classical exact decide (σ i ∈ A))).length ≤
        4 * 2 ^ ((depth + 1) / 2) * ((Q.length + 2 ^ depth - 1) / 2 ^ depth)) ∧
    ((prog.countQueries (compOracle σ) : ℝ) ≤
      126 * (Q.length : ℝ) * ((depth : ℝ) + 1) +
      10 * (Q.length : ℝ) * ((Nat.log 2 (oracle.numQueries * 2 ^ depth + 2) : ℝ) + 1) +
      50 * ((oracle.numQueries * 2 ^ depth + 1 : ℕ) : ℝ) ^ 3 +
      ((2 ^ depth : ℕ) : ℝ) * (C₁ * (n : ℝ) ^ (1 - α))) := by
  classical
  dsimp only
  simp only [mainAlgoRoundM, FreeM.eval_bind, FreeM.countQueries_bind]
  have hkd := partitionKDDepthM_spec hgp hperm d depth .x Q hnd
  dsimp only at hkd
  set L := (partitionKDDepthM d depth .x Q).eval (compOracle σ)
  have hcol := collectPhase1M_eval σ oracle oracle.numQueries hval.1 L
  set allQs := (collectPhase1M oracle L).eval (compOracle σ)
  have hans_eq :
      (batchRangeEmptinessM (fun i ↦ (σ i).color) Q allQs).eval (compOracle σ) =
        allQs.map (fun q ↦ decide (∃ i : Fin n, σ i ∈ listPts σ Q ∧ q.contains σ i)) := by
    refine List.ext_getElem (by rw [batchRangeEmptinessM_length, List.length_map])
      fun j hj1 hj2 ↦ ?_
    rw [List.getElem_map, Bool.eq_iff_iff,
      batchRangeEmptinessM_spec σ Q allQs j (by simpa using hj2)]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨p, hpQ, hc⟩; exact ⟨p, (mem_listPts σ Q _).mpr ⟨p, hpQ, rfl⟩, hc⟩
    · rintro ⟨p, hpMem, hc⟩
      obtain ⟨p', hp'Q, hpeq⟩ := (mem_listPts σ Q _).mp hpMem
      have hpp : p' = p := hperm.1 hpeq
      subst hpp
      exact ⟨p', hp'Q, hc⟩
  rw [hans_eq, hcol.1]
  have hpr := pruneLeavesM_spec hgp hval hconf L
    (fun p hp ↦ ⟨(hkd.1 p hp).1, (hkd.1 p hp).2.1, (hkd.1 p hp).2.2.1⟩)
    hkd.2.1 (fun i hi ↦ (hkd.2.2.1 i).mp hi)
  dsimp only at hpr
  set Q' := (pruneLeavesM oracle L ((L.flatMap fun p ↦
    (oracle.phase1 p.2).eval (compOracle σ)).map fun q ↦
      decide (∃ i : Fin n, σ i ∈ listPts σ Q ∧ q.contains σ i))).eval (compOracle σ)
  have hsubQ : ∀ i, i ∈ Q' → i ∈ Q := fun i hi ↦ by
    obtain ⟨p, hpL, hip, _⟩ := (hpr.2 i).mp hi
    exact (hkd.2.2.1 i).mp (List.mem_flatMap.mpr ⟨p, hpL, hip⟩)
  have hconf' : ConformsWith (listPts σ Q') S := by
    refine ⟨fun q hq ↦ hconf.1 ((mem_listPts σ Q _).mpr ?_), fun q hqPart ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := (mem_listPts σ Q' q).mp hq
      exact ⟨i, hsubQ i hi, rfl⟩
    · have hqQ : q ∈ listPts σ Q := hconf.2 q hqPart
      obtain ⟨i, hiQ, rfl⟩ := (mem_listPts σ Q q).mp hqQ
      obtain ⟨p, hpL, hip⟩ := List.mem_flatMap.mp ((hkd.2.2.1 i).mpr hiQ)
      have hns : ¬IsSafe S (p.2.toBox σ) := fun hsafe ↦
        lemma_safe hgp (hperm.mem i)
          ((PointBox.mem_toBox_iff (hkd.1 p hpL).2.2.1 _).mpr ((hkd.1 p hpL).2.2.1.2.2.2.2 i hip))
          hsafe hqPart
      exact (mem_listPts σ Q' _).mpr ⟨i, (hpr.2 i).mpr ⟨p, hpL, hip, hns⟩, rfl⟩
  refine ⟨hpr.1, hconf', hsubQ, fun A B hAB hBsafe ↦ ?_, ?_⟩
  · let badL := L.filter (fun p ↦
      decide (listCrossesLine σ .x B.xMin p.1 ∨ listCrossesLine σ .x B.xMax p.1 ∨
              listCrossesLine σ .y B.yMin p.1 ∨ listCrossesLine σ .y B.yMax p.1))
    have hsub_bad : ∀ i ∈ Q'.filter (fun i ↦ decide (σ i ∈ A)), i ∈ badL.flatMap Prod.fst := by
      intro i hi
      rw [List.mem_filter] at hi
      have hiA : σ i ∈ A := of_decide_eq_true hi.2
      obtain ⟨p, hpL, hip, hns⟩ := (hpr.2 i).mp hi.1
      have hnotAll : ¬∀ k ∈ p.1, B.mem (σ k) := fun hall ↦
        hns (obs_subbox (box_subbox_of_all_mem (hkd.1 p hpL).2.2.1 hall) hBsafe)
      push Not at hnotAll
      obtain ⟨k, hk, hkOut⟩ := hnotAll
      have hcross := crosses_boundary_of_in_and_out hip hk (hAB _ hiA) hkOut
      exact List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hpL, decide_eq_true hcross⟩, hip⟩
    have hndF : (Q'.filter (fun i ↦ decide (σ i ∈ A))).Nodup := hpr.1.filter _
    have hcard_le : (Q'.filter (fun i ↦ decide (σ i ∈ A))).length ≤
        (badL.flatMap Prod.fst).length := by
      have hfin : (Q'.filter (fun i ↦ decide (σ i ∈ A))).toFinset ⊆
          (badL.flatMap Prod.fst).toFinset :=
        fun i hi ↦ List.mem_toFinset.mpr (hsub_bad i (List.mem_toFinset.mp hi))
      have h1 := Finset.card_le_card hfin
      rw [List.toFinset_card_of_nodup hndF] at h1
      exact le_trans h1 (List.toFinset_card_le _)
    have hflat_le : (badL.flatMap Prod.fst).length ≤
        badL.length * ((Q.length + 2 ^ depth - 1) / 2 ^ depth) := by
      rw [List.length_flatMap]
      have hsum_le : ∀ (xs : List (List (Fin n) × PointBox n)) (M : ℕ),
          (∀ p ∈ xs, p.1.length ≤ M) → (xs.map (fun p ↦ p.1.length)).sum ≤ xs.length * M := by
        intro xs M
        induction xs with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hmap
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hmap x List.mem_cons_self
          have h2 := ih fun p hp ↦ hmap p (List.mem_cons_of_mem _ hp)
          have : (xs.length + 1) * M = M + xs.length * M := by ring
          omega
      exact hsum_le badL _ fun p hp ↦ (hkd.1 p (List.mem_filter.mp hp).1).2.2.2
    have hbad_le : badL.length ≤ 4 * 2 ^ ((depth + 1) / 2) := by
      have hfilt_or : ∀ (P₁ P₂ : List (Fin n) × PointBox n → Bool) (xs : List _),
          (xs.filter (fun x ↦ P₁ x || P₂ x)).length ≤
            (xs.filter P₁).length + (xs.filter P₂).length := by
        intro P₁ P₂ xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons]
          cases P₁ x <;> cases P₂ x <;> simp <;> omega
      have hEq : badL = L.filter (fun p ↦
          (decide (listCrossesLine σ .x B.xMin p.1) || decide (listCrossesLine σ .x B.xMax p.1)) ||
          (decide (listCrossesLine σ .y B.yMin p.1) ||
            decide (listCrossesLine σ .y B.yMax p.1))) := by
        dsimp only [badL]
        congr 1; funext p
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.or_eq_true, or_assoc]
      rw [hEq]
      have h1 := hfilt_or
        (fun p ↦ decide (listCrossesLine σ .x B.xMin p.1) ||
          decide (listCrossesLine σ .x B.xMax p.1))
        (fun p ↦ decide (listCrossesLine σ .y B.yMin p.1) ||
          decide (listCrossesLine σ .y B.yMax p.1))
        L
      have h2 := hfilt_or (fun p ↦ decide (listCrossesLine σ .x B.xMin p.1))
        (fun p ↦ decide (listCrossesLine σ .x B.xMax p.1)) L
      have h3 := hfilt_or (fun p ↦ decide (listCrossesLine σ .y B.yMin p.1))
        (fun p ↦ decide (listCrossesLine σ .y B.yMax p.1)) L
      have hx1 := hkd.2.2.2.2 .x B.xMin
      have hx2 := hkd.2.2.2.2 .x B.xMax
      have hy1 := hkd.2.2.2.2 .y B.yMin
      have hy2 := hkd.2.2.2.2 .y B.yMax
      simp only [↓reduceIte, reduceCtorEq] at hx1 hx2 hy1 hy2
      have hpow_le : 2 ^ (depth / 2) ≤ 2 ^ ((depth + 1) / 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact le_trans (le_trans hcard_le hflat_le) (Nat.mul_le_mul_right _ hbad_le)
  · have hqKD : ((partitionKDDepthM d depth .x Q).countQueries (compOracle σ) : ℝ) ≤
        126 * (Q.length : ℝ) * ((depth : ℝ) + 1) := by
      have h0 := partitionKDDepthM_countQueries_le hgp hperm d depth .x Q hnd
      have h1 : 122 * Q.length * depth + 4 * Q.length ≤ 126 * Q.length * (depth + 1) := by nlinarith
      exact_mod_cast le_trans h0 h1
    have hqBatch : ((batchRangeEmptinessM (fun i ↦ (σ i).color) Q allQs).countQueries
        (compOracle σ) : ℝ) ≤
        10 * (Q.length : ℝ) * ((Nat.log 2 (oracle.numQueries * 2 ^ depth + 2) : ℝ) + 1) +
        50 * ((oracle.numQueries * 2 ^ depth + 1 : ℕ) : ℝ) ^ 3 := by
      have h0 := batchRangeEmptinessM_countQueries_le (fun i ↦ (σ i).color) σ Q allQs
      have hallLen : allQs.length ≤ oracle.numQueries * 2 ^ depth := by
        rw [hcol.2, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hkd.2.2.2.1
      have hlog : Nat.log 2 (allQs.length + 2) ≤ Nat.log 2 (oracle.numQueries * 2 ^ depth + 2) :=
        Nat.log_mono_right (by omega)
      have hcub : (allQs.length + 1) ^ 3 ≤ (oracle.numQueries * 2 ^ depth + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have hnat : (batchRangeEmptinessM (fun i ↦ (σ i).color) Q allQs).countQueries
          (compOracle σ) ≤
          10 * Q.length * (Nat.log 2 (oracle.numQueries * 2 ^ depth + 2) + 1) +
          50 * (oracle.numQueries * 2 ^ depth + 1) ^ 3 := by
        have hmul := Nat.mul_le_mul_left (10 * Q.length) (Nat.add_le_add_right hlog 1)
        omega
      exact_mod_cast hnat
    have hqCP : (((collectPhase1M oracle L).countQueries (compOracle σ) +
        (pruneLeavesM oracle L ((batchRangeEmptinessM (fun i ↦ (σ i).color) Q allQs).eval
          (compOracle σ))).countQueries (compOracle σ) : ℕ) : ℝ) ≤
        ((2 ^ depth : ℕ) : ℝ) * (C₁ * (n : ℝ) ^ (1 - α)) := by
      have h0 := collect_and_prune_countQueries_le σ oracle α C₁ hval.2.2 L
        ((batchRangeEmptinessM (fun i ↦ (σ i).color) Q allQs).eval (compOracle σ))
      have hLle : (L.length : ℝ) ≤ ((2 ^ depth : ℕ) : ℝ) := by exact_mod_cast hkd.2.2.2.1
      have hC0 : 0 ≤ C₁ * (n : ℝ) ^ (1 - α) := by
        have h00 := hval.2.2 ⟨d, d, d, d⟩ []
        have hnn : (0 : ℝ) ≤ ((oracle.phase1 ⟨d, d, d, d⟩).countQueries (compOracle σ) +
          (oracle.phase2 ⟨d, d, d, d⟩ []).countQueries (compOracle σ) : ℝ) := by positivity
        linarith
      exact le_trans h0 (mul_le_mul_of_nonneg_right hLle hC0)
    rw [hcol.1] at hqBatch
    rw [hans_eq, hcol.1] at hqCP
    push_cast at hqBatch hqCP ⊢
    linarith

/-! ### Elementary summation lemmas for Algorithm 1 analysis (`main.tex:405-419`) -/

private theorem two_pow_two_pow_sum_le :
    ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), (2 ^ (2 ^ j) : ℕ)) ≤ 2 * 2 ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsq : 2 ^ (2 ^ (k + 1)) = (2 ^ (2 ^ k)) * (2 ^ (2 ^ k)) := by
      rw [← pow_add, pow_succ]; ring_nf
    have hge2 : 2 ≤ 2 ^ (2 ^ k) := Nat.le_self_pow (Nat.two_pow_pos k).ne' 2
    have h2le : 2 * 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ (k + 1)) := by
      rw [hsq]; exact Nat.mul_le_mul_right _ hge2
    omega

private theorem two_pow_two_pow_cube_sum_le :
    ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), (2 ^ (2 ^ j) : ℕ) ^ 3) ≤ 2 * (2 ^ (2 ^ k)) ^ 3 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsq : (2 ^ (2 ^ (k + 1))) ^ 3 = (2 ^ (2 ^ k)) ^ 3 * (2 ^ (2 ^ k)) ^ 3 := by
      rw [← mul_pow, ← pow_add, pow_succ]; ring_nf
    have hge2 : 2 ≤ (2 ^ (2 ^ k)) ^ 3 :=
      le_trans (by norm_num : 2 ≤ 2 ^ 3)
        (Nat.pow_le_pow_left (Nat.le_self_pow (Nat.two_pow_pos k).ne' 2) 3)
    have h2le : 2 * (2 ^ (2 ^ k)) ^ 3 ≤ (2 ^ (2 ^ (k + 1))) ^ 3 := by
      rw [hsq]; exact Nat.mul_le_mul_right _ hge2
    omega

private theorem geom_half_sum_le (M : ℕ) :
    (∑ t ∈ Finset.range M, (2 : ℝ) / (2 : ℝ) ^ t) ≤ 4 := by
  have h : (∑ t ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ t) = 2 - 2 / (2 : ℝ) ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpos : (2 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [hpos]
      ring
  have h2 : (∑ t ∈ Finset.range M, (2 : ℝ) / (2 : ℝ) ^ t) =
      2 * (∑ t ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [h2, h]
  have hnn : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ M := by positivity
  linarith

private theorem two_pow_ge_two_mul : ∀ t : ℕ, 1 ≤ t → 2 * t ≤ 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | hpos
    · norm_num
    · have := ih hpos; rw [pow_succ]; omega

private theorem tail_ratio_le {u t : ℕ} (hu : 1 ≤ u) :
    (2 : ℝ) ^ t / (2 : ℝ) ^ (u * (2 ^ t - 1)) ≤ 2 / (2 : ℝ) ^ t := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · norm_num
  · have h1 : 2 * t - 1 ≤ u * (2 ^ t - 1) := by
      have h2t := two_pow_ge_two_mul t ht
      have hsub : 2 * t - 1 ≤ 2 ^ t - 1 := by omega
      calc 2 * t - 1 ≤ 1 * (2 ^ t - 1) := by omega
        _ ≤ u * (2 ^ t - 1) := Nat.mul_le_mul_right _ hu
    have hpow : (2 : ℝ) ^ (2 * t - 1) ≤ (2 : ℝ) ^ (u * (2 ^ t - 1)) :=
      pow_le_pow_right₀ (by norm_num) h1
    have hmul : (2 : ℝ) ^ t * (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (2 * t - 1) := by
      rw [← pow_add, ← pow_succ']
      congr 1; omega
    rw [hmul]
    linarith

private theorem single_part_sum_le {n k J : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : ℕ → ℝ) (h0 : ∀ j, a j ≤ (k : ℝ))
    (h2 : ∀ m, m + 2 ≤ J → a (m + 2) ≤ 8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ m)) :
    (∑ j ∈ Finset.range (J + 1), a j * (2 : ℝ) ^ j) ≤
      267 * (k : ℝ) * (Real.logb 2 ((n : ℝ) / (k : ℝ)) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hdiv_ge1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hkn)
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) := Real.logb_nonneg (by norm_num) hdiv_ge1
  set L := Nat.log 2 (n / k)
  have hL_le_log : (L : ℝ) ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) := by
    have h1 : 1 ≤ n / k := Nat.div_pos hkn hk
    have h2 : (2 ^ L : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      have hnat : 2 ^ L ≤ n / k := Nat.pow_log_le_self 2 (by omega)
      have hmul : 2 ^ L * k ≤ n := le_trans (Nat.mul_le_mul_right k hnat) (Nat.div_mul_le_self n k)
      rw [le_div_iff₀ hk_pos]
      exact_mod_cast hmul
    rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos hn_pos hk_pos), Real.rpow_natCast]
    exact h2
  have hn_lt_pow : (n : ℝ) < (k : ℝ) * (2 : ℝ) ^ (L + 1) := by
    have hlt : n / k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (n / k)
    have hnat : n < k * 2 ^ (L + 1) := by
      have hdiv := Nat.div_add_mod n k
      have hmod := Nat.mod_lt n hk
      have h1 : n / k + 1 ≤ 2 ^ (L + 1) := hlt
      have h2 : k * (n / k + 1) ≤ k * 2 ^ (L + 1) := Nat.mul_le_mul_left k h1
      nlinarith
    exact_mod_cast hnat
  set m₀ := Nat.clog 2 (L + 1)
  have hu_ge : L + 1 ≤ 2 ^ m₀ := Nat.le_pow_clog (by decide) (L + 1)
  have hu_le : (2 ^ m₀ : ℕ) ≤ 2 * (L + 1) := by
    rcases Nat.eq_zero_or_pos m₀ with hm0 | hm0
    · rw [hm0]; norm_num; omega
    · have hlt : 2 ^ (m₀ - 1) < L + 1 := by
        by_contra hge; push Not at hge
        have := Nat.clog_le_of_le_pow hge
        omega
      have heq : 2 ^ m₀ = 2 * 2 ^ (m₀ - 1) := by
        conv_lhs => rw [show m₀ = (m₀ - 1) + 1 by omega, pow_succ]
        ring
      omega
  have hu_leR : ((2 ^ m₀ : ℕ) : ℝ) ≤ 2 * (Real.logb 2 ((n : ℝ) / (k : ℝ)) + 1) := by
    have : ((2 ^ m₀ : ℕ) : ℝ) ≤ 2 * ((L : ℝ) + 1) := by exact_mod_cast hu_le
    linarith
  rcases lt_or_ge J 2 with hJ2 | hJ2
  · rcases Nat.eq_zero_or_pos J with rfl | hJ1
    · simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one]
      nlinarith [h0 0]
    · have hJeq : J = 1 := by omega
      subst hJeq
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one]
      nlinarith [h0 0, h0 1]
  · have hsplit : (∑ j ∈ Finset.range (J + 1), a j * (2 : ℝ) ^ j) =
        a 0 * 1 + a 1 * 2 +
        ∑ m ∈ Finset.range (J - 1), a (m + 2) * (2 : ℝ) ^ (m + 2) := by
      have hEq : J + 1 = 2 + (J - 1) := by omega
      rw [hEq, Finset.sum_range_add]
      have h2s : (∑ x ∈ Finset.range 2, a x * (2 : ℝ) ^ x) = a 0 * 1 + a 1 * 2 := by
        simp [Finset.sum_range_succ]
      rw [h2s]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ by rw [add_comm 2 m]
    rw [hsplit]
    have htail_split :
        (∑ m ∈ Finset.range (J - 1), a (m + 2) * (2 : ℝ) ^ (m + 2)) ≤
          4 * (∑ m ∈ Finset.range m₀, (k : ℝ) * (2 : ℝ) ^ m) +
          4 * (∑ t ∈ Finset.range (J - 1),
            (8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + t))) * (2 : ℝ) ^ (m₀ + t)) := by
      have hstep : ∀ m ∈ Finset.range (J - 1),
          a (m + 2) * (2 : ℝ) ^ (m + 2) ≤
            (if m < m₀ then 4 * ((k : ℝ) * (2 : ℝ) ^ m)
             else 4 * ((8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + (m - m₀)))) *
               (2 : ℝ) ^ (m₀ + (m - m₀)))) := by
        intro m hm
        have hmJ : m + 2 ≤ J := by rw [Finset.mem_range] at hm; omega
        have hpow : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by rw [pow_add]; ring
        by_cases hlt : m < m₀
        · simp only [hlt, ↓reduceIte, hpow]
          have h1 := h0 (m + 2)
          have hp0 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
          nlinarith
        · simp only [hlt, ↓reduceIte, hpow]
          have hmEq : m₀ + (m - m₀) = m := by omega
          rw [hmEq]
          have h1 := h2 m hmJ
          have hp0 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
          nlinarith
      calc (∑ m ∈ Finset.range (J - 1), a (m + 2) * (2 : ℝ) ^ (m + 2))
          ≤ ∑ m ∈ Finset.range (J - 1),
              (if m < m₀ then 4 * ((k : ℝ) * (2 : ℝ) ^ m)
               else 4 * ((8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + (m - m₀)))) *
                 (2 : ℝ) ^ (m₀ + (m - m₀)))) := Finset.sum_le_sum hstep
        _ = (∑ m ∈ (Finset.range (J - 1)).filter (· < m₀), 4 * ((k : ℝ) * (2 : ℝ) ^ m)) +
            (∑ m ∈ (Finset.range (J - 1)).filter (fun m ↦ ¬m < m₀),
              4 * ((8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + (m - m₀)))) *
                (2 : ℝ) ^ (m₀ + (m - m₀)))) := by
              rw [Finset.sum_ite]
        _ ≤ (∑ m ∈ Finset.range m₀, 4 * ((k : ℝ) * (2 : ℝ) ^ m)) +
            (∑ t ∈ Finset.range (J - 1),
              4 * ((8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + t))) * (2 : ℝ) ^ (m₀ + t))) := by
              refine add_le_add ?_ ?_
              · refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_)
                  (fun _ _ _ ↦ by positivity)
                rw [Finset.mem_filter] at hm; exact Finset.mem_range.mpr hm.2
              · have hinj : Finset.sum ((Finset.range (J - 1)).filter (fun m ↦ ¬m < m₀))
                    (fun m ↦ 4 * ((8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + (m - m₀)))) *
                      (2 : ℝ) ^ (m₀ + (m - m₀)))) =
                    Finset.sum (((Finset.range (J - 1)).filter (fun m ↦ ¬m < m₀)).image (· - m₀))
                    (fun t ↦ 4 * ((8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + t))) *
                      (2 : ℝ) ^ (m₀ + t))) := by
                  symm
                  refine Finset.sum_image fun x hx y hy hxy ↦ ?_
                  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
                  omega
                rw [hinj]
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_)
                  (fun _ _ _ ↦ by positivity)
                rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
                rw [Finset.mem_filter, Finset.mem_range] at hm
                exact Finset.mem_range.mpr (by omega)
        _ = 4 * (∑ m ∈ Finset.range m₀, (k : ℝ) * (2 : ℝ) ^ m) +
            4 * (∑ t ∈ Finset.range (J - 1),
              (8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + t))) * (2 : ℝ) ^ (m₀ + t)) := by
              simp only [Finset.mul_sum]
    have hhead : (∑ m ∈ Finset.range m₀, (k : ℝ) * (2 : ℝ) ^ m) ≤ (k : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by
      rw [← Finset.mul_sum]
      have hgeom : (∑ m ∈ Finset.range m₀, (2 : ℝ) ^ m) = (2 : ℝ) ^ m₀ - 1 := by
        induction m₀ with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      rw [hgeom]
      have hcast : ((2 ^ m₀ : ℕ) : ℝ) = (2 : ℝ) ^ m₀ := by norm_cast
      rw [hcast]
      nlinarith
    have htail : (∑ t ∈ Finset.range (J - 1),
        (8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + t))) * (2 : ℝ) ^ (m₀ + t)) ≤
        32 * (k : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by
      set u := 2 ^ m₀
      have hu_pos : 1 ≤ u := Nat.one_le_two_pow
      have hnk : (n : ℝ) / (2 : ℝ) ^ u ≤ (k : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hpow_le : (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ u :=
          pow_le_pow_right₀ (by norm_num) hu_ge
        nlinarith
      have hterm : ∀ t ∈ Finset.range (J - 1),
          (8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + t))) * (2 : ℝ) ^ (m₀ + t) ≤
            8 * (k : ℝ) * (u : ℝ) * ((2 : ℝ) / (2 : ℝ) ^ t) := by
        intro t _
        have hpow_eq : 2 ^ (m₀ + t) = u + u * (2 ^ t - 1) := by
          rw [pow_add]
          have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
          calc u * 2 ^ t = u * (1 + (2 ^ t - 1)) := by congr 1; omega
            _ = u + u * (2 ^ t - 1) := by ring
        have hcastU : (u : ℝ) = (2 : ℝ) ^ m₀ := by norm_cast
        have hrew : (8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + t))) * (2 : ℝ) ^ (m₀ + t) =
            8 * ((n : ℝ) / (2 : ℝ) ^ u) * (u : ℝ) *
              ((2 : ℝ) ^ t / (2 : ℝ) ^ (u * (2 ^ t - 1))) := by
          rw [hpow_eq, pow_add (2 : ℝ) u _, pow_add (2 : ℝ) m₀ t, ← hcastU]
          ring
        rw [hrew]
        have htr := tail_ratio_le (t := t) hu_pos
        have h1 : 8 * ((n : ℝ) / (2 : ℝ) ^ u) * (u : ℝ) ≤ 8 * (k : ℝ) * (u : ℝ) := by
          have : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
          nlinarith
        have h2 : 0 ≤ (2 : ℝ) ^ t / (2 : ℝ) ^ (u * (2 ^ t - 1)) := by positivity
        have h3 : 0 ≤ 8 * (k : ℝ) * (u : ℝ) := by positivity
        calc 8 * ((n : ℝ) / (2 : ℝ) ^ u) * (u : ℝ) * ((2 : ℝ) ^ t / (2 : ℝ) ^ (u * (2 ^ t - 1)))
            ≤ 8 * (k : ℝ) * (u : ℝ) * ((2 : ℝ) ^ t / (2 : ℝ) ^ (u * (2 ^ t - 1))) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ ≤ 8 * (k : ℝ) * (u : ℝ) * (2 / (2 : ℝ) ^ t) :=
              mul_le_mul_of_nonneg_left htr h3
      calc (∑ t ∈ Finset.range (J - 1),
              (8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m₀ + t))) * (2 : ℝ) ^ (m₀ + t))
          ≤ ∑ t ∈ Finset.range (J - 1), 8 * (k : ℝ) * (u : ℝ) * ((2 : ℝ) / (2 : ℝ) ^ t) :=
              Finset.sum_le_sum hterm
        _ = 8 * (k : ℝ) * (u : ℝ) * (∑ t ∈ Finset.range (J - 1), (2 : ℝ) / (2 : ℝ) ^ t) := by
              rw [← Finset.mul_sum]
        _ ≤ 8 * (k : ℝ) * (u : ℝ) * 4 := by
              have hnn : 0 ≤ 8 * (k : ℝ) * (u : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_left (geom_half_sum_le (J - 1)) hnn
        _ = 32 * (k : ℝ) * (u : ℝ) := by ring
    have ha0 := h0 0
    have ha1 := h0 1
    nlinarith

/-- Double-summation entropy bound (`main.tex:411-418`) extracted as a standalone lemma. -/
private theorem double_sum_entropy_bound {n J : ℕ} (hn : 0 < n) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S)
    (Qof : ℕ → List (Fin n)) (hnd : ∀ j, (Qof j).Nodup)
    (hpow : ∀ r < J, 2 ^ (2 ^ r) ≤ n)
    (hsurv : ∀ j (A : Finset ColoredPoint) (B : Box), 1 ≤ j → (∀ p ∈ A, B.mem p) → IsSafe S B →
      ((Qof j).filter (fun i ↦ by classical exact decide (σ i ∈ A))).length ≤
        4 * 2 ^ ((2 ^ (j - 1) + 1) / 2) * ((n + 2 ^ (2 ^ (j - 1)) - 1) / 2 ^ (2 ^ (j - 1)))) :
    (∑ j ∈ Finset.range (J + 1), ((Qof j).length : ℝ) * (2 : ℝ) ^ j) ≤
      267 * ((n : ℝ) * (structuralEntropy S + 1)) := by
  classical
  obtain ⟨P, hP, hEntEq⟩ := exists_isRespectfulPartition_eq_structuralEntropy S
  have hcardS : S.card = n := hperm.card_eq.symm
  have hlen_sum : ∀ j, ((Qof j).length : ℝ) =
      ∑ A ∈ P, (((Qof j).filter (fun i ↦ decide (σ i ∈ A))).length : ℝ) := by
    intro j
    have hpart_bij : (Qof j).toFinset = P.biUnion (fun A ↦
        ((Qof j).filter (fun i ↦ decide (σ i ∈ A))).toFinset) := by
      ext i
      simp only [List.mem_toFinset, Finset.mem_biUnion, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hi
        have hiS : σ i ∈ S := hperm.mem i
        rw [← hP.1.2.2] at hiS
        obtain ⟨A, hAP, hiA⟩ := Finset.mem_biUnion.mp hiS
        exact ⟨A, hAP, hi, hiA⟩
      · rintro ⟨_, _, hi, _⟩; exact hi
    have hdisj : Set.PairwiseDisjoint (P : Set (Finset ColoredPoint))
        (fun A ↦ ((Qof j).filter (fun i ↦ decide (σ i ∈ A))).toFinset) := by
      intro A hA B hB hAB
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hiA hiB
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hiA hiB
      exact Finset.disjoint_left.mp (hP.1.2.1 hA hB hAB) hiA.2 hiB.2
    have hcard : (Qof j).length =
        ∑ A ∈ P, ((Qof j).filter (fun i ↦ decide (σ i ∈ A))).length := by
      rw [← List.toFinset_card_of_nodup (hnd j), hpart_bij, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun A _ ↦ List.toFinset_card_of_nodup ((hnd j).filter _)
    exact_mod_cast hcard
  have hswap : (∑ j ∈ Finset.range (J + 1), ((Qof j).length : ℝ) * (2 : ℝ) ^ j) =
      ∑ A ∈ P, ∑ j ∈ Finset.range (J + 1),
        (((Qof j).filter (fun i ↦ decide (σ i ∈ A))).length : ℝ) * (2 : ℝ) ^ j := by
    simp_rw [hlen_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap]
  have hperA : ∀ A ∈ P,
      (∑ j ∈ Finset.range (J + 1),
        (((Qof j).filter (fun i ↦ decide (σ i ∈ A))).length : ℝ) * (2 : ℝ) ^ j) ≤
        267 * (A.card : ℝ) * (Real.logb 2 ((n : ℝ) / (A.card : ℝ)) + 1) := by
    intro A hAP
    have hAne : 1 ≤ A.card := (hP.1.1 A hAP).card_pos
    have hAsub : A ⊆ S := fun p hp ↦ hP.1.2.2 ▸ Finset.mem_biUnion.mpr ⟨A, hAP, hp⟩
    have hAle : A.card ≤ n := hcardS ▸ Finset.card_le_card hAsub
    refine single_part_sum_le hAne hAle
      (fun j ↦ (((Qof j).filter (fun i ↦ decide (σ i ∈ A))).length : ℝ)) ?_ ?_
    · intro j
      have hndF := (hnd j).filter (fun i ↦ decide (σ i ∈ A))
      have himg : ((Qof j).filter (fun i ↦ decide (σ i ∈ A))).toFinset.image σ ⊆ A := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
        exact hi.2
      have hcard : ((Qof j).filter (fun i ↦ decide (σ i ∈ A))).length ≤ A.card := by
        rw [← List.toFinset_card_of_nodup hndF, ← Finset.card_image_of_injective _ hperm.1]
        exact Finset.card_le_card himg
      exact_mod_cast hcard
    · intro m hmJ
      have hpow_le_n : 2 ^ (2 ^ (m + 1)) ≤ n := hpow (m + 1) (by omega)
      rcases hP.2 A hAP with hcard1 | ⟨B, _, hAB, hBsafe⟩
      · have hndF := (hnd (m + 2)).filter (fun i ↦ decide (σ i ∈ A))
        have himg : ((Qof (m + 2)).filter (fun i ↦ decide (σ i ∈ A))).toFinset.image σ ⊆ A := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
          exact hi.2
        have hle1 : ((Qof (m + 2)).filter (fun i ↦ decide (σ i ∈ A))).length ≤ 1 := by
          rw [← hcard1, ← List.toFinset_card_of_nodup hndF,
            ← Finset.card_image_of_injective _ hperm.1]
          exact Finset.card_le_card himg
        have h2m_le : (2 : ℝ) ^ (2 ^ m) ≤ (n : ℝ) := by
          have hnat : 2 ^ (2 ^ m) ≤ 2 ^ (2 ^ (m + 1)) :=
            Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
          exact_mod_cast le_trans hnat hpow_le_n
        have hle1R : (((Qof (m + 2)).filter (fun i ↦ decide (σ i ∈ A))).length : ℝ) ≤ 1 := by
          exact_mod_cast hle1
        rw [le_div_iff₀ (by positivity)]
        have h2m_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ m) := by positivity
        nlinarith
      · have hbound := hsurv (m + 2) A B (by omega) hAB hBsafe
        have hsub1 : m + 2 - 1 = m + 1 := by omega
        rw [hsub1] at hbound
        have heven : (2 ^ (m + 1) + 1) / 2 = 2 ^ m := by rw [pow_succ]; omega
        rw [heven] at hbound
        set qnat := (n + 2 ^ (2 ^ (m + 1)) - 1) / 2 ^ (2 ^ (m + 1))
        have hceil_le : (qnat : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1)) := by
          have hnat : qnat ≤ n / 2 ^ (2 ^ (m + 1)) + 1 := by
            have hp := Nat.two_pow_pos (2 ^ (m + 1))
            have hdiv := Nat.div_add_mod n (2 ^ (2 ^ (m + 1)))
            have hmod := Nat.mod_lt n hp
            have hnum : n + 2 ^ (2 ^ (m + 1)) - 1 <
                (n / 2 ^ (2 ^ (m + 1)) + 2) * 2 ^ (2 ^ (m + 1)) := by
              have : (n / 2 ^ (2 ^ (m + 1)) + 2) * 2 ^ (2 ^ (m + 1)) =
                  2 ^ (2 ^ (m + 1)) * (n / 2 ^ (2 ^ (m + 1))) + 2 * 2 ^ (2 ^ (m + 1)) := by ring
              omega
            exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr hnum)
          have hdivR : ((n / 2 ^ (2 ^ (m + 1)) : ℕ) : ℝ) ≤
              (n : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1)) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self n (2 ^ (2 ^ (m + 1)))
          have h1R : (1 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1)) := by
            rw [one_le_div (by positivity)]; exact_mod_cast hpow_le_n
          have hcast : (qnat : ℝ) ≤ ((n / 2 ^ (2 ^ (m + 1)) : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
          have h2eq : 2 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1)) =
              (n : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1)) + (n : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1)) := by ring
          linarith
        have hboundR : (((Qof (m + 2)).filter (fun i ↦ decide (σ i ∈ A))).length : ℝ) ≤
            4 * (2 : ℝ) ^ (2 ^ m) * (qnat : ℝ) := by
          exact_mod_cast hbound
        have hpow_sq : (2 : ℝ) ^ (2 ^ (m + 1)) = (2 : ℝ) ^ (2 ^ m) * (2 : ℝ) ^ (2 ^ m) := by
          rw [← pow_add, pow_succ]; ring_nf
        calc (((Qof (m + 2)).filter (fun i ↦ decide (σ i ∈ A))).length : ℝ)
            ≤ 4 * (2 : ℝ) ^ (2 ^ m) * (2 * (n : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1))) :=
                le_trans hboundR (mul_le_mul_of_nonneg_left hceil_le (by positivity))
          _ = 8 * (n : ℝ) / (2 : ℝ) ^ (2 ^ m) := by
                rw [hpow_sq]
                have hne0 : (2 : ℝ) ^ (2 ^ m) ≠ 0 := by positivity
                field_simp [hne0]
                ring
  have hsum_ent : (∑ A ∈ P, (A.card : ℝ) * (Real.logb 2 ((n : ℝ) / (A.card : ℝ)) + 1)) =
      (n : ℝ) * (structuralEntropy S + 1) := by
    have hcard_sum : (∑ A ∈ P, (A.card : ℝ)) = (n : ℝ) := by
      have hnat : ∑ A ∈ P, A.card = n := by
        change ∑ A ∈ P, (id A).card = n
        rw [← Finset.card_biUnion hP.1.2.1, hP.1.2.2, hcardS]
      exact_mod_cast hnat
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hterm : ∀ A ∈ P,
        (A.card : ℝ) * (Real.logb 2 ((n : ℝ) / (A.card : ℝ)) + 1) =
          (n : ℝ) * (((A.card : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (A.card : ℝ))) +
          (A.card : ℝ) := fun A _ ↦ by field_simp [hn0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcard_sum,
      hEntEq, partitionEntropy_eq_sum, hcardS]
    ring
  calc (∑ A ∈ P, ∑ j ∈ Finset.range (J + 1),
          (((Qof j).filter (fun i ↦ decide (σ i ∈ A))).length : ℝ) * (2 : ℝ) ^ j)
      ≤ ∑ A ∈ P, 267 * (A.card : ℝ) * (Real.logb 2 ((n : ℝ) / (A.card : ℝ)) + 1) :=
          Finset.sum_le_sum hperA
    _ = 267 * ∑ A ∈ P, (A.card : ℝ) * (Real.logb 2 ((n : ℝ) / (A.card : ℝ)) + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ ↦ by ring
    _ = 267 * ((n : ℝ) * (structuralEntropy S + 1)) := by rw [hsum_ent]

/-! ### Theorem `thm:main_algo` (`main.tex:393-420`) -/

/-- **Theorem `thm:main_algo`** (`main.tex:393-420`): Given any valid preprocessed
`BoxSafetyOracle` answering box-safety tests on conforming subsets `S' ⊆ S` in `O(n^{1-α})` steps
plus `K = oracle.numQueries` range-emptiness queries, Algorithm 1 (`mainAlgoM`) reports the exact
set of participating points of `S` in `O(n (H(S) + 1))` comparisons. -/
theorem theorem_main_algo {n : ℕ} (hn : 0 < n) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {oracle : BoxSafetyOracle n} {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 0 ≤ C₁)
    (hval : oracle.IsValid σ S α C₁) :
    let D := max 6 (Nat.ceil (1 / α))
    let prog := mainAlgoM hn (fun i ↦ (σ i).color) oracle D
    (∀ i : Fin n, i ∈ prog.eval (compOracle σ) ↔ ParticipatesIn S (σ i)) ∧
    (prog.countQueries (compOracle σ) : ℝ) ≤
      (267 * ((272 + 10 * (Nat.clog 2 (oracle.numQueries + 2) : ℝ)) + 17 * (D : ℝ)) +
        100 * ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 + 2 * C₁) *
        ((n : ℝ) * (structuralEntropy S + 1)) := by
  classical
  set D := max 6 (Nat.ceil (1 / α))
  have hD6 : 6 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := by omega
  have hD_inv : 1 / (D : ℝ) ≤ α := by
    have h1 : 1 / α ≤ (D : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 6 _)
    have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    rw [div_le_iff₀ hD_rpos]
    have := (div_le_iff₀ hα).mp h1
    linarith
  set J := numRounds D n
  let Qof : ℕ → List (Fin n) := fun j ↦
    (mainAlgoLoopM (fun i ↦ (σ i).color) oracle ⟨0, hn⟩ j (List.finRange n)).eval (compOracle σ)
  have hQ0_pts : listPts σ (List.finRange n) = S := by
    ext p
    simp only [mem_listPts, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact hperm.mem i
    · intro hp
      obtain ⟨i, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hp)
      exact ⟨i, rfl⟩
  have hQ0_conf : ConformsWith (listPts σ (List.finRange n)) S := by
    rw [hQ0_pts]; exact ⟨fun _ h ↦ h, fun p hp ↦ hp.1⟩
  have hloop : ∀ j : ℕ,
      (Qof j).Nodup ∧
      ConformsWith (listPts σ (Qof j)) S ∧
      (∀ (A : Finset ColoredPoint) (B : Box), 1 ≤ j → (∀ p ∈ A, B.mem p) → IsSafe S B →
        ((Qof j).filter (fun i ↦ decide (σ i ∈ A))).length ≤
          4 * 2 ^ ((2 ^ (j - 1) + 1) / 2) * ((n + 2 ^ (2 ^ (j - 1)) - 1) / 2 ^ (2 ^ (j - 1)))) ∧
      (((mainAlgoLoopM (fun i ↦ (σ i).color) oracle ⟨0, hn⟩ j (List.finRange n)).countQueries
          (compOracle σ) : ℝ) ≤
        ∑ r ∈ Finset.range j,
          (126 * ((Qof r).length : ℝ) * ((2 ^ r : ℕ) + 1 : ℝ) +
           10 * ((Qof r).length : ℝ) *
             ((Nat.log 2 (oracle.numQueries * 2 ^ (2 ^ r) + 2) : ℝ) + 1) +
           50 * ((oracle.numQueries * 2 ^ (2 ^ r) + 1 : ℕ) : ℝ) ^ 3 +
           ((2 ^ (2 ^ r) : ℕ) : ℝ) * (C₁ * (n : ℝ) ^ (1 - α)))) := by
    intro j
    induction j with
    | zero =>
      refine ⟨List.nodup_finRange n, hQ0_conf, fun _ _ h1 ↦ by omega, ?_⟩
      simp [mainAlgoLoopM]
    | succ j ih =>
      obtain ⟨ihNd, ihConf, _, ihCost⟩ := ih
      have hQlen : (Qof j).length ≤ n := by
        have hle := ihNd.length_le_card
        simpa [Fintype.card_fin] using hle
      have hround := mainAlgoRoundM_spec hgp hperm hval ⟨0, hn⟩ (2 ^ j) ihNd ihConf
      dsimp only at hround
      have hQsucc : Qof (j + 1) =
          (mainAlgoRoundM (fun i ↦ (σ i).color) oracle ⟨0, hn⟩ (2 ^ j) (Qof j)).eval
            (compOracle σ) := by
        simp [Qof, mainAlgoLoopM, FreeM.eval_bind]
      refine ⟨hQsucc ▸ hround.1, hQsucc ▸ hround.2.1, fun A B _ hAB hBsafe ↦ ?_, ?_⟩
      · rw [hQsucc]
        have h1 := hround.2.2.2.1 A B hAB hBsafe
        have h2 : (Qof j).length + 2 ^ (2 ^ j) - 1 ≤ n + 2 ^ (2 ^ j) - 1 := by omega
        exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.div_le_div_right h2))
      · rw [Finset.sum_range_succ, mainAlgoLoopM, FreeM.countQueries_bind, Nat.cast_add]
        linarith [ihCost, hround.2.2.2.2]
  obtain ⟨hQJ_nd, hQJ_conf, _, hQJ_cost⟩ := hloop J
  have hcorrect : ∀ i : Fin n,
      i ∈ (mainAlgoM hn (fun j ↦ (σ j).color) oracle D).eval (compOracle σ) ↔
        ParticipatesIn S (σ i) := by
    intro i
    simp only [mainAlgoM, FreeM.eval_bind]
    rw [directParticipatingM_spec hgp hperm hQJ_nd i]
    constructor
    · rintro ⟨hiQ, hpart⟩
      exact (obs_conform_participates hgp hQJ_conf
        ((mem_listPts σ (Qof J) _).mpr ⟨i, hiQ, rfl⟩)).mpr hpart
    · intro hpart
      have hiMem : σ i ∈ listPts σ (Qof J) := hQJ_conf.2 (σ i) hpart
      obtain ⟨i', hi'Q, hEq⟩ := (mem_listPts σ (Qof J) _).mp hiMem
      have hiQ : i ∈ Qof J := (hperm.1 hEq) ▸ hi'Q
      exact ⟨hiQ, (obs_conform_participates hgp hQJ_conf hiMem).mp hpart⟩
  refine ⟨hcorrect, ?_⟩
  have hr_pow_le : ∀ r < J, (2 ^ (2 ^ r)) ^ D ≤ n := by
    intro r hr
    by_cases hsmall : Nat.log 2 n < D
    · simp only [J, numRounds, hsmall, ↓reduceIte] at hr; omega
    · simp only [J, numRounds, hsmall, ↓reduceIte] at hr
      have hr_le : r ≤ Nat.log 2 (Nat.log 2 n / D) := by omega
      have hdiv_pos : 0 < Nat.log 2 n / D := Nat.div_pos (not_lt.mp hsmall) hD_pos
      have h2r : 2 ^ r ≤ Nat.log 2 n / D :=
        le_trans (Nat.pow_le_pow_right (by decide) hr_le)
          (Nat.pow_log_le_self 2 hdiv_pos.ne')
      have hmul : 2 ^ r * D ≤ Nat.log 2 n :=
        le_trans (Nat.mul_le_mul_right D h2r) (Nat.div_mul_le_self _ D)
      rw [← pow_mul]
      exact le_trans (Nat.pow_le_pow_right (by decide) hmul) (Nat.pow_log_le_self 2 hn.ne')
  have hclog_le : Nat.clog 2 (Qof J).length ≤ D * 2 ^ J := by
    have hQJ_le : (Qof J).length ≤ n := by simpa [Fintype.card_fin] using hQJ_nd.length_le_card
    have h1 : Nat.clog 2 (Qof J).length ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hQJ_le
    have h2 : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
      · simp
      · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
        exact Nat.clog_le_of_le_pow hlt.le
    have h3 : Nat.log 2 n + 1 ≤ D * 2 ^ J := by
      by_cases hsmall : Nat.log 2 n < D
      · simp only [J, numRounds, hsmall, ↓reduceIte, pow_zero, mul_one]; omega
      · simp only [J, numRounds, hsmall, ↓reduceIte]
        have hlt : Nat.log 2 n / D < 2 ^ (Nat.log 2 (Nat.log 2 n / D) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) _
        have hdiv := Nat.div_add_mod (Nat.log 2 n) D
        have hmod := Nat.mod_lt (Nat.log 2 n) hD_pos
        have hprod : D * (Nat.log 2 n / D + 1) ≤ D * 2 ^ (Nat.log 2 (Nat.log 2 n / D) + 1) :=
          Nat.mul_le_mul_left D hlt
        nlinarith
    omega
  have hdouble := double_sum_entropy_bound hn hperm Qof (fun j ↦ (hloop j).1)
    (fun r hr ↦ le_trans (Nat.le_self_pow hD_pos.ne' _) (hr_pow_le r hr))
    (fun j A B hj hAB hBsafe ↦ (hloop j).2.2.1 A B hj hAB hBsafe)
  have hsub_cube : (∑ r ∈ Finset.range J, ((oracle.numQueries * 2 ^ (2 ^ r) + 1 : ℕ) : ℝ) ^ 3) ≤
      2 * ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) := by
    cases hJ : J with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ k =>
      have hterm : ∀ r ∈ Finset.range (k + 1),
          ((oracle.numQueries * 2 ^ (2 ^ r) + 1 : ℕ) : ℝ) ^ 3 ≤
            ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 * ((2 ^ (2 ^ r) : ℕ) : ℝ) ^ 3 := by
        intro r _
        have h1 : oracle.numQueries * 2 ^ (2 ^ r) + 1 ≤
            (oracle.numQueries + 1) * 2 ^ (2 ^ r) := by
          have : 1 ≤ 2 ^ (2 ^ r) := Nat.one_le_two_pow
          nlinarith
        have h2 : (oracle.numQueries * 2 ^ (2 ^ r) + 1) ^ 3 ≤
            ((oracle.numQueries + 1) * 2 ^ (2 ^ r)) ^ 3 := Nat.pow_le_pow_left h1 3
        rw [mul_pow] at h2
        exact_mod_cast h2
      have hsum := two_pow_two_pow_cube_sum_le k
      have hk_le : (2 ^ (2 ^ k)) ^ 3 ≤ n := by
        have hD := hr_pow_le k (by omega)
        exact le_trans (Nat.pow_le_pow_right (Nat.one_le_two_pow) (by omega : 3 ≤ D)) hD
      have hsumR : (∑ r ∈ Finset.range (k + 1), ((2 ^ (2 ^ r) : ℕ) : ℝ) ^ 3) ≤ 2 * (n : ℝ) := by
        have hnat : (∑ r ∈ Finset.range (k + 1), (2 ^ (2 ^ r)) ^ 3) ≤ 2 * n := by omega
        exact_mod_cast hnat
      calc (∑ r ∈ Finset.range (k + 1), ((oracle.numQueries * 2 ^ (2 ^ r) + 1 : ℕ) : ℝ) ^ 3)
          ≤ ∑ r ∈ Finset.range (k + 1),
              ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 * ((2 ^ (2 ^ r) : ℕ) : ℝ) ^ 3 :=
                Finset.sum_le_sum hterm
        _ = ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 *
              (∑ r ∈ Finset.range (k + 1), ((2 ^ (2 ^ r) : ℕ) : ℝ) ^ 3) := by
                rw [← Finset.mul_sum]
        _ ≤ ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 * (2 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hsumR (by positivity)
        _ = 2 * ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) := by ring
  have hsub_oracle : (∑ r ∈ Finset.range J, ((2 ^ (2 ^ r) : ℕ) : ℝ) * (C₁ * (n : ℝ) ^ (1 - α))) ≤
      2 * C₁ * (n : ℝ) := by
    cases hJ : J with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ k =>
      have hsum := two_pow_two_pow_sum_le k
      have hsumR : (∑ r ∈ Finset.range (k + 1), ((2 ^ (2 ^ r) : ℕ) : ℝ)) ≤
          2 * ((2 ^ (2 ^ k) : ℕ) : ℝ) := by exact_mod_cast hsum
      have hk_rpow : ((2 ^ (2 ^ k) : ℕ) : ℝ) ≤ (n : ℝ) ^ α := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpowD : (((2 ^ (2 ^ k) : ℕ) : ℝ) ^ (D : ℝ)) ≤ (n : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hr_pow_le k (by omega)
        have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
        have hstep1 : ((2 ^ (2 ^ k) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (D : ℝ)) := by
          calc ((2 ^ (2 ^ k) : ℕ) : ℝ)
              = (((2 ^ (2 ^ k) : ℕ) : ℝ) ^ (D : ℝ)) ^ (1 / (D : ℝ)) := by
                  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hD_rpos.ne',
                    Real.rpow_one]
            _ ≤ (n : ℝ) ^ (1 / (D : ℝ)) :=
                  Real.rpow_le_rpow (by positivity) hpowD (by positivity)
        exact le_trans hstep1 (Real.rpow_le_rpow_of_exponent_le hn1 hD_inv)
      have hprod : ((2 ^ (2 ^ k) : ℕ) : ℝ) * (n : ℝ) ^ (1 - α) ≤ (n : ℝ) := by
        calc ((2 ^ (2 ^ k) : ℕ) : ℝ) * (n : ℝ) ^ (1 - α)
            ≤ (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) :=
                mul_le_mul_of_nonneg_right hk_rpow (by positivity)
          _ = (n : ℝ) ^ (α + (1 - α)) := (Real.rpow_add (Nat.cast_pos.mpr hn) _ _).symm
          _ = (n : ℝ) := by ring_nf; exact Real.rpow_one _
      rw [← Finset.sum_mul]
      calc (∑ r ∈ Finset.range (k + 1), ((2 ^ (2 ^ r) : ℕ) : ℝ)) * (C₁ * (n : ℝ) ^ (1 - α))
          ≤ (2 * ((2 ^ (2 ^ k) : ℕ) : ℝ)) * (C₁ * (n : ℝ) ^ (1 - α)) :=
              mul_le_mul_of_nonneg_right hsumR (by positivity)
        _ = 2 * C₁ * (((2 ^ (2 ^ k) : ℕ) : ℝ) * (n : ℝ) ^ (1 - α)) := by ring
        _ ≤ 2 * C₁ * (n : ℝ) := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hper_r : ∀ r ∈ Finset.range J,
      126 * ((Qof r).length : ℝ) * ((2 ^ r : ℕ) + 1 : ℝ) +
      10 * ((Qof r).length : ℝ) * ((Nat.log 2 (oracle.numQueries * 2 ^ (2 ^ r) + 2) : ℝ) + 1) ≤
        (272 + 10 * (Nat.clog 2 (oracle.numQueries + 2) : ℝ)) *
          (((Qof r).length : ℝ) * (2 : ℝ) ^ r) := by
    intro r _
    have hlog_le : Nat.log 2 (oracle.numQueries * 2 ^ (2 ^ r) + 2) ≤
        Nat.clog 2 (oracle.numQueries + 2) + 2 ^ r := by
      have h1 : oracle.numQueries * 2 ^ (2 ^ r) + 2 ≤
          (oracle.numQueries + 2) * 2 ^ (2 ^ r) := by
        have : 1 ≤ 2 ^ (2 ^ r) := Nat.one_le_two_pow
        nlinarith
      have h2 : (oracle.numQueries + 2) * 2 ^ (2 ^ r) ≤
          2 ^ (Nat.clog 2 (oracle.numQueries + 2)) * 2 ^ (2 ^ r) :=
        Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
      rw [← pow_add] at h2
      have hlt : oracle.numQueries * 2 ^ (2 ^ r) + 2 <
          2 ^ (Nat.clog 2 (oracle.numQueries + 2) + 2 ^ r + 1) := by
        have hpos : 0 < 2 ^ (Nat.clog 2 (oracle.numQueries + 2) + 2 ^ r) := Nat.two_pow_pos _
        rw [pow_succ]; omega
      have := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
      omega
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ r)
    have hlogR : (Nat.log 2 (oracle.numQueries * 2 ^ (2 ^ r) + 2) : ℝ) + 1 ≤
        (Nat.clog 2 (oracle.numQueries + 2) : ℝ) * (2 : ℝ) ^ r + 2 * (2 : ℝ) ^ r := by
      have h0 : (Nat.log 2 (oracle.numQueries * 2 ^ (2 ^ r) + 2) : ℝ) ≤
          (Nat.clog 2 (oracle.numQueries + 2) : ℝ) + (2 : ℝ) ^ r := by exact_mod_cast hlog_le
      have hclog0 : (0 : ℝ) ≤ (Nat.clog 2 (oracle.numQueries + 2) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2r_cast : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by norm_cast
    have hQ0 : (0 : ℝ) ≤ ((Qof r).length : ℝ) := Nat.cast_nonneg _
    rw [h2r_cast]
    nlinarith
  have hloop_bound :
      ((mainAlgoLoopM (fun i ↦ (σ i).color) oracle ⟨0, hn⟩ J (List.finRange n)).countQueries
        (compOracle σ) : ℝ) ≤
      (272 + 10 * (Nat.clog 2 (oracle.numQueries + 2) : ℝ)) *
        (∑ r ∈ Finset.range J, ((Qof r).length : ℝ) * (2 : ℝ) ^ r) +
      100 * ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) +
      2 * C₁ * (n : ℝ) := by
    have hsplit_sum :
        (∑ r ∈ Finset.range J,
          (126 * ((Qof r).length : ℝ) * ((2 ^ r : ℕ) + 1 : ℝ) +
           10 * ((Qof r).length : ℝ) *
             ((Nat.log 2 (oracle.numQueries * 2 ^ (2 ^ r) + 2) : ℝ) + 1) +
           50 * ((oracle.numQueries * 2 ^ (2 ^ r) + 1 : ℕ) : ℝ) ^ 3 +
           ((2 ^ (2 ^ r) : ℕ) : ℝ) * (C₁ * (n : ℝ) ^ (1 - α)))) =
        (∑ r ∈ Finset.range J,
          (126 * ((Qof r).length : ℝ) * ((2 ^ r : ℕ) + 1 : ℝ) +
           10 * ((Qof r).length : ℝ) *
             ((Nat.log 2 (oracle.numQueries * 2 ^ (2 ^ r) + 2) : ℝ) + 1))) +
        50 * (∑ r ∈ Finset.range J, ((oracle.numQueries * 2 ^ (2 ^ r) + 1 : ℕ) : ℝ) ^ 3) +
        (∑ r ∈ Finset.range J, ((2 ^ (2 ^ r) : ℕ) : ℝ) * (C₁ * (n : ℝ) ^ (1 - α))) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have hlin : (∑ r ∈ Finset.range J,
          (126 * ((Qof r).length : ℝ) * ((2 ^ r : ℕ) + 1 : ℝ) +
           10 * ((Qof r).length : ℝ) *
             ((Nat.log 2 (oracle.numQueries * 2 ^ (2 ^ r) + 2) : ℝ) + 1))) ≤
        (272 + 10 * (Nat.clog 2 (oracle.numQueries + 2) : ℝ)) *
          (∑ r ∈ Finset.range J, ((Qof r).length : ℝ) * (2 : ℝ) ^ r) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hper_r
    rw [hsplit_sum] at hQJ_cost
    linarith
  have hdir : ((directParticipatingM (fun i ↦ (σ i).color) (Qof J)).countQueries
      (compOracle σ) : ℝ) ≤ 17 * (D : ℝ) * (((Qof J).length : ℝ) * (2 : ℝ) ^ J) := by
    have h0 := directParticipatingM_countQueries_le hgp hperm hQJ_nd
    have h1 : 17 * (Qof J).length * Nat.clog 2 (Qof J).length ≤
        17 * D * ((Qof J).length * 2 ^ J) := by
      have := Nat.mul_le_mul_left (17 * (Qof J).length) hclog_le
      calc 17 * (Qof J).length * Nat.clog 2 (Qof J).length
          ≤ 17 * (Qof J).length * (D * 2 ^ J) := this
        _ = 17 * D * ((Qof J).length * 2 ^ J) := by ring
    exact_mod_cast le_trans h0 h1
  have hsum_sub : (∑ r ∈ Finset.range J, ((Qof r).length : ℝ) * (2 : ℝ) ^ r) ≤
      (∑ j ∈ Finset.range (J + 1), ((Qof j).length : ℝ) * (2 : ℝ) ^ j) := by
    rw [Finset.sum_range_succ]
    have : (0 : ℝ) ≤ ((Qof J).length : ℝ) * (2 : ℝ) ^ J := by positivity
    linarith
  have htermJ : ((Qof J).length : ℝ) * (2 : ℝ) ^ J ≤
      (∑ j ∈ Finset.range (J + 1), ((Qof j).length : ℝ) * (2 : ℝ) ^ j) := by
    rw [Finset.sum_range_succ]
    have : (0 : ℝ) ≤ ∑ j ∈ Finset.range J, ((Qof j).length : ℝ) * (2 : ℝ) ^ j :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hH_nn : 0 ≤ structuralEntropy S := structuralEntropy_nonneg S
  have hn_le_ent : (n : ℝ) ≤ (n : ℝ) * (structuralEntropy S + 1) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  rw [mainAlgoM, FreeM.countQueries_bind, Nat.cast_add]
  have hc1_nn : 0 ≤ 272 + 10 * (Nat.clog 2 (oracle.numQueries + 2) : ℝ) := by positivity
  have hc2_nn : 0 ≤ 17 * (D : ℝ) := by positivity
  have hc3_nn : 0 ≤ 100 * ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 + 2 * C₁ := by positivity
  have hcomb1 : (272 + 10 * (Nat.clog 2 (oracle.numQueries + 2) : ℝ)) *
      (∑ r ∈ Finset.range J, ((Qof r).length : ℝ) * (2 : ℝ) ^ r) +
      17 * (D : ℝ) * (((Qof J).length : ℝ) * (2 : ℝ) ^ J) ≤
      ((272 + 10 * (Nat.clog 2 (oracle.numQueries + 2) : ℝ)) + 17 * (D : ℝ)) *
        (267 * ((n : ℝ) * (structuralEntropy S + 1))) := by
    have ha := mul_le_mul_of_nonneg_left (le_trans hsum_sub hdouble) hc1_nn
    have hb := mul_le_mul_of_nonneg_left (le_trans htermJ hdouble) hc2_nn
    linarith
  have hcomb2 : (100 * ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 + 2 * C₁) * (n : ℝ) ≤
      (100 * ((oracle.numQueries + 1 : ℕ) : ℝ) ^ 3 + 2 * C₁) *
        ((n : ℝ) * (structuralEntropy S + 1)) :=
    mul_le_mul_of_nonneg_left hn_le_ent hc3_nn
  linarith

end

end Papers.arxiv_2106_05638
