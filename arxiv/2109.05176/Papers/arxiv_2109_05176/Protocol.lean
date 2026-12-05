module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esam Nsour, Mohammad Fasha, "Implementing
   Parallel Quick Sort Algorithm on OTIS Hyper Hexa-Cell (OHHC) Interconnection Network",
   arXiv:2109.05176, https://arxiv.org/abs/2109.05176. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.List.Sort
public import Papers.arxiv_2109_05176.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parallel QuickSort Partitioning, OHHC Message-Passing Protocol, and Theorem 3

Formalization of Sections 3.1, 3.2 (Figures 3.1–3.5), and 4.2 (Theorem 3) of Esam Nsour and
Mohammad Fasha, *"Implementing Parallel Quick Sort Algorithm on OTIS Hyper Hexa-Cell (OHHC)
Interconnection Network"* (`arXiv:2109.05176`, `paper.md:184-305`, `319-326`).

## Main definitions

* `Papers.arxiv_2109_05176.partitionBuckets`, `parallelQuickSort`, `clampedRangeBucket`:
  range-based array partitioning and zero-merge-cost parallel sorting (Section 3.1).
* `Papers.arxiv_2109_05176.hhc1Parent`, `firstSetBit`, `hypercubeParent`, `ohhcParent`:
  exact three-phase (inner HHC, hypercube binomial tree, OTIS optical link) parent routing of
  Figures 3.1–3.5.
* `Papers.arxiv_2109_05176.hhc1WaitFor`, `hypercubeWaitFor`, `group0NormalWaitFor`,
  `group0HeadWaitFor`, `group0MasterWaitFor`: static wait-for subarray counts of Figures 3.1–3.5.
* `Papers.arxiv_2109_05176.ohhcCommTree`: the undirected spanning tree of `ohhcGraph` formed
  by all point-to-point transfers of the Section 3.2 protocol.

## Main results

* `parallelQuickSort_perm`, `parallelQuickSort_sorted`: any monotone bucket partition followed by
  independent per-processor sorting and ordered concatenation yields a globally sorted permutation
  without any comparison-based merge phase (`paper.md:186`).
* `hypercubeWaitFor_conservation`, `group0_total_payload_conservation`: exact subarray conservation
  at every node of the hypercube binomial tree (Figure 3.2) and OTIS Group 0 (Figures 3.4–3.5).
* `ohhcCommTree_le`, `ohhcCommTree_isTree`: the protocol uses only valid electronic/optical OHHC
  links and forms a spanning tree of `ohhcGraph dh G hG`.
* `theorem_3_communication_steps_repaired`, `communication_steps_lower_bound`: exact transfer count
  `12 * G * 2 ^ (dh - 1) - 2` (electronic `12 * G * 2 ^ (dh - 1) - 2 * G`, optical `2 * G - 2`),
  matching the graph-theoretic spanning-tree lower bound `2 * (N_proc - 1)`.
* `theorem_3_literal_eq_iff`, `theorem_3_literal_strict_undercount`,
  `theorem_3_literal_counterexample`: proof that the paper's literal formula `12 * G * dh - 2`
  agrees iff `dh = 1 ∨ dh = 2` and strictly undercounts for every `dh ≥ 3` (including the Table 1.1
  3-D full OHHC instance `dh = 3, G = 24`: `862 < 1150`).
-/

public section

namespace Papers.arxiv_2109_05176

open SimpleGraph

/-! ### Section 3.1: Range-Partitioned Parallel QuickSort Correctness -/

/-- Partition an input list into `P` sub-arrays (buckets) according to `bucket : α → Fin P`. -/
@[expose] def partitionBuckets {α : Type*} (P : ℕ) (bucket : α → Fin P) (xs : List α) :
    Fin P → List α :=
  fun i ↦ xs.filter (fun x ↦ decide (bucket x = i))

/-- Parallel QuickSort pipeline (Section 3.1–3.2): partition into `P` buckets, apply a sequential
sorting routine `seqSort` independently to each bucket, and concatenate the sorted buckets in
processor order `0, ..., P - 1` without a comparison-based merge phase. -/
@[expose] def parallelQuickSort {α : Type*} (P : ℕ) (bucket : α → Fin P)
    (seqSort : List α → List α) (xs : List α) : List α :=
  (List.finRange P).flatMap (fun i ↦ seqSort (partitionBuckets P bucket xs i))

/-- Paper's literal step divider `SubDivider = (maxVal - minVal) / P` (`paper.md:188`). -/
def paperSubDivider (minVal maxVal P : ℕ) : ℕ := (maxVal - minVal) / P

/-- Paper's literal raw bucket index `masterArray[i] / SubDivider` (`paper.md:189`). -/
def rawTargetBucket (d a : ℕ) : ℕ := a / d

/-- Monotonicity of integer-division bucketing. -/
theorem rawTargetBucket_lt_imp_lt {d a b : ℕ}
    (h : rawTargetBucket d a < rawTargetBucket d b) : a < b := by
  unfold rawTargetBucket at h
  by_contra hle
  have hge : b ≤ a := Nat.le_of_not_lt hle
  have hdiv : b / d ≤ a / d := Nat.div_le_div_right hge
  omega

/-- Shifted and clamped range bucket `min (P - 1) ((a - minVal) / d) : Fin P`, mapping every
natural number into a valid processor index in `Fin P` while preserving strict monotonicity. -/
@[expose] def clampedRangeBucket (minVal d P : ℕ) (hP : 0 < P) (a : ℕ) : Fin P :=
  ⟨min (P - 1) ((a - minVal) / d), by omega⟩

/-- Strict monotonicity of `clampedRangeBucket`: elements assigned to earlier buckets are strictly
smaller than elements assigned to later buckets. -/
theorem clampedRangeBucket_lt_imp_lt {minVal d P a b : ℕ} (hP : 0 < P)
    (h : clampedRangeBucket minVal d P hP a < clampedRangeBucket minVal d P hP b) : a < b := by
  have hval : min (P - 1) ((a - minVal) / d) < min (P - 1) ((b - minVal) / d) := h
  have hdiv : (a - minVal) / d < (b - minVal) / d := by omega
  have hsub : a - minVal < b - minVal := rawTargetBucket_lt_imp_lt hdiv
  omega

/-- Concatenating all `P` buckets produced by `partitionBuckets` is a permutation of `xs`. -/
theorem flatMap_partitionBuckets_perm {α : Type*} (P : ℕ) (bucket : α → Fin P) (xs : List α) :
    ((List.finRange P).flatMap (partitionBuckets P bucket xs)).Perm xs := by
  classical
  rw [List.perm_iff_count]
  intro a
  rw [List.count_flatMap]
  have hmap : ∀ i : Fin P,
      List.count a (partitionBuckets P bucket xs i) =
        if i = bucket a then List.count a xs else 0 := by
    intro i
    unfold partitionBuckets
    induction xs with
    | nil => simp
    | cons x tl ih =>
      simp only [List.filter_cons, List.count_cons]
      by_cases hxa : x = a
      · subst hxa
        by_cases hi : i = bucket x
        · subst hi; simp [ih]
        · have hne : ¬ bucket x = i := fun h ↦ hi h.symm
          simp [hi, hne, ih]
      · have hne : (x == a) = false := beq_false_of_ne hxa
        by_cases hbx : bucket x = i <;> simp [hbx, List.count_cons, hne, ih]
  have hmap_list : (List.finRange P).map (fun i ↦ List.count a (partitionBuckets P bucket xs i)) =
      (List.finRange P).map (fun i ↦ if i = bucket a then List.count a xs else 0) :=
    List.map_congr_left (fun i _ ↦ hmap i)
  rw [show (List.finRange P).map (List.count a ∘ partitionBuckets P bucket xs) =
      (List.finRange P).map (fun i ↦ List.count a (partitionBuckets P bucket xs i)) from rfl,
    hmap_list]
  have hsum : ∀ (l : List (Fin P)), l.Nodup → bucket a ∈ l →
      (l.map fun i ↦ if i = bucket a then List.count a xs else 0).sum = List.count a xs := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons x tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hx : x = bucket a
      · subst hx
        have hzero : (tl.map fun i ↦ if i = bucket a then List.count a xs else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          rw [List.mem_map] at hy
          obtain ⟨i, hi, rfl⟩ := hy
          have hne : i ≠ bucket a := fun heq ↦ hnd.1 (heq ▸ hi)
          simp [hne]
        simp [hzero]
      · simp only [hx, ↓reduceIte, zero_add]
        have hmem' : bucket a ∈ tl := by
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact (hx rfl).elim
          · exact htl
        exact ih hnd.2 hmem'
  exact hsum (List.finRange P) (List.nodup_finRange P) (List.mem_finRange (bucket a))

/-- `parallelQuickSort` returns a permutation of its input whenever `seqSort` preserves
permutations. -/
theorem parallelQuickSort_perm {α : Type*} (P : ℕ) (bucket : α → Fin P)
    (seqSort : List α → List α) (hperm : ∀ ys, (seqSort ys).Perm ys) (xs : List α) :
    (parallelQuickSort P bucket seqSort xs).Perm xs := by
  unfold parallelQuickSort
  have hflat : ∀ l : List (Fin P),
      (l.flatMap fun i ↦ seqSort (partitionBuckets P bucket xs i)).Perm
        (l.flatMap (partitionBuckets P bucket xs)) := by
    intro l
    induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons]
      exact (hperm _).append ih
  exact (hflat (List.finRange P)).trans (flatMap_partitionBuckets_perm P bucket xs)

/-- **Section 3.1 sorting correctness (`paper.md:186`)**: if `bucket` is monotone
(`bucket x < bucket y → x ≤ y`) and `seqSort` produces a sorted permutation of each sub-array,
then concatenating the sorted buckets yields a globally sorted list with no merge step needed. -/
theorem parallelQuickSort_sorted {α : Type*} [LinearOrder α] (P : ℕ) (bucket : α → Fin P)
    (hmono : ∀ x y, bucket x < bucket y → x ≤ y)
    (seqSort : List α → List α)
    (hperm : ∀ ys, (seqSort ys).Perm ys)
    (hsort : ∀ ys, (seqSort ys).Pairwise (· ≤ ·))
    (xs : List α) :
    (parallelQuickSort P bucket seqSort xs).Pairwise (· ≤ ·) := by
  unfold parallelQuickSort
  have hfin : (List.finRange P).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  have hgen : ∀ (l : List (Fin P)), l.Pairwise (· < ·) →
      (l.flatMap fun i ↦ seqSort (partitionBuckets P bucket xs i)).Pairwise (· ≤ ·) := by
    intro l hl
    induction l with
    | nil => simp
    | cons i is ih =>
      rw [List.pairwise_cons] at hl
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨hsort _, ih hl.2, fun a ha b hb ↦ ?_⟩
      have ha' : a ∈ partitionBuckets P bucket xs i := (hperm _).subset ha
      have ha_eq : bucket a = i := of_decide_eq_true (List.mem_filter.mp ha').2
      rw [List.mem_flatMap] at hb
      obtain ⟨j, hj, hbj⟩ := hb
      have hb' : b ∈ partitionBuckets P bucket xs j := (hperm _).subset hbj
      have hb_eq : bucket b = j := of_decide_eq_true (List.mem_filter.mp hb').2
      exact hmono a b (ha_eq.symm ▸ hb_eq.symm ▸ hl.1 j hj)
  exact hgen (List.finRange P) hfin

/-- Concrete instantiation of Section 3.1 using `clampedRangeBucket` and `List.mergeSort (· ≤ ·)`:
globally sorted permutation on every `List ℕ` for any `minVal`, `d`, and `0 < P`. -/
theorem parallelQuickSort_clampedRange_correct (minVal d P : ℕ) (hP : 0 < P)
    (xs : List ℕ) :
    (parallelQuickSort P (clampedRangeBucket minVal d P hP) (List.mergeSort · (· ≤ ·)) xs).Perm
      xs ∧
    (parallelQuickSort P (clampedRangeBucket minVal d P hP) (List.mergeSort · (· ≤ ·)) xs).Pairwise
      (· ≤ ·) := by
  refine ⟨parallelQuickSort_perm P _ _ (fun ys ↦ List.mergeSort_perm ys (· ≤ ·)) xs, ?_⟩
  refine parallelQuickSort_sorted P _ (fun x y hlt ↦ le_of_lt
      (clampedRangeBucket_lt_imp_lt hP hlt)) _
    (fun ys ↦ List.mergeSort_perm ys (· ≤ ·))
    (fun ys ↦ ?_) xs
  simpa using List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun a b c h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b ↦ by simp [Bool.or_eq_true, le_total]) ys

/-- Non-vacuity witness for Section 3.1 on a 1-D full OHHC (`P = 36` processors) sorting an
unsorted integer list into its unique sorted permutation `[1, 7, 7, 15, 42, 63, 100]`. -/
theorem parallelQuickSort_ohhc_1d_witness :
    parallelQuickSort 36 (clampedRangeBucket 1 3 36 (by decide)) (List.mergeSort · (· ≤ ·))
      [42, 7, 100, 1, 15, 7, 63] = [1, 7, 7, 15, 42, 63, 100] := by
  have ⟨hperm, hsort⟩ := parallelQuickSort_clampedRange_correct 1 3 36 (by decide)
    [42, 7, 100, 1, 15, 7, 63]
  have hperm' : [42, 7, 100, 1, 15, 7, 63].Perm [1, 7, 7, 15, 42, 63, 100] := by decide
  exact (hperm.trans hperm').eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hsort (by decide)

/-! ### Section 3.2: Figures 3.1–3.2 Inner HHC and HyperCube Accumulation Trees -/

/-- Inner 1-D HHC parent map from Figure 3.1 (`paper.md:207, 214-226`):
nodes `3 → 1`, `4 → 2`, and `1, 2, 5 → 0`. -/
@[expose] def hhc1Parent : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 0

/-- Every non-head node in `Fin 6` sends to an adjacent node in `hhc1Graph` (Figure 3.1). -/
theorem hhc1Parent_adj {v : Fin 6} (hv : v ≠ 0) : hhc1Graph.Adj v (hhc1Parent v) := by
  fin_cases v
  · exact (hv rfl).elim
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Static wait-for subarray counts of Figure 3.1 (`paper.md:214-226`):
node `0` waits for `6`, nodes `1, 2` wait for `2`, leaves `3, 4, 5` hold `1`. -/
@[expose] def hhc1WaitFor : Fin 6 → ℕ
  | 0 => 6
  | 1 => 2
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | 5 => 1

/-- Exact flow conservation for Figure 3.1: every node's wait count equals `1` (its own sub-array)
plus the sum of wait counts received from its inner-HHC children. -/
theorem hhc1WaitFor_conservation (v : Fin 6) :
    hhc1WaitFor v =
      1 + ∑ u ∈ Finset.univ.filter (fun u : Fin 6 ↦ u ≠ 0 ∧ hhc1Parent u = v), hhc1WaitFor u := by
  fin_cases v <;> decide

/-- Least significant set bit of a `k`-bit Boolean vector (`GetMyFirstLeastSignificantBit` in
Figure 3.2, `paper.md:239`, 0-indexed as `Fin k`, so `myFirstSetBit = r.val + 1`). -/
def firstSetBit : {k : ℕ} → (Fin k → Bool) → Option (Fin k)
  | 0, _ => none
  | k + 1, b =>
    if b 0 then some 0 else (firstSetBit (fun i : Fin k ↦ b i.succ)).map Fin.succ

/-- `firstSetBit b = none` iff `b` is the all-false vector. -/
theorem firstSetBit_eq_none_iff :
    ∀ {k : ℕ} {b : Fin k → Bool}, firstSetBit b = none ↔ ∀ i, b i = false
  | 0, _ => by simp [firstSetBit]
  | k + 1, b => by
    simp only [firstSetBit]
    cases h0 : b 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff, firstSetBit_eq_none_iff]
      constructor
      · intro h i
        exact Fin.cases h0 h i
      · intro h i
        exact h i.succ
    · simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp [h0]⟩

/-- If `firstSetBit b = some r`, then bit `r` is `true` and every bit strictly below `r` is
`false`. -/
theorem firstSetBit_spec :
    ∀ {k : ℕ} {b : Fin k → Bool} {r : Fin k},
      firstSetBit b = some r → b r = true ∧ ∀ j : Fin k, j < r → b j = false
  | 0, _, r, _ => r.elim0
  | k + 1, b, r, h => by
    simp only [firstSetBit] at h
    cases h0 : b 0
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      obtain ⟨hbr', hbelow⟩ := firstSetBit_spec hr'
      refine ⟨hbr', fun j hj ↦ ?_⟩
      refine Fin.cases (fun _ ↦ h0)
        (fun j' hj' ↦ hbelow j' (Fin.succ_lt_succ_iff.mp hj')) j hj
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨h0, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩

/-- Characterization of `firstSetBit b = some r`: `b r = true` and all lower bits are `false`. -/
theorem firstSetBit_eq_some_iff {k : ℕ} {b : Fin k → Bool} {r : Fin k} :
    firstSetBit b = some r ↔ b r = true ∧ ∀ j : Fin k, j < r → b j = false := by
  refine ⟨firstSetBit_spec, fun ⟨hbr, hbelow⟩ ↦ ?_⟩
  cases h : firstSetBit b with
  | none =>
    have hall := firstSetBit_eq_none_iff.mp h r
    rw [hbr] at hall
    cases hall
  | some s =>
    obtain ⟨hbs, hsbelow⟩ := firstSetBit_spec h
    congr 1
    rcases lt_trichotomy s r with hlt | heq | hgt
    · have := hbelow s hlt
      rw [hbs] at this
      cases this
    · exact heq
    · have := hsbelow r hgt
      rw [hbr] at this
      cases this

/-- HyperCube binomial-tree parent map from Figure 3.2 (`paper.md:239-244`):
clears the least significant set bit of `b` (fixing the all-false vector). -/
def hypercubeParent {k : ℕ} (b : Fin k → Bool) : Fin k → Bool :=
  match firstSetBit b with
  | none => b
  | some r => Function.update b r false

/-- Clearing the least significant set bit moves along an edge of `qCube k`. -/
theorem hypercubeParent_adj {k : ℕ} {b : Fin k → Bool} {r : Fin k} (hr : firstSetBit b = some r) :
    (qCube k).Adj b (hypercubeParent b) := by
  unfold hypercubeParent
  rw [hr]
  dsimp only
  have hbr : b r = true := (firstSetBit_spec hr).1
  have hnot : false = !b r := by simp [hbr]
  rw [hnot]
  exact qCube_adj_update_not b r

/-- Numeric identity matching Figure 3.2 line 242
(`sendToHHC ← HyperCubeNodeId - pow(2, myFirstSetBit - 1)`). -/
theorem bitsToNat_hypercubeParent {k : ℕ} {b : Fin k → Bool} {r : Fin k}
    (hr : firstSetBit b = some r) :
    bitsToNat (hypercubeParent b) + 2 ^ r.val = bitsToNat b := by
  unfold hypercubeParent
  rw [hr]
  exact bitsToNat_update_false b (firstSetBit_spec hr).1

/-- Static wait-for subarray counts of Figure 3.2 (`6 * 2 ^ r` for `firstSetBit b = some r`,
`paper.md:241`) and Figure 3.3 (`6 * 2 ^ k` at root `b = allFalse`, `paper.md:253`). -/
def hypercubeWaitFor {k : ℕ} (b : Fin k → Bool) : ℕ :=
  match firstSetBit b with
  | none => 6 * 2 ^ k
  | some r => 6 * 2 ^ r.val

private theorem sum_two_pow_range (m : ℕ) :
    ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

private theorem sum_two_pow_fin (m : ℕ) :
    ∑ j : Fin m, 2 ^ j.val = 2 ^ m - 1 := by
  rw [← sum_two_pow_range]
  refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr j.isLt
  · intro _ _ _ _ h; exact Fin.ext h
  · intro n hn; exact ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- **Exact binomial-tree flow conservation for Figures 3.2–3.3 (`paper.md:241, 253`)**:
at every hypercube node `b`, `hypercubeWaitFor b` equals `6` (its inner-HHC payload) plus the sum
of `hypercubeWaitFor c` over all non-zero hypercube children `c` sending to `b`. -/
theorem hypercubeWaitFor_conservation {k : ℕ} (b : Fin k → Bool) :
    hypercubeWaitFor b =
      6 + ∑ c ∈ Finset.univ.filter (fun c : Fin k → Bool ↦
            (firstSetBit c).isSome ∧ hypercubeParent c = b),
          hypercubeWaitFor c := by
  cases hb : firstSetBit b with
  | none =>
    have hall : ∀ i, b i = false := firstSetBit_eq_none_iff.mp hb
    have hchild : Finset.univ.filter (fun c : Fin k → Bool ↦
        (firstSetBit c).isSome ∧ hypercubeParent c = b) =
        Finset.univ.image (fun j : Fin k ↦ Function.update b j true) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hsome, hpar⟩
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
        refine ⟨j, ?_⟩
        unfold hypercubeParent at hpar
        rw [hj] at hpar
        funext i
        by_cases hij : i = j
        · subst hij; simp [(firstSetBit_spec hj).1]
        · have hval := congrFun hpar i
          simp only [Function.update_of_ne hij] at hval
          simp [hij, hval]
      · rintro ⟨j, rfl⟩
        have hfsb : firstSetBit (Function.update b j true) = some j := by
          rw [firstSetBit_eq_some_iff]
          refine ⟨by simp, fun i hi ↦ ?_⟩
          have hne : i ≠ j := ne_of_lt hi
          simp [hne, hall i]
        refine ⟨by simp [hfsb], ?_⟩
        unfold hypercubeParent
        rw [hfsb]
        funext i
        by_cases hij : i = j
        · subst hij; simp [hall i]
        · simp [hij]
    rw [hchild, Finset.sum_image]
    · have hterm : ∀ j : Fin k, hypercubeWaitFor (Function.update b j true) = 6 * 2 ^ j.val := by
        intro j
        have hfsb : firstSetBit (Function.update b j true) = some j := by
          rw [firstSetBit_eq_some_iff]
          refine ⟨by simp, fun i hi ↦ by simp [ne_of_lt hi, hall i]⟩
        simp [hypercubeWaitFor, hfsb]
      simp_rw [hterm, ← Finset.mul_sum, sum_two_pow_fin]
      simp only [hypercubeWaitFor, hb]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    · intro j₁ _ j₂ _ heq
      by_contra hne
      have hval := congrFun heq j₁
      simp only [Function.update_self, Function.update_of_ne hne, hall j₁] at hval
      cases hval
  | some r =>
    obtain ⟨hbr, hbelow⟩ := firstSetBit_spec hb
    have hchild : Finset.univ.filter (fun c : Fin k → Bool ↦
        (firstSetBit c).isSome ∧ hypercubeParent c = b) =
        (Finset.univ.filter (fun j : Fin k ↦ j < r)).image
          (fun j : Fin k ↦ Function.update b j true) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hsome, hpar⟩
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨hcj, hcbelow⟩ := firstSetBit_spec hj
        unfold hypercubeParent at hpar
        rw [hj] at hpar
        dsimp only at hpar
        have hjlt : j < r := by
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
          · have hval := congrFun hpar r
            simp only [Function.update_self, hbr] at hval
            cases hval
          · have hcr : c r = false := hcbelow r hlt
            have hval := congrFun hpar r
            rw [Function.update_of_ne (ne_of_lt hlt), hcr, hbr] at hval
            cases hval
        refine ⟨j, hjlt, ?_⟩
        funext i
        by_cases hij : i = j
        · subst hij; simp [hcj]
        · have hval := congrFun hpar i
          simp only [Function.update_of_ne hij] at hval
          simp [hij, hval]
      · rintro ⟨j, hjlt, rfl⟩
        have hfsb : firstSetBit (Function.update b j true) = some j := by
          rw [firstSetBit_eq_some_iff]
          refine ⟨by simp, fun i hi ↦ ?_⟩
          have hne : i ≠ j := ne_of_lt hi
          simp [hne, hbelow i (lt_trans hi hjlt)]
        refine ⟨by simp [hfsb], ?_⟩
        unfold hypercubeParent
        rw [hfsb]
        funext i
        by_cases hij : i = j
        · subst hij; simp [hbelow i hjlt]
        · simp [hij]
    rw [hchild, Finset.sum_image]
    · have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < r),
          hypercubeWaitFor (Function.update b j true) = 6 * 2 ^ j.val := by
        intro j hj
        have hjlt : j < r := (Finset.mem_filter.mp hj).2
        have hfsb : firstSetBit (Function.update b j true) = some j := by
          rw [firstSetBit_eq_some_iff]
          refine ⟨by simp, fun i hi ↦ by simp [ne_of_lt hi, hbelow i (lt_trans hi hjlt)]⟩
        simp [hypercubeWaitFor, hfsb]
      rw [Finset.sum_congr rfl hterm]
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < r), 6 * 2 ^ j.val =
          ∑ m : Fin r.val, 6 * 2 ^ m.val := by
        refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro m _
          exact ⟨⟨m.val, lt_trans m.isLt r.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩
        · intro _ _; rfl
      rw [hbij, ← Finset.mul_sum, sum_two_pow_fin]
      simp only [hypercubeWaitFor, hb]
      have hpos : 1 ≤ 2 ^ r.val := Nat.one_le_two_pow
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁lt : j₁ < r := (Finset.mem_filter.mp hj₁).2
      by_contra hne
      have hval := congrFun heq j₁
      simp only [Function.update_self, Function.update_of_ne hne, hbelow j₁ hj₁lt] at hval
      cases hval

/-! ### Figures 3.4–3.5: OTIS Group 0 Static Wait Counts and Global Payload Conservation -/

/-- Figure 3.4 & 3.5 `normalHHCNodeWaitFor` for full OHHC (`paper.md:266, 299`):
each non-master node in OTIS group 0 holds its own 1 sub-array plus all `6 * 2 ^ (dh - 1)`
sub-arrays received optically from its transpose group. -/
def group0NormalWaitFor (dh : ℕ) : ℕ := 6 * 2 ^ (dh - 1) + 1

/-- Figure 3.4 `aggregateHHCNodeWaitFor` (`paper.md:267`): nodes 1 and 2 of each HHC cell in
OTIS group 0 wait for `2 * normalHHCNodeWaitFor`. -/
def group0AggregateWaitFor (dh : ℕ) : ℕ := 2 * group0NormalWaitFor dh

/-- Figure 3.4 & 3.5 `normalHHCHeadNodeWaitFor` (`paper.md:268, 300`): head node 0 of each
non-zero HHC cell in OTIS group 0 waits for `6 * normalHHCNodeWaitFor`. -/
def group0HeadWaitFor (dh : ℕ) : ℕ := 6 * group0NormalWaitFor dh

/-- Figure 3.4 `masterHHCHeadNodeWaitFor` (`paper.md:269`): master head node `(0, 0)` receives
from its 5 inner-HHC peers plus its own 1 sub-array (no optical incoming link). -/
def group0MasterWaitFor (dh : ℕ) : ℕ := 5 * group0NormalWaitFor dh + 1

/-- **Full-OHHC Group 0 total conservation theorem (Figures 3.4–3.5, `paper.md:266-305`)**:
summing the master inner-HHC load `group0MasterWaitFor dh` and the `dh - 1` hypercube binomial
subtrees `group0HeadWaitFor dh * 2 ^ j` delivers all `(6 * 2 ^ (dh - 1)) ^ 2 = 36 * 4 ^ (dh - 1)`
sub-arrays of the full OHHC network to the master node `(0, (allFalse, 0))`. -/
theorem group0_total_payload_conservation (dh : ℕ) :
    group0MasterWaitFor dh +
        ∑ j : Fin (dh - 1), group0HeadWaitFor dh * 2 ^ j.val =
      Fintype.card (HHCVertex dh × HHCVertex dh) := by
  rw [← Finset.mul_sum, sum_two_pow_fin, fullOHHC_processor_count]
  unfold group0MasterWaitFor group0HeadWaitFor group0NormalWaitFor
  have hpos : 1 ≤ 2 ^ (dh - 1) := Nat.one_le_two_pow
  have h4 : (4 : ℕ) ^ (dh - 1) = 2 ^ (dh - 1) * 2 ^ (dh - 1) := by rw [← mul_pow]; rfl
  rw [h4]
  zify [hpos]
  ring

/-! ### Unified Section 3.2 Communication Tree and Theorem 3 (Section 4.2) -/

/-- Master root processor `(0, (allFalse, 0))` in a $G$-group OHHC network. -/
def ohhcRoot {dh G : ℕ} (hG_pos : 1 ≤ G) : Fin G × HHCVertex dh :=
  (⟨0, hG_pos⟩, (fun _ ↦ false, 0))

/-- Unified point-to-point parent map implementing Phases (a), (b), (c), and (d) of Section 3.2
(Figures 3.1–3.5) on any $G$-group $d_h$-dimensional OHHC network (`1 ≤ G ≤ 6 * 2 ^ (dh - 1)`). -/
def ohhcParent {dh G : ℕ} (hG_pos : 1 ≤ G) (hG : G ≤ 6 * 2 ^ (dh - 1))
    (u : Fin G × HHCVertex dh) : Fin G × HHCVertex dh :=
  if u.2.2 ≠ 0 then
    (u.1, (u.2.1, hhc1Parent u.2.2))
  else if (firstSetBit u.2.1).isSome then
    (u.1, (hypercubeParent u.2.1, 0))
  else if u.1.val ≠ 0 then
    (⟨0, hG_pos⟩, (hhcVertexEquiv dh).symm ⟨u.1.val, lt_of_lt_of_le u.1.isLt hG⟩)
  else
    u

private def hhc1Rank : Fin 6 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 1

private theorem hhc1Rank_parent_lt {v : Fin 6} (hv : v ≠ 0) :
    hhc1Rank (hhc1Parent v) < hhc1Rank v := by
  fin_cases v
  · exact (hv rfl).elim
  · decide
  · decide
  · decide
  · decide
  · decide

private def hhcLocalRank {dh : ℕ} (v : HHCVertex dh) : ℕ :=
  3 * bitsToNat v.1 + hhc1Rank v.2

private theorem hhcLocalRank_lt {dh : ℕ} (v : HHCVertex dh) :
    hhcLocalRank v < 3 * 2 ^ (dh - 1) := by
  rcases v with ⟨hc, v2⟩
  unfold hhcLocalRank
  dsimp only
  have h1 : bitsToNat hc < 2 ^ (dh - 1) := bitsToNat_lt (dh - 1) hc
  have h2 : hhc1Rank v2 ≤ 2 := by fin_cases v2 <;> decide
  omega

private def ohhcRank {dh G : ℕ} (u : Fin G × HHCVertex dh) : ℕ :=
  (if u.1.val = 0 then 0 else 3 * 2 ^ (dh - 1)) + hhcLocalRank u.2

private theorem ohhcParent_of_hhc1_ne_zero {dh G : ℕ} (hG_pos : 1 ≤ G)
    (hG : G ≤ 6 * 2 ^ (dh - 1)) {u : Fin G × HHCVertex dh} (hv : u.2.2 ≠ 0) :
    ohhcParent hG_pos hG u = (u.1, (u.2.1, hhc1Parent u.2.2)) := by
  unfold ohhcParent
  split_ifs <;> simp_all

private theorem ohhcParent_of_firstSetBit_isSome {dh G : ℕ} (hG_pos : 1 ≤ G)
    (hG : G ≤ 6 * 2 ^ (dh - 1)) {u : Fin G × HHCVertex dh} (hv : u.2.2 = 0)
    (hfsb : (firstSetBit u.2.1).isSome) :
    ohhcParent hG_pos hG u = (u.1, (hypercubeParent u.2.1, 0)) := by
  unfold ohhcParent
  split_ifs <;> simp_all

private theorem ohhcParent_of_group_ne_zero {dh G : ℕ} (hG_pos : 1 ≤ G)
    (hG : G ≤ 6 * 2 ^ (dh - 1)) {u : Fin G × HHCVertex dh} (hv : u.2.2 = 0)
    (hfsb : firstSetBit u.2.1 = none) (hg : u.1.val ≠ 0) :
    ohhcParent hG_pos hG u =
      (⟨0, hG_pos⟩, (hhcVertexEquiv dh).symm ⟨u.1.val, lt_of_lt_of_le u.1.isLt hG⟩) := by
  unfold ohhcParent
  split_ifs <;> simp_all

private theorem ohhcRank_parent_lt {dh G : ℕ} (hG_pos : 1 ≤ G) (hG : G ≤ 6 * 2 ^ (dh - 1))
    {u : Fin G × HHCVertex dh} (hu : u ≠ ohhcRoot hG_pos) :
    ohhcRank (ohhcParent hG_pos hG u) < ohhcRank u := by
  by_cases hv : u.2.2 ≠ 0
  · rw [ohhcParent_of_hhc1_ne_zero hG_pos hG hv]
    simp only [ohhcRank, hhcLocalRank]
    have hlt := hhc1Rank_parent_lt hv
    omega
  · push Not at hv
    by_cases hfsb : (firstSetBit u.2.1).isSome
    · rw [ohhcParent_of_firstSetBit_isSome hG_pos hG hv hfsb]
      simp only [ohhcRank, hhcLocalRank, hv]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hfsb
      have hsub := bitsToNat_hypercubeParent hr
      have hpow : 1 ≤ 2 ^ r.val := Nat.one_le_two_pow
      omega
    · have hnone : firstSetBit u.2.1 = none := Option.not_isSome_iff_eq_none.mp hfsb
      have hall : u.2.1 = fun _ ↦ false := funext (firstSetBit_eq_none_iff.mp hnone)
      have hg : u.1.val ≠ 0 := by
        intro hg0
        apply hu
        apply Prod.ext
        · exact Fin.ext hg0
        · exact Prod.ext hall hv
      rw [ohhcParent_of_group_ne_zero hG_pos hG hv hnone hg]
      simp only [ohhcRank, hg, ↓reduceIte, zero_add]
      have hlt := hhcLocalRank_lt ((hhcVertexEquiv dh).symm ⟨u.1.val, lt_of_lt_of_le u.1.isLt hG⟩)
      omega

/-- Every non-root processor's transfer in Section 3.2 traverses a genuine electronic or optical
edge of `ohhcGraph dh G hG`. -/
theorem ohhcParent_adj {dh G : ℕ} (hG_pos : 1 ≤ G) (hG : G ≤ 6 * 2 ^ (dh - 1))
    {u : Fin G × HHCVertex dh} (hu : u ≠ ohhcRoot hG_pos) :
    (ohhcGraph dh G hG).Adj u (ohhcParent hG_pos hG u) := by
  by_cases hv : u.2.2 ≠ 0
  · rw [ohhcParent_of_hhc1_ne_zero hG_pos hG hv]
    exact Or.inl ⟨rfl, Or.inr ⟨hhc1Parent_adj hv, rfl⟩⟩
  · push Not at hv
    by_cases hfsb : (firstSetBit u.2.1).isSome
    · rw [ohhcParent_of_firstSetBit_isSome hG_pos hG hv hfsb]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hfsb
      exact Or.inl ⟨rfl, Or.inl ⟨hypercubeParent_adj hr, hv⟩⟩
    · have hnone : firstSetBit u.2.1 = none := Option.not_isSome_iff_eq_none.mp hfsb
      have hall : u.2.1 = fun _ ↦ false := funext (firstSetBit_eq_none_iff.mp hnone)
      have hg : u.1.val ≠ 0 := by
        intro hg0
        apply hu
        apply Prod.ext
        · exact Fin.ext hg0
        · exact Prod.ext hall hv
      rw [ohhcParent_of_group_ne_zero hG_pos hG hv hnone hg]
      refine Or.inr ⟨fun h ↦ hg (congrArg Fin.val h), ?_, rfl⟩
      rw [hhcVertexEquiv_symm_zero]
      exact Prod.ext hall hv

/-- The undirected communication graph of Section 3.2 (Figures 3.1–3.5) on a $G$-group
$d_h$-dimensional OHHC network: edges are the parent-child links `(u, ohhcParent u)` for
`u ≠ ohhcRoot`. -/
def ohhcCommTree {dh G : ℕ} (hG_pos : 1 ≤ G) (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    SimpleGraph (Fin G × HHCVertex dh) where
  Adj u v :=
    (u ≠ ohhcRoot hG_pos ∧ ohhcParent hG_pos hG u = v) ∨
    (v ≠ ohhcRoot hG_pos ∧ ohhcParent hG_pos hG v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
    · have hlt := ohhcRank_parent_lt hG_pos hG hu
      rw [heq] at hlt
      omega⟩

/-- Every edge of `ohhcCommTree` is an actual communication link of `ohhcGraph dh G hG`. -/
theorem ohhcCommTree_le {dh G : ℕ} (hG_pos : 1 ≤ G) (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    ohhcCommTree hG_pos hG ≤ ohhcGraph dh G hG := by
  intro u v h
  rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact ohhcParent_adj hG_pos hG hu
  · exact (ohhcParent_adj hG_pos hG hv).symm

private theorem ohhcCommTree_reachable_root {dh G : ℕ} (hG_pos : 1 ≤ G)
    (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    ∀ u : Fin G × HHCVertex dh, (ohhcCommTree hG_pos hG).Reachable u (ohhcRoot hG_pos) := by
  intro u
  have haux : ∀ n : ℕ, ∀ v : Fin G × HHCVertex dh, ohhcRank v ≤ n →
      (ohhcCommTree hG_pos hG).Reachable v (ohhcRoot hG_pos) := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hroot : v = ohhcRoot hG_pos
      · rw [hroot]
      · have hlt := ohhcRank_parent_lt hG_pos hG hroot
        omega
    | succ n ih =>
      intro v hv
      by_cases hroot : v = ohhcRoot hG_pos
      · rw [hroot]
      · have hlt := ohhcRank_parent_lt hG_pos hG hroot
        have hadj : (ohhcCommTree hG_pos hG).Adj v (ohhcParent hG_pos hG v) :=
          Or.inl ⟨hroot, rfl⟩
        exact hadj.reachable.trans (ih _ (by omega))
  exact haux (ohhcRank u) u le_rfl

/-- `ohhcCommTree` is connected. -/
theorem ohhcCommTree_connected {dh G : ℕ} (hG_pos : 1 ≤ G) (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    (ohhcCommTree hG_pos hG).Connected := by
  have : Nonempty (Fin G × HHCVertex dh) := ⟨ohhcRoot hG_pos⟩
  refine ⟨fun u v ↦ ?_⟩
  exact (ohhcCommTree_reachable_root hG_pos hG u).trans
    (ohhcCommTree_reachable_root hG_pos hG v).symm

/-- Exact one-way transfer count of `ohhcCommTree`: `6 * G * 2 ^ (dh - 1) - 1`. -/
theorem ohhcCommTree_card_edges {dh G : ℕ} (hG_pos : 1 ≤ G) (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    Nat.card (ohhcCommTree hG_pos hG).edgeSet = 6 * G * 2 ^ (dh - 1) - 1 := by
  classical
  let V := Fin G × HHCVertex dh
  let r0 : V := ohhcRoot (dh := dh) hG_pos
  have hbij : Finset.card (ohhcCommTree hG_pos hG).edgeFinset =
      Finset.card (Finset.univ.erase r0) := by
    refine (Finset.card_bij
      (fun (u : V) (_ : u ∈ Finset.univ.erase r0) ↦
        s(u, ohhcParent hG_pos hG u)) ?_ ?_ ?_).symm
    · intro u hu
      rw [mem_edgeFinset, mem_edgeSet]
      exact Or.inl ⟨(Finset.mem_erase.mp hu).1, rfl⟩
    · intro u hu v hv heq
      have hu' : u ≠ r0 := (Finset.mem_erase.mp hu).1
      have hv' : v ≠ r0 := (Finset.mem_erase.mp hv).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · have hlt1 := ohhcRank_parent_lt hG_pos hG hu'
        have hlt2 := ohhcRank_parent_lt hG_pos hG hv'
        rw [h2] at hlt1
        rw [← h1] at hlt2
        omega
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet] at he
        rcases he with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · exact ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, rfl⟩
        · exact ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, Sym2.eq_swap⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, hbij,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_ohhc_vertices]
  ring_nf

/-- **Spanning-tree theorem for Section 3.2**: `ohhcCommTree` is a genuine spanning tree of
`ohhcGraph dh G hG`. -/
theorem ohhcCommTree_isTree {dh G : ℕ} (hG_pos : 1 ≤ G) (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    (ohhcCommTree hG_pos hG).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨ohhcCommTree_connected hG_pos hG, ?_⟩
  rw [ohhcCommTree_card_edges hG_pos hG, Nat.card_eq_fintype_card, card_ohhc_vertices]
  have hpos : 1 ≤ G * (6 * 2 ^ (dh - 1)) := by
    have h2 : 1 ≤ 2 ^ (dh - 1) := Nat.one_le_two_pow
    nlinarith
  have hmul : 6 * G * 2 ^ (dh - 1) = G * (6 * 2 ^ (dh - 1)) := by ring
  omega

/-- Number of optical one-way transfers in Section 3.2 (Figure 3.3): `G - 1`. -/
theorem ohhcCommTree_optical_steps_one_way {dh G : ℕ} (hG_pos : 1 ≤ G)
    (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    (Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
      u ≠ ohhcRoot hG_pos ∧ (ohhcParent hG_pos hG u).1 ≠ u.1)).card = G - 1 := by
  have hset : Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
      u ≠ ohhcRoot hG_pos ∧ (ohhcParent hG_pos hG u).1 ≠ u.1) =
      (Finset.univ.erase (⟨0, hG_pos⟩ : Fin G)).image
        (fun g : Fin G ↦ (g, (fun _ ↦ false, 0))) := by
    ext ⟨g, hc, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨_, hne⟩
      unfold ohhcParent at hne
      by_cases hv : v ≠ 0
      · simp [hv] at hne
      · push Not at hv
        by_cases hfsb : (firstSetBit hc).isSome
        · simp [hv, hfsb] at hne
        · have hnone : firstSetBit hc = none := Option.not_isSome_iff_eq_none.mp hfsb
          have hall : hc = fun _ ↦ false := funext (firstSetBit_eq_none_iff.mp hnone)
          by_cases hg : g.val ≠ 0
          · refine ⟨g, ⟨fun h ↦ hg (congrArg Fin.val h), trivial⟩,
              Prod.ext rfl (Prod.ext hall.symm hv.symm)⟩
          · simp [hv, hfsb, hg] at hne
    · rintro ⟨g', ⟨hg', _⟩, heq⟩
      obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      have hgval : g'.val ≠ 0 := fun h ↦ hg' (Fin.ext h)
      refine ⟨fun h ↦ hg' (congrArg Prod.fst h), ?_⟩
      unfold ohhcParent
      have hnone : firstSetBit (fun _ : Fin (dh - 1) ↦ false) = none :=
        firstSetBit_eq_none_iff.mpr (fun _ ↦ rfl)
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hnone, Option.isSome_none,
        Bool.false_eq_true, hgval, not_false_eq_true]
      exact fun h ↦ hgval (congrArg Fin.val h).symm
  rw [hset, Finset.card_image_of_injective]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · intro g₁ g₂ h
    exact congrArg Prod.fst h

/-- Number of electronic one-way transfers in Section 3.2 (Figures 3.1, 3.2, 3.4, 3.5):
`6 * G * 2 ^ (dh - 1) - G`. -/
theorem ohhcCommTree_electronic_steps_one_way {dh G : ℕ} (hG_pos : 1 ≤ G)
    (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    (Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
      u ≠ ohhcRoot hG_pos ∧ (ohhcParent hG_pos hG u).1 = u.1)).card =
      6 * G * 2 ^ (dh - 1) - G := by
  let r0 : Fin G × HHCVertex dh := ohhcRoot (dh := dh) hG_pos
  have hdisj : Disjoint
      (Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
        u ≠ r0 ∧ (ohhcParent hG_pos hG u).1 = u.1))
      (Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
        u ≠ r0 ∧ (ohhcParent hG_pos hG u).1 ≠ u.1)) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h2.2 h1.2
  have hunion :
      (Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
        u ≠ r0 ∧ (ohhcParent hG_pos hG u).1 = u.1)) ∪
      (Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
        u ≠ r0 ∧ (ohhcParent hG_pos hG u).1 ≠ u.1)) =
      Finset.univ.erase r0 := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    tauto
  have hcard :
      (Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
        u ≠ r0 ∧ (ohhcParent hG_pos hG u).1 = u.1)).card +
      (Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
        u ≠ r0 ∧ (ohhcParent hG_pos hG u).1 ≠ u.1)).card =
      (Finset.univ.erase r0).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [ohhcCommTree_optical_steps_one_way hG_pos hG,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_ohhc_vertices] at hcard
  dsimp only [r0] at hcard
  have h2 : 1 ≤ 2 ^ (dh - 1) := Nat.one_le_two_pow
  have hmul : G * (6 * 2 ^ (dh - 1)) = 6 * G * 2 ^ (dh - 1) := by ring
  omega

/-- **Repaired Theorem 3 (Section 4.2, `paper.md:323-325`)**: the exact round-trip number of
point-to-point communication steps (scatter from master root to all `N = 6 * G * 2 ^ (dh - 1)`
processors and gather back via `ohhcCommTree`) is `12 * G * 2 ^ (dh - 1) - 2`, decomposed into
`12 * G * 2 ^ (dh - 1) - 2 * G` electronic steps and `2 * G - 2` optical steps. -/
theorem theorem_3_communication_steps_repaired {dh G : ℕ} (hG_pos : 1 ≤ G)
    (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    2 * Nat.card (ohhcCommTree hG_pos hG).edgeSet = 12 * G * 2 ^ (dh - 1) - 2 ∧
    2 * (Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
      u ≠ ohhcRoot hG_pos ∧ (ohhcParent hG_pos hG u).1 = u.1)).card =
      12 * G * 2 ^ (dh - 1) - 2 * G ∧
    2 * (Finset.univ.filter (fun u : Fin G × HHCVertex dh ↦
      u ≠ ohhcRoot hG_pos ∧ (ohhcParent hG_pos hG u).1 ≠ u.1)).card = 2 * G - 2 := by
  rw [ohhcCommTree_card_edges hG_pos hG,
    ohhcCommTree_electronic_steps_one_way hG_pos hG,
    ohhcCommTree_optical_steps_one_way hG_pos hG]
  have h2 : 1 ≤ 2 ^ (dh - 1) := Nat.one_le_two_pow
  have hge : G ≤ 6 * G * 2 ^ (dh - 1) := by nlinarith
  have h12 : 12 * G * 2 ^ (dh - 1) = 2 * (6 * G * 2 ^ (dh - 1)) := by ring
  omega

/-- **Graph-theoretic lower bound for Theorem 3**: ANY connected spanning communication subgraph
`H` on all `6 * G * 2 ^ (dh - 1)` OHHC processors requires at least `12 * G * 2 ^ (dh - 1) - 2`
round-trip communication steps (achieved with equality by `ohhcCommTree`). -/
theorem communication_steps_lower_bound {dh G : ℕ}
    {H : SimpleGraph (Fin G × HHCVertex dh)} (hH_conn : H.Connected) :
    12 * G * 2 ^ (dh - 1) - 2 ≤ 2 * Nat.card H.edgeSet := by
  have hlb := hH_conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, card_ohhc_vertices] at hlb
  have hmul : G * (6 * 2 ^ (dh - 1)) = 6 * G * 2 ^ (dh - 1) := by ring
  have h12 : 12 * G * 2 ^ (dh - 1) = 2 * (6 * G * 2 ^ (dh - 1)) := by ring
  omega

/-- Paper's literal Theorem 3 formula `12 * G * dh - 2` (`paper.md:323`). -/
def theorem3LiteralSteps (G dh : ℕ) : ℕ := 12 * G * dh - 2

private theorem two_pow_sub_one_gt_of_ge_three : ∀ {dh : ℕ}, 3 ≤ dh → dh < 2 ^ (dh - 1)
  | 3, _ => by decide
  | dh + 4, _ => by
    have ih := two_pow_sub_one_gt_of_ge_three (dh := dh + 3) (by omega)
    have hpow : 2 ^ (dh + 4 - 1) = 2 * 2 ^ (dh + 3 - 1) := by
      have : dh + 4 - 1 = (dh + 3 - 1) + 1 := by omega
      rw [this, pow_succ']
    omega

/-- **Exact agreement characterization for literal Theorem 3**: for `1 ≤ dh` and `1 ≤ G`, the
paper's literal formula `12 * G * dh - 2` equals the true round-trip communication-step count
`12 * G * 2 ^ (dh - 1) - 2` if and only if `dh = 1 ∨ dh = 2`. -/
theorem theorem_3_literal_eq_iff {dh G : ℕ} (hdh : 1 ≤ dh) (hG_pos : 1 ≤ G) :
    theorem3LiteralSteps G dh = 12 * G * 2 ^ (dh - 1) - 2 ↔ dh = 1 ∨ dh = 2 := by
  unfold theorem3LiteralSteps
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    have hge3 : 3 ≤ dh := by omega
    have hlt := two_pow_sub_one_gt_of_ge_three hge3
    have hmul : 12 * G * dh < 12 * G * 2 ^ (dh - 1) := by nlinarith
    have h2 : 2 ≤ 12 * G * dh := by nlinarith
    omega
  · rintro (rfl | rfl) <;> norm_num

/-- **Disproof of literal Theorem 3 for all `dh ≥ 3`**: for every `dh ≥ 3` and
`1 ≤ G`, the literal formula `12 * G * dh - 2` is strictly smaller than the
round-trip communication count of ANY connected spanning subgraph `H` on `Fin G × HHCVertex dh`
(and in particular of the paper's own `ohhcCommTree` protocol). -/
theorem theorem_3_literal_strict_undercount {dh G : ℕ} (hdh : 3 ≤ dh) (hG_pos : 1 ≤ G)
    {H : SimpleGraph (Fin G × HHCVertex dh)} (hH_conn : H.Connected) :
    theorem3LiteralSteps G dh < 2 * Nat.card H.edgeSet := by
  have hlb := communication_steps_lower_bound hH_conn
  have hlt := two_pow_sub_one_gt_of_ge_three hdh
  unfold theorem3LiteralSteps
  have hmul : 12 * G * dh < 12 * G * 2 ^ (dh - 1) := by nlinarith
  have h2 : 12 * G * dh ≥ 2 := by nlinarith
  omega

/-- **Concrete Table 1.1 counterexample to literal Theorem 3** (`dh = 3`, full OHHC `G = 24`,
`576` processors, `paper.md:154, 323-325`): literal Theorem 3 gives `862`, whereas `ohhcCommTree`
(and any connected spanning communication tree on 576 processors) requires `1150` round-trip steps;
similarly for half OHHC (`G = 12`, `288` processors), `430 < 574`. -/
theorem theorem_3_literal_counterexample :
    theorem3LiteralSteps 24 3 = 862 ∧
    2 * Nat.card (ohhcCommTree (dh := 3) (G := 24) (by decide) (by decide)).edgeSet = 1150 ∧
    theorem3LiteralSteps 24 3 <
      2 * Nat.card (ohhcCommTree (dh := 3) (G := 24) (by decide) (by decide)).edgeSet ∧
    theorem3LiteralSteps 12 3 = 430 ∧
    2 * Nat.card (ohhcCommTree (dh := 3) (G := 12) (by decide) (by decide)).edgeSet = 574 ∧
    theorem3LiteralSteps 12 3 <
      2 * Nat.card (ohhcCommTree (dh := 3) (G := 12) (by decide) (by decide)).edgeSet := by
  have h24 := (theorem_3_communication_steps_repaired (dh := 3) (G := 24) (by decide) (by decide)).1
  have h12 := (theorem_3_communication_steps_repaired (dh := 3) (G := 12) (by decide) (by decide)).1
  rw [h24, h12]
  unfold theorem3LiteralSteps
  norm_num

end Papers.arxiv_2109_05176
