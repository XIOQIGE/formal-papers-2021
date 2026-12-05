module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Chia Michael Yeh, Yan Zheng, Junpeng
   Wang, Huiyuan Chen, Zhongfang Zhuang, Wei Zhang, Eamonn Keogh, "Error-bounded Approximate
   Time Series Joins Using Compact Dictionary Representations of Time Series", arXiv:2112.12965,
   https://arxiv.org/abs/2112.12965. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.WithBot
public import Papers.arxiv_2112_12965.Defs
public import Papers.arxiv_2112_12965.Guarantees

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Dictionary Learning, Dictionary Join, Proposition 1, and Exclusion-Zone Analysis

This module formalizes Section 3 of Yeh et al. (`arXiv:2112.12965`):
* **Algorithm 2 (`alg:dict_join`, `main.tex:481-498`)**: `joinDictionary`, proving exact
  equivalence with `approxMatrixProfile` (when `𝐃_{B,m}` is nonempty) and the work-sum
  identity `∑_{D_B ∈ 𝐃_B} |D_B| · n = |𝐃_B| · n` (`main.tex:530-531`).
* **Algorithm 1 (`alg:dictionary`, `main.tex:339-376`)**: `selfJoinMatrixProfile`,
  `processedMatrixProfile`, `learnDictionary`, proving:
  - **Proposition 1 (`prop:false`, `main.tex:562-565`)**: `𝐃_{B,m} ⊆ 𝐁_m`,
  - nonemptiness of `𝐃_{B,m}` after `≥ 1` step,
  - the merged distance profile loop invariant `S[i] = NNDist(T_B[i], 𝐃_{B,m})`
    (`main.tex:383, 466`), and
  - end-to-end satisfaction of Guarantee 1 (`gua:false`) and Guarantee 2 (`gua:error`) when
    composing Algorithm 1 with Algorithm 2.
* **Context windows and overlap merging (`main.tex:427-454`, Fig. 6)**: `Slice`,
  `Slice.extendContext`, `Slice.merge`, proving that contiguous slices, context extensions,
  and merged overlapping elements preserve Proposition 1, strictly reduce storage size on
  overlapping segments, and monotonically reduce `maxError`.
* **Exclusion-zone iteration bound (`main.tex:469-474`)**: sharp upper bound
  `n_iter ≤ (n - m) / (m / 2 + 1) + 1` (and `n_iter * m ≤ 2 * n - m`), tightness for all
  `m ≤ n`, and a concrete counterexample at `n = 10, m = 4` showing that `3 > 10 / 4`
  non-excluded iterations occur (refining the informal `n / m` constant on `main.tex:471`
  while preserving the `O(n / m)` and `O(n^2)` asymptotic complexity).
-/

public section

namespace Papers.arxiv_2112_12965

/-! ### Helper lemmas on `dictAllSubsequences` -/

/-- The empty dictionary has empty all-subsequences set. -/
@[simp]
theorem dictAllSubsequences_nil (m : ℕ) : dictAllSubsequences [] m = ∅ := by
  ext x
  simp [mem_dictAllSubsequences]

/-- Cons equation for `dictAllSubsequences` when the head element has length `≥ m`. -/
theorem dictAllSubsequences_cons_of_le {e : DictEntry} {D : Dictionary} {m : ℕ}
    [DecidableEq (TimeSeries m)] (h : m ≤ e.len) :
    dictAllSubsequences (e :: D) m =
      allSubsequencesSet e.series m h ∪ dictAllSubsequences D m := by
  ext x
  simp only [mem_dictAllSubsequences, Finset.mem_union, mem_allSubsequencesSet, List.mem_cons]
  constructor
  · rintro ⟨e', rfl | he', h', i, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨e', he', h', i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨e', he', h', i, rfl⟩)
    · exact ⟨e, Or.inl rfl, h, i, rfl⟩
    · exact ⟨e', Or.inr he', h', i, rfl⟩

/-- Cons equation for `dictAllSubsequences` when the head element has length `< m`. -/
theorem dictAllSubsequences_cons_of_lt {e : DictEntry} {D : Dictionary} {m : ℕ}
    (h : e.len < m) :
    dictAllSubsequences (e :: D) m = dictAllSubsequences D m := by
  ext x
  simp only [mem_dictAllSubsequences, List.mem_cons]
  constructor
  · rintro ⟨e', rfl | he', h', i, rfl⟩
    · omega
    · exact ⟨e', he', h', i, rfl⟩
  · rintro ⟨e', he', h', i, rfl⟩
    exact ⟨e', Or.inr he', h', i, rfl⟩

/-- For a length-`m` dictionary element `⟨m, x⟩`, its all-subsequences set is `{x}`. -/
theorem allSubsequencesSet_self {m : ℕ} (x : TimeSeries m) :
    allSubsequencesSet x m (le_refl m) = {x} := by
  ext y
  simp only [mem_allSubsequencesSet, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    ext k
    have hi : i.1 = 0 := by omega
    simp [subsequence_apply, hi]
  · rintro rfl
    refine ⟨⟨0, by omega⟩, ?_⟩
    ext k
    simp [subsequence_apply]

/-! ### Algorithm 2: Similarity Join with Dictionary (`alg:dict_join`, `main.tex:481-498`) -/

/-- Inter-similarity join between `T_A` and a single dictionary element `e`, returning `⊤`
(`∞`) if `e.len < m` (`main.tex:492`). -/
noncomputable def joinDictEntry {nA m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (hA : m ≤ nA) (e : DictEntry) :
    Fin (nA - m + 1) → WithTop ℝ :=
  if h : m ≤ e.len then
    fun i ↦ ↑(matrixProfile d T_A e.series hA h i)
  else
    fun _ ↦ ⊤

/-- **Algorithm 2 (`JoinDictionary`, `alg:dict_join`, `main.tex:481-498`)**: initializes
`P̂_{AB}` to `∞` (`⊤ : WithTop ℝ`) of length `n_A - m + 1` and iteratively combines each
`T_A ⋈_{θ_1NN, m} D_B` via elementwise minimum. -/
noncomputable def joinDictionary {nA m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (D : Dictionary) (hA : m ≤ nA) :
    Fin (nA - m + 1) → WithTop ℝ :=
  D.foldl (fun acc e i ↦ min (acc i) (joinDictEntry d T_A hA e i)) (fun _ ↦ ⊤)

private theorem joinDictionary_foldl_eq {nA m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (hA : m ≤ nA) (D : Dictionary)
    (init : Fin (nA - m + 1) → WithTop ℝ) (i : Fin (nA - m + 1)) :
    D.foldl (fun acc e j ↦ min (acc j) (joinDictEntry d T_A hA e j)) init i =
      min (init i) (joinDictionary d T_A D hA i) := by
  induction D generalizing init with
  | nil =>
      simp [joinDictionary]
  | cons e D ih =>
      simp only [joinDictionary, List.foldl_cons] at ih ⊢
      rw [ih, ih (fun j ↦ min ⊤ (joinDictEntry d T_A hA e j))]
      simp only [min_eq_right le_top, min_assoc]

private theorem nnDist_congr {α : Type*} (d : α → α → ℝ) (x : α)
    {Y₁ Y₂ : Finset α} (h₁ : Y₁.Nonempty) (h₂ : Y₂.Nonempty) (heq : Y₁ = Y₂) :
    nnDist d x Y₁ h₁ = nnDist d x Y₂ h₂ := by
  subst heq
  rfl

/-- Recursive equation for `joinDictionary` on `e :: D`. -/
theorem joinDictionary_cons {nA m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (e : DictEntry) (D : Dictionary) (hA : m ≤ nA)
    (i : Fin (nA - m + 1)) :
    joinDictionary d T_A (e :: D) hA i =
      min (joinDictEntry d T_A hA e i) (joinDictionary d T_A D hA i) := by
  simp only [joinDictionary, List.foldl_cons]
  rw [joinDictionary_foldl_eq]
  simp only [min_eq_right le_top]
  rfl

/-- When `dictAllSubsequences D m` is empty, `joinDictionary` returns `⊤` (`∞`). -/
theorem joinDictionary_eq_top_of_empty {nA m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (D : Dictionary) (hA : m ≤ nA)
    (hEmpty : dictAllSubsequences D m = ∅) (i : Fin (nA - m + 1)) :
    joinDictionary d T_A D hA i = ⊤ := by
  induction D with
  | nil => simp [joinDictionary]
  | cons e D ih =>
      have hlt : e.len < m := by
        by_contra hge
        have hle : m ≤ e.len := Nat.le_of_not_lt hge
        have hne : (dictAllSubsequences (e :: D) m).Nonempty :=
          dictAllSubsequences_nonempty_iff.2 ⟨e, List.mem_cons_self, hle⟩
        rw [hEmpty] at hne
        exact Finset.not_nonempty_empty hne
      rw [dictAllSubsequences_cons_of_lt hlt] at hEmpty
      have hnotle : ¬ m ≤ e.len := Nat.not_le_of_lt hlt
      rw [joinDictionary_cons, joinDictEntry]
      simp only [hnotle, ↓reduceDIte, ih hEmpty, min_self]

/-- **Exactness of Algorithm 2 (`alg:dict_join`)**: whenever `𝐃_{B,m}` is nonempty,
`joinDictionary` computes the exact approximate matrix profile `P̂_{AB}` defined via
`NNDist` against `𝐃_{B,m}`. -/
theorem joinDictionary_eq_approxMatrixProfile {nA m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (D : Dictionary) (hA : m ≤ nA)
    (hD : (dictAllSubsequences D m).Nonempty) (i : Fin (nA - m + 1)) :
    joinDictionary d T_A D hA i = ↑(approxMatrixProfile d T_A D hA hD i) := by
  classical
  induction D with
  | nil =>
      simp only [dictAllSubsequences_nil, Finset.not_nonempty_empty] at hD
  | cons e D ih =>
      rw [joinDictionary_cons]
      by_cases he : m ≤ e.len
      · rw [joinDictEntry, dite_eq_left he]
        by_cases hD' : (dictAllSubsequences D m).Nonempty
        · rw [ih hD']
          simp only [approxMatrixProfile_apply, matrixProfile_apply, ← WithTop.coe_min]
          congr 1
          have hcons := dictAllSubsequences_cons_of_le (D := D) he
          have hnn := nnDist_union d (subsequence T_A m hA i)
            (allSubsequencesSet_nonempty e.series m he) hD'
          symm
          convert hnn using 2
        · have hEmpty : dictAllSubsequences D m = ∅ := Finset.not_nonempty_iff_eq_empty.1 hD'
          rw [joinDictionary_eq_top_of_empty d T_A D hA hEmpty i, min_top_right]
          simp only [approxMatrixProfile_apply, matrixProfile_apply]
          congr 1
          have hcons := dictAllSubsequences_cons_of_le (D := D) he
          have hset : allSubsequencesSet e.series m he = dictAllSubsequences (e :: D) m := by
            simpa [hEmpty] using hcons.symm
          exact nnDist_congr d (subsequence T_A m hA i) _ hD hset
      · have hlt : e.len < m := Nat.lt_of_not_ge he
        rw [joinDictEntry]
        simp only [he, ↓reduceDIte, min_eq_right le_top]
        have hcons : dictAllSubsequences D m = dictAllSubsequences (e :: D) m :=
          (dictAllSubsequences_cons_of_lt hlt).symm
        have hD' : (dictAllSubsequences D m).Nonempty := hcons.symm ▸ hD
        rw [ih hD']
        simp only [approxMatrixProfile_apply]
        congr 1
        exact nnDist_congr d (subsequence T_A m hA i) hD' hD hcons

/-- Work-sum identity for Algorithm 2 (`main.tex:530-531`):
`∑_{D_B ∈ 𝐃_B} |D_B| · n = |𝐃_B| · n`. -/
theorem joinDictionary_work_sum (D : Dictionary) (n : ℕ) :
    (D.map fun e ↦ e.len * n).sum = dictTotalSize D * n := by
  induction D with
  | nil => simp [dictTotalSize_nil]
  | cons e D ih =>
      simp only [List.map_cons, List.sum_cons, dictTotalSize_cons] at ih ⊢
      rw [ih, add_mul]

/-! ### Exclusion zones, argmin over `WithTop ℝ`, and Algorithm 1 (`alg:dictionary`) -/

/-- The trivial-match exclusion zone `|i - j| ≤ ⌊m / 2⌋` (`main.tex:358, 412`),
expressed via symmetric natural-number distance `(i - j) + (j - i) ≤ m / 2`. -/
def inExclusionZone (m i j : ℕ) : Prop :=
  (i - j) + (j - i) ≤ m / 2

instance instDecidableInExclusionZone (m i j : ℕ) : Decidable (inExclusionZone m i j) :=
  inferInstanceAs (Decidable ((i - j) + (j - i) ≤ m / 2))

/-- Reflexivity of `inExclusionZone`. -/
theorem inExclusionZone_self (m i : ℕ) : inExclusionZone m i i := by
  simp [inExclusionZone]

/-- Symmetry of `inExclusionZone`. -/
theorem inExclusionZone_comm (m i j : ℕ) : inExclusionZone m i j ↔ inExclusionZone m j i := by
  simp [inExclusionZone, Nat.add_comm]

/-- Non-trivial-match self-join matrix profile `P_B = T_B ⋈_{θ_1NN, m} T_B` with trivial-match
exclusion zone `¬ inExclusionZone m i j` (`main.tex:350, 412`), returning `⊤` if no index
lies outside `i`'s exclusion zone. -/
noncomputable def selfJoinMatrixProfile {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB) (i : Fin (nB - m + 1)) : WithTop ℝ :=
  let valid := (Finset.univ : Finset (Fin (nB - m + 1))).filter
    fun j ↦ ¬ inExclusionZone m i.1 j.1
  if h : valid.Nonempty then
    ↑(valid.inf' h fun j ↦ d (subsequence T_B m hB i) (subsequence T_B m hB j))
  else
    ⊤

/-- Real-valued self-join matrix profile obtained from `selfJoinMatrixProfile` (defaulting to
`0` only when the time series is shorter than the exclusion zone). -/
noncomputable def selfJoinMatrixProfileReal {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB) (i : Fin (nB - m + 1)) : ℝ :=
  (selfJoinMatrixProfile d T_B hB i).untopD 0

/-- Lower bound for `selfJoinMatrixProfileReal` whenever at least one non-excluded index exists. -/
theorem le_selfJoinMatrixProfileReal {nB m : ℕ} {d : TimeSeries m → TimeSeries m → ℝ}
    (T_B : TimeSeries nB) (hB : m ≤ nB) (i : Fin (nB - m + 1)) {r : ℝ}
    (hex : ∃ j : Fin (nB - m + 1), ¬ inExclusionZone m i.1 j.1)
    (hle : ∀ j : Fin (nB - m + 1), ¬ inExclusionZone m i.1 j.1 →
      r ≤ d (subsequence T_B m hB i) (subsequence T_B m hB j)) :
    r ≤ selfJoinMatrixProfileReal d T_B hB i := by
  have hne : ((Finset.univ : Finset (Fin (nB - m + 1))).filter
      fun j ↦ ¬ inExclusionZone m i.1 j.1).Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
  simp only [selfJoinMatrixProfileReal, selfJoinMatrixProfile, hne, ↓reduceDIte,
    WithTop.untopD_coe, Finset.le_inf'_iff]
  intro j hj
  exact hle j (Finset.mem_filter.1 hj).2

/-- Upper bound for `selfJoinMatrixProfileReal` from any non-excluded index `j`. -/
theorem selfJoinMatrixProfileReal_le {nB m : ℕ} {d : TimeSeries m → TimeSeries m → ℝ}
    (T_B : TimeSeries nB) (hB : m ≤ nB) (i j : Fin (nB - m + 1))
    (hj : ¬ inExclusionZone m i.1 j.1) :
    selfJoinMatrixProfileReal d T_B hB i ≤
      d (subsequence T_B m hB i) (subsequence T_B m hB j) := by
  have hmem : j ∈ (Finset.univ : Finset (Fin (nB - m + 1))).filter
      fun k ↦ ¬ inExclusionZone m i.1 k.1 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
  have hne : ((Finset.univ : Finset (Fin (nB - m + 1))).filter
      fun k ↦ ¬ inExclusionZone m i.1 k.1).Nonempty := ⟨j, hmem⟩
  simp only [selfJoinMatrixProfileReal, selfJoinMatrixProfile, hne, ↓reduceDIte,
    WithTop.untopD_coe]
  exact Finset.inf'_le (fun k ↦ d (subsequence T_B m hB i) (subsequence T_B m hB k)) hmem

/-- Processed matrix profile `P'_B` computed in lines 7–10 of Algorithm 1 (`main.tex:354-359`):
subtracts `S` from `P_B` and masks the `± m / 2` exclusion zone around every chosen dictionary
start index with `∞` (`⊤`). -/
def processedMatrixProfile {N : ℕ} (P_B S : Fin N → ℝ) (chosen : List (Fin N)) (m : ℕ)
    (k : Fin N) : WithTop ℝ :=
  if ∃ c ∈ chosen, inExclusionZone m c.1 k.1 then ⊤ else ↑(P_B k - S k)

/-- Evaluation of `processedMatrixProfile` at an excluded index. -/
theorem processedMatrixProfile_eq_top {N : ℕ} (P_B S : Fin N → ℝ) (chosen : List (Fin N))
    (m : ℕ) {k : Fin N} (hex : ∃ c ∈ chosen, inExclusionZone m c.1 k.1) :
    processedMatrixProfile P_B S chosen m k = ⊤ := by
  simp only [processedMatrixProfile, hex, ↓reduceIte]

/-- Evaluation of `processedMatrixProfile` at an unexcluded index. -/
theorem processedMatrixProfile_eq_coe {N : ℕ} (P_B S : Fin N → ℝ) (chosen : List (Fin N))
    (m : ℕ) {k : Fin N} (hnot : ∀ c ∈ chosen, ¬ inExclusionZone m c.1 k.1) :
    processedMatrixProfile P_B S chosen m k = ↑(P_B k - S k) := by
  have hne : ¬ ∃ c ∈ chosen, inExclusionZone m c.1 k.1 := by push Not; exact hnot
  simp only [processedMatrixProfile, hne, ↓reduceIte]

/-- Smallest-index `argmin` of a function `f : Fin N → WithTop ℝ` on a nonempty index set
(`main.tex:360`). -/
noncomputable def argminWithTop {N : ℕ} (f : Fin N → WithTop ℝ) (hN : 0 < N) : Fin N := by
  classical
  exact (List.finRange N).foldl
    (fun best k ↦ if f k < f best then k else best) ⟨0, hN⟩

private theorem argminWithTop_foldl_le {N : ℕ} (f : Fin N → WithTop ℝ)
    (l : List (Fin N)) (init : Fin N) :
    let res := l.foldl (fun best k ↦ if f k < f best then k else best) init
    f res ≤ f init ∧ ∀ k ∈ l, f res ≤ f k := by
  induction l generalizing init with
  | nil =>
      exact ⟨le_rfl, fun _ hk ↦ by simp at hk⟩
  | cons a t ih =>
      simp only [List.foldl_cons]
      by_cases h : f a < f init
      · simp only [h, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih a
        refine ⟨h1.trans h.le, fun k hk ↦ ?_⟩
        rcases List.mem_cons.1 hk with rfl | hk'
        · exact h1
        · exact h2 k hk'
      · simp only [h, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih init
        refine ⟨h1, fun k hk ↦ ?_⟩
        rcases List.mem_cons.1 hk with rfl | hk'
        · exact h1.trans (not_lt.1 h)
        · exact h2 k hk'

/-- `argminWithTop f hN` attains the global minimum of `f` on `Fin N`. -/
theorem argminWithTop_le {N : ℕ} (f : Fin N → WithTop ℝ) (hN : 0 < N) (k : Fin N) :
    f (argminWithTop f hN) ≤ f k := by
  classical
  have h := (argminWithTop_foldl_le f (List.finRange N) ⟨0, hN⟩).2 k (List.mem_finRange k)
  simpa only [argminWithTop] using h

/-- If `f k < f j` for all `j ≠ k`, then `argminWithTop f hN = k`. -/
theorem argminWithTop_eq_of_strict_min {N : ℕ} (f : Fin N → WithTop ℝ) (hN : 0 < N)
    {k : Fin N} (hk : ∀ j : Fin N, j ≠ k → f k < f j) :
    argminWithTop f hN = k := by
  by_contra hne
  have h1 := argminWithTop_le f hN k
  have h2 := hk (argminWithTop f hN) hne
  exact not_lt_of_ge h1 h2

/-- If `f 0 ≤ f k` for all `k`, then `argminWithTop f hN = ⟨0, hN⟩` (smallest-index tie break). -/
theorem argminWithTop_eq_zero_of_le {N : ℕ} (f : Fin N → WithTop ℝ) (hN : 0 < N)
    (h0 : ∀ k : Fin N, f ⟨0, hN⟩ ≤ f k) :
    argminWithTop f hN = ⟨0, hN⟩ := by
  classical
  have hfold : ∀ (l : List (Fin N)),
      l.foldl (fun best k ↦ if f k < f best then k else best) ⟨0, hN⟩ = ⟨0, hN⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
        have hna : ¬ f a < f ⟨0, hN⟩ := not_lt_of_ge (h0 a)
        simp only [List.foldl_cons, hna, ↓reduceIte, ih]
  simpa only [argminWithTop] using hfold (List.finRange N)

/-- Mutable state maintained across iterations of Algorithm 1 (`LearnDictionary`,
`main.tex:347-374`). -/
structure LearnState (nB m : ℕ) where
  /-- Start indices `j` of subsequences added to `𝐃_B` (newest first). -/
  chosen : List (Fin (nB - m + 1))
  /-- Learned dictionary `𝐃_B`. -/
  dict : Dictionary
  /-- Merged distance profile `S` (line 4, lines 15–19). -/
  mergedDP : Fin (nB - m + 1) → ℝ
  /-- Whether `S` has been initialized from the first added dictionary element (line 16). -/
  hasMergedDP : Bool

/-- Initial state of Algorithm 1 before entering the main loop (`main.tex:351-352`). -/
def learnDictionaryInit (nB m : ℕ) : LearnState nB m :=
  ⟨[], [], fun _ ↦ 0, false⟩

/-- Distance-profile update (lines 15–19 of Algorithm 1, `main.tex:366-371`):
computes `S' = GetDistanceProfile(T_B, T_B[j : j + m])`, setting `S ← S'` on the first
iteration and `S ← ElementwiseMin(S, S')` thereafter. -/
def updateMergedDP {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB) (j : Fin (nB - m + 1))
    (st : LearnState nB m) : Fin (nB - m + 1) → ℝ :=
  let S' := distanceProfile d (subsequence T_B m hB j) T_B hB
  if !st.hasMergedDP then
    fun i ↦ S' i
  else
    fun i ↦ min (st.mergedDP i) (S' i)

/-- Main `while True` loop of Algorithm 1 (`LearnDictionary`, `main.tex:353-372`), parameterized
by a termination predicate `termCond` (supporting both memory-budget and max-error stopping
criteria, `main.tex:458-461`) and an iteration cap `fuel`. Stops early once all indices lie in
the exclusion zone of previously selected dictionary elements. -/
noncomputable def learnDictionaryLoop {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool) :
    ℕ → LearnState nB m → LearnState nB m
  | 0, st => st
  | fuel + 1, st =>
      let P'_B := processedMatrixProfile P_B st.mergedDP st.chosen m
      let j := argminWithTop P'_B (Nat.succ_pos _)
      let entry : DictEntry := ⟨m, subsequence T_B m hB j⟩
      let st₁ : LearnState nB m :=
        ⟨j :: st.chosen, entry :: st.dict, st.mergedDP, st.hasMergedDP⟩
      if termCond st₁ then
        st₁
      else
        let S_next := updateMergedDP d T_B hB j st
        let st₂ : LearnState nB m := ⟨st₁.chosen, st₁.dict, S_next, true⟩
        if _ : ∃ k : Fin (nB - m + 1), ∀ c ∈ st₂.chosen, ¬ inExclusionZone m c.1 k.1 then
          learnDictionaryLoop d T_B hB P_B termCond fuel st₂
        else
          st₂

/-- **Algorithm 1 (`LearnDictionary`, `alg:dictionary`, `main.tex:339-376`)**: runs
`learnDictionaryLoop` from `learnDictionaryInit nB m` using the self-join profile `P_B`
(either exact `selfJoinMatrixProfileReal` or an approximate self-join profile as in
`main.tex:381, 473`) for up to `maxSteps` iterations. -/
noncomputable def learnDictionary {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    (maxSteps : ℕ := nB - m + 1) : LearnState nB m :=
  learnDictionaryLoop d T_B hB P_B termCond maxSteps (learnDictionaryInit nB m)

/-- Unfolding equation connecting `learnDictionary` to `learnDictionaryLoop`. -/
theorem learnDictionary_eq_loop {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    (maxSteps : ℕ) :
    learnDictionary d T_B hB P_B termCond maxSteps =
      learnDictionaryLoop d T_B hB P_B termCond maxSteps (learnDictionaryInit nB m) := by
  rfl

/-- One-step reduction equation for `learnDictionaryLoop` when `termCond` does not trigger
and an unexcluded index remains. -/
theorem learnDictionaryLoop_succ_continue {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    (fuel : ℕ) (st : LearnState nB m)
    {j : Fin (nB - m + 1)}
    (hj : argminWithTop (processedMatrixProfile P_B st.mergedDP st.chosen m) (Nat.succ_pos _) = j)
    (hterm : termCond ⟨j :: st.chosen, ⟨m, subsequence T_B m hB j⟩ :: st.dict,
      st.mergedDP, st.hasMergedDP⟩ = false)
    (hmore : ∃ k : Fin (nB - m + 1), ∀ c ∈ j :: st.chosen, ¬ inExclusionZone m c.1 k.1) :
    learnDictionaryLoop d T_B hB P_B termCond (fuel + 1) st =
      learnDictionaryLoop d T_B hB P_B termCond fuel
        ⟨j :: st.chosen, ⟨m, subsequence T_B m hB j⟩ :: st.dict,
          updateMergedDP d T_B hB j st, true⟩ := by
  simp only [learnDictionaryLoop, hj, hterm, Bool.false_eq_true, ↓reduceIte, hmore, ↓reduceDIte]

/-- One-step termination equation for `learnDictionaryLoop` when `termCond` does not trigger
and all indices become excluded after adding `j`. -/
theorem learnDictionaryLoop_succ_exhaust {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    (fuel : ℕ) (st : LearnState nB m)
    {j : Fin (nB - m + 1)}
    (hj : argminWithTop (processedMatrixProfile P_B st.mergedDP st.chosen m) (Nat.succ_pos _) = j)
    (hterm : termCond ⟨j :: st.chosen, ⟨m, subsequence T_B m hB j⟩ :: st.dict,
      st.mergedDP, st.hasMergedDP⟩ = false)
    (hexh : ∀ k : Fin (nB - m + 1), ∃ c ∈ j :: st.chosen, inExclusionZone m c.1 k.1) :
    learnDictionaryLoop d T_B hB P_B termCond (fuel + 1) st =
      ⟨j :: st.chosen, ⟨m, subsequence T_B m hB j⟩ :: st.dict,
        updateMergedDP d T_B hB j st, true⟩ := by
  have hnomore : ¬ ∃ k : Fin (nB - m + 1), ∀ c ∈ j :: st.chosen, ¬ inExclusionZone m c.1 k.1 := by
    push Not
    exact hexh
  simp only [learnDictionaryLoop, hj, hterm, Bool.false_eq_true, ↓reduceIte, hnomore, ↓reduceDIte]

/-- Coordinate evaluation of `updateMergedDP` on the first iteration (`hasMergedDP = false`). -/
theorem updateMergedDP_of_false {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB) (j : Fin (nB - m + 1))
    {st : LearnState nB m} (hflag : st.hasMergedDP = false) (i : Fin (nB - m + 1)) :
    updateMergedDP d T_B hB j st i = d (subsequence T_B m hB j) (subsequence T_B m hB i) := by
  simp only [updateMergedDP, hflag, Bool.not_false, ↓reduceIte, distanceProfile_apply]

/-- Initial state has empty `chosen`, empty `dict`, zero `mergedDP`, and `hasMergedDP = false`. -/
@[simp]
theorem learnDictionaryInit_chosen (nB m : ℕ) : (learnDictionaryInit nB m).chosen = [] := by
  rfl

/-- Initial state `mergedDP` is identically zero. -/
@[simp]
theorem learnDictionaryInit_mergedDP (nB m : ℕ) (i : Fin (nB - m + 1)) :
    (learnDictionaryInit nB m).mergedDP i = 0 := by
  rfl

/-- Initial state has `hasMergedDP = false`. -/
@[simp]
theorem learnDictionaryInit_hasMergedDP (nB m : ℕ) :
    (learnDictionaryInit nB m).hasMergedDP = false := by
  rfl

/-- Termination condition 1 (`main.tex:458`): stop once the dictionary reaches `budget` entries. -/
def memoryTermCond {nB m : ℕ} (budget : ℕ) (st : LearnState nB m) : Bool :=
  decide (budget ≤ st.dict.length)

/-- Termination condition 2 (`main.tex:458`): stop once the theoretical max error drops to at
most `eps` (noncomputable over `ℝ`). -/
noncomputable def maxErrorTermCond {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB) (eps : ℝ) (st : LearnState nB m) : Bool := by
  classical
  exact if hD : (dictAllSubsequences st.dict m).Nonempty then
    decide (maxError d T_B st.dict hB hD ≤ eps)
  else
    false

/-! ### Loop invariants, Proposition 1 (`prop:false`), and End-to-End Guarantees -/

private structure LearnInv {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB) (st : LearnState nB m) : Prop where
  dict_eq : st.dict = st.chosen.map fun j ↦ ⟨m, subsequence T_B m hB j⟩
  pairwise_sep : st.chosen.Pairwise fun a b ↦ ¬ inExclusionZone m a.1 b.1
  empty_of_uninit : st.hasMergedDP = false → st.chosen = []
  mergedDP_spec : (∀ x y, d x y = d y x) → st.hasMergedDP = true →
    ∃ hD : (dictAllSubsequences st.dict m).Nonempty,
      ∀ i : Fin (nB - m + 1),
        st.mergedDP i = nnDist d (subsequence T_B m hB i) (dictAllSubsequences st.dict m) hD

private theorem learnInv_step_dict_sub {nB m : ℕ} (T_B : TimeSeries nB) (hB : m ≤ nB)
    {chosen : List (Fin (nB - m + 1))} {dict : Dictionary}
    (hdict : dict = chosen.map fun j ↦ ⟨m, subsequence T_B m hB j⟩) :
    dictAllSubsequences dict m ⊆ allSubsequencesSet T_B m hB := by
  intro x hx
  obtain ⟨e, he, hlen, i, rfl⟩ := mem_dictAllSubsequences.1 hx
  rw [hdict, List.mem_map] at he
  obtain ⟨j, _, rfl⟩ := he
  have hmem : subsequence (subsequence T_B m hB j) m hlen i ∈
      allSubsequencesSet (subsequence T_B m hB j) m hlen :=
    subsequence_mem_allSubsequencesSet _ m hlen i
  rw [allSubsequencesSet_self, Finset.mem_singleton] at hmem
  rw [hmem]
  exact subsequence_mem_allSubsequencesSet T_B m hB j

private theorem learnInv_update {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB) (P_B : Fin (nB - m + 1) → ℝ)
    {st : LearnState nB m} (hinv : LearnInv d T_B hB st)
    (hunexcl : ∃ k : Fin (nB - m + 1), ∀ c ∈ st.chosen, ¬ inExclusionZone m c.1 k.1) :
    let P'_B := processedMatrixProfile P_B st.mergedDP st.chosen m
    let j := argminWithTop P'_B (Nat.succ_pos _)
    let entry : DictEntry := ⟨m, subsequence T_B m hB j⟩
    let st₁ : LearnState nB m := ⟨j :: st.chosen, entry :: st.dict, st.mergedDP, st.hasMergedDP⟩
    let st₂ : LearnState nB m :=
      ⟨st₁.chosen, st₁.dict, updateMergedDP d T_B hB j st, true⟩
    (∀ c ∈ st.chosen, ¬ inExclusionZone m j.1 c.1) ∧
      LearnInv d T_B hB st₂ := by
  classical
  dsimp only
  set P'_B := processedMatrixProfile P_B st.mergedDP st.chosen m
  set j := argminWithTop P'_B (Nat.succ_pos _)
  obtain ⟨k, hk⟩ := hunexcl
  have hPk : P'_B k ≠ ⊤ := by
    have hnot : ¬ ∃ c ∈ st.chosen, inExclusionZone m c.1 k.1 := by
      push Not; exact hk
    simp only [P'_B, processedMatrixProfile, hnot, ↓reduceIte]
    exact WithTop.coe_ne_top
  have hPj : P'_B j ≠ ⊤ := by
    intro htop
    have hle := argminWithTop_le P'_B (Nat.succ_pos _) k
    rw [htop, top_le_iff] at hle
    exact hPk hle
  have hj_unexcl : ∀ c ∈ st.chosen, ¬ inExclusionZone m c.1 j.1 := by
    by_contra hex
    push Not at hex
    have htop : P'_B j = ⊤ := by
      simp only [P'_B, processedMatrixProfile, hex, ↓reduceIte]
    exact hPj htop
  have hj_sym : ∀ c ∈ st.chosen, ¬ inExclusionZone m j.1 c.1 :=
    fun c hc ↦ (inExclusionZone_comm m j.1 c.1).not.2 (hj_unexcl c hc)
  refine ⟨hj_sym, ?_⟩
  refine ⟨?_, List.pairwise_cons.2 ⟨hj_sym, hinv.pairwise_sep⟩, (fun h ↦ by cases h), ?_⟩
  · simp [hinv.dict_eq]
  · intro hsym _
    have hne : (dictAllSubsequences (⟨m, subsequence T_B m hB j⟩ :: st.dict) m).Nonempty :=
      dictAllSubsequences_nonempty_iff.2 ⟨⟨m, subsequence T_B m hB j⟩, List.mem_cons_self, le_rfl⟩
    refine ⟨hne, fun i ↦ ?_⟩
    simp only [updateMergedDP]
    cases hflag : st.hasMergedDP
    · -- First iteration: `st.dict = []`
      have hch : st.chosen = [] := hinv.empty_of_uninit hflag
      have hdict0 : st.dict = [] := by simp [hinv.dict_eq, hch]
      simp only [Bool.not_false, ↓reduceIte, distanceProfile_apply]
      have hset : dictAllSubsequences (⟨m, subsequence T_B m hB j⟩ :: st.dict) m =
          {subsequence T_B m hB j} := by
        rw [hdict0, dictAllSubsequences_cons_of_le (le_refl m), dictAllSubsequences_nil,
          Finset.union_empty, allSubsequencesSet_self]
      rw [hsym]
      have hsingle := nnDist_singleton d (subsequence T_B m hB i) (subsequence T_B m hB j)
      symm
      convert hsingle using 2
    · -- Subsequent iteration: `st.hasMergedDP = true`
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, distanceProfile_apply]
      obtain ⟨hD', hspec⟩ := hinv.mergedDP_spec hsym hflag
      rw [hspec i, hsym]
      have hcons : dictAllSubsequences (⟨m, subsequence T_B m hB j⟩ :: st.dict) m =
          {subsequence T_B m hB j} ∪ dictAllSubsequences st.dict m := by
        rw [dictAllSubsequences_cons_of_le (le_refl m), allSubsequencesSet_self]
      have hunion := nnDist_union d (subsequence T_B m hB i)
        (Finset.singleton_nonempty (subsequence T_B m hB j)) hD'
      rw [nnDist_singleton] at hunion
      rw [min_comm]
      symm
      convert hunion using 2

private theorem learnDictionaryLoop_invariants {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool) :
    ∀ (fuel : ℕ) (st : LearnState nB m),
      LearnInv d T_B hB st →
      (∃ k : Fin (nB - m + 1), ∀ c ∈ st.chosen, ¬ inExclusionZone m c.1 k.1) →
      let res := learnDictionaryLoop d T_B hB P_B termCond fuel st
      res.dict = res.chosen.map (fun j ↦ ⟨m, subsequence T_B m hB j⟩) ∧
        res.chosen.Pairwise (fun a b ↦ ¬ inExclusionZone m a.1 b.1) ∧
        (0 < fuel → res.chosen ≠ []) ∧
        ((∀ x y, d x y = d y x) → res.hasMergedDP = true →
          termCond res = false →
          ∃ hD : (dictAllSubsequences res.dict m).Nonempty,
            ∀ i : Fin (nB - m + 1),
              res.mergedDP i = nnDist d (subsequence T_B m hB i)
                (dictAllSubsequences res.dict m) hD) := by
  intro fuel
  induction fuel with
  | zero =>
      intro st hinv _
      refine ⟨hinv.dict_eq, hinv.pairwise_sep, fun h ↦ absurd h (Nat.lt_irrefl 0),
        fun hsym hflag _ ↦ hinv.mergedDP_spec hsym hflag⟩
  | succ fuel ih =>
      intro st hinv hunexcl
      obtain ⟨hj_sym, hinv₂⟩ := learnInv_update d T_B hB P_B hinv hunexcl
      dsimp only [learnDictionaryLoop]
      set P'_B := processedMatrixProfile P_B st.mergedDP st.chosen m
      set j := argminWithTop P'_B (Nat.succ_pos _)
      set entry : DictEntry := ⟨m, subsequence T_B m hB j⟩
      set st₁ : LearnState nB m := ⟨j :: st.chosen, entry :: st.dict, st.mergedDP, st.hasMergedDP⟩
      by_cases hterm : termCond st₁ = true
      · simp only [hterm, ↓reduceIte]
        refine ⟨by simp [st₁, entry, hinv.dict_eq],
          List.pairwise_cons.2 ⟨hj_sym, hinv.pairwise_sep⟩,
          fun _ ↦ List.cons_ne_nil _ _,
          fun _ _ hf ↦ by simp at hf⟩
      · simp only [hterm, Bool.false_eq_true, ↓reduceIte]
        set st₂ : LearnState nB m :=
          ⟨st₁.chosen, st₁.dict, updateMergedDP d T_B hB j st, true⟩
        by_cases hmore : ∃ k : Fin (nB - m + 1), ∀ c ∈ st₂.chosen, ¬ inExclusionZone m c.1 k.1
        · rw [dite_eq_left hmore]
          obtain ⟨h1, h2, h3, h4⟩ := ih st₂ hinv₂ hmore
          refine ⟨h1, h2, fun _ ↦ ?_, h4⟩
          cases fuel with
          | zero => simp [learnDictionaryLoop]
          | succ f => exact h3 (Nat.succ_pos f)
        · rw [dite_eq_right (fun h ↦ False.elim (hmore h))]
          refine ⟨hinv₂.dict_eq, hinv₂.pairwise_sep, fun _ ↦ List.cons_ne_nil _ _,
            fun hsym hflag _ ↦ hinv₂.mergedDP_spec hsym hflag⟩

private theorem learnDictionary_invariants {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    (maxSteps : ℕ) :
    let res := learnDictionary d T_B hB P_B termCond maxSteps
    res.dict = res.chosen.map (fun j ↦ ⟨m, subsequence T_B m hB j⟩) ∧
      res.chosen.Pairwise (fun a b ↦ ¬ inExclusionZone m a.1 b.1) ∧
      (0 < maxSteps → res.chosen ≠ []) ∧
      ((∀ x y, d x y = d y x) → res.hasMergedDP = true →
        termCond res = false →
        ∃ hD : (dictAllSubsequences res.dict m).Nonempty,
          ∀ i : Fin (nB - m + 1),
            res.mergedDP i = nnDist d (subsequence T_B m hB i)
              (dictAllSubsequences res.dict m) hD) := by
  have hinit : LearnInv d T_B hB (learnDictionaryInit nB m) :=
    ⟨rfl, List.Pairwise.nil, fun _ ↦ rfl, fun _ h ↦ by cases h⟩
  have hunexcl : ∃ k : Fin (nB - m + 1),
      ∀ c ∈ (learnDictionaryInit nB m).chosen, ¬ inExclusionZone m c.1 k.1 :=
    ⟨⟨0, Nat.succ_pos _⟩, fun _ hc ↦ by simp [learnDictionaryInit] at hc⟩
  exact learnDictionaryLoop_invariants d T_B hB P_B termCond maxSteps _ hinit hunexcl

/-- **Proposition 1 (`prop:false`, `main.tex:562-565`)**: given a time series `T_B` and
subsequence length `m ≤ n_B`, the all-subsequences set `𝐃_{B,m}` of any dictionary `𝐃_B`
returned by Algorithm 1 (`learnDictionary`) is a subset of `𝐁_m`. -/
theorem proposition_dictAllSubsequences_subset {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    (maxSteps : ℕ := nB - m + 1) :
    dictAllSubsequences (learnDictionary d T_B hB P_B termCond maxSteps).dict m ⊆
      allSubsequencesSet T_B m hB :=
  learnInv_step_dict_sub T_B hB
    (learnDictionary_invariants d T_B hB P_B termCond maxSteps).1

/-- Algorithm 1 (`learnDictionary`) produces a dictionary with nonempty `𝐃_{B,m}` whenever at
least one iteration is allowed (`0 < maxSteps`), because insertion occurs before the termination
check (`main.tex:362-365`). -/
theorem learnDictionary_dictAllSubsequences_nonempty {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    {maxSteps : ℕ} (hSteps : 0 < maxSteps) :
    (dictAllSubsequences (learnDictionary d T_B hB P_B termCond maxSteps).dict m).Nonempty := by
  have hres := learnDictionary_invariants d T_B hB P_B termCond maxSteps
  obtain ⟨j, tl, hch⟩ := List.exists_cons_of_ne_nil (hres.2.2.1 hSteps)
  refine dictAllSubsequences_nonempty_iff.2 ⟨⟨m, subsequence T_B m hB j⟩, ?_, le_rfl⟩
  rw [hres.1, hch]
  exact List.mem_cons_self

/-- Pairwise exclusion-zone separation of all start indices selected by Algorithm 1. -/
theorem learnDictionary_chosen_pairwise {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    (maxSteps : ℕ := nB - m + 1) :
    (learnDictionary d T_B hB P_B termCond maxSteps).chosen.Pairwise
      fun a b ↦ ¬ inExclusionZone m a.1 b.1 :=
  (learnDictionary_invariants d T_B hB P_B termCond maxSteps).2.1

/-- Loop invariant for the merged distance profile `S` in Algorithm 1 (`main.tex:383, 466`):
whenever `d` is symmetric and Algorithm 1 finishes without early break on the last step,
`S[i] = NNDist(T_B[i], 𝐃_{B,m})` for every `i`, and consequently `max_i S[i] = e_max`. -/
theorem learnDictionary_mergedDP_eq_nnDist {nB m : ℕ}
    {d : TimeSeries m → TimeSeries m → ℝ} (hsym : ∀ x y, d x y = d y x)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    {maxSteps : ℕ}
    (hflag : (learnDictionary d T_B hB P_B termCond maxSteps).hasMergedDP = true)
    (hnoterm : termCond (learnDictionary d T_B hB P_B termCond maxSteps) = false) :
    ∃ hD : (dictAllSubsequences (learnDictionary d T_B hB P_B termCond maxSteps).dict m).Nonempty,
      (∀ i : Fin (nB - m + 1),
        (learnDictionary d T_B hB P_B termCond maxSteps).mergedDP i =
          nnDist d (subsequence T_B m hB i)
            (dictAllSubsequences (learnDictionary d T_B hB P_B termCond maxSteps).dict m) hD) ∧
      Finset.univ.sup' Finset.univ_nonempty
        (learnDictionary d T_B hB P_B termCond maxSteps).mergedDP =
        maxError d T_B (learnDictionary d T_B hB P_B termCond maxSteps).dict hB hD := by
  obtain ⟨hD, hspec⟩ :=
    (learnDictionary_invariants d T_B hB P_B termCond maxSteps).2.2.2 hsym hflag hnoterm
  refine ⟨hD, hspec, ?_⟩
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [hspec i]
    exact nnDist_le_maxError d T_B _ hB hD (subsequence_mem_allSubsequencesSet T_B m hB i)
  · rw [maxError_le_iff]
    intro x hx
    obtain ⟨i, rfl⟩ := (mem_allSubsequencesSet T_B m hB).1 hx
    rw [← hspec i]
    exact Finset.le_sup'
      (f := (learnDictionary d T_B hB P_B termCond maxSteps).mergedDP)
      (Finset.mem_univ i)

/-- **End-to-End Guarantee 1 (`alg:dictionary` + `alg:dict_join` + `prop:false` + `lem:false`)**:
joining any query time series `T_A` with a dictionary learned by Algorithm 1 via Algorithm 2
never underestimates the exact matrix profile `P_{AB}`. -/
theorem learnDictionary_join_no_false_negative {nA nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    {maxSteps : ℕ} (hSteps : 0 < maxSteps)
    (i : Fin (nA - m + 1)) :
    ↑(matrixProfile d T_A T_B hA hB i) ≤
      joinDictionary d T_A (learnDictionary d T_B hB P_B termCond maxSteps).dict hA i := by
  have hD := learnDictionary_dictAllSubsequences_nonempty d T_B hB P_B termCond hSteps
  have hsub := proposition_dictAllSubsequences_subset d T_B hB P_B termCond maxSteps
  rw [joinDictionary_eq_approxMatrixProfile d T_A _ hA hD i, WithTop.coe_le_coe]
  exact lemma_no_false_negative d T_A T_B _ hA hB hD hsub i

/-- **End-to-End Guarantee 2 (`alg:dictionary` + `alg:dict_join` + `prop:false` + `lem:error`)**:
for any distance `d` satisfying the triangle inequality, joining any `T_A` with a dictionary
learned by Algorithm 1 via Algorithm 2 satisfies `|P̂_{AB}[i] - P_{AB}[i]| ≤ e_max`. -/
theorem learnDictionary_join_max_error {nA nB m : ℕ}
    {d : TimeSeries m → TimeSeries m → ℝ}
    (htri : ∀ x y z : TimeSeries m, d x z ≤ d x y + d y z)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    {maxSteps : ℕ} (hSteps : 0 < maxSteps)
    (i : Fin (nA - m + 1)) :
    let D := (learnDictionary d T_B hB P_B termCond maxSteps).dict
    let hD := learnDictionary_dictAllSubsequences_nonempty d T_B hB P_B termCond hSteps
    joinDictionary d T_A D hA i = ↑(approxMatrixProfile d T_A D hA hD i) ∧
      |approxMatrixProfile d T_A D hA hD i - matrixProfile d T_A T_B hA hB i| ≤
        maxError d T_B D hB hD := by
  have hD := learnDictionary_dictAllSubsequences_nonempty d T_B hB P_B termCond hSteps
  have hsub := proposition_dictAllSubsequences_subset d T_B hB P_B termCond maxSteps
  exact ⟨joinDictionary_eq_approxMatrixProfile d T_A _ hA hD i,
    abs_approxMatrixProfile_sub_matrixProfile_le htri T_A T_B _ hA hB hD hsub i⟩

/-! ### Context Windows and Overlap Merging (`main.tex:427-454`, Fig. 6) -/

/-- A contiguous slice `[start, start + len)` of a length-`n` time series `T`, used to model
context-windowed and overlap-merged dictionary segments (`main.tex:428-454`). -/
@[ext]
structure Slice (n : ℕ) where
  /-- Zero-based starting index in `T`. -/
  start : ℕ
  /-- Length of the contiguous slice. -/
  len : ℕ
  /-- The slice lies within `T`. -/
  end_le : start + len ≤ n

/-- Extract the contiguous `DictEntry` corresponding to `s : Slice n` from `T : TimeSeries n`. -/
def Slice.toDictEntry {n : ℕ} (T : TimeSeries n) (s : Slice n) : DictEntry :=
  ⟨s.len, WithLp.toLp 2 fun k : Fin s.len ↦ T ⟨s.start + k.1, by have := s.end_le; omega⟩⟩

/-- Length of a `Slice.toDictEntry` equals `s.len`. -/
@[simp]
theorem Slice.toDictEntry_len {n : ℕ} (T : TimeSeries n) (s : Slice n) :
    (s.toDictEntry T).len = s.len := by
  rfl

/-- Coordinate evaluation of a `Slice.toDictEntry`. -/
theorem Slice.toDictEntry_series_apply {n : ℕ} (T : TimeSeries n) (s : Slice n)
    (k : Fin (s.toDictEntry T).len) :
    (s.toDictEntry T).series k =
      T ⟨s.start + k.1, by have := s.toDictEntry_len T; have := s.end_le; have := k.2; omega⟩ := by
  rfl

/-- Convert a list of contiguous slices of `T` into a `Dictionary`. -/
def slicesToDictionary {n : ℕ} (T : TimeSeries n) (slices : List (Slice n)) : Dictionary :=
  slices.map (Slice.toDictEntry T)

/-- **Proposition 1 for general slice dictionaries (context windows & merged segments)**:
any dictionary consisting of contiguous slices of `T_B` satisfies `𝐃_{B,m} ⊆ 𝐁_m`. -/
theorem dictAllSubsequences_slicesToDictionary_subset {nB m : ℕ}
    (T_B : TimeSeries nB) (hB : m ≤ nB) (slices : List (Slice nB)) :
    dictAllSubsequences (slicesToDictionary T_B slices) m ⊆ allSubsequencesSet T_B m hB := by
  intro x hx
  obtain ⟨e, he, hlen, i, rfl⟩ := mem_dictAllSubsequences.1 hx
  rw [slicesToDictionary, List.mem_map] at he
  obtain ⟨s, _, rfl⟩ := he
  have hlen' : m ≤ s.len := hlen
  have hi' : i.1 < s.len - m + 1 := i.2
  have hend : s.start + s.len ≤ nB := s.end_le
  refine (mem_allSubsequencesSet T_B m hB).2 ⟨⟨s.start + i.1, by omega⟩, ?_⟩
  ext k
  rw [subsequence_apply, subsequence_apply]
  simp only [Slice.toDictEntry]
  exact congrArg (fun idx : Fin nB ↦ T_B idx) (Fin.ext (by dsimp only; omega))

/-- Context-window expansion (`main.tex:428-430`): extends a slice by `leftPad` points on the
left and `rightPad` points on the right, clamped to `[0, n]`. -/
def Slice.extendContext {n : ℕ} (s : Slice n) (leftPad rightPad : ℕ) : Slice n where
  start := s.start - leftPad
  len := min n (s.start + s.len + rightPad) - (s.start - leftPad)
  end_le := by have := s.end_le; omega

/-- Merging two slices `s₁, s₂` into their minimal covering slice `[min a₁ a₂, max b₁ b₂)`
(`main.tex:452-454`, Fig. 6). -/
def Slice.merge {n : ℕ} (s₁ s₂ : Slice n) : Slice n where
  start := min s₁.start s₂.start
  len := max (s₁.start + s₁.len) (s₂.start + s₂.len) - min s₁.start s₂.start
  end_le := by have := s₁.end_le; have := s₂.end_le; omega

/-- Length formula for a merged slice. -/
@[simp]
theorem Slice.merge_len {n : ℕ} (s₁ s₂ : Slice n) :
    (s₁.merge s₂).len = max (s₁.start + s₁.len) (s₂.start + s₂.len) - min s₁.start s₂.start := by
  rfl

/-- Start index formula for a merged slice. -/
@[simp]
theorem Slice.merge_start {n : ℕ} (s₁ s₂ : Slice n) :
    (s₁.merge s₂).start = min s₁.start s₂.start := by
  rfl

private theorem slice_subsequences_mono {n m : ℕ} (T : TimeSeries n)
    {s₁ s₂ : Slice n} (hstart : s₂.start ≤ s₁.start)
    (hend : s₁.start + s₁.len ≤ s₂.start + s₂.len) :
    dictAllSubsequences [s₁.toDictEntry T] m ⊆ dictAllSubsequences [s₂.toDictEntry T] m := by
  intro x hx
  obtain ⟨e, he, hlen, i, rfl⟩ := mem_dictAllSubsequences.1 hx
  rw [List.mem_singleton] at he
  subst he
  have hlen1 : m ≤ s₁.len := hlen
  have hi1 : i.1 < s₁.len - m + 1 := i.2
  have hlen2 : m ≤ (s₂.toDictEntry T).len := by
    simp only [Slice.toDictEntry]
    omega
  refine mem_dictAllSubsequences.2
    ⟨s₂.toDictEntry T, List.mem_singleton_self _, hlen2,
      ⟨s₁.start - s₂.start + i.1, by simp only [Slice.toDictEntry]; omega⟩, ?_⟩
  ext k
  rw [subsequence_apply, subsequence_apply]
  simp only [Slice.toDictEntry]
  exact congrArg (fun idx : Fin n ↦ T idx) (Fin.ext (by dsimp only; omega))

/-- Merging two slices `s₁, s₂` into `s₁.merge s₂` preserves all length-`m` subsequences of both
slices (and may cover additional spanning subsequences of `T`). -/
theorem dictAllSubsequences_subset_merge {n m : ℕ} (T : TimeSeries n) (s₁ s₂ : Slice n) :
    dictAllSubsequences [s₁.toDictEntry T, s₂.toDictEntry T] m ⊆
      dictAllSubsequences [(s₁.merge s₂).toDictEntry T] m := by
  intro x hx
  obtain ⟨e, he, hlen, i, rfl⟩ := mem_dictAllSubsequences.1 hx
  rcases List.mem_cons.1 he with rfl | he'
  · exact slice_subsequences_mono T (Nat.min_le_left _ _)
      (by simp only [Slice.merge]; omega)
      (mem_dictAllSubsequences.2 ⟨s₁.toDictEntry T, List.mem_singleton_self _, hlen, i, rfl⟩)
  · rw [List.mem_singleton] at he'
    subst he'
    exact slice_subsequences_mono T (Nat.min_le_right _ _)
      (by simp only [Slice.merge]; omega)
      (mem_dictAllSubsequences.2 ⟨s₂.toDictEntry T, List.mem_singleton_self _, hlen, i, rfl⟩)

/-- Merging two strictly overlapping slices strictly reduces total stored points
(`main.tex:452-454`, Fig. 6). -/
theorem merge_len_lt_add_of_overlap {n : ℕ} {s₁ s₂ : Slice n}
    (hoverlap : max s₁.start s₂.start < min (s₁.start + s₁.len) (s₂.start + s₂.len)) :
    (s₁.merge s₂).len < s₁.len + s₂.len := by
  simp only [Slice.merge]
  omega

/-- Merging overlapping slices monotonically reduces (or preserves) `maxError`. -/
theorem maxError_merge_le {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB) (s₁ s₂ : Slice nB)
    (hD : (dictAllSubsequences [s₁.toDictEntry T_B, s₂.toDictEntry T_B] m).Nonempty) :
    maxError d T_B [(s₁.merge s₂).toDictEntry T_B] hB
      (hD.mono (dictAllSubsequences_subset_merge T_B s₁ s₂)) ≤
      maxError d T_B [s₁.toDictEntry T_B, s₂.toDictEntry T_B] hB hD :=
  maxError_anti d T_B hB hD (dictAllSubsequences_subset_merge T_B s₁ s₂)

/-! ### Exclusion-Zone Iteration Bound and Sharp Refinement of `main.tex:471` -/

/-- **Sharp exclusion-zone packing bound**: any set `S` of start indices in `Fin (n - m + 1)`
that are pairwise outside each other's `± m / 2` exclusion zone satisfies
`|S| ≤ (n - m) / (m / 2 + 1) + 1`. -/
theorem exclusion_zone_card_le {n m : ℕ} {S : Finset (Fin (n - m + 1))}
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ inExclusionZone m a.1 b.1) :
    S.card ≤ (n - m) / (m / 2 + 1) + 1 := by
  by_cases h0 : S.card = 0
  · rw [h0]; exact Nat.zero_le _
  · set e : Fin S.card ↪o Fin (n - m + 1) := S.orderEmbOfFin rfl
    have hstep : ∀ (k : ℕ) (hk : k < S.card), k * (m / 2 + 1) ≤ (e ⟨k, hk⟩).1 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          have hk0 : k < S.card := Nat.lt_of_succ_lt hk
          have hih := ih hk0
          have hlt : e ⟨k, hk0⟩ < e ⟨k + 1, hk⟩ := e.strictMono (by simp)
          have hmem1 : e ⟨k, hk0⟩ ∈ S := S.orderEmbOfFin_mem rfl ⟨k, hk0⟩
          have hmem2 : e ⟨k + 1, hk⟩ ∈ S := S.orderEmbOfFin_mem rfl ⟨k + 1, hk⟩
          have hne : e ⟨k, hk0⟩ ≠ e ⟨k + 1, hk⟩ := ne_of_lt hlt
          have hnot := hsep _ hmem1 _ hmem2 hne
          simp only [inExclusionZone, not_le] at hnot
          have hval_lt : (e ⟨k, hk0⟩).1 < (e ⟨k + 1, hk⟩).1 := hlt
          have hadd : (e ⟨k, hk0⟩).1 + (m / 2 + 1) ≤ (e ⟨k + 1, hk⟩).1 := by omega
          calc
            (k + 1) * (m / 2 + 1) = k * (m / 2 + 1) + (m / 2 + 1) := by ring
            _ ≤ (e ⟨k, hk0⟩).1 + (m / 2 + 1) := Nat.add_le_add_right hih _
            _ ≤ (e ⟨k + 1, hk⟩).1 := hadd
    have hlast_lt : S.card - 1 < S.card := by omega
    have hbound : (S.card - 1) * (m / 2 + 1) ≤ n - m := by
      have h1 := hstep (S.card - 1) hlast_lt
      have h2 : (e ⟨S.card - 1, hlast_lt⟩).1 ≤ n - m := by
        have := (e ⟨S.card - 1, hlast_lt⟩).2
        omega
      exact h1.trans h2
    have hdiv : S.card - 1 ≤ (n - m) / (m / 2 + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 hbound
    omega

/-- Asymptotic-friendly linear consequence of `exclusion_zone_card_le`:
for `0 < m ≤ n`, `|S| * m ≤ 2 * n - m` (so `|S| < 2 n / m`, confirming `n_iter = O(n / m)`
and `O(n^2)` overall complexity when `m ≥ log n`, `main.tex:469-472`). -/
theorem exclusion_zone_card_mul_le {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {S : Finset (Fin (n - m + 1))}
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ inExclusionZone m a.1 b.1) :
    S.card * m ≤ 2 * n - m := by
  have hle := exclusion_zone_card_le hsep
  have hdiv_mul : ((n - m) / (m / 2 + 1)) * (m / 2 + 1) ≤ n - m :=
    Nat.div_mul_le_self (n - m) (m / 2 + 1)
  have hm2 : m ≤ 2 * (m / 2 + 1) := by omega
  have hsub_le : S.card - 1 ≤ (n - m) / (m / 2 + 1) := Nat.sub_le_of_le_add hle
  have h1 : (S.card - 1) * m ≤ 2 * (n - m) := by
    calc
      (S.card - 1) * m ≤ (S.card - 1) * (2 * (m / 2 + 1)) := Nat.mul_le_mul_left _ hm2
      _ = 2 * ((S.card - 1) * (m / 2 + 1)) := by ring
      _ ≤ 2 * (((n - m) / (m / 2 + 1)) * (m / 2 + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hsub_le)
      _ ≤ 2 * (n - m) := Nat.mul_le_mul_left 2 hdiv_mul
  cases hcard : S.card with
  | zero => omega
  | succ k =>
      rw [hcard] at h1
      simp only [Nat.add_sub_cancel] at h1
      have : (k + 1) * m = k * m + m := by ring
      omega

private theorem pairwise_symm_forall {α : Type*} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) {l : List α} (hpw : l.Pairwise R) :
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  induction l with
  | nil => intro _ ha; simp at ha
  | cons x t ih =>
      obtain ⟨hxt, hpw_t⟩ := List.pairwise_cons.1 hpw
      intro a ha b hb hab
      rcases List.mem_cons.1 ha with rfl | hat
      · rcases List.mem_cons.1 hb with rfl | hbt
        · exact absurd rfl hab
        · exact hxt b hbt
      · rcases List.mem_cons.1 hb with rfl | hbt
        · exact hsym _ _ (hxt a hat)
        · exact ih hpw_t a hat b hbt hab

/-- Every run of Algorithm 1 satisfies the sharp exclusion-zone iteration bound
`chosen.length ≤ (n_B - m) / (m / 2 + 1) + 1`. -/
theorem learnDictionary_iterations_le {nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (hB : m ≤ nB)
    (P_B : Fin (nB - m + 1) → ℝ)
    (termCond : LearnState nB m → Bool)
    (maxSteps : ℕ := nB - m + 1) :
    (learnDictionary d T_B hB P_B termCond maxSteps).chosen.length ≤
      (nB - m) / (m / 2 + 1) + 1 := by
  have hpw := learnDictionary_chosen_pairwise d T_B hB P_B termCond maxSteps
  have hnodup : (learnDictionary d T_B hB P_B termCond maxSteps).chosen.Nodup :=
    hpw.imp fun hne ↦ by
      rintro rfl
      exact hne (inExclusionZone_self m _)
  have hcard : (learnDictionary d T_B hB P_B termCond maxSteps).chosen.toFinset.card =
      (learnDictionary d T_B hB P_B termCond maxSteps).chosen.length :=
    List.toFinset_card_of_nodup hnodup
  rw [← hcard]
  apply exclusion_zone_card_le
  intro a ha b hb hab
  rw [List.mem_toFinset] at ha hb
  exact pairwise_symm_forall (fun x y h ↦ (inExclusionZone_comm m x.1 y.1).not.1 h) hpw a ha b hb
    hab

/-- Tightness of `exclusion_zone_card_le`: for all `m ≤ n`, the exact bound
`(n - m) / (m / 2 + 1) + 1` is attained by an explicit pairwise separated index set. -/
theorem exclusion_zone_bound_attained (n m : ℕ) :
    ∃ S : Finset (Fin (n - m + 1)),
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ inExclusionZone m a.1 b.1) ∧
      S.card = (n - m) / (m / 2 + 1) + 1 := by
  set K := (n - m) / (m / 2 + 1) + 1
  let f : Fin K → Fin (n - m + 1) := fun k ↦
    ⟨k.1 * (m / 2 + 1), by
      have hk : k.1 ≤ (n - m) / (m / 2 + 1) := by omega
      have hmul : k.1 * (m / 2 + 1) ≤ ((n - m) / (m / 2 + 1)) * (m / 2 + 1) :=
        Nat.mul_le_mul_right _ hk
      have hdiv := Nat.div_mul_le_self (n - m) (m / 2 + 1)
      omega⟩
  have hfinj : Function.Injective f := by
    intro k₁ k₂ heq
    have hval : k₁.1 * (m / 2 + 1) = k₂.1 * (m / 2 + 1) := congrArg Fin.val heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hval)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.1 hb
    have hkne : k₁ ≠ k₂ := fun h ↦ hab (h ▸ rfl)
    have hvalne : k₁.1 ≠ k₂.1 := fun h ↦ hkne (Fin.ext h)
    simp only [inExclusionZone, not_le]
    rcases lt_or_gt_of_ne hvalne with hlt | hgt
    · have hmul : (k₁.1 + 1) * (m / 2 + 1) ≤ k₂.1 * (m / 2 + 1) := Nat.mul_le_mul_right _ hlt
      have hadd : k₁.1 * (m / 2 + 1) + (m / 2 + 1) ≤ k₂.1 * (m / 2 + 1) := by
        simpa [Nat.succ_mul] using hmul
      dsimp only [f]
      omega
    · have hmul : (k₂.1 + 1) * (m / 2 + 1) ≤ k₁.1 * (m / 2 + 1) := Nat.mul_le_mul_right _ hgt
      have hadd : k₂.1 * (m / 2 + 1) + (m / 2 + 1) ≤ k₁.1 * (m / 2 + 1) := by
        simpa [Nat.succ_mul] using hmul
      dsimp only [f]
      omega
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

/-- **Counterexample to the literal `n / m` iteration bound on `main.tex:471`**:
at `n = 10` and `m = 4`, the three indices `{0, 3, 6} ⊆ Fin 7` are pairwise outside each
other's `± m / 2 = ± 2` exclusion zones, yet `3 > 10 / 4 = 2.5`. -/
theorem exclusion_zone_exceeds_n_div_m_counterexample :
    ∃ S : Finset (Fin (10 - 4 + 1)),
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ inExclusionZone 4 a.1 b.1) ∧
      (10 : ℝ) / (4 : ℝ) < (S.card : ℝ) := by
  obtain ⟨S, hsep, hcard⟩ := exclusion_zone_bound_attained 10 4
  refine ⟨S, hsep, ?_⟩
  have hc : S.card = 3 := by simpa using hcard
  rw [hc]
  norm_num

end Papers.arxiv_2112_12965
