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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Approximate Time Series Joins

This module formalizes the foundational definitions of Section 2.1 and Section 3.3 of
Yeh et al., *Error-bounded Approximate Time Series Joins Using Compact Dictionary Representations
of Time Series* (`arXiv:2112.12965`).

## Main definitions

* `TimeSeries`: a length-`n` real-valued time series modeled as `EuclideanSpace ℝ (Fin n)`
  (Definition 1, `main.tex:150-152`).
* `subsequence`: contiguous length-`m` subsequence `T_{i,m}` starting at position `i`
  (Definition 2, `main.tex:157-160`).
* `allSubsequencesVec`, `allSubsequencesSet`: ordered sequence and finite set `𝐀_m` of all
  length-`m` subsequences (Definition 3, `main.tex:165-168`).
* `distanceProfile`: distance (or similarity) profile of a query `Q` against `T`
  (Definition 4, `main.tex:173-175`).
* `isNearestNeighbor`, `isOneNNJoin`: 1NN-join relation `θ_1NN` (Definition 5, `main.tex:205-207`).
* `similarityJoinSet`: similarity join set `𝐉_{AB,m}` (Definition 6, `main.tex:211-213`).
* `matrixProfile`, `matrixProfileSim`: exact inter-time series matrix profile `P_{AB}` for
  distance and similarity measures (Definition 7, `def:matrix_pro`, `main.tex:217-221`).
* `DictEntry`, `Dictionary`, `dictAllSubsequences`: compact dictionary representation `𝐃_B` and
  its all-subsequences set `𝐃_{B,m}` (Definition 8, `main.tex:538-540`).
* `nnDist`, `nnSim`: nearest neighbor distance (and similarity) function `NNDist(X, 𝐘)`
  (Definition 9, `main.tex:546-548`), together with its exact identification with `Metric.infDist`.
* `maxError`: theoretical maximum error bound `e_max` (Definition 10, `main.tex:584-586`),
  together with its exact identification with `Metric.hausdorffDist`.
* `NoFalseNegativeGuarantee`, `MaxErrorGuarantee`: formal statements of Guarantee 1
  (`gua:false`, `main.tex:256-259`) and Guarantee 2 (`gua:error`, `main.tex:268-271`).
* `IsDiscord`, `IsStrictDiscord`: time series discord predicates (`main.tex:274`).
-/

public section

namespace Papers.arxiv_2112_12965

/-! ### Time series, subsequences, and all-subsequences sets (Definitions 1–3) -/

/-- A time series of length `n` is a vector `T ∈ ℝ^n` equipped with the standard Euclidean
inner-product and metric space structure (Definition 1, `main.tex:150-152`). -/
public abbrev TimeSeries (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The contiguous length-`m` subsequence `T_{i,m}` of a time series `T ∈ ℝ^n` starting at
0-based index `i : Fin (n - m + 1)`, assuming `m ≤ n` (Definition 2, `main.tex:157-160`). -/
def subsequence {n : ℕ} (T : TimeSeries n) (m : ℕ) (hm : m ≤ n)
    (i : Fin (n - m + 1)) : TimeSeries m :=
  WithLp.toLp 2 fun k : Fin m ↦ T ⟨i.1 + k.1, by omega⟩

/-- Coordinate evaluation of a subsequence at offset `k : Fin m`. -/
@[simp]
theorem subsequence_apply {n : ℕ} (T : TimeSeries n) (m : ℕ) (hm : m ≤ n)
    (i : Fin (n - m + 1)) (k : Fin m) :
    subsequence T m hm i k = T ⟨i.1 + k.1, by omega⟩ := by
  rfl

/-- The ordered all-subsequences vector `𝐀_m` of `T`, indexed by `i : Fin (n - m + 1)`
(Definition 3, `main.tex:165-168`). -/
def allSubsequencesVec {n : ℕ} (T : TimeSeries n) (m : ℕ) (hm : m ≤ n) :
    Fin (n - m + 1) → TimeSeries m :=
  subsequence T m hm

/-- Entry evaluation of the ordered all-subsequences vector. -/
theorem allSubsequencesVec_eq_subsequence {n : ℕ} (T : TimeSeries n) (m : ℕ) (hm : m ≤ n)
    (i : Fin (n - m + 1)) :
    allSubsequencesVec T m hm i = subsequence T m hm i := by
  rfl

/-- The finite set `𝐀_m` of all length-`m` subsequences of `T` (Definition 3,
`main.tex:165-168`). -/
noncomputable def allSubsequencesSet {n : ℕ} (T : TimeSeries n) (m : ℕ) (hm : m ≤ n) :
    Finset (TimeSeries m) := by
  classical
  exact Finset.univ.image (allSubsequencesVec T m hm)

/-- Membership in `allSubsequencesSet T m hm` characterizes length-`m` subsequences of `T`. -/
theorem mem_allSubsequencesSet {n : ℕ} (T : TimeSeries n) (m : ℕ) (hm : m ≤ n)
    {x : TimeSeries m} :
    x ∈ allSubsequencesSet T m hm ↔ ∃ i : Fin (n - m + 1), subsequence T m hm i = x := by
  classical
  simp [allSubsequencesSet, allSubsequencesVec_eq_subsequence]

/-- Every subsequence `subsequence T m hm i` belongs to `allSubsequencesSet T m hm`. -/
theorem subsequence_mem_allSubsequencesSet {n : ℕ} (T : TimeSeries n) (m : ℕ) (hm : m ≤ n)
    (i : Fin (n - m + 1)) :
    subsequence T m hm i ∈ allSubsequencesSet T m hm :=
  (mem_allSubsequencesSet T m hm).2 ⟨i, rfl⟩

/-- The all-subsequences set of any time series `T` of length `n ≥ m` is nonempty. -/
theorem allSubsequencesSet_nonempty {n : ℕ} (T : TimeSeries n) (m : ℕ) (hm : m ≤ n) :
    (allSubsequencesSet T m hm).Nonempty :=
  ⟨subsequence T m hm ⟨0, Nat.succ_pos _⟩, subsequence_mem_allSubsequencesSet T m hm _⟩

/-! ### Distance profile (Definition 4) -/

/-- The distance (or similarity) profile `S ∈ ℝ^{n - m + 1}` between a query `Q ∈ ℝ^m` and
every length-`m` subsequence of `T ∈ ℝ^n` under measure `d` (Definition 4, `main.tex:173-175`). -/
def distanceProfile {n m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (Q : TimeSeries m) (T : TimeSeries n) (hm : m ≤ n) : TimeSeries (n - m + 1) :=
  WithLp.toLp 2 fun i : Fin (n - m + 1) ↦ d Q (subsequence T m hm i)

/-- Coordinate evaluation of a distance profile. -/
@[simp]
theorem distanceProfile_apply {n m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (Q : TimeSeries m) (T : TimeSeries n) (hm : m ≤ n) (i : Fin (n - m + 1)) :
    distanceProfile d Q T hm i = d Q (subsequence T m hm i) := by
  rfl

/-! ### Nearest neighbor distance and similarity functions (Definition 9) -/

/-- Nearest neighbor distance `NNDist(x, Y)` from a point `x` to a nonempty finite set `Y`
under a real-valued distance function `d` (Definition 9, `main.tex:546-548`). -/
def nnDist {α : Type*} (d : α → α → ℝ) (x : α) (Y : Finset α) (hY : Y.Nonempty) : ℝ :=
  Y.inf' hY (d x)

/-- Nearest neighbor similarity `NNSim(x, Y)` from a point `x` to a nonempty finite set `Y`
under a real-valued similarity measure `s` (similarity dual for `main.tex:261`). -/
def nnSim {α : Type*} (s : α → α → ℝ) (x : α) (Y : Finset α) (hY : Y.Nonempty) : ℝ :=
  Y.sup' hY (s x)

/-- `nnDist d x Y hY` is bounded above by `d x y` for every `y ∈ Y`. -/
theorem nnDist_le {α : Type*} (d : α → α → ℝ) (x : α) {Y : Finset α} (hY : Y.Nonempty)
    {y : α} (hy : y ∈ Y) :
    nnDist d x Y hY ≤ d x y :=
  Finset.inf'_le (d x) hy

/-- `r ≤ nnDist d x Y hY` iff `r ≤ d x y` for all `y ∈ Y`. -/
theorem le_nnDist_iff {α : Type*} (d : α → α → ℝ) (x : α) {Y : Finset α} (hY : Y.Nonempty)
    {r : ℝ} :
    r ≤ nnDist d x Y hY ↔ ∀ y ∈ Y, r ≤ d x y :=
  Finset.le_inf'_iff hY (d x)

/-- A nearest neighbor achieving `nnDist d x Y hY` exists in any nonempty finite set `Y`. -/
theorem exists_mem_nnDist_eq {α : Type*} (d : α → α → ℝ) (x : α) {Y : Finset α}
    (hY : Y.Nonempty) :
    ∃ y ∈ Y, d x y = nnDist d x Y hY := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_mem_eq_inf' hY (d x)
  exact ⟨y, hy, hmin.symm⟩

/-- Antitonicity of `nnDist` with respect to set inclusion (`Y₁ ⊆ Y₂`). -/
theorem nnDist_anti {α : Type*} (d : α → α → ℝ) (x : α) {Y₁ Y₂ : Finset α}
    (hY₁ : Y₁.Nonempty) (hsub : Y₁ ⊆ Y₂) :
    nnDist d x Y₂ (hY₁.mono hsub) ≤ nnDist d x Y₁ hY₁ :=
  Finset.inf'_mono (d x) hsub hY₁

/-- Nonnegativity of `nnDist` whenever `d` is nonnegative. -/
theorem nnDist_nonneg {α : Type*} {d : α → α → ℝ} (hd : ∀ u v, 0 ≤ d u v)
    (x : α) {Y : Finset α} (hY : Y.Nonempty) :
    0 ≤ nnDist d x Y hY :=
  (le_nnDist_iff d x hY).2 fun y _ ↦ hd x y

/-- `nnDist d x Y hY = 0` when `x ∈ Y`, `d x x = 0`, and `d` is nonnegative. -/
theorem nnDist_eq_zero_of_mem {α : Type*} {d : α → α → ℝ} (h0 : ∀ u, d u u = 0)
    (hd : ∀ u v, 0 ≤ d u v) {x : α} {Y : Finset α} (hY : Y.Nonempty) (hx : x ∈ Y) :
    nnDist d x Y hY = 0 :=
  le_antisymm (by simpa [h0 x] using nnDist_le d x hY hx) (nnDist_nonneg hd x hY)

/-- `nnDist` for a singleton `{y}` equals `d x y`. -/
@[simp]
theorem nnDist_singleton {α : Type*} (d : α → α → ℝ) (x y : α) :
    nnDist d x {y} (Finset.singleton_nonempty y) = d x y := by
  simp [nnDist]

/-- `nnDist` over a union of nonempty finite sets is the minimum of the two `nnDist` values. -/
theorem nnDist_union {α : Type*} [DecidableEq α] (d : α → α → ℝ) (x : α)
    {Y₁ Y₂ : Finset α} (h₁ : Y₁.Nonempty) (h₂ : Y₂.Nonempty) :
    nnDist d x (Y₁ ∪ Y₂) (h₁.mono Finset.subset_union_left) =
      min (nnDist d x Y₁ h₁) (nnDist d x Y₂ h₂) := by
  exact Finset.inf'_union h₁ h₂ (d x)

/-- Exact identification of `nnDist dist` with Mathlib's canonical `Metric.infDist` on any
`PseudoMetricSpace`. -/
theorem nnDist_dist_eq_infDist {α : Type*} [PseudoMetricSpace α] (x : α)
    {Y : Finset α} (hY : Y.Nonempty) :
    nnDist dist x Y hY = Metric.infDist x (Y : Set α) := by
  apply le_antisymm
  · rw [Metric.le_infDist (Finset.coe_nonempty.2 hY)]
    intro y hy
    exact nnDist_le dist x hY (Finset.mem_coe.1 hy)
  · rw [le_nnDist_iff]
    intro y hy
    exact Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 hy)

/-- `s x y ≤ nnSim s x Y hY` for every `y ∈ Y`. -/
theorem le_nnSim {α : Type*} (s : α → α → ℝ) (x : α) {Y : Finset α} (hY : Y.Nonempty)
    {y : α} (hy : y ∈ Y) :
    s x y ≤ nnSim s x Y hY :=
  Finset.le_sup' (s x) hy

/-- `nnSim s x Y hY ≤ r` iff `s x y ≤ r` for all `y ∈ Y`. -/
theorem nnSim_le_iff {α : Type*} (s : α → α → ℝ) (x : α) {Y : Finset α} (hY : Y.Nonempty)
    {r : ℝ} :
    nnSim s x Y hY ≤ r ↔ ∀ y ∈ Y, s x y ≤ r :=
  Finset.sup'_le_iff hY (s x)

/-- Monotonicity of `nnSim` with respect to set inclusion (`Y₁ ⊆ Y₂`). -/
theorem nnSim_mono {α : Type*} (s : α → α → ℝ) (x : α) {Y₁ Y₂ : Finset α}
    (hY₁ : Y₁.Nonempty) (hsub : Y₁ ⊆ Y₂) :
    nnSim s x Y₁ hY₁ ≤ nnSim s x Y₂ (hY₁.mono hsub) :=
  Finset.sup'_mono (s x) hsub hY₁

/-! ### 1NN-join relation, similarity join set, and matrix profile (Definitions 5–7) -/

/-- `y` is a nearest neighbor of `q` in `Y` under distance `d`. -/
def isNearestNeighbor {α : Type*} (d : α → α → ℝ) (q : α) (Y : Finset α) (y : α) : Prop :=
  y ∈ Y ∧ ∀ z ∈ Y, d q y ≤ d q z

/-- Characterization of nearest neighbors via `nnDist`. -/
theorem isNearestNeighbor_iff_eq_nnDist {α : Type*} (d : α → α → ℝ) (q : α)
    {Y : Finset α} (hY : Y.Nonempty) {y : α} :
    isNearestNeighbor d q Y y ↔ y ∈ Y ∧ d q y = nnDist d q Y hY := by
  constructor
  · rintro ⟨hy, hmin⟩
    exact ⟨hy, le_antisymm (by rw [le_nnDist_iff]; exact hmin) (nnDist_le d q hY hy)⟩
  · rintro ⟨hy, heq⟩
    exact ⟨hy, fun z hz ↦ heq.symm ▸ nnDist_le d q hY hz⟩

/-- The 1NN-join predicate `θ_1NN(𝐀_m[i], 𝐁_m[j])`: returns true iff `𝐁_m[j]` is a nearest
neighbor of `𝐀_m[i]` in `𝐁_m` under distance `d` (Definition 5, `main.tex:205-207`). -/
def isOneNNJoin {nA nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (hA : m ≤ nA) (hB : m ≤ nB)
    (i : Fin (nA - m + 1)) (j : Fin (nB - m + 1)) : Prop :=
  isNearestNeighbor d (subsequence T_A m hA i) (allSubsequencesSet T_B m hB)
    (subsequence T_B m hB j)

/-- Characterization of `isOneNNJoin` via pairwise distances. -/
theorem isOneNNJoin_iff {nA nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (hA : m ≤ nA) (hB : m ≤ nB)
    (i : Fin (nA - m + 1)) (j : Fin (nB - m + 1)) :
    isOneNNJoin d T_A T_B hA hB i j ↔
      ∀ k : Fin (nB - m + 1),
        d (subsequence T_A m hA i) (subsequence T_B m hB j) ≤
          d (subsequence T_A m hA i) (subsequence T_B m hB k) := by
  constructor
  · intro h k
    exact h.2 _ (subsequence_mem_allSubsequencesSet T_B m hB k)
  · intro h
    refine ⟨subsequence_mem_allSubsequencesSet T_B m hB j, fun z hz ↦ ?_⟩
    obtain ⟨k, rfl⟩ := (mem_allSubsequencesSet T_B m hB).1 hz
    exact h k

/-- Similarity-measure dual of `isOneNNJoin`: `𝐁_m[j]` maximizes similarity to `𝐀_m[i]`. -/
def isOneNNJoinSim {nA nB m : ℕ} (s : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (hA : m ≤ nA) (hB : m ≤ nB)
    (i : Fin (nA - m + 1)) (j : Fin (nB - m + 1)) : Prop :=
  ∀ k : Fin (nB - m + 1), s (subsequence T_A m hA i) (subsequence T_B m hB k) ≤
    s (subsequence T_A m hA i) (subsequence T_B m hB j)

/-- Every subsequence of `T_A` admits at least one 1NN-join partner in `T_B`. -/
theorem exists_isOneNNJoin {nA nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (hA : m ≤ nA) (hB : m ≤ nB)
    (i : Fin (nA - m + 1)) :
    ∃ j : Fin (nB - m + 1), isOneNNJoin d T_A T_B hA hB i j := by
  obtain ⟨y, hy, heq⟩ :=
    exists_mem_nnDist_eq d (subsequence T_A m hA i) (allSubsequencesSet_nonempty T_B m hB)
  obtain ⟨j, rfl⟩ := (mem_allSubsequencesSet T_B m hB).1 hy
  refine ⟨j, ?_⟩
  rw [isOneNNJoin, isNearestNeighbor_iff_eq_nnDist d _ (allSubsequencesSet_nonempty T_B m hB)]
  exact ⟨hy, heq⟩

/-- The similarity join set `𝐉_{AB,m}` consisting of all 1NN pairs `⟨𝐀_m[i], 𝐁_m[j]⟩`
(Definition 6, `main.tex:211-213`). -/
def similarityJoinSet {nA nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (hA : m ≤ nA) (hB : m ≤ nB) :
    Set (TimeSeries m × TimeSeries m) :=
  { p | ∃ (i : Fin (nA - m + 1)) (j : Fin (nB - m + 1)),
    p = (subsequence T_A m hA i, subsequence T_B m hB j) ∧
    isOneNNJoin d T_A T_B hA hB i j }

/-- The exact inter-time series matrix profile `P_{AB} = T_A ⋈_{θ_1NN, m} T_B ∈ ℝ^{n_A - m + 1}`
for a distance measure `d` (Definition 7, `def:matrix_pro`, `main.tex:217-221`). -/
noncomputable def matrixProfile {nA nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (hA : m ≤ nA) (hB : m ≤ nB) :
    TimeSeries (nA - m + 1) :=
  WithLp.toLp 2 fun i : Fin (nA - m + 1) ↦
    nnDist d (subsequence T_A m hA i) (allSubsequencesSet T_B m hB)
      (allSubsequencesSet_nonempty T_B m hB)

/-- Coordinate evaluation of the exact matrix profile `P_{AB}[i]`. -/
@[simp]
theorem matrixProfile_apply {nA nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (hA : m ≤ nA) (hB : m ≤ nB)
    (i : Fin (nA - m + 1)) :
    matrixProfile d T_A T_B hA hB i =
      nnDist d (subsequence T_A m hA i) (allSubsequencesSet T_B m hB)
        (allSubsequencesSet_nonempty T_B m hB) := by
  rfl

/-- Every 1NN pair `⟨𝐀_m[i], 𝐁_m[j]⟩` in `𝐉_{AB,m}` attains the matrix profile value `P_{AB}[i]`. -/
theorem dist_eq_matrixProfile_of_isOneNNJoin {nA nB m : ℕ}
    (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (hA : m ≤ nA) (hB : m ≤ nB)
    {i : Fin (nA - m + 1)} {j : Fin (nB - m + 1)}
    (hjoin : isOneNNJoin d T_A T_B hA hB i j) :
    d (subsequence T_A m hA i) (subsequence T_B m hB j) =
      matrixProfile d T_A T_B hA hB i :=
  ((isNearestNeighbor_iff_eq_nnDist d _ (allSubsequencesSet_nonempty T_B m hB)).1 hjoin).2

/-- Similarity-measure matrix profile `P_{AB}` using `nnSim` (`main.tex:219, 261`). -/
noncomputable def matrixProfileSim {nA nB m : ℕ} (s : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (hA : m ≤ nA) (hB : m ≤ nB) :
    TimeSeries (nA - m + 1) :=
  WithLp.toLp 2 fun i : Fin (nA - m + 1) ↦
    nnSim s (subsequence T_A m hA i) (allSubsequencesSet T_B m hB)
      (allSubsequencesSet_nonempty T_B m hB)

/-- Coordinate evaluation of the similarity matrix profile. -/
@[simp]
theorem matrixProfileSim_apply {nA nB m : ℕ} (s : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (hA : m ≤ nA) (hB : m ≤ nB)
    (i : Fin (nA - m + 1)) :
    matrixProfileSim s T_A T_B hA hB i =
      nnSim s (subsequence T_A m hA i) (allSubsequencesSet T_B m hB)
        (allSubsequencesSet_nonempty T_B m hB) := by
  rfl

/-! ### Dictionaries, all-subsequences set of a dictionary, and approximate joins (Definition 8) -/

/-- A single dictionary element `D_B ∈ 𝐃_B`, storing a variable-length real time series
(supporting both length-`m` motifs and longer context-windowed or merged segments). -/
structure DictEntry where
  /-- Length of the stored time series segment. -/
  len : ℕ
  /-- Values of the stored time series segment. -/
  series : TimeSeries len

/-- A dictionary representation `𝐃_B` is a finite list of time series elements. -/
public abbrev Dictionary : Type := List DictEntry

/-- Total number of stored real data points `|𝐃_B| = ∑_{D_B ∈ 𝐃_B} |D_B|`
(`main.tex:530-531`). -/
def dictTotalSize (D : Dictionary) : ℕ :=
  (D.map DictEntry.len).sum

/-- Empty dictionary has total size `0`. -/
@[simp]
theorem dictTotalSize_nil : dictTotalSize [] = 0 := by
  rfl

/-- Cons equation for `dictTotalSize`. -/
@[simp]
theorem dictTotalSize_cons (e : DictEntry) (D : Dictionary) :
    dictTotalSize (e :: D) = e.len + dictTotalSize D := by
  rfl

/-- The all-subsequences set of a single dictionary element for window length `m`
(empty if `e.len < m`). -/
noncomputable def dictEntrySubsequences (e : DictEntry) (m : ℕ) : Finset (TimeSeries m) :=
  if h : m ≤ e.len then allSubsequencesSet e.series m h else ∅

/-- The all-subsequences set `𝐃_{B,m}` of a dictionary `𝐃_B`, obtained by sliding a window
of length `m` across each `D_B ∈ 𝐃_B` (Definition 8, `main.tex:538-540`). -/
noncomputable def dictAllSubsequences (D : Dictionary) (m : ℕ) : Finset (TimeSeries m) := by
  classical
  exact D.toFinset.biUnion fun e ↦ dictEntrySubsequences e m

/-- Membership characterization for `dictAllSubsequences D m`. -/
theorem mem_dictAllSubsequences {D : Dictionary} {m : ℕ} {x : TimeSeries m} :
    x ∈ dictAllSubsequences D m ↔
      ∃ e ∈ D, ∃ (h : m ≤ e.len), ∃ i : Fin (e.len - m + 1),
        subsequence e.series m h i = x := by
  classical
  simp only [dictAllSubsequences, Finset.mem_biUnion, List.mem_toFinset, dictEntrySubsequences]
  constructor
  · rintro ⟨e, he, hx⟩
    split_ifs at hx with h
    · obtain ⟨i, rfl⟩ := (mem_allSubsequencesSet e.series m h).1 hx
      exact ⟨e, he, h, i, rfl⟩
    · simp at hx
  · rintro ⟨e, he, h, i, rfl⟩
    refine ⟨e, he, ?_⟩
    rw [dite_eq_left h]
    exact subsequence_mem_allSubsequencesSet e.series m h i

/-- `dictAllSubsequences D m` is nonempty iff some dictionary element has length at least `m`. -/
theorem dictAllSubsequences_nonempty_iff {D : Dictionary} {m : ℕ} :
    (dictAllSubsequences D m).Nonempty ↔ ∃ e ∈ D, m ≤ e.len := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨e, he, h, _, _⟩ := mem_dictAllSubsequences.1 hx
    exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨subsequence e.series m h ⟨0, Nat.succ_pos _⟩,
      mem_dictAllSubsequences.2 ⟨e, he, h, ⟨0, Nat.succ_pos _⟩, rfl⟩⟩

/-- Appending an element to a dictionary monotonically enlarges `dictAllSubsequences`. -/
theorem dictAllSubsequences_subset_cons (e : DictEntry) (D : Dictionary) (m : ℕ) :
    dictAllSubsequences D m ⊆ dictAllSubsequences (e :: D) m := by
  intro x hx
  obtain ⟨e', he', h, i, rfl⟩ := mem_dictAllSubsequences.1 hx
  exact mem_dictAllSubsequences.2 ⟨e', List.mem_cons_of_mem e he', h, i, rfl⟩

/-- The approximate inter-time series matrix profile `P̂_{AB} = T_A ⋈_{θ_1NN, m} 𝐃_B`
defined via `NNDist` against `𝐃_{B,m}` (`main.tex:248, 592`). -/
noncomputable def approxMatrixProfile {nA m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (D : Dictionary) (hA : m ≤ nA)
    (hD : (dictAllSubsequences D m).Nonempty) : TimeSeries (nA - m + 1) :=
  WithLp.toLp 2 fun i : Fin (nA - m + 1) ↦
    nnDist d (subsequence T_A m hA i) (dictAllSubsequences D m) hD

/-- Coordinate evaluation of the approximate matrix profile `P̂_{AB}[i]`. -/
@[simp]
theorem approxMatrixProfile_apply {nA m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (D : Dictionary) (hA : m ≤ nA)
    (hD : (dictAllSubsequences D m).Nonempty) (i : Fin (nA - m + 1)) :
    approxMatrixProfile d T_A D hA hD i =
      nnDist d (subsequence T_A m hA i) (dictAllSubsequences D m) hD := by
  rfl

/-- Similarity-measure approximate matrix profile `P̂_{AB}` (`main.tex:261`). -/
noncomputable def approxMatrixProfileSim {nA m : ℕ} (s : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (D : Dictionary) (hA : m ≤ nA)
    (hD : (dictAllSubsequences D m).Nonempty) : TimeSeries (nA - m + 1) :=
  WithLp.toLp 2 fun i : Fin (nA - m + 1) ↦
    nnSim s (subsequence T_A m hA i) (dictAllSubsequences D m) hD

/-- Coordinate evaluation of the similarity approximate matrix profile. -/
@[simp]
theorem approxMatrixProfileSim_apply {nA m : ℕ} (s : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (D : Dictionary) (hA : m ≤ nA)
    (hD : (dictAllSubsequences D m).Nonempty) (i : Fin (nA - m + 1)) :
    approxMatrixProfileSim s T_A D hA hD i =
      nnSim s (subsequence T_A m hA i) (dictAllSubsequences D m) hD := by
  rfl

/-! ### Theoretical maximum error bound `e_max` (Definition 10) -/

/-- The theoretical maximum error bound
`e_max ≜ max_{T_{i,m} ∈ 𝐁_m} NNDist(T_{i,m}, 𝐃_{B,m})`
(Definition 10, `main.tex:584-586`). -/
noncomputable def maxError {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty) : ℝ :=
  (allSubsequencesSet T_B m hB).sup' (allSubsequencesSet_nonempty T_B m hB) fun x ↦
    nnDist d x (dictAllSubsequences D m) hD

/-- Every subsequence `x ∈ 𝐁_m` has nearest-neighbor distance to `𝐃_{B,m}` at most `e_max`. -/
theorem nnDist_le_maxError {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    {x : TimeSeries m} (hx : x ∈ allSubsequencesSet T_B m hB) :
    nnDist d x (dictAllSubsequences D m) hD ≤ maxError d T_B D hB hD :=
  Finset.le_sup' (f := fun x ↦ nnDist d x (dictAllSubsequences D m) hD) hx

/-- `maxError d T_B D hB hD ≤ r` iff every `x ∈ 𝐁_m` satisfies `NNDist(x, 𝐃_{B,m}) ≤ r`. -/
theorem maxError_le_iff {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty) {r : ℝ} :
    maxError d T_B D hB hD ≤ r ↔
      ∀ x ∈ allSubsequencesSet T_B m hB, nnDist d x (dictAllSubsequences D m) hD ≤ r :=
  Finset.sup'_le_iff (allSubsequencesSet_nonempty T_B m hB) _

/-- `maxError` is nonnegative whenever `d` is nonnegative. -/
theorem maxError_nonneg {nB m : ℕ} {d : TimeSeries m → TimeSeries m → ℝ}
    (hd : ∀ u v, 0 ≤ d u v) (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty) :
    0 ≤ maxError d T_B D hB hD := by
  obtain ⟨x, hx⟩ := allSubsequencesSet_nonempty T_B m hB
  exact (nnDist_nonneg hd x hD).trans (nnDist_le_maxError d T_B D hB hD hx)

/-- Enlarging a dictionary monotonically decreases `maxError` (`main.tex:641-642`). -/
theorem maxError_anti {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) {D₁ D₂ : Dictionary} (hB : m ≤ nB)
    (hD₁ : (dictAllSubsequences D₁ m).Nonempty)
    (hsub : dictAllSubsequences D₁ m ⊆ dictAllSubsequences D₂ m) :
    maxError d T_B D₂ hB (hD₁.mono hsub) ≤ maxError d T_B D₁ hB hD₁ := by
  rw [maxError_le_iff]
  intro x hx
  exact (nnDist_anti d x hD₁ hsub).trans (nnDist_le_maxError d T_B D₁ hB hD₁ hx)

/-- If the dictionary covers all subsequences of `T_B`, then `maxError = 0`. -/
theorem maxError_eq_zero_of_subset {nB m : ℕ} {d : TimeSeries m → TimeSeries m → ℝ}
    (h0 : ∀ u, d u u = 0) (hd : ∀ u v, 0 ≤ d u v)
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hcov : allSubsequencesSet T_B m hB ⊆ dictAllSubsequences D m) :
    maxError d T_B D hB hD = 0 := by
  apply le_antisymm
  · rw [maxError_le_iff]
    intro x hx
    rw [nnDist_eq_zero_of_mem h0 hd hD (hcov hx)]
  · exact maxError_nonneg hd T_B D hB hD

/-- When `𝐃_{B,m} ⊆ 𝐁_m` under standard Euclidean distance, `maxError` coincides with the
Hausdorff distance between `𝐁_m` and `𝐃_{B,m}` in `EuclideanSpace ℝ (Fin m)`. -/
theorem maxError_dist_eq_hausdorffDist {nB m : ℕ}
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB) :
    maxError dist T_B D hB hD =
      Metric.hausdorffDist (allSubsequencesSet T_B m hB : Set (TimeSeries m))
        (dictAllSubsequences D m : Set (TimeSeries m)) := by
  set B := allSubsequencesSet T_B m hB
  set S := dictAllSubsequences D m
  have hBne : (B : Set (TimeSeries m)).Nonempty :=
    Finset.coe_nonempty.2 (allSubsequencesSet_nonempty T_B m hB)
  have hSne : (S : Set (TimeSeries m)).Nonempty := Finset.coe_nonempty.2 hD
  have hBbdd : Bornology.IsBounded (B : Set (TimeSeries m)) := B.finite_toSet.isBounded
  have hSbdd : Bornology.IsBounded (S : Set (TimeSeries m)) := S.finite_toSet.isBounded
  have hED_ne : Metric.hausdorffEDist (B : Set (TimeSeries m)) (S : Set (TimeSeries m)) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hBne hSne hBbdd hSbdd
  apply le_antisymm
  · rw [maxError_le_iff]
    intro x hx
    rw [nnDist_dist_eq_infDist]
    exact Metric.infDist_le_hausdorffDist_of_mem (Finset.mem_coe.2 hx) hED_ne
  · exact Metric.hausdorffDist_le_of_infDist (maxError_nonneg (fun _ _ ↦ dist_nonneg) T_B D hB hD)
      (fun x hx ↦ by
        rw [← nnDist_dist_eq_infDist x hD]
        exact nnDist_le_maxError dist T_B D hB hD (Finset.mem_coe.1 hx))
      (fun y hy ↦ by
        rw [Metric.infDist_zero_of_mem (Finset.mem_coe.2 (hsub (Finset.mem_coe.1 hy)))]
        exact maxError_nonneg (fun _ _ ↦ dist_nonneg) T_B D hB hD)

/-! ### Formal statement of Guarantees 1 and 2 and Discord predicates -/

/-- **Guarantee 1 (No False Negative Guarantee, `gua:false`, `main.tex:256-259`)**:
for every query time series `T_A ∈ ℝ^{n_A}` (`m ≤ n_A`) and every subsequence index `i`,
the approximate matrix profile never underestimates the exact matrix profile:
`P̂_{AB}[i] ≥ P_{AB}[i]`. -/
def NoFalseNegativeGuarantee {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty) : Prop :=
  ∀ (nA : ℕ) (hA : m ≤ nA) (T_A : TimeSeries nA) (i : Fin (nA - m + 1)),
    matrixProfile d T_A T_B hA hB i ≤ approxMatrixProfile d T_A D hA hD i

/-- Characterization of `NoFalseNegativeGuarantee`. -/
theorem noFalseNegativeGuarantee_iff {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty) :
    NoFalseNegativeGuarantee d T_B D hB hD ↔
      ∀ (nA : ℕ) (hA : m ≤ nA) (T_A : TimeSeries nA) (i : Fin (nA - m + 1)),
        matrixProfile d T_A T_B hA hB i ≤ approxMatrixProfile d T_A D hA hD i :=
  Iff.rfl

/-- **Guarantee 2 (Max Error Guarantee, `gua:error`, `main.tex:268-271`)**:
there exists `e_max ∈ ℝ` such that for every query time series `T_A ∈ ℝ^{n_A}` (`m ≤ n_A`)
and every subsequence index `i`, `|P̂_{AB}[i] - P_{AB}[i]| ≤ e_max`. -/
def MaxErrorGuarantee {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty) : Prop :=
  ∃ e_max : ℝ, ∀ (nA : ℕ) (hA : m ≤ nA) (T_A : TimeSeries nA) (i : Fin (nA - m + 1)),
    |approxMatrixProfile d T_A D hA hD i - matrixProfile d T_A T_B hA hB i| ≤ e_max

/-- Characterization of `MaxErrorGuarantee`. -/
theorem maxErrorGuarantee_iff {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty) :
    MaxErrorGuarantee d T_B D hB hD ↔
      ∃ e_max : ℝ, ∀ (nA : ℕ) (hA : m ≤ nA) (T_A : TimeSeries nA) (i : Fin (nA - m + 1)),
        |approxMatrixProfile d T_A D hA hD i - matrixProfile d T_A T_B hA hB i| ≤ e_max :=
  Iff.rfl

/-- A subsequence index `i` is a *time series discord* of matrix profile `P` if it attains the
largest matrix profile value (`main.tex:274`). -/
def IsDiscord {N : ℕ} (P : TimeSeries N) (i : Fin N) : Prop :=
  ∀ j : Fin N, P j ≤ P i

/-- Characterization of `IsDiscord`. -/
theorem isDiscord_iff {N : ℕ} (P : TimeSeries N) (i : Fin N) :
    IsDiscord P i ↔ ∀ j : Fin N, P j ≤ P i :=
  Iff.rfl

/-- A subsequence index `i` is the *unique (strict) time series discord* of matrix profile `P`
if `P i` is strictly larger than every other entry `P j` (`j ≠ i`). -/
def IsStrictDiscord {N : ℕ} (P : TimeSeries N) (i : Fin N) : Prop :=
  ∀ j : Fin N, j ≠ i → P j < P i

/-- Characterization of `IsStrictDiscord`. -/
theorem isStrictDiscord_iff {N : ℕ} (P : TimeSeries N) (i : Fin N) :
    IsStrictDiscord P i ↔ ∀ j : Fin N, j ≠ i → P j < P i :=
  Iff.rfl

/-- Every strict discord is a discord. -/
theorem IsStrictDiscord.isDiscord {N : ℕ} {P : TimeSeries N} {i : Fin N}
    (h : IsStrictDiscord P i) : IsDiscord P i := fun j ↦ by
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · exact (h j hji).le

end Papers.arxiv_2112_12965
