module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05341.MultivariateEncoding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-Cut Change-Point Configurations and Deterministic Separation

This module formalizes ordered `k`-cut configurations, the multi-cut within-group variance
objective (Eqs. (7)–(8)), and deterministic separation quantities from Sections 3.3–3.4 of
Wang and Hsieh (2021), *An Encoding Approach for Stable Change Point Detection*
(`arXiv:2105.05341v1`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05341.IsOrderedCuts`,
  `Papers.arxiv_2105_05341.exists_isOrderedCuts_of_le`,
  `Papers.arxiv_2105_05341.extendedCut`,
  `Papers.arxiv_2105_05341.seqDetectedCuts`: strictly increasing interior `k`-cut
  configurations, extended boundary vectors, and per-sequence detected cut lists.
- `Papers.arxiv_2105_05341.multiCutVariance`,
  `Papers.arxiv_2105_05341.maxChangePointError`,
  `Papers.arxiv_2105_05341.maxChangePointError_lt_iff`: multi-cut within-group variance
  objective `\hat{G}(\tau_1, \dots, \tau_k)` and normalized change-point estimation error.
- `Papers.arxiv_2105_05341.minGap`, `Papers.arxiv_2105_05341.minJumpSq`,
  `Papers.arxiv_2105_05341.seqCutMaxDev`,
  `Papers.arxiv_2105_05341.exists_separated_true_change_point`: minimum spacing, minimum
  squared jump, sequence-cut deviation, and the pigeonhole separation lemma.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`), Sections 3.3–3.4:
- Eqs. (7)–(8) (lines 221–227): `multiCutVariance`.
- Theorem 2 preliminaries (lines 332–340): `seqDetectedCuts`, `maxChangePointError`,
  `minGap`, `minJumpSq`, `seqCutMaxDev`, `exists_separated_true_change_point`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set
open scoped BigOperators

namespace Papers.arxiv_2105_05341

/-! ### Ordered Multi-Cut Configurations and Objective Function -/

/-- Predicate asserting that `τ : Fin k → ℕ` is a strictly increasing sequence of `k` interior
change-point locations in `(0, N)`. -/
@[nolint defsWithUnderscore, expose] def IsOrderedCuts (N k : ℕ) (τ : Fin k → ℕ) : Prop :=
  StrictMono τ ∧ ∀ i : Fin k, 0 < τ i ∧ τ i < N

/-- Definitional unfolding of `IsOrderedCuts`. -/
theorem isOrderedCuts_def (N k : ℕ) (τ : Fin k → ℕ) :
    IsOrderedCuts N k τ ↔ StrictMono τ ∧ ∀ i : Fin k, 0 < τ i ∧ τ i < N :=
  Iff.rfl

/-- Whenever `k + 1 ≤ N`, there exists an ordered `k`-tuple of interior cut points in `(0, N)`. -/
theorem exists_isOrderedCuts_of_le {N k : ℕ} (hNk : k + 1 ≤ N) :
    ∃ τ : Fin k → ℕ, IsOrderedCuts N k τ :=
  ⟨fun i ↦ i.1 + 1, fun _ _ hij ↦ Nat.succ_lt_succ hij,
    fun i ↦ ⟨Nat.succ_pos i.1, by dsimp only; have := i.isLt; omega⟩⟩

/-- When `1 ≤ k`, any `IsOrderedCuts N k τ` forces `0 < N`. -/
lemma isOrderedCuts_pos {N k : ℕ} (hk : 1 ≤ k) {τ : Fin k → ℕ} (hτ : IsOrderedCuts N k τ) :
    0 < N := by
  have h0 := hτ.2 ⟨0, hk⟩
  omega

/-- Strict pairwise order of `List.ofFn τ` for an ordered cut tuple `τ`. -/
lemma pairwise_lt_ofFn_of_isOrderedCuts {N k : ℕ} {τ : Fin k → ℕ}
    (hτ : IsOrderedCuts N k τ) : (List.ofFn τ).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr fun _ _ hij ↦ hτ.1 hij

/-- Canonicalization preserves `List.ofFn τ` when `IsOrderedCuts N k τ`. -/
lemma canonicalCuts_ofFn_of_isOrderedCuts {N k : ℕ} {τ : Fin k → ℕ}
    (hτ : IsOrderedCuts N k τ) : canonicalCuts N (List.ofFn τ) = List.ofFn τ := by
  refine canonicalCuts_eq_self (pairwise_lt_ofFn_of_isOrderedCuts hτ) fun x hx ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hτ.2 i

/-- Extended boundary-and-cut vector `(0, τ_0, ..., τ_{k-1}, N) : Fin (k + 2) → ℕ`. -/
@[nolint defsWithUnderscore, expose]
def extendedCut (N k : ℕ) (τ : Fin k → ℕ) (i : Fin (k + 2)) : ℕ :=
  if h0 : i.1 = 0 then 0 else if hk1 : i.1 = k + 1 then N else τ ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `extendedCut`. -/
theorem extendedCut_def (N k : ℕ) (τ : Fin k → ℕ) (i : Fin (k + 2)) :
    extendedCut N k τ i =
      if h0 : i.1 = 0 then 0 else if hk1 : i.1 = k + 1 then N else τ ⟨i.1 - 1, by omega⟩ := rfl

@[simp]
lemma extendedCut_zero (N k : ℕ) (τ : Fin k → ℕ) : extendedCut N k τ 0 = 0 := by
  simp [extendedCut_def]

@[simp]
lemma extendedCut_last (N k : ℕ) (τ : Fin k → ℕ) :
    extendedCut N k τ (Fin.last (k + 1)) = N := by
  simp [extendedCut_def]

@[simp]
lemma extendedCut_castSucc_succ (N k : ℕ) (τ : Fin k → ℕ) (i : Fin k) :
    extendedCut N k τ i.castSucc.succ = τ i := by
  have hi := i.isLt
  rw [extendedCut_def, dite_eq_right (by simp), dite_eq_right (by simp; omega)]
  rfl

lemma extendedCut_succ_castSucc (N k : ℕ) (τ : Fin k → ℕ) (i : Fin k) :
    extendedCut N k τ i.succ.castSucc = τ i := by
  rw [Fin.castSucc_succ]
  exact extendedCut_castSucc_succ N k τ i

private lemma ofFn_extendedCut (N k : ℕ) (τ : Fin k → ℕ) :
    List.ofFn (extendedCut N k τ) = 0 :: List.ofFn τ ++ [N] := by
  refine List.ext_getElem (by simp) fun n hn1 hn2 ↦ ?_
  simp only [List.getElem_ofFn, extendedCut_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · rw [dite_eq_right (by omega)]
    by_cases hnk : n = k + 1
    · subst hnk
      rw [dite_eq_left rfl]
      simp [List.getElem_append_right]
    · rw [dite_eq_right hnk]
      have hn_lt : n < k + 2 := by rw [List.length_ofFn] at hn1; exact hn1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [List.cons_append, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp; omega)]
      simp

private lemma zip_tail_ofFn {m : ℕ} (f : Fin (m + 1) → ℕ) :
    (List.ofFn f).zip (List.ofFn f).tail =
      List.ofFn fun i : Fin m ↦ (f i.castSucc, f i.succ) := by
  refine List.ext_getElem (by simp) fun n hn1 hn2 ↦ ?_
  simp only [List.getElem_zip, List.getElem_tail, List.getElem_ofFn]
  rfl

/-- Explicit `List.ofFn` representation of `segmentIntervals N (List.ofFn τ)` for ordered cuts. -/
theorem segmentIntervals_ofFn_of_isOrderedCuts {N k : ℕ} (hN : 0 < N) {τ : Fin k → ℕ}
    (hτ : IsOrderedCuts N k τ) :
    segmentIntervals N (List.ofFn τ) =
      List.ofFn fun i : Fin (k + 1) ↦
        (extendedCut N k τ i.castSucc, extendedCut N k τ i.succ) := by
  rw [segmentIntervals_def]
  split_ifs with h0
  · omega
  · dsimp only
    rw [canonicalCuts_ofFn_of_isOrderedCuts hτ, ← ofFn_extendedCut N k τ, zip_tail_ofFn]

/-- Ordered list of detected change-point locations in sequence `j` across those `i : Fin k`
for which `j ∈ C i`. -/
@[nolint defsWithUnderscore, expose]
def seqDetectedCuts {V k : ℕ} (C : Fin k → Finset (Fin V)) (τHatSeq : Fin V → Fin k → ℕ)
    (j : Fin V) : List ℕ :=
  (((Finset.univ : Finset (Fin k)).filter (fun i ↦ j ∈ C i)).sort (· ≤ ·)).map (τHatSeq j)

/-- Definitional unfolding of `seqDetectedCuts`. -/
theorem seqDetectedCuts_def {V k : ℕ} (C : Fin k → Finset (Fin V)) (τHatSeq : Fin V → Fin k → ℕ)
    (j : Fin V) :
    seqDetectedCuts C τHatSeq j =
      (((Finset.univ : Finset (Fin k)).filter (fun i ↦ j ∈ C i)).sort (· ≤ ·)).map
        (τHatSeq j) := rfl

@[simp, grind =]
lemma mem_seqDetectedCuts {V k : ℕ} (C : Fin k → Finset (Fin V)) (τHatSeq : Fin V → Fin k → ℕ)
    (j : Fin V) (x : ℕ) :
    x ∈ seqDetectedCuts C τHatSeq j ↔ ∃ i : Fin k, j ∈ C i ∧ τHatSeq j i = x := by
  simp [seqDetectedCuts_def]

/-- Multi-cut within-group variance aggregation objective `\hat{G}(\tau_1, \dots, \tau_k)`
evaluated on reconstructed per-sequence parameter vectors across `V` Bernoulli sequences. -/
@[nolint defsWithUnderscore, expose]
noncomputable def multiCutVariance {V k : ℕ} (E : Fin V → ℕ → ℕ)
    (C : Fin k → Finset (Fin V)) (τHatSeq : Fin V → Fin k → ℕ) (N : ℕ)
    (τ : Fin k → ℕ) : ℝ :=
  withinGroupVariance (reconstructedParamVec E (seqDetectedCuts C τHatSeq) N) N (List.ofFn τ)

/-- Definitional unfolding of `multiCutVariance`. -/
theorem multiCutVariance_def {V k : ℕ} (E : Fin V → ℕ → ℕ)
    (C : Fin k → Finset (Fin V)) (τHatSeq : Fin V → Fin k → ℕ) (N : ℕ)
    (τ : Fin k → ℕ) :
    multiCutVariance E C τHatSeq N τ =
      withinGroupVariance (reconstructedParamVec E (seqDetectedCuts C τHatSeq) N) N
        (List.ofFn τ) := rfl

/-- `multiCutVariance` is everywhere nonnegative. -/
theorem multiCutVariance_nonneg {V k : ℕ} (E : Fin V → ℕ → ℕ)
    (C : Fin k → Finset (Fin V)) (τHatSeq : Fin V → Fin k → ℕ) (N : ℕ)
    (τ : Fin k → ℕ) : 0 ≤ multiCutVariance E C τHatSeq N τ :=
  withinGroupVariance_nonneg _ _ _

/-- Every coordinate of `reconstructedParamVec E cuts N t` lies in `[0, 1]`. -/
theorem reconstructedParamVec_mem_Icc {V : ℕ} (E : Fin V → ℕ → ℕ) (cuts : Fin V → List ℕ)
    (N t : ℕ) (j : Fin V) : reconstructedParamVec E cuts N t j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [reconstructedParamVec_apply, piecewiseSegmentMean_def]
  cases hfind : (segmentIntervals N (cuts j)).find? fun ab ↦ ab.1 < t ∧ t ≤ ab.2 with
  | none => simp
  | some ab => exact segmentEmpiricalMean_mem_Icc (E j) ab.1 ab.2

/-- Maximum normalized change-point estimation error
`\max_{0 \le i < k} |\tau_i / N - \gamma^*_{i+1}|`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def maxChangePointError {k : ℕ} (hk : 1 ≤ k) (τ : Fin k → ℕ) (N : ℕ)
    (γStar : Fin (k + 2) → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    fun i ↦ |(τ i : ℝ) / (N : ℝ) - γStar i.succ.castSucc|

/-- Definitional unfolding of `maxChangePointError`. -/
theorem maxChangePointError_def {k : ℕ} (hk : 1 ≤ k) (τ : Fin k → ℕ) (N : ℕ)
    (γStar : Fin (k + 2) → ℝ) :
    maxChangePointError hk τ N γStar =
      (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        fun i ↦ |(τ i : ℝ) / (N : ℝ) - γStar i.succ.castSucc| := rfl

/-- `maxChangePointError` is everywhere nonnegative. -/
theorem maxChangePointError_nonneg {k : ℕ} (hk : 1 ≤ k) (τ : Fin k → ℕ) (N : ℕ)
    (γStar : Fin (k + 2) → ℝ) : 0 ≤ maxChangePointError hk τ N γStar := by
  rw [maxChangePointError_def]
  exact le_trans (abs_nonneg _) (Finset.le_sup'
    (fun i : Fin k ↦ |(τ i : ℝ) / (N : ℝ) - γStar i.succ.castSucc|) (Finset.mem_univ ⟨0, hk⟩))

/-- `maxChangePointError hk τ N γStar < ε` if and only if every coordinate error
`|\tau_i / N - \gamma^*_{i+1}|` is strictly less than `ε`. -/
theorem maxChangePointError_lt_iff {k : ℕ} (hk : 1 ≤ k) (τ : Fin k → ℕ) (N : ℕ)
    (γStar : Fin (k + 2) → ℝ) (ε : ℝ) :
    maxChangePointError hk τ N γStar < ε ↔
      ∀ i : Fin k, |(τ i : ℝ) / (N : ℝ) - γStar i.succ.castSucc| < ε := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  rw [maxChangePointError_def, Finset.sup'_lt_iff hne]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-! ### Deterministic Separation Quantities and Pigeonhole Lemma -/

/-- Minimum spacing `\min_{0 \le i \le k} (\gamma^*_{i+1} - \gamma^*_i)` between consecutive
normalized change-point locations `\gamma^* : \mathrm{Fin}(k + 2) \to \mathbb{R}`. -/
@[nolint defsWithUnderscore, expose] def minGap {k : ℕ} (γStar : Fin (k + 2) → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (k + 1))).inf' ⟨0, Finset.mem_univ _⟩
    fun i ↦ γStar i.succ - γStar i.castSucc

/-- Definitional unfolding of `minGap`. -/
theorem minGap_def {k : ℕ} (γStar : Fin (k + 2) → ℝ) :
    minGap γStar =
      (Finset.univ : Finset (Fin (k + 1))).inf' ⟨0, Finset.mem_univ _⟩
        fun i ↦ γStar i.succ - γStar i.castSucc := rfl

lemma minGap_le {k : ℕ} (γStar : Fin (k + 2) → ℝ) (i : Fin (k + 1)) :
    minGap γStar ≤ γStar i.succ - γStar i.castSucc :=
  Finset.inf'_le (fun j : Fin (k + 1) ↦ γStar j.succ - γStar j.castSucc) (Finset.mem_univ i)

/-- Positivity of `minGap γStar` when `γStar` is strictly increasing. -/
theorem minGap_pos {k : ℕ} {γStar : Fin (k + 2) → ℝ} (hγ : StrictMono γStar) :
    0 < minGap γStar := by
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  rw [minGap_def, Finset.lt_inf'_iff hne]
  intro i _
  exact sub_pos.mpr (hγ Fin.castSucc_lt_succ)

lemma minGap_le_sub_of_lt {k : ℕ} {γStar : Fin (k + 2) → ℝ} (hγ : Monotone γStar)
    {i j : Fin (k + 2)} (hij : i < j) :
    minGap γStar ≤ γStar j - γStar i := by
  have hi : i.1 < k + 1 := lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)
  let i' : Fin (k + 1) := ⟨i.1, hi⟩
  have h1 : minGap γStar ≤ γStar i'.succ - γStar i'.castSucc := minGap_le γStar i'
  have h2 : i'.castSucc = i := Fin.ext rfl
  have h3 : γStar i'.succ ≤ γStar j := hγ (Fin.le_def.mpr (by simpa [i'] using hij))
  rw [h2] at h1
  linarith

/-- Minimum squared coordinate jump across active encoded sequences and true change points. -/
@[nolint defsWithUnderscore, expose]
def minJumpSq {k V : ℕ} (p : Fin V → Fin (k + 1) → ℝ) (C : Fin k → Finset (Fin V))
    (hk : 1 ≤ k) (hC_ne : ∀ i : Fin k, (C i).Nonempty) : ℝ :=
  (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    fun i ↦ (C i).sup' (hC_ne i) fun j ↦ (p j i.castSucc - p j i.succ) ^ 2

/-- Definitional unfolding of `minJumpSq`. -/
theorem minJumpSq_def {k V : ℕ} (p : Fin V → Fin (k + 1) → ℝ) (C : Fin k → Finset (Fin V))
    (hk : 1 ≤ k) (hC_ne : ∀ i : Fin k, (C i).Nonempty) :
    minJumpSq p C hk hC_ne =
      (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        fun i ↦ (C i).sup' (hC_ne i) fun j ↦ (p j i.castSucc - p j i.succ) ^ 2 := rfl

/-- Nonnegativity of `minJumpSq`. -/
theorem minJumpSq_nonneg {k V : ℕ} (p : Fin V → Fin (k + 1) → ℝ) (C : Fin k → Finset (Fin V))
    (hk : 1 ≤ k) (hC_ne : ∀ i : Fin k, (C i).Nonempty) :
    0 ≤ minJumpSq p C hk hC_ne := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  rw [minJumpSq_def, Finset.le_inf'_iff hne]
  intro i _
  obtain ⟨j₀, hj₀⟩ := hC_ne i
  exact le_trans (sq_nonneg _)
    (Finset.le_sup' (fun j' ↦ (p j' i.castSucc - p j' i.succ) ^ 2) hj₀)

/-- Positivity of `minJumpSq` whenever every change point has at least one active channel in `C i`
with a nonzero parameter jump. -/
theorem minJumpSq_pos {k V : ℕ} {p : Fin V → Fin (k + 1) → ℝ} {C : Fin k → Finset (Fin V)}
    (hk : 1 ≤ k) (hC_ne : ∀ i : Fin k, (C i).Nonempty)
    (hC_jump : ∀ i : Fin k, ∃ j ∈ C i, p j i.castSucc ≠ p j i.succ) :
    0 < minJumpSq p C hk hC_ne := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  rw [minJumpSq_def, Finset.lt_inf'_iff hne]
  intro i _
  obtain ⟨j, hj, hne_j⟩ := hC_jump i
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_j))
    (Finset.le_sup' (fun j' ↦ (p j' i.castSucc - p j' i.succ) ^ 2) hj)

/-- For every change point `i`, there exists an active channel `j ∈ C i` whose squared jump is at
least `minJumpSq p C hk hC_ne`. -/
theorem exists_mem_minJumpSq_le {k V : ℕ} (p : Fin V → Fin (k + 1) → ℝ)
    (C : Fin k → Finset (Fin V)) (hk : 1 ≤ k) (hC_ne : ∀ i : Fin k, (C i).Nonempty)
    (i : Fin k) :
    ∃ j ∈ C i, minJumpSq p C hk hC_ne ≤ (p j i.castSucc - p j i.succ) ^ 2 := by
  obtain ⟨j, hj, hmax⟩ :=
    Finset.exists_mem_eq_sup' (hC_ne i) fun j ↦ (p j i.castSucc - p j i.succ) ^ 2
  refine ⟨j, hj, hmax ▸ Finset.inf'_le
    (fun i' : Fin k ↦ (C i').sup' (hC_ne i') fun j' ↦ (p j' i'.castSucc - p j' i'.succ) ^ 2)
    (Finset.mem_univ i)⟩

/-- Maximum absolute deviation `\zeta_i = \max_{j \in C_i} |\hat{\tau}_i^{(j)} - \tau^*_{i+1}|`
of sequence-specific change-point estimators from `\tau^*_{i+1}` across `j \in C_i`. -/
@[nolint defsWithUnderscore, expose]
def seqCutMaxDev {V k : ℕ} (C : Fin k → Finset (Fin V)) (τHatSeq : Fin V → Fin k → ℕ)
    (τStar : Fin (k + 2) → ℕ) (i : Fin k) : ℕ :=
  (C i).sup fun j ↦ Int.natAbs ((τHatSeq j i : ℤ) - (τStar i.succ.castSucc : ℤ))

/-- Definitional unfolding of `seqCutMaxDev`. -/
theorem seqCutMaxDev_def {V k : ℕ} (C : Fin k → Finset (Fin V)) (τHatSeq : Fin V → Fin k → ℕ)
    (τStar : Fin (k + 2) → ℕ) (i : Fin k) :
    seqCutMaxDev C τHatSeq τStar i =
      (C i).sup fun j ↦ Int.natAbs ((τHatSeq j i : ℤ) - (τStar i.succ.castSucc : ℤ)) := rfl

lemma natAbs_sub_le_seqCutMaxDev {V k : ℕ} (C : Fin k → Finset (Fin V))
    (τHatSeq : Fin V → Fin k → ℕ) (τStar : Fin (k + 2) → ℕ) {i : Fin k} {j : Fin V}
    (hj : j ∈ C i) :
    Int.natAbs ((τHatSeq j i : ℤ) - (τStar i.succ.castSucc : ℤ)) ≤
      seqCutMaxDev C τHatSeq τStar i :=
  Finset.le_sup (f := fun j' ↦ Int.natAbs ((τHatSeq j' i : ℤ) - (τStar i.succ.castSucc : ℤ))) hj

private lemma strictMono_fin_eq_id {k : ℕ} (a : Fin k → Fin k) (ha : StrictMono a) :
    a = id := by
  ext i
  have h1 : i ≤ a i := ha.id_le i
  let b : Fin k → Fin k := fun x ↦ ⟨k - 1 - (a ⟨k - 1 - x.1, by omega⟩).1, by omega⟩
  have hb : StrictMono b := fun x y hxy ↦ by
    have hxy' : (⟨k - 1 - y.1, by omega⟩ : Fin k) < ⟨k - 1 - x.1, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp only; omega)
    have hay := ha hxy'
    exact Fin.lt_def.mpr (by dsimp only [b]; have := (a ⟨k - 1 - x.1, by omega⟩).isLt; omega)
  have h2 : (⟨k - 1 - i.1, by omega⟩ : Fin k) ≤ b ⟨k - 1 - i.1, by omega⟩ :=
    hb.id_le ⟨k - 1 - i.1, by omega⟩
  have h2' : (a i).1 ≤ i.1 := by
    have hle := Fin.le_def.mp h2
    dsimp only [b] at hle
    have hi_eq : (⟨k - 1 - (k - 1 - i.1), by omega⟩ : Fin k) = i :=
      Fin.ext (by dsimp only; omega)
    rw [hi_eq] at hle
    have := (a i).isLt
    omega
  exact le_antisymm h2' (Fin.le_def.mp h1)

/-- **Pigeonhole separation lemma**: if `\gamma^*` is strictly increasing and `\tau` is an
ordered `k`-cut of `(0, N)` with `\varepsilon \le \mathrm{maxChangePointError}(\tau, N, \gamma^*)`,
then some true change point `\gamma^*_{i^*+1}` is separated from all normalized empirical cuts
`\tau_a / N` by at least `\min(\varepsilon, \mathrm{minGap}(\gamma^*) / 3)`. -/
theorem exists_separated_true_change_point {k N : ℕ} (hk : 1 ≤ k)
    {γStar : Fin (k + 2) → ℝ} (hγ_mono : StrictMono γStar)
    {τ : Fin k → ℕ} (hτ : IsOrderedCuts N k τ) {ε : ℝ}
    (hε : ε ≤ maxChangePointError hk τ N γStar) :
    ∃ iStar : Fin k, ∀ a : Fin k,
      min ε (minGap γStar / 3) ≤ |(τ a : ℝ) / (N : ℝ) - γStar iStar.succ.castSucc| := by
  by_cases hε_pos : 0 < ε
  · set δ : ℝ := min ε (minGap γStar / 3)
    have hgap_pos : 0 < minGap γStar := minGap_pos hγ_mono
    have hδ_pos : 0 < δ := lt_min hε_pos (by positivity)
    have hδ_le_gap : δ ≤ minGap γStar / 3 := min_le_right _ _
    have hδ_le_ε : δ ≤ ε := min_le_left _ _
    by_contra hcon
    push Not at hcon
    choose a ha using hcon
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (isOrderedCuts_pos hk hτ)
    have ha_mono : StrictMono a := fun i j hij ↦ by
      have hij' : i.succ.castSucc < j.succ.castSucc :=
        Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij)
      have hgap_ij : minGap γStar ≤ γStar j.succ.castSucc - γStar i.succ.castSucc :=
        minGap_le_sub_of_lt hγ_mono.monotone hij'
      have hai := abs_lt.mp (ha i)
      have haj := abs_lt.mp (ha j)
      have hdiv_lt : (τ (a i) : ℝ) / (N : ℝ) < (τ (a j) : ℝ) / (N : ℝ) := by
        linarith [hai.2, haj.1]
      have hnat_lt : τ (a i) < τ (a j) :=
        Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hN_pos).mp hdiv_lt)
      exact hτ.1.lt_iff_lt.mp hnat_lt
    have ha_id : a = id := strictMono_fin_eq_id a ha_mono
    have hlt_max : maxChangePointError hk τ N γStar < ε := by
      rw [maxChangePointError_lt_iff]
      intro i
      have hai := ha i
      rw [ha_id, id_eq] at hai
      exact lt_of_lt_of_le hai hδ_le_ε
    linarith
  · push Not at hε_pos
    refine ⟨⟨0, hk⟩, fun a ↦ le_trans (min_le_left _ _) (le_trans hε_pos (abs_nonneg _))⟩

/-- Every segment `(a, b) ∈ segmentIntervals N cuts` has left endpoint equal to `0` or an
interior canonical cut, and right endpoint equal to `N` or an interior canonical cut. -/
theorem segmentIntervals_endpoints {N a b : ℕ} {cuts : List ℕ}
    (hab : (a, b) ∈ segmentIntervals N cuts) :
    (a = 0 ∨ a ∈ canonicalCuts N cuts) ∧ (b = N ∨ b ∈ canonicalCuts N cuts) := by
  have hlt := segmentIntervals_lt hab
  rw [segmentIntervals_def] at hab
  split_ifs at hab with hN
  · simp at hab
  · dsimp only at hab
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.mp (List.of_mem_zip hab).1 with h0 | hmem'
      · exact Or.inl h0
      · rcases List.mem_append.mp hmem' with hcs | hN'
        · exact Or.inr hcs
        · rw [List.mem_singleton] at hN'
          exfalso
          rcases List.mem_cons.mp (List.mem_of_mem_tail (List.of_mem_zip hab).2) with hb0 | hb'
          · omega
          · rcases List.mem_append.mp hb' with hbcs | hbN
            · have := (mem_canonicalCuts.mp hbcs).2.2; omega
            · rw [List.mem_singleton] at hbN; omega
    · rcases List.mem_cons.mp (List.mem_of_mem_tail (List.of_mem_zip hab).2) with h0 | hmem'
      · omega
      · rcases List.mem_append.mp hmem' with hcs | hN'
        · exact Or.inr hcs
        · exact Or.inl (List.mem_singleton.mp hN')

end Papers.arxiv_2105_05341

end
