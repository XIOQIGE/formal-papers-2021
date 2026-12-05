module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh HajiAkhondi-Meybodi, Arash
   Mohammadi, Jamshid Abouei, Ming Hou, Konstantinos N. Plataniotis, "Joint Transmission Scheme
   and Coded Content Placement in Cluster-centric UAV-aided Cellular Networks", arXiv:2101.11787
   (updated 2021-07-15), https://arxiv.org/abs/2101.11787. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11787.Defs
public import Papers.arxiv_2101_11787.SpatialClustering

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Success Probability, Content Growth Factor, and Random-Walk Mobility in CCUF Networks

This module formalizes the analytical success-probability derivations under simple mobility and
non-backtracking random-walk mobility, the content growth factor $\varkappa$, the stationary
Parallel Transmission segment coverage bridge, and the low- versus high-skewness Zipf popularity
crossover theorems for the Cluster-centric and Coded UAV-aided Femtocaching (CCUF) framework of
HajiAkhondi-Meybodi, Mohammadi, Abouei, Hou, and Plataniotis (`arXiv:2101.11787`,
`Parastoo_IoT_vf.tex`). All definitions and theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_11787.uncodedSuccessProb`,
  `Papers.arxiv_2101_11787.codedSimpleSuccessProb`, and
  `Papers.arxiv_2101_11787.contentGrowthFactor`: simple-movement uncoded and coded success
  probabilities $p_{uc}$ and $p_{cc}$, their popular-plus-tail decomposition, agreement with
  `popularTier` and `mediocreTier` under `zipfPopularity`, content growth factor $\varkappa$, and
  strict coded dominance.
* `Papers.arxiv_2101_11787.IsNonBacktrackingWalk`,
  `Papers.arxiv_2101_11787.nonBacktrackingWalks`,
  `Papers.arxiv_2101_11787.FindsNewSegmentAtLast`,
  `Papers.arxiv_2101_11787.novelLastWalks`, and
  `Papers.arxiv_2101_11787.randomWalkNewSegmentProb`: finite non-backtracking random-walk
  trajectory ensemble on `Fin N_s`, path-reversal bijection onto initial-state-avoiding walks,
  starting-cell invariance, exact trajectory counts, and first-principles closed-form derivation of
  $p_{ns}[n_0] = ((N_s - 2) / (N_s - 1))^{n_0 - 2}$.
* `Papers.arxiv_2101_11787.literalDisplayedRwCodedProb`,
  `Papers.arxiv_2101_11787.one_lt_literalDisplayedRwCodedProb_example`,
  `Papers.arxiv_2101_11787.avgNewSegmentProb`,
  `Papers.arxiv_2101_11787.repairedRwCodedSuccessProb`,
  `Papers.arxiv_2101_11787.allDistinctWalkProb`, and
  `Papers.arxiv_2101_11787.stationary_parallelTransmission_segment_coverage`: verbatim displayed
  random-walk formula together with a finite-Zipf witness exceeding $1$, per-contact normalized
  random-walk coded success probability in $[0, 1]$, geometric closed form, collision-free
  full-walk probability bound, low- versus high-skewness popularity crossover theorems, and
  stationary Parallel Transmission segment coverage.

## Source correspondence

* Subsection III-C.1 (`Parastoo_IoT_vf.tex`, Eqs. (21)–(24), lines 329–356):
  `uncodedSuccessProb`, `codedSimpleSuccessProb`, `codedSimpleSuccessProb_eq_sum_Icc`,
  `codedSimpleSuccessProb_zipfPopularity_eq_tiers`, `uncodedSuccessProb_eq_popular_add_tail`,
  `contentGrowthFactor`, `one_le_contentGrowthFactor`, `one_lt_contentGrowthFactor`,
  `uncodedSuccessProb_le_codedSimpleSuccessProb`,
  `uncodedSuccessProb_lt_codedSimpleSuccessProb_zipf`.
* Subsection III-C.2 and Remark 2 (`Parastoo_IoT_vf.tex`, Eqs. (25)–(28) and Remark 2, lines
  358–393): `IsNonBacktrackingWalk`, `nonBacktrackingWalks`, `FindsNewSegmentAtLast`,
  `novelLastWalks`, `randomWalkNewSegmentProb`, `randomWalkNewSegmentProb_one`,
  `randomWalkNewSegmentProb_two`, `randomWalkNewSegmentProb_three`,
  `randomWalkNewSegmentProb_eq_pow_div`, `literalDisplayedRwCodedProb`, `avgNewSegmentProb`,
  `repairedRwCodedSuccessProb`, `allDistinctWalkProb`,
  `stationary_parallelTransmission_segment_coverage`.
* Section IV (`Parastoo_IoT_vf.tex`, Figs. 5 and 6, lines 533–535):
  `uncodedSuccessProb_lt_repairedRwCodedSuccessProb_zero_skewness`,
  `uncodedSuccessProb_lt_conventionalCcuf_zero_skewness`,
  `repairedRwCodedSuccessProb_zero_lt_uncoded_of_high_skewness`.

## Formalization notes

* Random-walk coded success probability (`Parastoo_IoT_vf.tex`, Subsection III-C.2, Eq. (28),
  lines 385–388): the displayed formula writes
  $\sum_{l=1}^{N_p} p_l + \sum_{n=1}^{N_s} \frac{(N_s - 2)^{n - 2}}{(N_s - 1)^{n - 2}}
  (\sum_{l = N_p + 1}^{N_s (C_f - \lfloor \alpha C_f \rfloor)} p_l)$, omitting the $1 / N_s$
  per-contact averaging across the $N_s$ time slots, applying the $n_0 > 2$ closed form
  $((N_s - 2) / (N_s - 1))^{n - 2}$ from Eq. (27) at $n = 1$ (which yields
  $(N_s - 1) / (N_s - 2) > 1$ rather than $p_{ns}[1] = 1$ stated on line 362), and writing upper
  summation limit $N_a$ instead of $N_p + N_a$. On the paper's standing Section IV parameters
  ($N_s = 7$, $C_f = 10$, $\alpha = 1 / 5 \in [0.2, 0.4]$, $\gamma = 1 / 2 \in [0.5, 0.6]$,
  $N_c = 100$), `one_lt_literalDisplayedRwCodedProb_example` proves that
  `literalDisplayedRwCodedProb` strictly exceeds $1$ (and exceeds `codedSimpleSuccessProb`);
  `repairedRwCodedSuccessProb` averages the exact contact probabilities $p_{ns}[n]$ over
  $1 \le n \le N_s$ across the mediocre range $N_p + 1 \le l \le N_p + N_a$ and lies in $[0, 1]$
  for every finite Zipf law.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11787

/-! ### Simple Movement Success Probability and Content Growth Factor -/

/-- Success probability $p_{uc} = \sum_{l=1}^{C_f} p_l$ of downloading a requested file completely
from femtocell caches of capacity $C_f$ under uncoded cluster-centric placement. -/
def uncodedSuccessProb (p : ℕ → ℝ) (C_f : ℕ) : ℝ := ∑ l ∈ Finset.Icc 1 C_f, p l

/-- Definitional expansion of `uncodedSuccessProb`. -/
theorem uncodedSuccessProb_def (p : ℕ → ℝ) (C_f : ℕ) :
    uncodedSuccessProb p C_f = ∑ l ∈ Finset.Icc 1 C_f, p l := by rfl

/-- Evaluation of `uncodedSuccessProb` as the cumulative popularity over $\{1, \ldots, C_f\}$. -/
@[simp, grind =]
theorem uncodedSuccessProb_apply (p : ℕ → ℝ) (C_f : ℕ) :
    uncodedSuccessProb p C_f = ∑ l ∈ Finset.Icc 1 C_f, p l := by rfl

/-- Success probability $p_{cc} = \sum_{l=1}^{N_p} p_l + \sum_{l=N_p+1}^{N_p+N_a} p_l$ under the
simple movement scenario in which a mobile ground user visits a distinct femtocell access point in
each of $N_s$ consecutive slots. -/
def codedSimpleSuccessProb (p : ℕ → ℝ) (N_s : ℕ) (α : ℝ) (C_f : ℕ) : ℝ :=
  (∑ l ∈ Finset.Icc 1 (popularCount α C_f), p l) +
    ∑ l ∈ Finset.Icc (popularCount α C_f + 1) (popularCount α C_f + mediocreCount N_s α C_f), p l

/-- Definitional expansion of `codedSimpleSuccessProb`. -/
theorem codedSimpleSuccessProb_def (p : ℕ → ℝ) (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    codedSimpleSuccessProb p N_s α C_f =
      (∑ l ∈ Finset.Icc 1 (popularCount α C_f), p l) +
        ∑ l ∈ Finset.Icc (popularCount α C_f + 1)
          (popularCount α C_f + mediocreCount N_s α C_f), p l := by rfl

/-- Evaluation of `codedSimpleSuccessProb` as popular-tier plus mediocre-tier request mass. -/
@[simp, grind =]
theorem codedSimpleSuccessProb_apply (p : ℕ → ℝ) (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    codedSimpleSuccessProb p N_s α C_f =
      (∑ l ∈ Finset.Icc 1 (popularCount α C_f), p l) +
        ∑ l ∈ Finset.Icc (popularCount α C_f + 1)
          (popularCount α C_f + mediocreCount N_s α C_f), p l := by rfl

private lemma Icc_one_union_Icc_succ (a b : ℕ) (hab : a ≤ b) :
    Finset.Icc 1 a ∪ Finset.Icc (a + 1) b = Finset.Icc 1 b := by
  ext l; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private lemma disjoint_Icc_one_Icc_succ (a b : ℕ) :
    Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
  rw [Finset.disjoint_left]; intro l h₁ h₂; rw [Finset.mem_Icc] at h₁ h₂; omega

/-- Single-interval representation of `codedSimpleSuccessProb` over $\{1, \ldots, N_p + N_a\}$. -/
theorem codedSimpleSuccessProb_eq_sum_Icc (p : ℕ → ℝ) (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    codedSimpleSuccessProb p N_s α C_f =
      ∑ l ∈ Finset.Icc 1 (popularCount α C_f + mediocreCount N_s α C_f), p l := by
  rw [codedSimpleSuccessProb_def, ← Finset.sum_union (disjoint_Icc_one_Icc_succ _ _),
    Icc_one_union_Icc_succ _ _ (Nat.le_add_right _ _)]

private lemma sum_zipfPopularity_Icc_eq_min (N_c a b : ℕ) (γ : ℝ) :
    ∑ l ∈ Finset.Icc a b, zipfPopularity N_c γ l =
      ∑ l ∈ Finset.Icc a (min b N_c), zipfPopularity N_c γ l := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left b N_c)) fun l hl hnot ↦ ?_
  rw [Finset.mem_Icc] at hl; rw [Finset.mem_Icc, le_min_iff] at hnot
  exact zipfPopularity_apply_of_notMem γ (by rw [Finset.mem_Icc]; omega)

/-- Under `zipfPopularity N_c γ`, `codedSimpleSuccessProb` equals the sum of request probabilities
over `popularTier N_c α C_f` and `mediocreTier N_c N_s α C_f`. -/
theorem codedSimpleSuccessProb_zipfPopularity_eq_tiers (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (γ : ℝ) :
    codedSimpleSuccessProb (zipfPopularity N_c γ) N_s α C_f =
      (∑ l ∈ popularTier N_c α C_f, zipfPopularity N_c γ l) +
        ∑ l ∈ mediocreTier N_c N_s α C_f, zipfPopularity N_c γ l := by
  rw [codedSimpleSuccessProb_def, popularTier_def, mediocreTier_def,
    sum_zipfPopularity_Icc_eq_min N_c 1 (popularCount α C_f) γ,
    sum_zipfPopularity_Icc_eq_min N_c (popularCount α C_f + 1)
      (popularCount α C_f + mediocreCount N_s α C_f) γ]

/-- Popular-plus-tail decomposition of `uncodedSuccessProb` whenever $\alpha \le 1$. -/
theorem uncodedSuccessProb_eq_popular_add_tail (p : ℕ → ℝ) {α : ℝ} (hα : α ≤ 1) (C_f : ℕ) :
    uncodedSuccessProb p C_f =
      (∑ l ∈ Finset.Icc 1 (popularCount α C_f), p l) +
        ∑ l ∈ Finset.Icc (popularCount α C_f + 1) C_f, p l := by
  rw [uncodedSuccessProb_def,
    ← Icc_one_union_Icc_succ (popularCount α C_f) C_f (popularCount_le_cacheSize hα C_f),
    Finset.sum_union (disjoint_Icc_one_Icc_succ _ _)]

/-- At $\alpha = 1$ (Uncoded UUF), `codedSimpleSuccessProb` coincides with `uncodedSuccessProb`. -/
theorem codedSimpleSuccessProb_one (p : ℕ → ℝ) (N_s C_f : ℕ) :
    codedSimpleSuccessProb p N_s 1 C_f = uncodedSuccessProb p C_f := by
  rw [codedSimpleSuccessProb_eq_sum_Icc, popularCount_one, mediocreCount_one, add_zero,
    uncodedSuccessProb_def]

/-- Content growth factor $\varkappa = (\lfloor \alpha C_f \rfloor + N_s (C_f - \lfloor \alpha C_f
\rfloor)) / C_f$, measuring the ratio of distinct popular and mediocre files accessible across a
coded femtocell inter-cluster to the single-node cache capacity $C_f$. -/
def contentGrowthFactor (N_s : ℕ) (α : ℝ) (C_f : ℕ) : ℝ :=
  ((popularCount α C_f + mediocreCount N_s α C_f : ℕ) : ℝ) / (C_f : ℝ)

/-- Definitional expansion of `contentGrowthFactor`. -/
theorem contentGrowthFactor_def (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    contentGrowthFactor N_s α C_f =
      ((popularCount α C_f + mediocreCount N_s α C_f : ℕ) : ℝ) / (C_f : ℝ) := by rfl

/-- Evaluation of `contentGrowthFactor` in terms of `C_f`, `N_s`, and $\lfloor \alpha C_f \rfloor$.
-/
@[simp, grind =]
theorem contentGrowthFactor_apply (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    contentGrowthFactor N_s α C_f =
      ((⌊α * (C_f : ℝ)⌋₊ + N_s * (C_f - ⌊α * (C_f : ℝ)⌋₊) : ℕ) : ℝ) / (C_f : ℝ) := by
  rw [contentGrowthFactor_def, popularCount_apply, mediocreCount_apply]

/-- For $C_f > 0$, $1 \le N_s$, and $\alpha \le 1$, the content growth factor satisfies
$1 \le \varkappa$. -/
theorem one_le_contentGrowthFactor {N_s C_f : ℕ} {α : ℝ}
    (hNs : 1 ≤ N_s) (hCf : 0 < C_f) (hα : α ≤ 1) :
    1 ≤ contentGrowthFactor N_s α C_f := by
  rw [contentGrowthFactor_def, one_le_div (Nat.cast_pos.mpr hCf)]
  exact Nat.cast_le.mpr (cacheSize_le_popularCount_add_mediocreCount hNs hα)

/-- When $2 \le N_s$ and $\lfloor \alpha C_f \rfloor < C_f$, `contentGrowthFactor` strictly exceeds
$1$. -/
theorem one_lt_contentGrowthFactor {N_s C_f : ℕ} {α : ℝ}
    (hNs : 2 ≤ N_s) (hp : popularCount α C_f < C_f) :
    1 < contentGrowthFactor N_s α C_f := by
  rw [contentGrowthFactor_def, one_lt_div (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hp))]
  exact Nat.cast_lt.mpr (cacheSize_lt_popularCount_add_mediocreCount hNs hp)

/-- For $\alpha \le 1$ and $1 \le N_s$, `contentGrowthFactor` is bounded above by $N_s$. -/
theorem contentGrowthFactor_le_segments {N_s C_f : ℕ} {α : ℝ}
    (hNs : 1 ≤ N_s) (hα : α ≤ 1) :
    contentGrowthFactor N_s α C_f ≤ (N_s : ℝ) := by
  rcases Nat.eq_zero_or_pos C_f with rfl | hCf
  · simp
  · rw [contentGrowthFactor_def, div_le_iff₀ (Nat.cast_pos.mpr hCf)]
    have hp : popularCount α C_f ≤ C_f := popularCount_le_cacheSize hα C_f
    have hm : popularCount α C_f ≤ N_s * popularCount α C_f := Nat.le_mul_of_pos_left _ hNs
    simp only [mediocreCount_apply, popularCount_apply] at hm hp ⊢
    have hnat : ⌊α * (C_f : ℝ)⌋₊ + N_s * (C_f - ⌊α * (C_f : ℝ)⌋₊) ≤ N_s * C_f := by
      calc ⌊α * (C_f : ℝ)⌋₊ + N_s * (C_f - ⌊α * (C_f : ℝ)⌋₊)
          ≤ N_s * ⌊α * (C_f : ℝ)⌋₊ + N_s * (C_f - ⌊α * (C_f : ℝ)⌋₊) := Nat.add_le_add_right hm _
        _ = N_s * C_f := by rw [← Nat.mul_add, Nat.add_sub_of_le hp]
    exact_mod_cast hnat

/-- At $\alpha = 0$ (Conventional CCUF) with $C_f > 0$, `contentGrowthFactor` equals $N_s$. -/
theorem contentGrowthFactor_zero (N_s : ℕ) {C_f : ℕ} (hCf : 0 < C_f) :
    contentGrowthFactor N_s 0 C_f = (N_s : ℝ) := by
  rw [contentGrowthFactor_def, popularCount_zero, mediocreCount_zero, zero_add, Nat.cast_mul,
    mul_div_assoc, div_self (Nat.cast_ne_zero.mpr hCf.ne'), mul_one]

/-- At $\alpha = 1$ (Uncoded UUF) with $C_f > 0$, `contentGrowthFactor` equals $1$. -/
theorem contentGrowthFactor_one (N_s : ℕ) {C_f : ℕ} (hCf : 0 < C_f) :
    contentGrowthFactor N_s 1 C_f = 1 := by
  rw [contentGrowthFactor_def, popularCount_one, mediocreCount_one, add_zero,
    div_self (Nat.cast_ne_zero.mpr hCf.ne')]

/-- Under any nonnegative popularity profile $p \ge 0$ with $1 \le N_s$ and $\alpha \le 1$, coded
simple-movement success probability dominates uncoded success probability. -/
theorem uncodedSuccessProb_le_codedSimpleSuccessProb {p : ℕ → ℝ} (hp : ∀ l, 0 ≤ p l)
    {N_s C_f : ℕ} {α : ℝ} (hNs : 1 ≤ N_s) (hα : α ≤ 1) :
    uncodedSuccessProb p C_f ≤ codedSimpleSuccessProb p N_s α C_f := by
  rw [uncodedSuccessProb_def, codedSimpleSuccessProb_eq_sum_Icc]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (cacheSize_le_popularCount_add_mediocreCount hNs hα))
    fun l _ _ ↦ hp l

/-- Under `zipfPopularity N_c γ`, whenever $2 \le N_s$, $\lfloor \alpha C_f \rfloor < C_f$, and
$C_f < N_c$, coded simple-movement placement achieves strictly higher success probability than
uncoded placement. -/
theorem uncodedSuccessProb_lt_codedSimpleSuccessProb_zipf {N_c N_s C_f : ℕ} {α γ : ℝ}
    (hNs : 2 ≤ N_s) (hp : popularCount α C_f < C_f) (hCf : C_f < N_c) :
    uncodedSuccessProb (zipfPopularity N_c γ) C_f <
      codedSimpleSuccessProb (zipfPopularity N_c γ) N_s α C_f := by
  rw [uncodedSuccessProb_def, codedSimpleSuccessProb_eq_sum_Icc]
  have hlt := cacheSize_lt_popularCount_add_mediocreCount hNs hp
  exact Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc_right hlt.le)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by rw [Finset.mem_Icc]; omega)
    ((zipfPopularity_pos_iff N_c γ (C_f + 1)).mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    fun l _ _ ↦ zipfPopularity_nonneg N_c γ l

/-! ### Non-Backtracking Random-Walk Trajectory Ensemble and Contact Success Probabilities -/

/-- Predicate characterizing a non-backtracking trajectory $x : \mathrm{Fin}\,n_0 \to
\mathrm{Fin}\,N_s$ across an inter-cluster of $N_s$ femtocell access points, requiring consecutive
contacts to visit distinct cells ($x(k + 1) \ne x(k)$). -/
def IsNonBacktrackingWalk {N_s n₀ : ℕ} (x : Fin n₀ → Fin N_s) : Prop :=
  ∀ k : ℕ, (hk : k + 1 < n₀) → x ⟨k + 1, hk⟩ ≠ x ⟨k, Nat.lt_of_succ_lt hk⟩

/-- Definitional expansion of `IsNonBacktrackingWalk`. -/
theorem isNonBacktrackingWalk_def {N_s n₀ : ℕ} (x : Fin n₀ → Fin N_s) :
    IsNonBacktrackingWalk x ↔
      ∀ k : ℕ, (hk : k + 1 < n₀) → x ⟨k + 1, hk⟩ ≠ x ⟨k, Nat.lt_of_succ_lt hk⟩ := by rfl

/-- Stepwise characterization of `IsNonBacktrackingWalk`. -/
@[simp, grind =]
theorem isNonBacktrackingWalk_iff {N_s n₀ : ℕ} (x : Fin n₀ → Fin N_s) :
    IsNonBacktrackingWalk x ↔
      ∀ k : ℕ, (hk : k + 1 < n₀) → x ⟨k + 1, hk⟩ ≠ x ⟨k, Nat.lt_of_succ_lt hk⟩ := by rfl

/-- Finite ensemble of all non-backtracking length-$n_0$ femtocell contact trajectories in an
inter-cluster of size $N_s$. -/
def nonBacktrackingWalks (N_s n₀ : ℕ) : Finset (Fin n₀ → Fin N_s) :=
  let _ : DecidablePred (@IsNonBacktrackingWalk N_s n₀) := Classical.decPred _
  Finset.univ.filter IsNonBacktrackingWalk

/-- Membership characterization for `nonBacktrackingWalks`. -/
@[simp, grind =]
theorem mem_nonBacktrackingWalks_iff {N_s n₀ : ℕ} {x : Fin n₀ → Fin N_s} :
    x ∈ nonBacktrackingWalks N_s n₀ ↔ IsNonBacktrackingWalk x := by
  classical
  change x ∈ Finset.univ.filter IsNonBacktrackingWalk ↔ IsNonBacktrackingWalk x
  simp

/-- Definitional expansion of membership in `nonBacktrackingWalks`. -/
theorem mem_nonBacktrackingWalks_def {N_s n₀ : ℕ} (x : Fin n₀ → Fin N_s) :
    x ∈ nonBacktrackingWalks N_s n₀ ↔
      ∀ k : ℕ, (hk : k + 1 < n₀) → x ⟨k + 1, hk⟩ ≠ x ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  mem_nonBacktrackingWalks_iff

/-- Predicate stating that a trajectory $x : \mathrm{Fin}\,n_0 \to \mathrm{Fin}\,N_s$ visits a
femtocell access point at its final contact $n_0 - 1$ that was not visited during any earlier
contact $m < n_0 - 1$, thereby delivering a novel encoded segment. -/
def FindsNewSegmentAtLast {N_s n₀ : ℕ} (hn₀ : 0 < n₀) (x : Fin n₀ → Fin N_s) : Prop :=
  ∀ m : Fin n₀, m.1 < n₀ - 1 → x ⟨n₀ - 1, Nat.sub_lt hn₀ zero_lt_one⟩ ≠ x m

/-- Definitional expansion of `FindsNewSegmentAtLast`. -/
theorem findsNewSegmentAtLast_def {N_s n₀ : ℕ} (hn₀ : 0 < n₀) (x : Fin n₀ → Fin N_s) :
    FindsNewSegmentAtLast hn₀ x ↔
      ∀ m : Fin n₀, m.1 < n₀ - 1 → x ⟨n₀ - 1, Nat.sub_lt hn₀ zero_lt_one⟩ ≠ x m := by rfl

/-- Characterization of `FindsNewSegmentAtLast`. -/
@[simp, grind =]
theorem findsNewSegmentAtLast_iff {N_s n₀ : ℕ} (hn₀ : 0 < n₀) (x : Fin n₀ → Fin N_s) :
    FindsNewSegmentAtLast hn₀ x ↔
      ∀ m : Fin n₀, m.1 < n₀ - 1 → x ⟨n₀ - 1, Nat.sub_lt hn₀ zero_lt_one⟩ ≠ x m := by rfl

/-- Sub-ensemble of non-backtracking length-$n_0$ walks whose final contact $n_0 - 1$ visits a
femtocell access point distinct from all previous contacts. -/
def novelLastWalks (N_s n₀ : ℕ) (hn₀ : 0 < n₀) : Finset (Fin n₀ → Fin N_s) :=
  let _ : DecidablePred (FindsNewSegmentAtLast (N_s := N_s) hn₀) := Classical.decPred _
  (nonBacktrackingWalks N_s n₀).filter (FindsNewSegmentAtLast hn₀)

/-- Membership characterization for `novelLastWalks`. -/
@[simp, grind =]
theorem mem_novelLastWalks_iff {N_s n₀ : ℕ} {hn₀ : 0 < n₀} {x : Fin n₀ → Fin N_s} :
    x ∈ novelLastWalks N_s n₀ hn₀ ↔ IsNonBacktrackingWalk x ∧ FindsNewSegmentAtLast hn₀ x := by
  classical
  change x ∈ (nonBacktrackingWalks N_s n₀).filter (FindsNewSegmentAtLast hn₀) ↔ _
  rw [Finset.mem_filter, mem_nonBacktrackingWalks_iff]

/-- Probability $p_{ns}[n_0]$ of obtaining a novel encoded segment at the $n_0$-th femtocell
contact under uniform non-backtracking random-walk mobility across an inter-cluster of $N_s$
femtocell access points. -/
def randomWalkNewSegmentProb (N_s n₀ : ℕ) (hn₀ : 0 < n₀) : ℝ :=
  ((novelLastWalks N_s n₀ hn₀).card : ℝ) / ((nonBacktrackingWalks N_s n₀).card : ℝ)

/-- Definitional expansion of `randomWalkNewSegmentProb`. -/
theorem randomWalkNewSegmentProb_def (N_s n₀ : ℕ) (hn₀ : 0 < n₀) :
    randomWalkNewSegmentProb N_s n₀ hn₀ =
      ((novelLastWalks N_s n₀ hn₀).card : ℝ) / ((nonBacktrackingWalks N_s n₀).card : ℝ) := by rfl

/-- Evaluation of `randomWalkNewSegmentProb` as the ratio of `novelLastWalks` to
`nonBacktrackingWalks` cardinalities. -/
@[simp, grind =]
theorem randomWalkNewSegmentProb_apply (N_s n₀ : ℕ) (hn₀ : 0 < n₀) :
    randomWalkNewSegmentProb N_s n₀ hn₀ =
      ((novelLastWalks N_s n₀ hn₀).card : ℝ) / ((nonBacktrackingWalks N_s n₀).card : ℝ) := by rfl

private def walkInit {N_s m : ℕ} (x : Fin (m + 1) → Fin N_s) : Fin m → Fin N_s :=
  fun i ↦ x i.castSucc

private lemma walkInit_snoc {N_s m : ℕ} (y : Fin m → Fin N_s) (a : Fin N_s) :
    walkInit (Fin.snoc y a) = y := by ext i; simp [walkInit]

private lemma snoc_walkInit_last {N_s m : ℕ} (x : Fin (m + 1) → Fin N_s) :
    Fin.snoc (walkInit x) (x (Fin.last m)) = x := by
  ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [walkInit]) i

private lemma isNonBacktrackingWalk_succ_iff {N_s m : ℕ} (hm : 0 < m)
    (x : Fin (m + 1) → Fin N_s) :
    IsNonBacktrackingWalk x ↔
      IsNonBacktrackingWalk (walkInit x) ∧
        x (Fin.last m) ≠ walkInit x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
  constructor
  · intro hx
    refine ⟨fun k hk ↦ by simpa [walkInit, Fin.castSucc_mk] using hx k (Nat.lt_succ_of_lt hk), ?_⟩
    have hk' : (m - 1) + 1 < m + 1 := by omega
    have hstep := hx (m - 1) hk'
    have hlast : (⟨(m - 1) + 1, hk'⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (Nat.sub_add_cancel hm)
    have hprev : (⟨m - 1, Nat.lt_of_succ_lt hk'⟩ : Fin (m + 1)) =
        (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).castSucc := rfl
    rwa [hlast, hprev] at hstep
  · rintro ⟨hinit, hlast⟩ k hk
    by_cases hkm : k + 1 < m
    · simpa [walkInit, Fin.castSucc_mk] using hinit k hkm
    · obtain rfl : k = m - 1 := by omega
      have hl : (⟨(m - 1) + 1, hk⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (Nat.sub_add_cancel hm)
      have hp : (⟨m - 1, Nat.lt_of_succ_lt hk⟩ : Fin (m + 1)) =
          (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).castSucc := rfl
      rwa [hl, hp]

private lemma card_nonBacktrackingWalks_succ {N_s m : ℕ} (hm : 0 < m) :
    (nonBacktrackingWalks N_s (m + 1)).card =
      (nonBacktrackingWalks N_s m).card * (N_s - 1) := by
  classical
  let fiber : (Fin m → Fin N_s) → Finset (Fin (m + 1) → Fin N_s) := fun y ↦
    (Finset.univ.erase (y ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)).image (Fin.snoc y)
  have hbiUnion : nonBacktrackingWalks N_s (m + 1) =
      (nonBacktrackingWalks N_s m).biUnion fiber := by
    ext x
    simp only [mem_nonBacktrackingWalks_iff, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, fiber, isNonBacktrackingWalk_succ_iff hm]
    exact ⟨fun ⟨hi, hn⟩ ↦ ⟨walkInit x, hi, x (Fin.last m), hn, snoc_walkInit_last x⟩,
      fun ⟨y, hy, a, ha, h⟩ ↦ h ▸ by rw [walkInit_snoc, Fin.snoc_last]; exact ⟨hy, ha⟩⟩
  have hdisj : (nonBacktrackingWalks N_s m : Set (Fin m → Fin N_s)).PairwiseDisjoint fiber := by
    intro y₁ _ y₂ _ hne; change Disjoint (fiber y₁) (fiber y₂); rw [Finset.disjoint_left]
    intro x hx₁ hx₂; simp only [Finset.mem_image, fiber] at hx₁ hx₂
    obtain ⟨a₁, _, rfl⟩ := hx₁; obtain ⟨a₂, _, heq⟩ := hx₂
    exact hne (by simpa [walkInit_snoc] using (congrArg walkInit heq).symm)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  have hcard : ∀ y ∈ nonBacktrackingWalks N_s m, (fiber y).card = N_s - 1 := fun y _ ↦ by
    dsimp only [fiber]
    rw [Finset.card_image_of_injective _ fun a₁ a₂ h ↦ by
      simpa using congrArg (fun z ↦ z (Fin.last m)) h]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]

/-- Exact cardinality of `nonBacktrackingWalks N_s n₀` for $1 \le n_0$. -/
theorem card_nonBacktrackingWalks {N_s n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    (nonBacktrackingWalks N_s n₀).card = N_s * (N_s - 1) ^ (n₀ - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n₀ = k + 1 := ⟨n₀ - 1, by omega⟩
  induction k with
  | zero =>
    have huniv : nonBacktrackingWalks N_s 1 = Finset.univ := by
      ext x; rw [mem_nonBacktrackingWalks_iff, isNonBacktrackingWalk_iff]
      simp only [Finset.mem_univ, iff_true]; intro j hj; omega
    simp [huniv]
  | succ k ih =>
    rw [card_nonBacktrackingWalks_succ (Nat.succ_pos k), ih (Nat.succ_pos k)]
    simp [pow_succ, mul_assoc]

/-- Non-backtracking walks of length $n_0$ starting at a prescribed initial femtocell access point
$i_0 : \mathrm{Fin}\,N_s$ have cardinality $(N_s - 1)^{n_0 - 1}$. -/
theorem card_nonBacktrackingWalks_startingAt {N_s n₀ : ℕ} (hn₀ : 0 < n₀) (i₀ : Fin N_s) :
    ((nonBacktrackingWalks N_s n₀).filter (fun x ↦ x ⟨0, hn₀⟩ = i₀)).card =
      (N_s - 1) ^ (n₀ - 1) := by
  classical
  have hNs : 0 < N_s := Fin.pos i₀
  have hpart : (nonBacktrackingWalks N_s n₀).card =
      ∑ j : Fin N_s, ((nonBacktrackingWalks N_s n₀).filter (fun x ↦ x ⟨0, hn₀⟩ = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hx₁ hx₂; rw [Finset.mem_filter] at hx₁ hx₂; exact hne (hx₁.2.symm.trans hx₂.2)
  have heq : ∀ j : Fin N_s,
      ((nonBacktrackingWalks N_s n₀).filter (fun x ↦ x ⟨0, hn₀⟩ = j)).card =
        ((nonBacktrackingWalks N_s n₀).filter (fun x ↦ x ⟨0, hn₀⟩ = i₀)).card := fun j ↦ by
    let σ : Equiv.Perm (Fin N_s) := Equiv.swap i₀ j
    refine Finset.card_bij (fun x _ ↦ σ ∘ x)
      (fun x hx ↦ ?_) (fun _ _ _ _ hc ↦ funext fun t ↦ σ.injective (congrFun hc t))
      (fun y hy ↦ ⟨σ ∘ y, ?_, by ext t; simp [σ]⟩)
    · rw [Finset.mem_filter, mem_nonBacktrackingWalks_iff] at hx ⊢
      exact ⟨fun k hk ↦ σ.injective.ne (hx.1 k hk), by simp [hx.2, σ]⟩
    · rw [Finset.mem_filter, mem_nonBacktrackingWalks_iff] at hy ⊢
      exact ⟨fun k hk ↦ σ.injective.ne (hy.1 k hk), by simp [hy.2, σ]⟩
  rw [Finset.sum_congr rfl fun j _ ↦ heq j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, card_nonBacktrackingWalks hn₀] at hpart
  exact Nat.eq_of_mul_eq_mul_left hNs hpart.symm

/-- Starting-cell symmetry: for any initial femtocell access point $i_0 : \mathrm{Fin}\,N_s$ in an
inter-cluster with $2 \le N_s$, the conditional probability of obtaining a novel segment at contact
$n_0$ given $x(0) = i_0$ equals `randomWalkNewSegmentProb N_s n₀ hn₀`. -/
theorem randomWalkNewSegmentProb_cond_startingAt {N_s n₀ : ℕ} (hNs : 2 ≤ N_s) (hn₀ : 0 < n₀)
    (i₀ : Fin N_s) :
    (((novelLastWalks N_s n₀ hn₀).filter (fun x ↦ x ⟨0, hn₀⟩ = i₀)).card : ℝ) /
        (((nonBacktrackingWalks N_s n₀).filter (fun x ↦ x ⟨0, hn₀⟩ = i₀)).card : ℝ) =
      randomWalkNewSegmentProb N_s n₀ hn₀ := by
  classical
  have hNs_pos : 0 < N_s := by omega
  have hpart_nov : (novelLastWalks N_s n₀ hn₀).card =
      ∑ j : Fin N_s, ((novelLastWalks N_s n₀ hn₀).filter (fun x ↦ x ⟨0, hn₀⟩ = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hx₁ hx₂; rw [Finset.mem_filter] at hx₁ hx₂; exact hne (hx₁.2.symm.trans hx₂.2)
  have heq_nov : ∀ j : Fin N_s,
      ((novelLastWalks N_s n₀ hn₀).filter (fun x ↦ x ⟨0, hn₀⟩ = j)).card =
        ((novelLastWalks N_s n₀ hn₀).filter (fun x ↦ x ⟨0, hn₀⟩ = i₀)).card := fun j ↦ by
    let σ : Equiv.Perm (Fin N_s) := Equiv.swap i₀ j
    refine Finset.card_bij (fun x _ ↦ σ ∘ x)
      (fun x hx ↦ ?_) (fun _ _ _ _ hc ↦ funext fun t ↦ σ.injective (congrFun hc t))
      (fun y hy ↦ ⟨σ ∘ y, ?_, by ext t; simp [σ]⟩)
    · rw [Finset.mem_filter, mem_novelLastWalks_iff] at hx ⊢
      exact ⟨⟨fun k hk ↦ σ.injective.ne (hx.1.1 k hk),
        fun m hm ↦ σ.injective.ne (hx.1.2 m hm)⟩, by simp [hx.2, σ]⟩
    · rw [Finset.mem_filter, mem_novelLastWalks_iff] at hy ⊢
      exact ⟨⟨fun k hk ↦ σ.injective.ne (hy.1.1 k hk),
        fun m hm ↦ σ.injective.ne (hy.1.2 m hm)⟩, by simp [hy.2, σ]⟩
  rw [Finset.sum_congr rfl fun j _ ↦ heq_nov j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hpart_nov
  rw [randomWalkNewSegmentProb_def, hpart_nov, card_nonBacktrackingWalks hn₀,
    card_nonBacktrackingWalks_startingAt hn₀ i₀, Nat.cast_mul, Nat.cast_mul]
  exact (mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hNs_pos.ne')).symm

/-- Predicate stating that a trajectory $y : \mathrm{Fin}\,n_0 \to \mathrm{Fin}\,N_s$ never
revisits its initial femtocell access point $y(0)$ at any positive step $m > 0$. -/
def AvoidsInitialCell {N_s n₀ : ℕ} (hn₀ : 0 < n₀) (y : Fin n₀ → Fin N_s) : Prop :=
  ∀ m : Fin n₀, 0 < m.1 → y m ≠ y ⟨0, hn₀⟩

/-- Definitional expansion of `AvoidsInitialCell`. -/
theorem avoidsInitialCell_def {N_s n₀ : ℕ} (hn₀ : 0 < n₀) (y : Fin n₀ → Fin N_s) :
    AvoidsInitialCell hn₀ y ↔ ∀ m : Fin n₀, 0 < m.1 → y m ≠ y ⟨0, hn₀⟩ := by rfl

/-- Characterization of `AvoidsInitialCell`. -/
@[simp, grind =]
theorem avoidsInitialCell_iff {N_s n₀ : ℕ} (hn₀ : 0 < n₀) (y : Fin n₀ → Fin N_s) :
    AvoidsInitialCell hn₀ y ↔ ∀ m : Fin n₀, 0 < m.1 → y m ≠ y ⟨0, hn₀⟩ := by rfl

/-- Sub-ensemble of non-backtracking length-$n_0$ walks that never revisit their initial femtocell
access point $y(0)$ at any positive step $m > 0$. -/
def initialAvoidingWalks (N_s n₀ : ℕ) (hn₀ : 0 < n₀) : Finset (Fin n₀ → Fin N_s) :=
  let _ : DecidablePred (AvoidsInitialCell (N_s := N_s) hn₀) := Classical.decPred _
  (nonBacktrackingWalks N_s n₀).filter (AvoidsInitialCell hn₀)

/-- Membership characterization for `initialAvoidingWalks`. -/
@[simp, grind =]
theorem mem_initialAvoidingWalks_iff {N_s n₀ : ℕ} {hn₀ : 0 < n₀} {y : Fin n₀ → Fin N_s} :
    y ∈ initialAvoidingWalks N_s n₀ hn₀ ↔
      IsNonBacktrackingWalk y ∧ AvoidsInitialCell hn₀ y := by
  classical
  change y ∈ (nonBacktrackingWalks N_s n₀).filter (AvoidsInitialCell hn₀) ↔ _
  rw [Finset.mem_filter, mem_nonBacktrackingWalks_iff]

/-- Trajectory time-reversal operator sending $x : \mathrm{Fin}\,n_0 \to \mathrm{Fin}\,N_s$ to
$k \mapsto x(n_0 - 1 - k)$. -/
def reverseWalk {N_s n₀ : ℕ} (x : Fin n₀ → Fin N_s) : Fin n₀ → Fin N_s :=
  fun k ↦ x ⟨n₀ - 1 - k.1, by omega⟩

/-- Definitional expansion of `reverseWalk`. -/
theorem reverseWalk_def {N_s n₀ : ℕ} (x : Fin n₀ → Fin N_s) (k : Fin n₀) :
    reverseWalk x k = x ⟨n₀ - 1 - k.1, by omega⟩ := by rfl

/-- Coordinatewise evaluation of `reverseWalk`. -/
@[simp, grind =]
theorem reverseWalk_apply {N_s n₀ : ℕ} (x : Fin n₀ → Fin N_s) (k : Fin n₀) :
    reverseWalk x k = x ⟨n₀ - 1 - k.1, by omega⟩ := by rfl

/-- Time-reversing a trajectory twice returns the original trajectory. -/
@[simp]
theorem reverseWalk_reverseWalk {N_s n₀ : ℕ} (x : Fin n₀ → Fin N_s) :
    reverseWalk (reverseWalk x) = x := by
  ext k
  have hk : k.1 < n₀ := k.2
  have hidx : (⟨n₀ - 1 - (n₀ - 1 - k.1), by omega⟩ : Fin n₀) = k := Fin.ext (by dsimp; omega)
  simp only [reverseWalk_apply, hidx]

/-- Time-reversal preserves `IsNonBacktrackingWalk`. -/
theorem isNonBacktrackingWalk_reverseWalk_iff {N_s n₀ : ℕ} (x : Fin n₀ → Fin N_s) :
    IsNonBacktrackingWalk (reverseWalk x) ↔ IsNonBacktrackingWalk x := by
  have imp : ∀ z : Fin n₀ → Fin N_s,
      IsNonBacktrackingWalk z → IsNonBacktrackingWalk (reverseWalk z) := fun z hz k hk ↦ by
    simp only [reverseWalk_apply]
    have hj : (n₀ - 2 - k) + 1 < n₀ := by omega
    have hstep := hz (n₀ - 2 - k) hj
    have heq₁ : (⟨n₀ - 1 - (k + 1), by omega⟩ : Fin n₀) =
        ⟨n₀ - 2 - k, Nat.lt_of_succ_lt hj⟩ := Fin.ext (by dsimp; omega)
    have heq₂ : (⟨n₀ - 1 - k, by omega⟩ : Fin n₀) = ⟨(n₀ - 2 - k) + 1, hj⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq₁, heq₂]; exact hstep.symm
  exact ⟨fun h ↦ by simpa using imp (reverseWalk x) h, imp x⟩

/-- Path-reversal duality: `reverseWalk x` avoids its initial cell iff `x` finds a novel segment at
its final contact. -/
theorem avoidsInitialCell_reverseWalk_iff {N_s n₀ : ℕ} (hn₀ : 0 < n₀)
    (x : Fin n₀ → Fin N_s) :
    AvoidsInitialCell hn₀ (reverseWalk x) ↔ FindsNewSegmentAtLast hn₀ x := by
  simp only [avoidsInitialCell_iff, findsNewSegmentAtLast_iff, reverseWalk_apply]
  have hzero : (⟨n₀ - 1 - 0, by omega⟩ : Fin n₀) = ⟨n₀ - 1, Nat.sub_lt hn₀ zero_lt_one⟩ :=
    Fin.ext (by simp)
  rw [hzero]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · have hm_lt : m.1 < n₀ := m.2
    have hpos : 0 < n₀ - 1 - m.1 := by omega
    have hrev := h ⟨n₀ - 1 - m.1, by omega⟩ (by dsimp; exact hpos)
    have hm_eq : (⟨n₀ - 1 - (n₀ - 1 - m.1), by omega⟩ : Fin n₀) = m := Fin.ext (by dsimp; omega)
    rwa [hm_eq, ne_comm] at hrev
  · have hm_lt : m.1 < n₀ := m.2
    have hlt : n₀ - 1 - m.1 < n₀ - 1 := by omega
    exact (h ⟨n₀ - 1 - m.1, by omega⟩ (by dsimp; exact hlt)).symm

/-- Path-reversal bijection: `novelLastWalks N_s n₀ hn₀` has the exact same cardinality as
`initialAvoidingWalks N_s n₀ hn₀`. -/
theorem card_novelLastWalks_eq_card_initialAvoidingWalks (N_s n₀ : ℕ) (hn₀ : 0 < n₀) :
    (novelLastWalks N_s n₀ hn₀).card = (initialAvoidingWalks N_s n₀ hn₀).card := by
  refine Finset.card_bij (fun x _ ↦ reverseWalk x) (fun x hx ↦ ?_)
    (fun _ _ _ _ heq ↦ by simpa using congrArg reverseWalk heq)
    (fun y hy ↦ ⟨reverseWalk y, ?_, reverseWalk_reverseWalk y⟩)
  · rw [mem_novelLastWalks_iff] at hx
    rwa [mem_initialAvoidingWalks_iff, isNonBacktrackingWalk_reverseWalk_iff,
      avoidsInitialCell_reverseWalk_iff]
  · rw [mem_initialAvoidingWalks_iff] at hy
    rwa [mem_novelLastWalks_iff, isNonBacktrackingWalk_reverseWalk_iff,
      ← avoidsInitialCell_reverseWalk_iff hn₀ (reverseWalk y), reverseWalk_reverseWalk]

private lemma card_initialAvoidingWalks_succ {N_s m : ℕ} (hNs : 2 ≤ N_s) (hm : 2 ≤ m) :
    (initialAvoidingWalks N_s (m + 1) (Nat.succ_pos m)).card =
      (initialAvoidingWalks N_s m (by omega)).card * (N_s - 2) := by
  classical
  have hm_pos : 0 < m := by omega
  let allowed : (Fin m → Fin N_s) → Finset (Fin N_s) := fun y ↦
    (Finset.univ.erase (y ⟨0, hm_pos⟩)).erase (y ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩)
  let fiber : (Fin m → Fin N_s) → Finset (Fin (m + 1) → Fin N_s) := fun y ↦
    (allowed y).image (Fin.snoc y)
  have hbiUnion : initialAvoidingWalks N_s (m + 1) (Nat.succ_pos m) =
      (initialAvoidingWalks N_s m hm_pos).biUnion fiber := by
    ext x
    simp only [mem_initialAvoidingWalks_iff, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, fiber, allowed,
      isNonBacktrackingWalk_succ_iff hm_pos]
    constructor
    · rintro ⟨⟨hinit_nb, hlast_ne⟩, hav⟩
      refine ⟨walkInit x, ⟨hinit_nb, fun j hj ↦ ?_⟩, x (Fin.last m),
        ⟨hlast_ne, by simpa [walkInit] using hav (Fin.last m) hm_pos⟩, snoc_walkInit_last x⟩
      simpa [walkInit] using hav j.castSucc hj
    · rintro ⟨y, ⟨hy_nb, hy_av⟩, a, ⟨ha_prev, ha_zero⟩, rfl⟩
      rw [walkInit_snoc, Fin.snoc_last]
      refine ⟨⟨hy_nb, ha_prev⟩, fun j ↦ ?_⟩
      have hz : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = (⟨0, hm_pos⟩ : Fin m).castSucc := rfl
      refine Fin.lastCases ?_ ?_ j
      · intro _; rw [hz, Fin.snoc_last, Fin.snoc_castSucc]; exact ha_zero
      · intro i hi; rw [hz, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hy_av i hi
  have hdisj :
      (initialAvoidingWalks N_s m hm_pos : Set (Fin m → Fin N_s)).PairwiseDisjoint fiber := by
    intro y₁ _ y₂ _ hne; change Disjoint (fiber y₁) (fiber y₂); rw [Finset.disjoint_left]
    intro x hx₁ hx₂; simp only [Finset.mem_image, fiber] at hx₁ hx₂
    obtain ⟨a₁, _, rfl⟩ := hx₁; obtain ⟨a₂, _, heq⟩ := hx₂
    exact hne (by simpa [walkInit_snoc] using (congrArg walkInit heq).symm)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  have hcard : ∀ y ∈ initialAvoidingWalks N_s m hm_pos, (fiber y).card = N_s - 2 := fun y hy ↦ by
    rw [mem_initialAvoidingWalks_iff] at hy; dsimp only [fiber, allowed]
    rw [Finset.card_image_of_injective _ fun a₁ a₂ h ↦ by
      simpa using congrArg (fun z ↦ z (Fin.last m)) h]
    have hmem : y ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ ∈ Finset.univ.erase (y ⟨0, hm_pos⟩) :=
      Finset.mem_erase.mpr ⟨hy.2 _ (by dsimp; omega), Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]

private lemma card_initialAvoidingWalks_add_two {N_s : ℕ} (hNs : 2 ≤ N_s) (k : ℕ) :
    (initialAvoidingWalks N_s (k + 2) (by omega)).card =
      N_s * (N_s - 1) * (N_s - 2) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one]
    have hall : initialAvoidingWalks N_s 2 (by omega) = nonBacktrackingWalks N_s 2 := by
      ext y; rw [mem_initialAvoidingWalks_iff, mem_nonBacktrackingWalks_iff]
      refine ⟨And.left, fun hy ↦ ⟨hy, fun m hm ↦ ?_⟩⟩
      have hm_lt := m.2
      have hm1 : m = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hm1]; exact hy 0 (by omega)
    change (initialAvoidingWalks N_s 2 (by omega)).card = N_s * (N_s - 1)
    rw [hall, card_nonBacktrackingWalks (by omega : 1 ≤ 2)]; simp
  | succ k ih =>
    have hstep := card_initialAvoidingWalks_succ (m := k + 2) hNs (by omega)
    have heq : initialAvoidingWalks N_s (k + 1 + 2) (by omega) =
        initialAvoidingWalks N_s ((k + 2) + 1) (Nat.succ_pos (k + 2)) := rfl
    rw [heq, hstep, ih, pow_succ, mul_assoc]

/-- Exact trajectory count for `novelLastWalks` when $2 \le N_s$ and $2 \le n_0$. -/
theorem card_novelLastWalks {N_s n₀ : ℕ} (hNs : 2 ≤ N_s) (hn₀ : 2 ≤ n₀) :
    (novelLastWalks N_s n₀ (by omega)).card = N_s * (N_s - 1) * (N_s - 2) ^ (n₀ - 2) := by
  rw [card_novelLastWalks_eq_card_initialAvoidingWalks N_s n₀ (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, n₀ = k + 2 := ⟨n₀ - 2, by omega⟩
  simpa using card_initialAvoidingWalks_add_two hNs k

/-- At the initial contact $n_0 = 1$ with $1 \le N_s$, the ground user downloads a novel segment
with probability $1$. -/
theorem randomWalkNewSegmentProb_one {N_s : ℕ} (hNs : 1 ≤ N_s) :
    randomWalkNewSegmentProb N_s 1 zero_lt_one = 1 := by
  have hall : novelLastWalks N_s 1 zero_lt_one = nonBacktrackingWalks N_s 1 := by
    ext x; rw [mem_novelLastWalks_iff, mem_nonBacktrackingWalks_iff]
    exact ⟨And.left, fun hx ↦ ⟨hx, fun m hm ↦ by omega⟩⟩
  have hcard : (nonBacktrackingWalks N_s 1).card = N_s := by
    simpa using card_nonBacktrackingWalks (N_s := N_s) (n₀ := 1) le_rfl
  rw [randomWalkNewSegmentProb_def, hall, hcard]
  exact div_self (by positivity)

/-- Closed-form contact probability for $2 \le N_s$ and $2 \le n_0$:
$p_{ns}[n_0] = (N_s - 2)^{n_0 - 2} / (N_s - 1)^{n_0 - 2}$. -/
theorem randomWalkNewSegmentProb_eq_pow_div {N_s n₀ : ℕ} (hNs : 2 ≤ N_s) (hn₀ : 2 ≤ n₀) :
    randomWalkNewSegmentProb N_s n₀ (by omega) =
      ((N_s : ℝ) - 2) ^ (n₀ - 2) / ((N_s : ℝ) - 1) ^ (n₀ - 2) := by
  rw [randomWalkNewSegmentProb_def, card_novelLastWalks hNs hn₀,
    card_nonBacktrackingWalks (by omega : 1 ≤ n₀)]
  have hsub : n₀ - 1 = (n₀ - 2) + 1 := by omega
  rw [hsub, pow_succ']
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ N_s), Nat.cast_sub hNs]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  have hNs_ne : (N_s : ℝ) ≠ 0 := by positivity
  have hNs1_ne : (N_s : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N_s : ℝ) := Nat.ofNat_le_cast.mpr hNs; linarith
  have hfac : (N_s : ℝ) * ((N_s : ℝ) - 1) * ((N_s : ℝ) - 2) ^ (n₀ - 2) /
      ((N_s : ℝ) * (((N_s : ℝ) - 1) * ((N_s : ℝ) - 1) ^ (n₀ - 2))) =
      (((N_s : ℝ) * ((N_s : ℝ) - 1)) * ((N_s : ℝ) - 2) ^ (n₀ - 2)) /
        (((N_s : ℝ) * ((N_s : ℝ) - 1)) * ((N_s : ℝ) - 1) ^ (n₀ - 2)) := by ring_nf
  rw [hfac, mul_div_mul_left _ _ (mul_ne_zero hNs_ne hNs1_ne)]

/-- At the second contact $n_0 = 2$ with $2 \le N_s$, $p_{ns}[2] = 1$. -/
theorem randomWalkNewSegmentProb_two {N_s : ℕ} (hNs : 2 ≤ N_s) :
    randomWalkNewSegmentProb N_s 2 (by omega) = 1 := by
  simpa using randomWalkNewSegmentProb_eq_pow_div hNs (le_rfl : 2 ≤ 2)

/-- At the third contact $n_0 = 3$ with $2 \le N_s$, $p_{ns}[3] = (N_s - 2) / (N_s - 1)$. -/
theorem randomWalkNewSegmentProb_three {N_s : ℕ} (hNs : 2 ≤ N_s) :
    randomWalkNewSegmentProb N_s 3 (by omega) = ((N_s : ℝ) - 2) / ((N_s : ℝ) - 1) := by
  simpa using randomWalkNewSegmentProb_eq_pow_div hNs (by omega : 2 ≤ 3)

/-- Every contact probability `randomWalkNewSegmentProb N_s n₀ hn₀` lies in $[0, 1]$. -/
theorem randomWalkNewSegmentProb_bounds (N_s : ℕ) {n₀ : ℕ} (hn₀ : 0 < n₀) :
    0 ≤ randomWalkNewSegmentProb N_s n₀ hn₀ ∧ randomWalkNewSegmentProb N_s n₀ hn₀ ≤ 1 := by
  rw [randomWalkNewSegmentProb_def]
  refine ⟨by positivity, ?_⟩
  have hle : (novelLastWalks N_s n₀ hn₀).card ≤ (nonBacktrackingWalks N_s n₀).card := by
    classical
    change ((nonBacktrackingWalks N_s n₀).filter (FindsNewSegmentAtLast hn₀)).card ≤ _
    exact Finset.card_filter_le _ _
  rcases eq_or_lt_of_le (Nat.cast_nonneg (nonBacktrackingWalks N_s n₀).card : (0 : ℝ) ≤ _)
    with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (Nat.cast_le.mpr hle)

/-! ### Random-Walk Coded Success Probability, Discrepancy Witness, and Skewness Crossover -/

/-- Verbatim displayed random-walk coded expression
$\sum_{l=1}^{N_p} p_l + \big(\sum_{n=1}^{N_s} \frac{(N_s - 2)^{n - 2}}{(N_s - 1)^{n - 2}}\big)
\sum_{l=N_p+1}^{N_a} p_l$ evaluated over $\mathbb{R}$ with signed integer exponent $(n : \mathbb{Z})
- 2$. -/
def literalDisplayedRwCodedProb (p : ℕ → ℝ) (N_s : ℕ) (α : ℝ) (C_f : ℕ) : ℝ :=
  (∑ l ∈ Finset.Icc 1 (popularCount α C_f), p l) +
    (∑ n ∈ Finset.Icc 1 N_s,
      (((N_s : ℝ) - 2) ^ ((n : ℤ) - 2)) / (((N_s : ℝ) - 1) ^ ((n : ℤ) - 2))) *
      (∑ l ∈ Finset.Icc (popularCount α C_f + 1) (mediocreCount N_s α C_f), p l)

/-- Definitional expansion of `literalDisplayedRwCodedProb`. -/
theorem literalDisplayedRwCodedProb_def (p : ℕ → ℝ) (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    literalDisplayedRwCodedProb p N_s α C_f =
      (∑ l ∈ Finset.Icc 1 (popularCount α C_f), p l) +
        (∑ n ∈ Finset.Icc 1 N_s,
          (((N_s : ℝ) - 2) ^ ((n : ℤ) - 2)) / (((N_s : ℝ) - 1) ^ ((n : ℤ) - 2))) *
          (∑ l ∈ Finset.Icc (popularCount α C_f + 1) (mediocreCount N_s α C_f), p l) := by rfl

/-- Evaluation of `literalDisplayedRwCodedProb`. -/
@[simp, grind =]
theorem literalDisplayedRwCodedProb_apply (p : ℕ → ℝ) (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    literalDisplayedRwCodedProb p N_s α C_f =
      (∑ l ∈ Finset.Icc 1 ⌊α * (C_f : ℝ)⌋₊, p l) +
        (∑ n ∈ Finset.Icc 1 N_s,
          (((N_s : ℝ) - 2) ^ ((n : ℤ) - 2)) / (((N_s : ℝ) - 1) ^ ((n : ℤ) - 2))) *
          (∑ l ∈ Finset.Icc (⌊α * (C_f : ℝ)⌋₊ + 1) (N_s * (C_f - ⌊α * (C_f : ℝ)⌋₊)), p l) := by
  rw [literalDisplayedRwCodedProb_def, popularCount_apply, mediocreCount_apply]

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

private lemma inv_sqrt_le_two_mul_sub_sqrt {r : ℕ} (hr : 1 ≤ r) :
    ((r : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 2 * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
  rw [rpow_neg_half_eq_inv_sqrt (Nat.cast_nonneg r)]
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have hmono : Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ Real.sqrt (r : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le r 1))
  have hdiff :
      (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) *
        (Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ)) = 1 := by
    calc (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) *
          (Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ))
        = Real.sqrt (r : ℝ) ^ 2 - Real.sqrt ((r - 1 : ℕ) : ℝ) ^ 2 := by ring
      _ = (r : ℝ) - ((r - 1 : ℕ) : ℝ) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg r), Real.sq_sqrt (Nat.cast_nonneg _)]
      _ = 1 := by rw [Nat.cast_sub hr, Nat.cast_one]; ring
  rw [inv_eq_one_div, div_le_iff₀ hsqrt_pos]
  nlinarith

private lemma sum_rpow_neg_half_Icc_two_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ r ∈ Finset.Icc (2 : ℕ) N, (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (Real.sqrt (N : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 2 (k + 1 + 1) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 2 ∉ Finset.Icc 2 (k + 1) := by rw [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    have hterm := inv_sqrt_le_two_mul_sub_sqrt (r := k + 2) (by omega)
    have hsub_eq : k + 2 - 1 = k + 1 := by omega
    rw [hsub_eq] at hterm
    have hih := ih (Nat.succ_pos k)
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; linarith

/-- Concrete discrepancy witness on genuine finite-Zipf CCUF parameters ($N_s = 7$, $C_f = 10$,
$\alpha = 1 / 5 \in [0.2, 0.4]$, $\gamma = 1 / 2 \in [0.5, 0.6]$, $N_c = 100$, so $N_p = 2$,
$N_a = 56$, and $N_p + N_a = 58 \le 100$): `literalDisplayedRwCodedProb` strictly exceeds $1$ and
strictly exceeds the upper-envelope `codedSimpleSuccessProb`. -/
theorem one_lt_literalDisplayedRwCodedProb_example :
    popularCount (1 / 5 : ℝ) 10 = 2 ∧
      mediocreCount 7 (1 / 5 : ℝ) 10 = 56 ∧
      1 < literalDisplayedRwCodedProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 ∧
      codedSimpleSuccessProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 <
        literalDisplayedRwCodedProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 := by
  have hp : popularCount (1 / 5 : ℝ) 10 = 2 := by
    have hmul : (1 / 5 : ℝ) * ((10 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [popularCount_def, hmul, Nat.floor_natCast]
  have hm : mediocreCount 7 (1 / 5 : ℝ) 10 = 56 := by rw [mediocreCount_def, hp]
  have hweight : (91 / 30 : ℝ) ≤
      ∑ n ∈ Finset.Icc (1 : ℕ) 7,
        (((7 : ℝ) - 2) ^ ((n : ℤ) - 2)) / (((7 : ℝ) - 1) ^ ((n : ℤ) - 2)) := by
    have hsub : Finset.Icc (1 : ℕ) 3 ⊆ Finset.Icc (1 : ℕ) 7 :=
      Finset.Icc_subset_Icc_right (by omega)
    have hnn : ∀ n ∈ Finset.Icc (1 : ℕ) 7, n ∉ Finset.Icc (1 : ℕ) 3 →
        0 ≤ (((7 : ℝ) - 2) ^ ((n : ℤ) - 2)) / (((7 : ℝ) - 1) ^ ((n : ℤ) - 2)) :=
      fun _ _ _ ↦ div_nonneg (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _)
    have h3 : ∑ n ∈ Finset.Icc (1 : ℕ) 3,
        (((7 : ℝ) - 2) ^ ((n : ℤ) - 2)) / (((7 : ℝ) - 1) ^ ((n : ℤ) - 2)) = 91 / 30 := by
      have hset : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
      rw [hset]; norm_num
    exact h3 ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  let Z100 : ℝ := ∑ r ∈ Finset.Icc (1 : ℕ) 100, (r : ℝ) ^ (-(1 / 2 : ℝ))
  have hnorm_le : Z100 ≤ 19 := by
    dsimp [Z100]
    have hsplit : Finset.Icc (1 : ℕ) 100 = insert 1 (Finset.Icc (2 : ℕ) 100) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc (2 : ℕ) 100 := by rw [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    have h1 : ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
    have h100 : Real.sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have htail := sum_rpow_neg_half_Icc_two_le 100 (by omega)
    rw [Nat.cast_ofNat, h100] at htail
    linarith
  have hnorm_pos : 0 < Z100 := by
    refine Finset.sum_pos (fun r hr ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1) _
  have hmed_lb : (27 / 76 : ℝ) ≤
      ∑ l ∈ Finset.Icc (3 : ℕ) 56, zipfPopularity 100 (1 / 2) l := by
    have hterm_lb : ∀ l ∈ Finset.Icc (3 : ℕ) 56,
        (1 / 8 : ℝ) / Z100 ≤ zipfPopularity 100 (1 / 2) l := by
      intro l hl
      have hl_bounds := Finset.mem_Icc.mp hl
      have hl_mem : l ∈ Finset.Icc (1 : ℕ) 100 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [zipfPopularity_eq_div_sum (1 / 2) hl_mem]
      change (1 / 8 : ℝ) / Z100 ≤ (l : ℝ) ^ (-(1 / 2 : ℝ)) / Z100
      apply div_le_div_of_nonneg_right _ hnorm_pos.le
      rw [rpow_neg_half_eq_inv_sqrt (Nat.cast_nonneg l), one_div]
      have hsqrt_le : Real.sqrt (l : ℝ) ≤ 8 := by
        calc Real.sqrt (l : ℝ) ≤ Real.sqrt (64 : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast (by omega : l ≤ 64))
          _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt_pos : 0 < Real.sqrt (l : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      exact inv_anti₀ hsqrt_pos hsqrt_le
    have hsum_const : ∑ _l ∈ Finset.Icc (3 : ℕ) 56, (1 / 8 : ℝ) / Z100 = (27 / 4 : ℝ) / Z100 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      ring_nf
    have hdiv_lb : (27 / 76 : ℝ) ≤ (27 / 4 : ℝ) / Z100 := by
      rw [le_div_iff₀ hnorm_pos]; linarith
    exact hdiv_lb.trans (hsum_const ▸ Finset.sum_le_sum hterm_lb)
  have hgt_one : 1 < literalDisplayedRwCodedProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 := by
    rw [literalDisplayedRwCodedProb_def, hp, hm]
    have hpop_nn : 0 ≤ ∑ l ∈ Finset.Icc (1 : ℕ) 2, zipfPopularity 100 (1 / 2) l :=
      Finset.sum_nonneg fun l _ ↦ zipfPopularity_nonneg 100 (1 / 2) l
    have hweight' : (91 / 30 : ℝ) ≤
        ∑ n ∈ Finset.Icc (1 : ℕ) 7,
          (((7 : ℕ) : ℝ) - 2) ^ ((n : ℤ) - 2) / (((7 : ℕ) : ℝ) - 1) ^ ((n : ℤ) - 2) := by
      simpa using hweight
    have hprod := mul_le_mul hweight' hmed_lb (by norm_num) (by linarith)
    have hgt : (1 : ℝ) < (91 / 30 : ℝ) * (27 / 76 : ℝ) := by norm_num
    exact lt_of_lt_of_le hgt (by linarith)
  have hcoded_le_one :
      codedSimpleSuccessProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 ≤ 1 := by
    rw [codedSimpleSuccessProb_eq_sum_Icc]
    exact sum_zipfPopularity_le_one (by omega) (1 / 2) _
  exact ⟨hp, hm, hgt_one, hcoded_le_one.trans_lt hgt_one⟩

/-- Per-contact average probability $\bar{p}_{ns}(N_s) = \frac{1}{N_s} \sum_{n=1}^{N_s} p_{ns}[n]$
of obtaining a novel encoded segment across the $N_s$ contacts of a download window (defined to be
$0$ when $N_s = 0$). -/
def avgNewSegmentProb (N_s : ℕ) : ℝ :=
  if _ : 0 < N_s then
    (∑ n : Fin N_s, randomWalkNewSegmentProb N_s (n.1 + 1) (Nat.succ_pos n.1)) / (N_s : ℝ)
  else
    0

/-- Definitional expansion of `avgNewSegmentProb`. -/
theorem avgNewSegmentProb_def (N_s : ℕ) :
    avgNewSegmentProb N_s =
      if _ : 0 < N_s then
        (∑ n : Fin N_s, randomWalkNewSegmentProb N_s (n.1 + 1) (Nat.succ_pos n.1)) / (N_s : ℝ)
      else
        0 := by rfl

/-- Evaluation of `avgNewSegmentProb` for positive segment count $0 < N_s$. -/
@[simp, grind =]
theorem avgNewSegmentProb_apply_of_pos {N_s : ℕ} (hNs : 0 < N_s) :
    avgNewSegmentProb N_s =
      (∑ n : Fin N_s, randomWalkNewSegmentProb N_s (n.1 + 1) (Nat.succ_pos n.1)) / (N_s : ℝ) := by
  rw [avgNewSegmentProb_def, dite_eq_left_iff.mpr fun h ↦ absurd hNs h]

/-- At $N_s = 0$, `avgNewSegmentProb` evaluates to $0$. -/
theorem avgNewSegmentProb_zero : avgNewSegmentProb 0 = 0 := by rw [avgNewSegmentProb_def]; simp

/-- At $N_s = 1$, `avgNewSegmentProb` equals $1$. -/
theorem avgNewSegmentProb_one : avgNewSegmentProb 1 = 1 := by
  rw [avgNewSegmentProb_apply_of_pos zero_lt_one, Fin.sum_univ_one]
  simpa using randomWalkNewSegmentProb_one (le_rfl : 1 ≤ 1)

/-- Closed-form geometric sum for `avgNewSegmentProb` when $2 \le N_s$:
$N_s \bar{p}_{ns}(N_s) = 1 + (N_s - 1)\big(1 - ((N_s - 2) / (N_s - 1))^{N_s - 1}\big)$. -/
theorem mul_avgNewSegmentProb_eq_geom {N_s : ℕ} (hNs : 2 ≤ N_s) :
    (N_s : ℝ) * avgNewSegmentProb N_s =
      1 + ((N_s : ℝ) - 1) * (1 - (((N_s : ℝ) - 2) / ((N_s : ℝ) - 1)) ^ (N_s - 1)) := by
  have hNs_pos : 0 < N_s := by omega
  rw [avgNewSegmentProb_apply_of_pos hNs_pos,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNs_pos.ne')]
  obtain ⟨m, rfl⟩ : ∃ m, N_s = m + 1 := ⟨N_s - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  have h0 : randomWalkNewSegmentProb (m + 1) ((0 : Fin (m + 1)).1 + 1) (Nat.succ_pos _) = 1 :=
    randomWalkNewSegmentProb_one (by omega)
  let r : ℝ := (((m + 1 : ℕ) : ℝ) - 2) / (((m + 1 : ℕ) : ℝ) - 1)
  have htail : ∀ j : Fin m,
      randomWalkNewSegmentProb (m + 1) ((j.succ).1 + 1) (Nat.succ_pos _) = r ^ j.1 := fun j ↦ by
    have hj2 : 2 ≤ (j.succ).1 + 1 := by simp [Fin.val_succ]
    rw [randomWalkNewSegmentProb_eq_pow_div hNs hj2]
    have hexp : (j.succ).1 + 1 - 2 = j.1 := by simp [Fin.val_succ]
    rw [hexp, div_pow]
  rw [h0, Finset.sum_congr rfl fun j _ ↦ htail j, Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k) m]
  have hden : (((m + 1 : ℕ) : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr hNs; linarith
  have hr_ne : r ≠ 1 := by
    intro heq
    have h2 := (div_eq_one_iff_eq hden).mp heq
    linarith
  rw [geom_sum_eq hr_ne]
  have halg : 1 + (r ^ m - 1) / (r - 1) = 1 + (((m + 1 : ℕ) : ℝ) - 1) * (1 - r ^ m) := by
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
    have hrel : (r - 1) * (((m + 1 : ℕ) : ℝ) - 1) = -1 := by
      dsimp [r]; field_simp [hden]; ring
    field_simp [hr1]
    calc r - 1 + (r ^ m - 1)
        = r - 1 + (-1) * (1 - r ^ m) := by ring
      _ = r - 1 + ((r - 1) * (((m + 1 : ℕ) : ℝ) - 1)) * (1 - r ^ m) := by rw [hrel]
      _ = (r - 1) * (1 + (((m + 1 : ℕ) : ℝ) - 1) * (1 - r ^ m)) := by ring
  simpa [r] using halg

/-- For $2 \le N_s$, $2 \le N_s \bar{p}_{ns}(N_s)$ since the first two contacts succeed with
probability $1$. -/
theorem two_le_mul_avgNewSegmentProb {N_s : ℕ} (hNs : 2 ≤ N_s) :
    2 ≤ (N_s : ℝ) * avgNewSegmentProb N_s := by
  have hNs_pos : 0 < N_s := by omega
  rw [avgNewSegmentProb_apply_of_pos hNs_pos,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNs_pos.ne')]
  let i₀ : Fin N_s := ⟨0, by omega⟩
  let i₁ : Fin N_s := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have hnn : ∀ n ∈ (Finset.univ : Finset (Fin N_s)), n ∉ ({i₀, i₁} : Finset (Fin N_s)) →
      0 ≤ randomWalkNewSegmentProb N_s (n.1 + 1) (Nat.succ_pos n.1) :=
    fun n _ _ ↦ (randomWalkNewSegmentProb_bounds N_s (Nat.succ_pos n.1)).1
  have hpair : ∑ n ∈ ({i₀, i₁} : Finset (Fin N_s)),
      randomWalkNewSegmentProb N_s (n.1 + 1) (Nat.succ_pos n.1) = 2 := by
    rw [Finset.sum_pair hne]
    linarith [randomWalkNewSegmentProb_one (N_s := N_s) (by omega),
      randomWalkNewSegmentProb_two hNs]
  linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) hnn]

/-- `avgNewSegmentProb N_s` is strictly positive whenever $1 \le N_s$. -/
theorem avgNewSegmentProb_pos {N_s : ℕ} (hNs : 1 ≤ N_s) :
    0 < avgNewSegmentProb N_s := by
  rcases eq_or_lt_of_le hNs with rfl | hgt
  · rw [avgNewSegmentProb_one]; norm_num
  · have h2 := two_le_mul_avgNewSegmentProb (N_s := N_s) hgt
    have hNs_pos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith

/-- `avgNewSegmentProb N_s` is nonnegative for all $N_s$. -/
theorem avgNewSegmentProb_nonneg (N_s : ℕ) : 0 ≤ avgNewSegmentProb N_s := by
  rcases Nat.eq_zero_or_pos N_s with rfl | hNs
  · rw [avgNewSegmentProb_zero]
  · exact (avgNewSegmentProb_pos hNs).le

/-- `avgNewSegmentProb N_s` is at most $1$ for all $N_s$. -/
theorem avgNewSegmentProb_le_one (N_s : ℕ) : avgNewSegmentProb N_s ≤ 1 := by
  rcases Nat.eq_zero_or_pos N_s with rfl | hNs
  · rw [avgNewSegmentProb_zero]; exact zero_le_one
  · rw [avgNewSegmentProb_apply_of_pos hNs, div_le_one (Nat.cast_pos.mpr hNs)]
    calc ∑ n : Fin N_s, randomWalkNewSegmentProb N_s (n.1 + 1) (Nat.succ_pos n.1)
        ≤ ∑ _n : Fin N_s, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ (randomWalkNewSegmentProb_bounds N_s (Nat.succ_pos n.1)).2
      _ = (N_s : ℝ) := by simp

/-- Whenever $3 \le N_s$, `avgNewSegmentProb N_s` is strictly less than $1$. -/
theorem avgNewSegmentProb_lt_one {N_s : ℕ} (hNs : 3 ≤ N_s) :
    avgNewSegmentProb N_s < 1 := by
  have hNs_pos : 0 < N_s := by omega
  rw [avgNewSegmentProb_apply_of_pos hNs_pos, div_lt_one (Nat.cast_pos.mpr hNs_pos)]
  let i₂ : Fin N_s := ⟨2, by omega⟩
  have hlt₂ : randomWalkNewSegmentProb N_s (i₂.1 + 1) (Nat.succ_pos i₂.1) < 1 := by
    have h3 : randomWalkNewSegmentProb N_s (i₂.1 + 1) (Nat.succ_pos i₂.1) =
        ((N_s : ℝ) - 2) / ((N_s : ℝ) - 1) := randomWalkNewSegmentProb_three (by omega)
    have : (3 : ℝ) ≤ (N_s : ℝ) := by exact_mod_cast hNs
    rw [h3, div_lt_one (by linarith)]; linarith
  calc ∑ n : Fin N_s, randomWalkNewSegmentProb N_s (n.1 + 1) (Nat.succ_pos n.1)
      < ∑ _n : Fin N_s, (1 : ℝ) := Finset.sum_lt_sum
        (fun n _ ↦ (randomWalkNewSegmentProb_bounds N_s (Nat.succ_pos n.1)).2)
        ⟨i₂, Finset.mem_univ i₂, hlt₂⟩
    _ = (N_s : ℝ) := by simp

/-- Per-contact normalized random-walk coded success probability
$\sum_{l=1}^{N_p} p_l + \bar{p}_{ns}(N_s) \sum_{l=N_p+1}^{N_p+N_a} p_l$. -/
def repairedRwCodedSuccessProb (p : ℕ → ℝ) (N_s : ℕ) (α : ℝ) (C_f : ℕ) : ℝ :=
  (∑ l ∈ Finset.Icc 1 (popularCount α C_f), p l) +
    avgNewSegmentProb N_s *
      ∑ l ∈ Finset.Icc (popularCount α C_f + 1) (popularCount α C_f + mediocreCount N_s α C_f), p l

/-- Definitional expansion of `repairedRwCodedSuccessProb`. -/
theorem repairedRwCodedSuccessProb_def (p : ℕ → ℝ) (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    repairedRwCodedSuccessProb p N_s α C_f =
      (∑ l ∈ Finset.Icc 1 (popularCount α C_f), p l) +
        avgNewSegmentProb N_s *
          ∑ l ∈ Finset.Icc (popularCount α C_f + 1)
            (popularCount α C_f + mediocreCount N_s α C_f), p l := by rfl

/-- Evaluation of `repairedRwCodedSuccessProb`. -/
@[simp, grind =]
theorem repairedRwCodedSuccessProb_apply (p : ℕ → ℝ) (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    repairedRwCodedSuccessProb p N_s α C_f =
      (∑ l ∈ Finset.Icc 1 ⌊α * (C_f : ℝ)⌋₊, p l) +
        avgNewSegmentProb N_s *
          ∑ l ∈ Finset.Icc (⌊α * (C_f : ℝ)⌋₊ + 1)
            (⌊α * (C_f : ℝ)⌋₊ + N_s * (C_f - ⌊α * (C_f : ℝ)⌋₊)), p l := by
  rw [repairedRwCodedSuccessProb_def, popularCount_apply, mediocreCount_apply]

/-- Tier-wise representation of `repairedRwCodedSuccessProb` under `zipfPopularity N_c γ`. -/
theorem repairedRwCodedSuccessProb_zipfPopularity_eq_tiers (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ)
    (γ : ℝ) :
    repairedRwCodedSuccessProb (zipfPopularity N_c γ) N_s α C_f =
      (∑ l ∈ popularTier N_c α C_f, zipfPopularity N_c γ l) +
        avgNewSegmentProb N_s * ∑ l ∈ mediocreTier N_c N_s α C_f, zipfPopularity N_c γ l := by
  rw [repairedRwCodedSuccessProb_def, popularTier_def, mediocreTier_def,
    sum_zipfPopularity_Icc_eq_min N_c 1 (popularCount α C_f) γ,
    sum_zipfPopularity_Icc_eq_min N_c (popularCount α C_f + 1)
      (popularCount α C_f + mediocreCount N_s α C_f) γ]

/-- At $\alpha = 1$ (Uncoded UUF), `repairedRwCodedSuccessProb` coincides with
`uncodedSuccessProb`. -/
theorem repairedRwCodedSuccessProb_one (p : ℕ → ℝ) (N_s C_f : ℕ) :
    repairedRwCodedSuccessProb p N_s 1 C_f = uncodedSuccessProb p C_f := by
  rw [repairedRwCodedSuccessProb_def, popularCount_one, mediocreCount_one, add_zero]
  have hempty : Finset.Icc (C_f + 1) C_f = ∅ := by simp
  rw [hempty, Finset.sum_empty, mul_zero, add_zero, uncodedSuccessProb_def]

/-- Valid probability bounds on `repairedRwCodedSuccessProb` for any nonempty library $N_c > 0$. -/
theorem repairedRwCodedSuccessProb_bounds_zipf {N_c : ℕ} (hNc : 0 < N_c)
    (N_s : ℕ) (α : ℝ) (C_f : ℕ) (γ : ℝ) :
    0 ≤ repairedRwCodedSuccessProb (zipfPopularity N_c γ) N_s α C_f ∧
      repairedRwCodedSuccessProb (zipfPopularity N_c γ) N_s α C_f ≤
        codedSimpleSuccessProb (zipfPopularity N_c γ) N_s α C_f ∧
      codedSimpleSuccessProb (zipfPopularity N_c γ) N_s α C_f ≤ 1 := by
  have hpop_nn : 0 ≤ ∑ l ∈ Finset.Icc 1 (popularCount α C_f), zipfPopularity N_c γ l :=
    Finset.sum_nonneg fun l _ ↦ zipfPopularity_nonneg N_c γ l
  have hmed_nn :
      0 ≤ ∑ l ∈ Finset.Icc (popularCount α C_f + 1)
            (popularCount α C_f + mediocreCount N_s α C_f), zipfPopularity N_c γ l :=
    Finset.sum_nonneg fun l _ ↦ zipfPopularity_nonneg N_c γ l
  refine ⟨?_, ?_, ?_⟩
  · rw [repairedRwCodedSuccessProb_def]
    exact add_nonneg hpop_nn (mul_nonneg (avgNewSegmentProb_nonneg N_s) hmed_nn)
  · rw [repairedRwCodedSuccessProb_def, codedSimpleSuccessProb_def]
    linarith [mul_le_mul_of_nonneg_right (avgNewSegmentProb_le_one N_s) hmed_nn]
  · rw [codedSimpleSuccessProb_eq_sum_Icc]; exact sum_zipfPopularity_le_one hNc γ _

/-- Strict random-walk penalty relative to simple movement when $3 \le N_s$, $N_a > 0$, and
$N_p < N_c$. -/
theorem repairedRwCodedSuccessProb_lt_codedSimpleSuccessProb_zipf {N_c N_s C_f : ℕ} {α γ : ℝ}
    (hNs : 3 ≤ N_s) (hmed : 0 < mediocreCount N_s α C_f) (hp : popularCount α C_f < N_c) :
    repairedRwCodedSuccessProb (zipfPopularity N_c γ) N_s α C_f <
      codedSimpleSuccessProb (zipfPopularity N_c γ) N_s α C_f := by
  rw [repairedRwCodedSuccessProb_def, codedSimpleSuccessProb_def]
  have hmed_pos :
      0 < ∑ l ∈ Finset.Icc (popularCount α C_f + 1)
            (popularCount α C_f + mediocreCount N_s α C_f), zipfPopularity N_c γ l :=
    Finset.sum_pos' (fun l _ ↦ zipfPopularity_nonneg N_c γ l)
      ⟨popularCount α C_f + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        (zipfPopularity_pos_iff N_c γ _).mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  linarith [mul_lt_mul_of_pos_right (avgNewSegmentProb_lt_one hNs) hmed_pos]

private def IsWalkInjective {N_s : ℕ} (x : Fin N_s → Fin N_s) : Prop :=
  Function.Injective x

/-- Ensemble of collision-free (injective) non-backtracking walks of length $N_s$ on `Fin N_s`. -/
def collisionFreeWalks (N_s : ℕ) : Finset (Fin N_s → Fin N_s) :=
  let _ : DecidablePred (@IsWalkInjective N_s) := Classical.decPred _
  (nonBacktrackingWalks N_s N_s).filter IsWalkInjective

/-- Membership characterization for `collisionFreeWalks`. -/
@[simp, grind =]
theorem mem_collisionFreeWalks_iff {N_s : ℕ} {x : Fin N_s → Fin N_s} :
    x ∈ collisionFreeWalks N_s ↔ IsNonBacktrackingWalk x ∧ Function.Injective x := by
  classical
  change x ∈ (nonBacktrackingWalks N_s N_s).filter IsWalkInjective ↔ _
  rw [Finset.mem_filter, mem_nonBacktrackingWalks_iff]
  rfl

/-- Probability within `nonBacktrackingWalks N_s N_s` that a trajectory visits all $N_s$ distinct
femtocell access points without collision (`Function.Injective x`), defined to be $0$ when
$N_s = 0$. -/
def allDistinctWalkProb (N_s : ℕ) : ℝ :=
  if _ : 0 < N_s then
    ((collisionFreeWalks N_s).card : ℝ) / ((nonBacktrackingWalks N_s N_s).card : ℝ)
  else
    0

/-- Definitional expansion of `allDistinctWalkProb`. -/
theorem allDistinctWalkProb_def (N_s : ℕ) :
    allDistinctWalkProb N_s =
      if _ : 0 < N_s then
        ((collisionFreeWalks N_s).card : ℝ) / ((nonBacktrackingWalks N_s N_s).card : ℝ)
      else
        0 := by rfl

/-- Evaluation of `allDistinctWalkProb` for $0 < N_s$. -/
@[simp, grind =]
theorem allDistinctWalkProb_apply_of_pos {N_s : ℕ} (hNs : 0 < N_s) :
    allDistinctWalkProb N_s =
      ((collisionFreeWalks N_s).card : ℝ) / ((nonBacktrackingWalks N_s N_s).card : ℝ) := by
  rw [allDistinctWalkProb_def, dite_eq_left_iff.mpr fun h ↦ absurd hNs h]

/-- Closed-form factorial expression for `allDistinctWalkProb` when $2 \le N_s$:
`allDistinctWalkProb N_s = N_s! / (N_s (N_s - 1)^{N_s - 1})`. -/
theorem allDistinctWalkProb_eq_factorial_div {N_s : ℕ} (hNs : 2 ≤ N_s) :
    allDistinctWalkProb N_s =
      (Nat.factorial N_s : ℝ) / ((N_s : ℝ) * ((N_s : ℝ) - 1) ^ (N_s - 1)) := by
  classical
  have hNs_pos : 0 < N_s := by omega
  have hcard_inj : (collisionFreeWalks N_s).card = Nat.factorial N_s := by
    have heq : collisionFreeWalks N_s =
        Finset.univ.map ⟨fun σ : Equiv.Perm (Fin N_s) ↦ (σ : Fin N_s → Fin N_s),
          DFunLike.coe_injective⟩ := by
      ext x
      simp only [mem_collisionFreeWalks_iff, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨_, hinj⟩ ↦ ⟨Equiv.ofBijective x (Finite.injective_iff_bijective.mp hinj), rfl⟩,
        ?_⟩
      rintro ⟨σ, rfl⟩
      exact ⟨fun k hk ↦ σ.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)), σ.injective⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [allDistinctWalkProb_apply_of_pos hNs_pos, hcard_inj,
    card_nonBacktrackingWalks (by omega : 1 ≤ N_s)]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ N_s), Nat.cast_one]

/-- Every collision-free trajectory of length $N_s$ finds a novel segment at the final contact, so
`allDistinctWalkProb N_s ≤ avgNewSegmentProb N_s` for all $1 \le N_s$. -/
theorem allDistinctWalkProb_le_avgNewSegmentProb {N_s : ℕ} (hNs : 1 ≤ N_s) :
    allDistinctWalkProb N_s ≤ avgNewSegmentProb N_s := by
  have hNs_pos : 0 < N_s := hNs
  have hlast_le : allDistinctWalkProb N_s ≤ randomWalkNewSegmentProb N_s N_s hNs_pos := by
    rw [allDistinctWalkProb_apply_of_pos hNs_pos, randomWalkNewSegmentProb_def]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun x hx ↦ by
      rw [mem_collisionFreeWalks_iff] at hx
      rw [mem_novelLastWalks_iff]
      exact ⟨hx.1, fun m hm ↦ hx.2.ne (Fin.ne_of_val_ne (by dsimp; omega))⟩
  have hlast_le_avg : ∀ n : Fin N_s,
      randomWalkNewSegmentProb N_s N_s hNs_pos ≤
        randomWalkNewSegmentProb N_s (n.1 + 1) (Nat.succ_pos n.1) := fun n ↦ by
    rcases eq_or_lt_of_le hNs with rfl | hNs2
    · have hn0 : n.1 + 1 = 1 := by omega
      simp only [hn0]
      exact le_rfl
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.succ_pos n.1) : 1 ≤ n.1 + 1) with hn1 | hn2
      · have hn0 : n.1 = 0 := by omega
        have h1 : randomWalkNewSegmentProb N_s (n.1 + 1) (Nat.succ_pos n.1) = 1 := by
          simpa [hn0] using randomWalkNewSegmentProb_one (N_s := N_s) (by omega)
        rw [h1]; exact (randomWalkNewSegmentProb_bounds N_s hNs_pos).2
      · rw [randomWalkNewSegmentProb_eq_pow_div hNs2 hNs2,
          randomWalkNewSegmentProb_eq_pow_div hNs2 hn2, ← div_pow, ← div_pow]
        have : (2 : ℝ) ≤ (N_s : ℝ) := Nat.ofNat_le_cast.mpr hNs2
        exact pow_le_pow_of_le_one (div_nonneg (by linarith) (by linarith))
          ((div_le_one (by linarith)).mpr (by linarith)) (by omega)
  have havg : randomWalkNewSegmentProb N_s N_s hNs_pos ≤ avgNewSegmentProb N_s := by
    rw [avgNewSegmentProb_apply_of_pos hNs_pos, le_div_iff₀ (Nat.cast_pos.mpr hNs_pos)]
    calc randomWalkNewSegmentProb N_s N_s hNs_pos * (N_s : ℝ)
        = ∑ _n : Fin N_s, randomWalkNewSegmentProb N_s N_s hNs_pos := by simp [mul_comm]
      _ ≤ ∑ n : Fin N_s, randomWalkNewSegmentProb N_s (n.1 + 1) (Nat.succ_pos n.1) :=
          Finset.sum_le_sum fun n _ ↦ hlast_le_avg n
  exact hlast_le.trans havg

/-- Low-skewness / uniform popularity crossover ($\gamma = 0$): whenever $2 \le N_s$,
$\lfloor \alpha C_f \rfloor < C_f$, and $N_p + N_a \le N_c$, coded random-walk placement strictly
outperforms uncoded placement (`uncodedSuccessProb < repairedRwCodedSuccessProb`). -/
theorem uncodedSuccessProb_lt_repairedRwCodedSuccessProb_zero_skewness {N_c N_s C_f : ℕ} {α : ℝ}
    (hNs : 2 ≤ N_s) (hp : popularCount α C_f < C_f)
    (hcap : popularCount α C_f + mediocreCount N_s α C_f ≤ N_c) :
    uncodedSuccessProb (zipfPopularity N_c 0) C_f <
      repairedRwCodedSuccessProb (zipfPopularity N_c 0) N_s α C_f := by
  have hα : α ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hCf_pos : 0 < C_f := Nat.zero_lt_of_lt hp
    have hge : C_f ≤ popularCount α C_f := by
      rw [popularCount_apply]
      exact Nat.le_floor (by nlinarith [(Nat.cast_pos.mpr hCf_pos : (0 : ℝ) < C_f)])
    omega
  have hCf_lt : C_f < popularCount α C_f + mediocreCount N_s α C_f :=
    cacheSize_lt_popularCount_add_mediocreCount hNs hp
  have hNc_pos : 0 < N_c := by omega
  have hunif_tail :
      ∑ l ∈ Finset.Icc (popularCount α C_f + 1) C_f, zipfPopularity N_c 0 l =
        ((C_f - popularCount α C_f : ℕ) : ℝ) / (N_c : ℝ) := by
    have hcongr : ∀ l ∈ Finset.Icc (popularCount α C_f + 1) C_f,
        zipfPopularity N_c 0 l = 1 / (N_c : ℝ) := fun l hl ↦ by
      have hlb := Finset.mem_Icc.mp hl
      exact zipfPopularity_zero_skewness (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : C_f + 1 - (popularCount α C_f + 1) = C_f - popularCount α C_f := by omega
    rw [hcard, mul_one_div]
  have hunif_med :
      ∑ l ∈ Finset.Icc (popularCount α C_f + 1)
          (popularCount α C_f + mediocreCount N_s α C_f), zipfPopularity N_c 0 l =
        (mediocreCount N_s α C_f : ℝ) / (N_c : ℝ) := by
    have hcongr : ∀ l ∈ Finset.Icc (popularCount α C_f + 1)
        (popularCount α C_f + mediocreCount N_s α C_f),
        zipfPopularity N_c 0 l = 1 / (N_c : ℝ) := fun l hl ↦ by
      have hlb := Finset.mem_Icc.mp hl
      exact zipfPopularity_zero_skewness (Finset.mem_Icc.mpr ⟨by omega, hlb.2.trans hcap⟩)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : popularCount α C_f + mediocreCount N_s α C_f + 1 - (popularCount α C_f + 1) =
        mediocreCount N_s α C_f := by omega
    rw [hcard, mul_one_div]
  rw [uncodedSuccessProb_eq_popular_add_tail _ hα C_f, repairedRwCodedSuccessProb_def,
    hunif_tail, hunif_med]
  have hmed_cast : (mediocreCount N_s α C_f : ℝ) =
      (N_s : ℝ) * ((C_f - popularCount α C_f : ℕ) : ℝ) := by
    rw [mediocreCount_apply, popularCount_apply, Nat.cast_mul]
  rw [hmed_cast]
  have hdiv_pos : 0 < ((C_f - popularCount α C_f : ℕ) : ℝ) / (N_c : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp)) (Nat.cast_pos.mpr hNc_pos)
  have hprod_ge := mul_le_mul_of_nonneg_right (two_le_mul_avgNewSegmentProb hNs) hdiv_pos.le
  have hrew : ((N_s : ℝ) * avgNewSegmentProb N_s) *
      (((C_f - popularCount α C_f : ℕ) : ℝ) / (N_c : ℝ)) =
      avgNewSegmentProb N_s * ((N_s : ℝ) * ((C_f - popularCount α C_f : ℕ) : ℝ) / (N_c : ℝ)) := by
    ring
  linarith

/-- Specialization of `uncodedSuccessProb_lt_repairedRwCodedSuccessProb_zero_skewness` to
Conventional CCUF ($\alpha = 0$): for $\gamma = 0$, $2 \le N_s$, $1 \le C_f$, and
$N_s C_f \le N_c$, Conventional CCUF ($\alpha = 0$) strictly outperforms Uncoded UUF ($\alpha = 1$).
-/
theorem uncodedSuccessProb_lt_conventionalCcuf_zero_skewness {N_c N_s C_f : ℕ}
    (hNs : 2 ≤ N_s) (hCf : 1 ≤ C_f) (hcap : N_s * C_f ≤ N_c) :
    uncodedSuccessProb (zipfPopularity N_c 0) C_f <
      repairedRwCodedSuccessProb (zipfPopularity N_c 0) N_s 0 C_f := by
  apply uncodedSuccessProb_lt_repairedRwCodedSuccessProb_zero_skewness hNs
  · rw [popularCount_zero]; omega
  · rw [popularCount_zero, mediocreCount_zero, zero_add]; exact hcap

/-- High-skewness popularity crossover: whenever $3 \le N_s$, $1 \le N_p$, $\alpha \le 1$, and the
top-ranked file probability $p_1$ strictly exceeds `avgNewSegmentProb N_s`, Conventional CCUF
($\alpha = 0$) is strictly bounded below $1$ and strictly outperformed by both Uncoded UUF and
hybrid CCUF under random-walk mobility. -/
theorem repairedRwCodedSuccessProb_zero_lt_uncoded_of_high_skewness {N_c N_s C_f : ℕ} {α γ : ℝ}
    (hNs : 3 ≤ N_s) (hp : 1 ≤ popularCount α C_f) (hα : α ≤ 1)
    (hskew : avgNewSegmentProb N_s < zipfPopularity N_c γ 1) :
    avgNewSegmentProb N_s < 1 ∧
      repairedRwCodedSuccessProb (zipfPopularity N_c γ) N_s 0 C_f <
        uncodedSuccessProb (zipfPopularity N_c γ) C_f ∧
      repairedRwCodedSuccessProb (zipfPopularity N_c γ) N_s 0 C_f <
        repairedRwCodedSuccessProb (zipfPopularity N_c γ) N_s α C_f := by
  have hp1_pos : 0 < zipfPopularity N_c γ 1 :=
    (avgNewSegmentProb_pos (by omega : 1 ≤ N_s)).trans hskew
  have hNc_pos : 0 < N_c := (Finset.mem_Icc.mp ((zipfPopularity_pos_iff N_c γ 1).mp hp1_pos)).2
  have hconv_le : repairedRwCodedSuccessProb (zipfPopularity N_c γ) N_s 0 C_f ≤
      avgNewSegmentProb N_s := by
    rw [repairedRwCodedSuccessProb_def, popularCount_zero, mediocreCount_zero]
    simp only [Nat.zero_add]
    have hempty : Finset.Icc (1 : ℕ) 0 = ∅ := by simp
    rw [hempty, Finset.sum_empty, zero_add]
    calc avgNewSegmentProb N_s * ∑ l ∈ Finset.Icc 1 (N_s * C_f), zipfPopularity N_c γ l
        ≤ avgNewSegmentProb N_s * 1 :=
          mul_le_mul_of_nonneg_left (sum_zipfPopularity_le_one hNc_pos γ _)
            (avgNewSegmentProb_nonneg N_s)
      _ = avgNewSegmentProb N_s := mul_one _
  have hp1_le_pop : zipfPopularity N_c γ 1 ≤
      ∑ l ∈ Finset.Icc 1 (popularCount α C_f), zipfPopularity N_c γ l := by
    have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 (popularCount α C_f) := fun l hl ↦ by
      rw [Finset.mem_singleton.mp hl]; exact Finset.mem_Icc.mpr ⟨le_rfl, hp⟩
    simpa using Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun l _ _ ↦ zipfPopularity_nonneg N_c γ l
  have hpop_le_ccuf : ∑ l ∈ Finset.Icc 1 (popularCount α C_f), zipfPopularity N_c γ l ≤
      repairedRwCodedSuccessProb (zipfPopularity N_c γ) N_s α C_f := by
    rw [repairedRwCodedSuccessProb_def]
    have hmed_nn :
        0 ≤ ∑ l ∈ Finset.Icc (popularCount α C_f + 1)
              (popularCount α C_f + mediocreCount N_s α C_f), zipfPopularity N_c γ l :=
      Finset.sum_nonneg fun l _ ↦ zipfPopularity_nonneg N_c γ l
    linarith [mul_nonneg (avgNewSegmentProb_nonneg N_s) hmed_nn]
  have hpop_le_uc : ∑ l ∈ Finset.Icc 1 (popularCount α C_f), zipfPopularity N_c γ l ≤
      uncodedSuccessProb (zipfPopularity N_c γ) C_f := by
    rw [uncodedSuccessProb_eq_popular_add_tail _ hα C_f]
    linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.Icc (popularCount α C_f + 1) C_f) ↦
      zipfPopularity_nonneg N_c γ l]
  exact ⟨avgNewSegmentProb_lt_one hNs,
    lt_of_le_of_lt hconv_le (lt_of_lt_of_le hskew (hp1_le_pop.trans hpop_le_uc)),
    lt_of_le_of_lt hconv_le (lt_of_lt_of_le hskew (hp1_le_pop.trans hpop_le_ccuf))⟩

/-- Stationary Parallel Transmission bridge: for a stationary user (`isStationary = true`)
requesting any mediocre-tier file $l_0 \in T_{\mathrm{med}}$, `indoorTransmissionMode` selects
`.parallelTransmission`, and under any orthogonal inter-cluster placement `Z`, every segment
$s : \mathrm{Fin}\,N_s$ of every mediocre file $l : \mathrm{Fin}\,N_a$ is delivered by a unique
femtocell access point with total indicator sum $1$. -/
theorem stationary_parallelTransmission_segment_coverage {N_c N_a N_s C_f : ℕ} {α : ℝ}
    (sinrAvg sinrTh : ℝ) {l₀ : ℕ} (hl₀ : l₀ ∈ mediocreTier N_c N_s α C_f)
    {Z : Fin N_s → Matrix (Fin N_a) (Fin N_s) ℝ} (hZ : IsOrthogonalSegmentPlacement Z)
    (l : Fin N_a) (s : Fin N_s) :
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh true l₀ = .parallelTransmission ∧
      (∃! i : Fin N_s, Z i l s = 1) ∧
      ∑ i : Fin N_s, Z i l s = 1 :=
  ⟨indoorTransmissionMode_mediocre_stationary sinrAvg sinrTh hl₀,
    existsUnique_fap_storing_segment hZ l s,
    sum_orthogonalSegmentPlacement_eq_one hZ l s⟩

end Papers.arxiv_2101_11787
