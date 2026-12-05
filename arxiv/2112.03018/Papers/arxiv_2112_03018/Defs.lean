module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Mohar, "Min-max theorem for the game
   of Cops and Robber on geodesic spaces", arXiv:2112.03018, https://arxiv.org/abs/2112.03018.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Cops and Robber on Geodesic Spaces

Foundational structures, cop-to-robber distance, agility predicates, and player strategy types for
the formalization of Bojan Mohar, *Min-max theorem for the game of Cops and Robber on geodesic
spaces* (`arXiv:2112.03018`,
`CR_geodesic_spaces_minmaxthm.tex`).

## Main declarations

- **Cop-to-Robber minimum distance (`copDist`)**:
  - `Papers.arxiv_2112_03018.copDist`, `Papers.arxiv_2112_03018.copDist_def`,
    `Papers.arxiv_2112_03018.copDist_nonneg`, `Papers.arxiv_2112_03018.copDist_le`,
    `Papers.arxiv_2112_03018.le_copDist_iff`, `Papers.arxiv_2112_03018.exists_copDist_eq`,
    `Papers.arxiv_2112_03018.copDist_eq_zero_iff`, `Papers.arxiv_2112_03018.copDist_le_diam`,
    `Papers.arxiv_2112_03018.abs_copDist_sub_le`,
    `Papers.arxiv_2112_03018.abs_copDist_sub_le_two_mul`,
    `Papers.arxiv_2112_03018.continuous_copDist`.
- **Agility functions, shifts, and partial sums**:
  - `Papers.arxiv_2112_03018.shift`, `Papers.arxiv_2112_03018.partialSum`,
    `Papers.arxiv_2112_03018.IsNonnegAgility`, `Papers.arxiv_2112_03018.IsPosAgility`,
    `Papers.arxiv_2112_03018.IsAgility`, `Papers.arxiv_2112_03018.IsDecreasingAgility`,
    `Papers.arxiv_2112_03018.constAgility`, `Papers.arxiv_2112_03018.harmonicAgility`.
- **Player strategies**:
  - `Papers.arxiv_2112_03018.RobberMoveStrategy`, `Papers.arxiv_2112_03018.RobberStrategy`,
    `Papers.arxiv_2112_03018.CopStrategy`.

## Source correspondence

- `CR_geodesic_spaces_minmaxthm.tex`:
  - Section 3 (Rules of the game, Strategies and value of the game): `IsAgility`, `constAgility`,
    `harmonicAgility`, `RobberMoveStrategy`, `RobberStrategy`, `CopStrategy`.
  - Section 4 (`d(r, c) = \min_{i \in [k]} d(r, c_i)`, shift `\delta\tau`, duration `T_N(\tau)`):
    `copDist`, `shift`, `partialSum`.
  - Section 5 (decreasing agility functions): `IsDecreasingAgility`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_03018

section CopDist

/-! ### 1. Cop-to-Robber Minimum Distance -/

/-- Minimum distance from the robber position `r : X` to a tuple of `k` cops `c : Fin k → X`,
matching `d(r, c) = \min_{i \in [k]} d(r, c_i)`. -/
def copDist {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] (r : X)
    (c : Fin k → X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ dist r (c i)

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]

/-- Unfolding lemma for `copDist`. -/
theorem copDist_def (r : X) (c : Fin k → X) :
    copDist r c = Finset.univ.inf' Finset.univ_nonempty fun i ↦ dist r (c i) := rfl

/-- `copDist` is always nonnegative. -/
theorem copDist_nonneg (r : X) (c : Fin k → X) : 0 ≤ copDist r c :=
  Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ dist_nonneg

/-- `copDist r c` is at most the distance from `r` to any individual cop `c i`. -/
theorem copDist_le (r : X) (c : Fin k → X) (i : Fin k) : copDist r c ≤ dist r (c i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Lower bound characterization for `copDist`: `a ≤ copDist r c` iff `a ≤ dist r (c i)` for all
`i`. -/
@[simp, grind =]
theorem le_copDist_iff {r : X} {c : Fin k → X} {a : ℝ} :
    a ≤ copDist r c ↔ ∀ i, a ≤ dist r (c i) := by
  simp [copDist_def]

/-- `copDist r c` is attained at some cop index `i : Fin k`. -/
theorem exists_copDist_eq (r : X) (c : Fin k → X) : ∃ i : Fin k, copDist r c = dist r (c i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ dist r (c i))
  exact ⟨i, hi⟩

/-- Lipschitz estimate for `copDist` in separate arguments:
`|copDist r c - copDist r' c'| ≤ dist r r' + dist c c'`. -/
theorem abs_copDist_sub_le (r r' : X) (c c' : Fin k → X) :
    |copDist r c - copDist r' c'| ≤ dist r r' + dist c c' := by
  have hle (u u' : X) (v v' : Fin k → X) : copDist u v - copDist u' v' ≤ dist u u' + dist v v' := by
    obtain ⟨i, hi⟩ := exists_copDist_eq u' v'
    have h1 : copDist u v ≤ dist u (v i) := copDist_le u v i
    have h2 : dist u (v i) ≤ dist u u' + dist u' (v' i) + dist (v' i) (v i) :=
      dist_triangle4 u u' (v' i) (v i)
    have h3 : dist (v' i) (v i) ≤ dist v v' := by
      rw [dist_comm]
      exact dist_le_pi_dist v v' i
    linarith
  exact abs_sub_le_iff.2 ⟨hle r r' c c', by
    simpa only [dist_comm r' r, dist_comm c' c] using hle r' r c' c⟩

/-- Lipschitz bound `2` on the product space:
`|copDist r c - copDist r' c'| ≤ 2 * dist (r, c) (r', c')`. -/
theorem abs_copDist_sub_le_two_mul (r r' : X) (c c' : Fin k → X) :
    |copDist r c - copDist r' c'| ≤ 2 * dist (r, c) (r', c') := by
  have h1 : dist r r' ≤ dist (r, c) (r', c') := le_max_left _ _
  have h2 : dist c c' ≤ dist (r, c) (r', c') := le_max_right _ _
  linarith [abs_copDist_sub_le r r' c c']

/-- `copDist` is jointly continuous on `X × (Fin k → X)`. -/
@[continuity, fun_prop]
theorem continuous_copDist : Continuous (fun p : X × (Fin k → X) ↦ copDist p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_copDist_sub_le_two_mul q.1 p.1 q.2 p.2).trans_lt (by linarith)

end PseudoMetric

/-- In a metric space, `copDist r c = 0` iff some cop coincides with the robber. -/
@[simp, grind =]
theorem copDist_eq_zero_iff {X : Type*} [MetricSpace X] {k : ℕ} [NeZero k] (r : X)
    (c : Fin k → X) : copDist r c = 0 ↔ ∃ i : Fin k, c i = r := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_copDist_eq r c
    rw [h, eq_comm, dist_eq_zero] at hi
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, hi⟩
    refine le_antisymm ?_ (copDist_nonneg r c)
    calc
      copDist r c ≤ dist r (c i) := copDist_le r c i
      _ = 0 := by rw [hi, dist_self]

/-- In a compact pseudometric space, `copDist r c` is bounded by `Metric.diam univ`. -/
theorem copDist_le_diam {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {k : ℕ} [NeZero k]
    (r : X) (c : Fin k → X) : copDist r c ≤ Metric.diam (Set.univ : Set X) := by
  obtain ⟨i, hi⟩ := exists_copDist_eq r c
  rw [hi]
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)

end CopDist

section AgilityCore

/-! ### 2. Agility Functions, Shifts, and Partial Sums -/

/-- The shifted agility function `δτ`, defined by `shift τ n = τ (n + 1)`. -/
def shift (τ : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ τ (n + 1)

lemma shift_def (τ : ℕ → ℝ) : shift τ = fun n ↦ τ (n + 1) :=
  rfl

@[simp]
lemma shift_apply (τ : ℕ → ℝ) (n : ℕ) : shift τ n = τ (n + 1) :=
  rfl

@[simp]
lemma shift_iterate (τ : ℕ → ℝ) (m n : ℕ) : (shift^[m] τ) n = τ (n + m) := by
  induction m generalizing τ with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, shift_apply, Nat.add_assoc]

/-- The total duration `T_N(τ) = ∑ i ∈ Finset.range N, τ i` of the first `N` steps of `τ`. -/
def partialSum (τ : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, τ i

lemma partialSum_def (τ : ℕ → ℝ) (N : ℕ) : partialSum τ N = ∑ i ∈ Finset.range N, τ i :=
  rfl

@[simp]
lemma partialSum_zero (τ : ℕ → ℝ) : partialSum τ 0 = 0 := by
  simp [partialSum_def]

lemma partialSum_succ (τ : ℕ → ℝ) (N : ℕ) :
    partialSum τ (N + 1) = partialSum τ N + τ N := by
  simp [partialSum_def, Finset.sum_range_succ]

lemma partialSum_add (τ : ℕ → ℝ) (M N : ℕ) :
    partialSum τ (M + N) = partialSum τ M + partialSum (shift^[M] τ) N := by
  simp only [partialSum_def, Finset.sum_range_add, shift_iterate]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.add_comm]

lemma partialSum_shift (τ : ℕ → ℝ) (N : ℕ) :
    partialSum τ (N + 1) = τ 0 + partialSum (shift τ) N := by
  rw [Nat.add_comm]
  simpa [partialSum_def, Finset.sum_range_one] using partialSum_add τ 1 N

/-- Predicate asserting that every step duration of `τ` is nonnegative. -/
def IsNonnegAgility (τ : ℕ → ℝ) : Prop :=
  ∀ n, 0 ≤ τ n

lemma isNonnegAgility_def (τ : ℕ → ℝ) : IsNonnegAgility τ ↔ ∀ n, 0 ≤ τ n :=
  Iff.rfl

/-- Predicate asserting that every step duration of `τ` is strictly positive. -/
def IsPosAgility (τ : ℕ → ℝ) : Prop :=
  ∀ n, 0 < τ n

lemma isPosAgility_def (τ : ℕ → ℝ) : IsPosAgility τ ↔ ∀ n, 0 < τ n :=
  Iff.rfl

lemma IsPosAgility.isNonneg {τ : ℕ → ℝ} (hτ : IsPosAgility τ) : IsNonnegAgility τ :=
  fun n ↦ (hτ n).le

lemma IsPosAgility.shift {τ : ℕ → ℝ} (hτ : IsPosAgility τ) :
    IsPosAgility (Papers.arxiv_2112_03018.shift τ) :=
  fun n ↦ hτ (n + 1)

lemma IsPosAgility.shift_iterate {τ : ℕ → ℝ} (hτ : IsPosAgility τ) (m : ℕ) :
    IsPosAgility (Papers.arxiv_2112_03018.shift^[m] τ) := by
  intro n
  rw [Papers.arxiv_2112_03018.shift_iterate]
  exact hτ (n + m)

lemma partialSum_nonneg {τ : ℕ → ℝ} (hτ : IsNonnegAgility τ) (N : ℕ) :
    0 ≤ partialSum τ N :=
  Finset.sum_nonneg fun i _ ↦ hτ i

lemma partialSum_mono {τ : ℕ → ℝ} (hτ : IsNonnegAgility τ) : Monotone (partialSum τ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [partialSum_succ]
  linarith [hτ n]

lemma partialSum_strictMono {τ : ℕ → ℝ} (hτ : IsPosAgility τ) : StrictMono (partialSum τ) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [partialSum_succ]
  linarith [hτ n]

/-- Predicate characterizing a standard agility function: strictly positive step durations whose
series diverges (`∑ τ n = ∞`). -/
def IsAgility (τ : ℕ → ℝ) : Prop :=
  (∀ n, 0 < τ n) ∧ ¬ Summable τ

lemma isAgility_def (τ : ℕ → ℝ) : IsAgility τ ↔ (∀ n, 0 < τ n) ∧ ¬ Summable τ :=
  Iff.rfl

lemma IsAgility.isPos {τ : ℕ → ℝ} (hτ : IsAgility τ) : IsPosAgility τ :=
  hτ.1

lemma IsAgility.isNonneg {τ : ℕ → ℝ} (hτ : IsAgility τ) : IsNonnegAgility τ :=
  fun n ↦ (hτ.1 n).le

lemma IsAgility.pos {τ : ℕ → ℝ} (hτ : IsAgility τ) (n : ℕ) : 0 < τ n :=
  hτ.1 n

lemma IsAgility.nonneg {τ : ℕ → ℝ} (hτ : IsAgility τ) (n : ℕ) : 0 ≤ τ n :=
  (hτ.1 n).le

lemma IsAgility.shift {τ : ℕ → ℝ} (hτ : IsAgility τ) :
    IsAgility (Papers.arxiv_2112_03018.shift τ) := by
  refine ⟨fun n ↦ hτ.1 (n + 1), ?_⟩
  intro hs
  exact hτ.2 ((summable_nat_add_iff (f := τ) 1).mp hs)

lemma IsAgility.shift_iterate {τ : ℕ → ℝ} (hτ : IsAgility τ) (m : ℕ) :
    IsAgility (Papers.arxiv_2112_03018.shift^[m] τ) := by
  induction m with
  | zero => simpa using hτ
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.shift

/-- A standard agility function has partial sums tending to `+∞`. -/
theorem IsAgility.tendsto_partialSum {τ : ℕ → ℝ} (hτ : IsAgility τ) :
    Filter.Tendsto (partialSum τ) Filter.atTop Filter.atTop := by
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg hτ.isNonneg).mp hτ.2

/-- A positive sequence is a standard agility function if and only if its partial sums tend to
`+∞`. -/
theorem isAgility_iff_tendsto_partialSum {τ : ℕ → ℝ} :
    IsAgility τ ↔ IsPosAgility τ ∧ Filter.Tendsto (partialSum τ) Filter.atTop Filter.atTop := by
  constructor
  · intro hτ
    exact ⟨hτ.isPos, hτ.tendsto_partialSum⟩
  · rintro ⟨hpos, htend⟩
    refine ⟨hpos, ?_⟩
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg hpos.isNonneg).mpr htend

/-- For every standard agility `τ` and every target duration `T : ℝ`, some finite prefix of `τ`
has total duration at least `T`. -/
theorem IsAgility.exists_partialSum_ge {τ : ℕ → ℝ} (hτ : IsAgility τ) (T : ℝ) :
    ∃ N, T ≤ partialSum τ N := by
  have hEv : ∀ᶠ N in Filter.atTop, T ≤ partialSum τ N :=
    hτ.tendsto_partialSum.eventually (Filter.eventually_ge_atTop T)
  exact hEv.exists

/-- Predicate characterizing a strictly decreasing standard agility function. -/
def IsDecreasingAgility (τ : ℕ → ℝ) : Prop :=
  IsAgility τ ∧ StrictAnti τ

lemma isDecreasingAgility_def (τ : ℕ → ℝ) :
    IsDecreasingAgility τ ↔ IsAgility τ ∧ StrictAnti τ :=
  Iff.rfl

lemma IsDecreasingAgility.isAgility {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) : IsAgility τ :=
  hτ.1

lemma IsDecreasingAgility.strictAnti {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) : StrictAnti τ :=
  hτ.2

lemma IsDecreasingAgility.shift {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    IsDecreasingAgility (Papers.arxiv_2112_03018.shift τ) :=
  ⟨hτ.1.shift, fun _ _ h ↦ hτ.2 (Nat.add_lt_add_right h 1)⟩

lemma IsDecreasingAgility.injective {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    Function.Injective τ :=
  hτ.2.injective

/-- The constant agility function taking value `c` at every step. -/
def constAgility (c : ℝ) : ℕ → ℝ :=
  fun _ ↦ c

lemma constAgility_def (c : ℝ) : constAgility c = fun _ ↦ c :=
  rfl

@[simp]
lemma constAgility_apply (c : ℝ) (n : ℕ) : constAgility c n = c :=
  rfl

/-- Every positive constant defines a standard agility function. -/
theorem isAgility_constAgility {c : ℝ} (hc : 0 < c) : IsAgility (constAgility c) := by
  refine ⟨fun _ ↦ hc, ?_⟩
  intro hs
  have h0 : Filter.Tendsto (constAgility c) Filter.atTop (nhds 0) :=
    hs.tendsto_atTop_zero
  have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  linarith

/-- The harmonic agility function `n ↦ c / (n + 1)`. -/
noncomputable def harmonicAgility (c : ℝ) : ℕ → ℝ :=
  fun (n : ℕ) ↦ c / ((n : ℝ) + 1)

lemma harmonicAgility_def (c : ℝ) : harmonicAgility c = fun (n : ℕ) ↦ c / ((n : ℝ) + 1) :=
  rfl

@[simp]
lemma harmonicAgility_apply (c : ℝ) (n : ℕ) : harmonicAgility c n = c / ((n : ℝ) + 1) :=
  rfl

/-- Every positive multiple of the harmonic sequence is a strictly decreasing standard agility
function. -/
theorem isDecreasingAgility_harmonicAgility {c : ℝ} (hc : 0 < c) :
    IsDecreasingAgility (harmonicAgility c) := by
  refine ⟨⟨fun n ↦ div_pos hc (by positivity), ?_⟩, ?_⟩
  · intro hs
    have hs' : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      have hmul := hs.mul_left c⁻¹
      refine hmul.congr fun n ↦ ?_
      simp only [harmonicAgility_apply, Nat.cast_add, Nat.cast_one]
      field_simp [hc.ne']
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp hs'
    exact Real.not_summable_one_div_natCast h1
  · refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    simp only [harmonicAgility_apply, Nat.cast_add, Nat.cast_one]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (n : ℝ) + 1 < (n : ℝ) + 1 + 1 := by linarith
    exact div_lt_div_of_pos_left hc h1 h2

end AgilityCore

section Strategies

/-! ### 3. Player Strategies -/

/-- Step-by-step move strategy of the robber on `X` against `k` cops. Given `(r, c, τ)`,
`s.move r c τ` selects the next robber point within `τ 0` of `r` whenever `0 ≤ τ 0`. -/
@[ext]
structure RobberMoveStrategy (X : Type*) [PseudoMetricSpace X] (k : ℕ) where
  /-- Next robber position selected from `(r, c, τ)`. -/
  move : X → (Fin k → X) → (ℕ → ℝ) → X
  /-- When `0 ≤ τ 0`, the robber moves by at most `τ 0`. -/
  dist_move_le : ∀ r c τ, 0 ≤ τ 0 → dist r (move r c τ) ≤ τ 0

/-- Coercion allowing a `RobberMoveStrategy` to be applied directly as a function. -/
instance instCoeFunRobberMoveStrategy {X : Type*} [PseudoMetricSpace X] {k : ℕ} :
    CoeFun (RobberMoveStrategy X k) (fun _ ↦ X → (Fin k → X) → (ℕ → ℝ) → X) where
  coe s := s.move

/-- Stationary move strategy in which the robber stays at his current position. -/
def RobberMoveStrategy.stay (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    RobberMoveStrategy X k where
  move r _ _ := r
  dist_move_le _ _ _ hτ := by simpa only [dist_self] using hτ

@[simp]
theorem RobberMoveStrategy.stay_move {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (r : X) (c : Fin k → X) (τ : ℕ → ℝ) : (RobberMoveStrategy.stay X k).move r c τ = r := rfl

/-- `RobberMoveStrategy X k` is inhabited by the stationary strategy `.stay`. -/
instance instInhabitedRobberMoveStrategy {X : Type*} [PseudoMetricSpace X] {k : ℕ} :
    Inhabited (RobberMoveStrategy X k) := ⟨RobberMoveStrategy.stay X k⟩

/-- Full strategy of the robber in the standard game: initial positions `(initR, initC)` together
with a step-by-step move strategy `moveStrat`. -/
@[ext]
structure RobberStrategy (X : Type*) [PseudoMetricSpace X] (k : ℕ) where
  /-- Initial position of the robber. -/
  initR : X
  /-- Initial positions of the `k` cops. -/
  initC : Fin k → X
  /-- Step-by-step move strategy played from `(initR, initC)`. -/
  moveStrat : RobberMoveStrategy X k

/-- Whenever `X` is nonempty, `RobberStrategy X k` is nonempty. -/
instance instNonemptyRobberStrategy {X : Type*} [PseudoMetricSpace X] {k : ℕ} [Nonempty X] :
    Nonempty (RobberStrategy X k) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨⟨x₀, fun _ ↦ x₀, RobberMoveStrategy.stay X k⟩⟩

/-- Step-by-step strategy of the `k` cops on `X`. Given the robber's new position `r'`, the
cops' current positions `c`, and remaining agility `τ`, `q.move r' c τ` selects the next cop
tuple with each cop moving by at most `τ 0` whenever `0 ≤ τ 0`. -/
@[ext]
structure CopStrategy (X : Type*) [PseudoMetricSpace X] (k : ℕ) where
  /-- Next cop tuple selected from `(r', c, τ)`. -/
  move : X → (Fin k → X) → (ℕ → ℝ) → (Fin k → X)
  /-- When `0 ≤ τ 0`, each cop moves by at most `τ 0`. -/
  dist_move_le : ∀ r' c τ, 0 ≤ τ 0 → ∀ i, dist (c i) (move r' c τ i) ≤ τ 0

/-- Coercion allowing a `CopStrategy` to be applied directly as a function. -/
instance instCoeFunCopStrategy {X : Type*} [PseudoMetricSpace X] {k : ℕ} :
    CoeFun (CopStrategy X k) (fun _ ↦ X → (Fin k → X) → (ℕ → ℝ) → (Fin k → X)) where
  coe q := q.move

/-- Product-metric bound on cop movement: when `0 ≤ τ 0`, `dist c (q.move r' c τ) ≤ τ 0`. -/
theorem CopStrategy.dist_le {X : Type*} [PseudoMetricSpace X] {k : ℕ} (q : CopStrategy X k)
    (r' : X) (c : Fin k → X) (τ : ℕ → ℝ) (hτ : 0 ≤ τ 0) : dist c (q.move r' c τ) ≤ τ 0 :=
  (dist_pi_le_iff hτ).2 (q.dist_move_le r' c τ hτ)

/-- Stationary cop strategy in which every cop stays at its current position. -/
def CopStrategy.stay (X : Type*) [PseudoMetricSpace X] (k : ℕ) : CopStrategy X k where
  move _ c _ := c
  dist_move_le _ _ _ hτ _ := by simpa only [dist_self] using hτ

@[simp]
theorem CopStrategy.stay_move {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (r' : X) (c : Fin k → X) (τ : ℕ → ℝ) : (CopStrategy.stay X k).move r' c τ = c := rfl

/-- `CopStrategy X k` is inhabited by the stationary strategy `.stay`. -/
instance instInhabitedCopStrategy {X : Type*} [PseudoMetricSpace X] {k : ℕ} :
    Inhabited (CopStrategy X k) := ⟨CopStrategy.stay X k⟩

end Strategies

end Papers.arxiv_2112_03018

end
