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

public import Papers.arxiv_2112_03018.Agility
public import Papers.arxiv_2112_03018.GeodesicTools

/-!
# Cops and Robber Game Definitions, Guaranteed Outcomes, and Cop Numbers

This module formalizes geodesic step helpers, gameplay trajectories, game outcomes,
guaranteed outcomes `\underline{\mathrm{Val}}_C` and `\overline{\mathrm{Val}}_R`, weak minimax,
cop-relocation from arbitrary initial positions, the compactness covering bound as the number of
cops grows, and the cop numbers `c(X)` and `c₁(X)` for Cops and Robber on geodesic spaces
(Bojan Mohar, *Min-max theorem for the game of Cops and Robber on geodesic spaces*,
`arXiv:2112.03018`, Section 3).

## Main declarations

* **Geodesic step helper**:
  - `Papers.arxiv_2112_03018.geodesicStep`: step from `x` towards `y` by distance at most `t`
    along a geodesic segment, with `dist_geodesicStep_left`, `geodesicStep_dist_right`, and
    `dist_geodesicStep_iterate_le`.
* **Trajectories, capture, and gameplay outcomes**:
  - `Papers.arxiv_2112_03018.trajectory`: discrete gameplay trajectory `(r^n, c^n)` with
    step-shift recurrence `trajectory_succ_eq_shift`.
  - `Papers.arxiv_2112_03018.CopsCatchFrom`, `Papers.arxiv_2112_03018.CopsCatch`: capture
    predicates.
  - `Papers.arxiv_2112_03018.gameOutcomeFrom`, `Papers.arxiv_2112_03018.finiteGameOutcomeFrom`,
    `Papers.arxiv_2112_03018.gameOutcome`: infinite and finite-horizon game values `v_τ(s, q)`.
* **Guaranteed outcomes & weak minimax**:
  - `Papers.arxiv_2112_03018.valCFrom`, `Papers.arxiv_2112_03018.valRFrom`: fixed-start
    values.
  - `Papers.arxiv_2112_03018.valCAt`, `Papers.arxiv_2112_03018.valRAt`: fixed-agility values
    `\underline{\mathrm{Val}}_C(\tau)` and `\overline{\mathrm{Val}}_R(\tau)`.
  - `Papers.arxiv_2112_03018.valC`, `Papers.arxiv_2112_03018.valR`: standard game values
    `\underline{\mathrm{Val}}_C` and `\overline{\mathrm{Val}}_R`, with weak minimax
    `valCAt_le_valRAt` and `valC_le_valR`, plus monotonicity in `k`.
* **Winning predicates, relocation, compactness bound, and cop numbers**:
  - `Papers.arxiv_2112_03018.CopsWin`, `Papers.arxiv_2112_03018.RobberWins`,
    `Papers.arxiv_2112_03018.CopsAlwaysCatch`.
  - `Papers.arxiv_2112_03018.copRelocStrategy`,
    `Papers.arxiv_2112_03018.valRAt_le_fixedCops_shift`: relocating cops to a chosen initial
    configuration `c★` under a decreasing agility.
  - `Papers.arxiv_2112_03018.exists_cops_valR_lt`,
    `Papers.arxiv_2112_03018.tendsto_valR_atTop_zero`: compactness covering bound
    `valR X k → 0` as `k → ∞`.
  - `Papers.arxiv_2112_03018.copNumber`, `Papers.arxiv_2112_03018.strongCopNumber`: cop
    number `c(X) : ℕ∞` and strong cop number `c₁(X) : ℕ∞`, with
    `copNumber_le_strongCopNumber` and unit-interval benchmark `strongCopNumber_unitInterval` /
    `copNumber_unitInterval`.

## Source correspondence

* `CR_geodesic_spaces_minmaxthm.tex`, Section 3:
  - Rules of the game, trajectories, capture, and `\label{eq:value of game}`: `trajectory`,
    `CopsCatchFrom`, `CopsCatch`, `gameOutcomeFrom`, `gameOutcome`.
  - Traditional initial-placement equivalence (cops choose first): `copRelocStrategy`,
    `valRAt_le_fixedCops_shift`, `fixedCops_le_valRAt`.
  - Guaranteed outcomes: `valCAt`, `valRAt`, `valC`, `valR`, `valCAt_le_valRAt`, `valC_le_valR`.
  - Compactness covering bound & cop numbers: `exists_cops_valR_lt`, `tendsto_valR_atTop_zero`,
    `CopsWin`, `RobberWins`, `CopsAlwaysCatch`, `copNumber`, `strongCopNumber`,
    `copNumber_le_strongCopNumber`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_03018

/-! ### 1. Geodesic Step Helper -/

section GeodesicStep

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]

/-- Move from `x` towards `y` along a geodesic segment by at most `t` (staying at `x` when
`t < 0`, reaching `y` when `0 ≤ t` and `dist x y ≤ t`, and otherwise stopping at distance `t`
from `x` and `dist x y - t` from `y`). -/
noncomputable def geodesicStep (x y : X) (t : ℝ) : X :=
  let := Classical.propDecidable
  if ht : t < 0 then x
  else if hxy : dist x y ≤ t then y
  else (exists_dist_eq_of_le (not_lt.mp ht) (not_le.mp hxy).le).choose

lemma geodesicStep_def (x y : X) (t : ℝ) :
    geodesicStep x y t =
      let := Classical.propDecidable
      if ht : t < 0 then x
      else if hxy : dist x y ≤ t then y
      else (exists_dist_eq_of_le (not_lt.mp ht) (not_le.mp hxy).le).choose :=
  rfl

/-- If `0 ≤ t` and `dist x y ≤ t`, then `geodesicStep x y t` reaches `y`. -/
theorem geodesicStep_of_le {x y : X} {t : ℝ} (ht : 0 ≤ t) (hxy : dist x y ≤ t) :
    geodesicStep x y t = y := by
  dsimp only [geodesicStep]
  rw [dite_eq_right (not_lt.mpr ht), dite_eq_left hxy]

/-- When `0 ≤ t`, `geodesicStep x y t` moves by at most `t` from `x`. -/
theorem dist_geodesicStep_left {x y : X} {t : ℝ} (ht : 0 ≤ t) :
    dist x (geodesicStep x y t) ≤ t := by
  dsimp only [geodesicStep]
  rw [dite_eq_right (not_lt.mpr ht)]
  split_ifs with hxy
  · exact hxy
  · exact (exists_dist_eq_of_le ht (not_le.mp hxy).le).choose_spec.1.le

/-- When `0 ≤ t`, the remaining distance from `geodesicStep x y t` to `y` is
`max 0 (dist x y - t)`. -/
theorem geodesicStep_dist_right {x y : X} {t : ℝ} (ht : 0 ≤ t) :
    dist (geodesicStep x y t) y = max 0 (dist x y - t) := by
  dsimp only [geodesicStep]
  rw [dite_eq_right (not_lt.mpr ht)]
  split_ifs with hxy
  · rw [dist_self, eq_comm, max_eq_left (sub_nonpos.mpr hxy)]
  · have hspec := (exists_dist_eq_of_le ht (not_le.mp hxy).le).choose_spec
    rw [hspec.2, eq_comm, max_eq_right (sub_nonneg.mpr (not_le.mp hxy).le)]

/-- Iterating `geodesicStep` towards a fixed target `z` for `N` steps under nonnegative step
lengths `τ n` contracts the distance to `z` by at least `partialSum τ n`. -/
theorem dist_geodesicStep_iterate_le (z : X) {τ : ℕ → ℝ} (hτ : ∀ n, 0 ≤ τ n) (c : ℕ → X)
    {N : ℕ} (hc : ∀ n < N, c (n + 1) = geodesicStep (c n) z (τ n)) {n : ℕ} (hn : n ≤ N) :
    dist (c n) z ≤ max 0 (dist (c 0) z - partialSum τ n) := by
  induction n with
  | zero => simp [dist_nonneg]
  | succ n ih =>
    rw [hc n (Nat.lt_of_succ_le hn), geodesicStep_dist_right (hτ n), partialSum_succ]
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp (ih (Nat.le_of_succ_le hn)) with h0 | hrem
    · have hcz : dist (c n) z = 0 := le_antisymm h0 dist_nonneg
      rw [hcz, zero_sub]
      exact (neg_nonpos.mpr (hτ n)).trans (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)

end GeodesicStep

/-! ### 2. Gameplay Trajectory, Capture, and Outcomes -/

section TrajectoryAndOutcome

section PseudoMetricAllK

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ}

/-- Trajectory `(r^n, c^n)` of the game starting from `(r₀, c₀)` with agility `τ`, robber move
strategy `s`, and cop strategy `q`. At step `n`, `τ_n = shift^[n] τ` is the remaining agility,
the robber moves first to `r' = s.move r c τ_n`, and the cops respond with `q.move r' c τ_n`. -/
def trajectory (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) (s : RobberMoveStrategy X k)
    (q : CopStrategy X k) : ℕ → X × (Fin k → X)
  | 0 => (r₀, c₀)
  | n + 1 =>
    let p := trajectory r₀ c₀ τ s q n
    let τn := shift^[n] τ
    let r' := s.move p.1 p.2 τn
    (r', q.move r' p.2 τn)

@[simp]
theorem trajectory_zero (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) (s : RobberMoveStrategy X k)
    (q : CopStrategy X k) :
    trajectory r₀ c₀ τ s q 0 = (r₀, c₀) :=
  rfl

theorem trajectory_succ (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) (s : RobberMoveStrategy X k)
    (q : CopStrategy X k) (n : ℕ) :
    trajectory r₀ c₀ τ s q (n + 1) =
      let p := trajectory r₀ c₀ τ s q n
      let τn := shift^[n] τ
      let r' := s.move p.1 p.2 τn
      (r', q.move r' p.2 τn) :=
  rfl

/-- Step-shift recurrence for `trajectory`: advancing by `n + 1` steps from `(r₀, c₀)` with `τ`
equals advancing by `n` steps from `(r₁, c₁)` with `shift τ`. -/
theorem trajectory_succ_eq_shift (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) (n : ℕ) :
    trajectory r₀ c₀ τ s q (n + 1) =
      trajectory (s.move r₀ c₀ τ) (q.move (s.move r₀ c₀ τ) c₀ τ) (shift τ) s q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trajectory_succ (n := n + 1), ih, trajectory_succ (n := n), Function.iterate_succ_apply]

/-- Along a trajectory with `0 ≤ τ n`, the robber moves by at most `τ n` at step `n`. -/
theorem trajectory_robber_dist_le (r₀ : X) (c₀ : Fin k → X) {τ : ℕ → ℝ}
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) {n : ℕ} (hτ : 0 ≤ τ n) :
    dist (trajectory r₀ c₀ τ s q n).1 (trajectory r₀ c₀ τ s q (n + 1)).1 ≤ τ n := by
  rw [trajectory_succ]
  have h0 : 0 ≤ (shift^[n] τ) 0 := by simpa [shift_iterate] using hτ
  simpa [shift_iterate] using s.dist_move_le _ _ _ h0

/-- Along a trajectory with `0 ≤ τ n`, each cop moves by at most `τ n` at step `n`. -/
theorem trajectory_cop_dist_le (r₀ : X) (c₀ : Fin k → X) {τ : ℕ → ℝ}
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) {n : ℕ} (hτ : 0 ≤ τ n) (i : Fin k) :
    dist ((trajectory r₀ c₀ τ s q n).2 i) ((trajectory r₀ c₀ τ s q (n + 1)).2 i) ≤ τ n := by
  rw [trajectory_succ]
  have h0 : 0 ≤ (shift^[n] τ) 0 := by simpa [shift_iterate] using hτ
  simpa [shift_iterate] using q.dist_move_le _ _ _ h0 i

/-- Along a trajectory with `0 ≤ τ n`, the cop configuration moves by at most `τ n` in the sup
metric at step `n`. -/
theorem trajectory_cops_dist_le (r₀ : X) (c₀ : Fin k → X) {τ : ℕ → ℝ}
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) {n : ℕ} (hτ : 0 ≤ τ n) :
    dist (trajectory r₀ c₀ τ s q n).2 (trajectory r₀ c₀ τ s q (n + 1)).2 ≤ τ n :=
  (dist_pi_le_iff hτ).2 (trajectory_cop_dist_le r₀ c₀ s q hτ)

/-- Capture predicate starting from `(r₀, c₀)`: some cop occupies the same point as the robber at
some step `n`. -/
def CopsCatchFrom (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) (s : RobberMoveStrategy X k)
    (q : CopStrategy X k) : Prop :=
  ∃ n : ℕ, ∃ i : Fin k, (trajectory r₀ c₀ τ s q n).2 i = (trajectory r₀ c₀ τ s q n).1

lemma copsCatchFrom_def (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) (s : RobberMoveStrategy X k)
    (q : CopStrategy X k) :
    CopsCatchFrom r₀ c₀ τ s q ↔
      ∃ n : ℕ, ∃ i : Fin k, (trajectory r₀ c₀ τ s q n).2 i = (trajectory r₀ c₀ τ s q n).1 :=
  Iff.rfl

theorem copsCatchFrom_iff (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) (s : RobberMoveStrategy X k)
    (q : CopStrategy X k) :
    CopsCatchFrom r₀ c₀ τ s q ↔
      (∃ i : Fin k, c₀ i = r₀) ∨
        CopsCatchFrom (s.move r₀ c₀ τ) (q.move (s.move r₀ c₀ τ) c₀ τ) (shift τ) s q := by
  constructor
  · rintro ⟨n, i, hi⟩
    cases n with
    | zero => exact Or.inl ⟨i, hi⟩
    | succ n =>
      rw [trajectory_succ_eq_shift] at hi
      exact Or.inr ⟨n, i, hi⟩
  · rintro (⟨i, hi⟩ | ⟨n, i, hi⟩)
    · exact ⟨0, i, hi⟩
    · exact ⟨n + 1, i, by rwa [trajectory_succ_eq_shift]⟩

/-- Capture predicate for a full robber strategy `s` and cop strategy `q` under agility `τ`. -/
def CopsCatch (τ : ℕ → ℝ) (s : RobberStrategy X k) (q : CopStrategy X k) : Prop :=
  CopsCatchFrom s.initR s.initC τ s.moveStrat q

lemma copsCatch_def (τ : ℕ → ℝ) (s : RobberStrategy X k) (q : CopStrategy X k) :
    CopsCatch τ s q ↔ CopsCatchFrom s.initR s.initC τ s.moveStrat q :=
  Iff.rfl

end PseudoMetricAllK

section OutcomeNeZero

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]

/-- Value `v_τ(r₀, c₀; s, q) = inf_{n ≥ 0} copDist r^n c^n` of the gameplay starting at
`(r₀, c₀)`. -/
noncomputable def gameOutcomeFrom (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) : ℝ :=
  ⨅ n : ℕ, copDist (trajectory r₀ c₀ τ s q n).1 (trajectory r₀ c₀ τ s q n).2

lemma gameOutcomeFrom_def (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    gameOutcomeFrom r₀ c₀ τ s q =
      ⨅ n : ℕ, copDist (trajectory r₀ c₀ τ s q n).1 (trajectory r₀ c₀ τ s q n).2 :=
  rfl

lemma bddBelow_range_copDist_trajectory (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    BddBelow (Set.range fun n : ℕ ↦
      copDist (trajectory r₀ c₀ τ s q n).1 (trajectory r₀ c₀ τ s q n).2) :=
  ⟨0, Set.forall_mem_range.2 fun _ ↦ copDist_nonneg _ _⟩

/-- Every gameplay outcome is nonnegative. -/
theorem gameOutcomeFrom_nonneg (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    0 ≤ gameOutcomeFrom r₀ c₀ τ s q :=
  le_ciInf fun _ ↦ copDist_nonneg _ _

/-- `gameOutcomeFrom` is at most the cop-to-robber distance at any step `n`. -/
theorem gameOutcomeFrom_le_step (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) (n : ℕ) :
    gameOutcomeFrom r₀ c₀ τ s q ≤
      copDist (trajectory r₀ c₀ τ s q n).1 (trajectory r₀ c₀ τ s q n).2 :=
  ciInf_le (bddBelow_range_copDist_trajectory r₀ c₀ τ s q) n

/-- `gameOutcomeFrom` is at most the initial cop-to-robber distance `copDist r₀ c₀`. -/
theorem gameOutcomeFrom_le_copDist_zero (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    gameOutcomeFrom r₀ c₀ τ s q ≤ copDist r₀ c₀ :=
  gameOutcomeFrom_le_step r₀ c₀ τ s q 0

/-- Lower-bound characterization of `gameOutcomeFrom`: `a ≤ gameOutcomeFrom ...` iff `a` bounds
the cop-to-robber distance at every step `n`. -/
theorem le_gameOutcomeFrom_iff {a : ℝ} {r₀ : X} {c₀ : Fin k → X} {τ : ℕ → ℝ}
    {s : RobberMoveStrategy X k} {q : CopStrategy X k} :
    a ≤ gameOutcomeFrom r₀ c₀ τ s q ↔
      ∀ n : ℕ, a ≤ copDist (trajectory r₀ c₀ τ s q n).1 (trajectory r₀ c₀ τ s q n).2 :=
  le_ciInf_iff (bddBelow_range_copDist_trajectory r₀ c₀ τ s q)

/-- In a compact space, `gameOutcomeFrom` is bounded above by `Metric.diam univ`. -/
theorem gameOutcomeFrom_le_diam [CompactSpace X] (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    gameOutcomeFrom r₀ c₀ τ s q ≤ Metric.diam (Set.univ : Set X) :=
  (gameOutcomeFrom_le_copDist_zero r₀ c₀ τ s q).trans (copDist_le_diam r₀ c₀)

/-- If the cops catch the robber at some step, the game outcome is `0`. -/
theorem gameOutcomeFrom_eq_zero_of_copsCatchFrom {r₀ : X} {c₀ : Fin k → X} {τ : ℕ → ℝ}
    {s : RobberMoveStrategy X k} {q : CopStrategy X k}
    (hcatch : CopsCatchFrom r₀ c₀ τ s q) :
    gameOutcomeFrom r₀ c₀ τ s q = 0 := by
  obtain ⟨n, i, hi⟩ := hcatch
  refine le_antisymm ?_ (gameOutcomeFrom_nonneg r₀ c₀ τ s q)
  calc
    gameOutcomeFrom r₀ c₀ τ s q ≤
        copDist (trajectory r₀ c₀ τ s q n).1 (trajectory r₀ c₀ τ s q n).2 :=
      gameOutcomeFrom_le_step r₀ c₀ τ s q n
    _ ≤ dist (trajectory r₀ c₀ τ s q n).1 ((trajectory r₀ c₀ τ s q n).2 i) :=
      copDist_le _ _ i
    _ = 0 := by rw [hi, dist_self]

/-- The outcome from `(r₀, c₀)` with `τ` is at most the outcome from the next state
`(r₁, c₁)` with `shift τ`. -/
theorem gameOutcomeFrom_step_le (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    gameOutcomeFrom r₀ c₀ τ s q ≤
      gameOutcomeFrom (s.move r₀ c₀ τ) (q.move (s.move r₀ c₀ τ) c₀ τ) (shift τ) s q := by
  refine le_gameOutcomeFrom_iff.2 fun n ↦ ?_
  rw [← trajectory_succ_eq_shift]
  exact gameOutcomeFrom_le_step r₀ c₀ τ s q (n + 1)

/-- Bellman-style one-step unfolding of `gameOutcomeFrom`: the infinite-horizon infimum equals
the minimum of `copDist r₀ c₀` and the shifted tail outcome. -/
theorem gameOutcomeFrom_eq_min_step (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    gameOutcomeFrom r₀ c₀ τ s q =
      min (copDist r₀ c₀)
        (gameOutcomeFrom (s.move r₀ c₀ τ) (q.move (s.move r₀ c₀ τ) c₀ τ) (shift τ) s q) := by
  refine le_antisymm
    (le_min (gameOutcomeFrom_le_copDist_zero r₀ c₀ τ s q) (gameOutcomeFrom_step_le r₀ c₀ τ s q))
    (le_gameOutcomeFrom_iff.2 fun n ↦ ?_)
  cases n with
  | zero => exact min_le_left _ _
  | succ n =>
    rw [trajectory_succ_eq_shift]
    exact (min_le_right _ _).trans (gameOutcomeFrom_le_step _ _ _ s q n)

/-- Finite `N`-step outcome `min_{0 ≤ n ≤ N} copDist r^n c^n` of the gameplay starting at
`(r₀, c₀)`. -/
noncomputable def finiteGameOutcomeFrom (N : ℕ) (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) : ℝ :=
  (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one
    fun n ↦ copDist (trajectory r₀ c₀ τ s q n).1 (trajectory r₀ c₀ τ s q n).2

lemma finiteGameOutcomeFrom_def (N : ℕ) (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    finiteGameOutcomeFrom N r₀ c₀ τ s q =
      (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one
        fun n ↦ copDist (trajectory r₀ c₀ τ s q n).1 (trajectory r₀ c₀ τ s q n).2 :=
  rfl

@[simp]
theorem finiteGameOutcomeFrom_zero (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    finiteGameOutcomeFrom 0 r₀ c₀ τ s q = copDist r₀ c₀ := by
  simp [finiteGameOutcomeFrom_def]

theorem finiteGameOutcomeFrom_nonneg (N : ℕ) (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    0 ≤ finiteGameOutcomeFrom N r₀ c₀ τ s q :=
  Finset.le_inf' Finset.nonempty_range_add_one _ fun _ _ ↦ copDist_nonneg _ _

theorem finiteGameOutcomeFrom_le_step {N n : ℕ} (hn : n ≤ N) (r₀ : X) (c₀ : Fin k → X)
    (τ : ℕ → ℝ) (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    finiteGameOutcomeFrom N r₀ c₀ τ s q ≤
      copDist (trajectory r₀ c₀ τ s q n).1 (trajectory r₀ c₀ τ s q n).2 :=
  Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- `finiteGameOutcomeFrom N` is antitone in the horizon `N`. -/
theorem finiteGameOutcomeFrom_antitone (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    Antitone (fun N ↦ finiteGameOutcomeFrom N r₀ c₀ τ s q) := by
  intro M N hMN
  refine Finset.le_inf' Finset.nonempty_range_add_one _ fun n hn ↦ ?_
  have hnN : n < N + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.add_le_add_right hMN 1)
  exact finiteGameOutcomeFrom_le_step (Nat.lt_succ_iff.mp hnN) r₀ c₀ τ s q

theorem gameOutcomeFrom_le_finiteGameOutcomeFrom (N : ℕ) (r₀ : X) (c₀ : Fin k → X)
    (τ : ℕ → ℝ) (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    gameOutcomeFrom r₀ c₀ τ s q ≤ finiteGameOutcomeFrom N r₀ c₀ τ s q :=
  Finset.le_inf' Finset.nonempty_range_add_one _ fun n _ ↦ gameOutcomeFrom_le_step r₀ c₀ τ s q n

/-- `gameOutcomeFrom` is the infimum of the finite-horizon outcomes `finiteGameOutcomeFrom N`. -/
theorem gameOutcomeFrom_eq_iInf_finiteGameOutcomeFrom (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    gameOutcomeFrom r₀ c₀ τ s q = ⨅ N : ℕ, finiteGameOutcomeFrom N r₀ c₀ τ s q := by
  have hbdd : BddBelow (Set.range fun N : ℕ ↦ finiteGameOutcomeFrom N r₀ c₀ τ s q) :=
    ⟨0, Set.forall_mem_range.2 fun N ↦ finiteGameOutcomeFrom_nonneg N r₀ c₀ τ s q⟩
  refine le_antisymm (le_ciInf fun N ↦ gameOutcomeFrom_le_finiteGameOutcomeFrom N r₀ c₀ τ s q) ?_
  refine le_gameOutcomeFrom_iff.2 fun n ↦ ?_
  exact (ciInf_le hbdd n).trans (finiteGameOutcomeFrom_le_step (le_refl n) r₀ c₀ τ s q)

/-- As `N → ∞`, the finite-horizon outcomes `finiteGameOutcomeFrom N` converge to
`gameOutcomeFrom`. -/
theorem tendsto_finiteGameOutcomeFrom (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) (q : CopStrategy X k) :
    Filter.Tendsto (fun N ↦ finiteGameOutcomeFrom N r₀ c₀ τ s q) Filter.atTop
      (nhds (gameOutcomeFrom r₀ c₀ τ s q)) := by
  have hbdd : BddBelow (Set.range fun N : ℕ ↦ finiteGameOutcomeFrom N r₀ c₀ τ s q) :=
    ⟨0, Set.forall_mem_range.2 fun N ↦ finiteGameOutcomeFrom_nonneg N r₀ c₀ τ s q⟩
  rw [gameOutcomeFrom_eq_iInf_finiteGameOutcomeFrom]
  exact tendsto_atTop_ciInf (finiteGameOutcomeFrom_antitone r₀ c₀ τ s q) hbdd

/-- Outcome `v_τ(s, q)` of the game with agility `τ`, full robber strategy `s`, and cop strategy
`q`. -/
noncomputable def gameOutcome (τ : ℕ → ℝ) (s : RobberStrategy X k) (q : CopStrategy X k) : ℝ :=
  gameOutcomeFrom s.initR s.initC τ s.moveStrat q

lemma gameOutcome_def (τ : ℕ → ℝ) (s : RobberStrategy X k) (q : CopStrategy X k) :
    gameOutcome τ s q = gameOutcomeFrom s.initR s.initC τ s.moveStrat q :=
  rfl

theorem gameOutcome_nonneg (τ : ℕ → ℝ) (s : RobberStrategy X k) (q : CopStrategy X k) :
    0 ≤ gameOutcome τ s q :=
  gameOutcomeFrom_nonneg s.initR s.initC τ s.moveStrat q

theorem gameOutcome_le_diam [CompactSpace X] (τ : ℕ → ℝ) (s : RobberStrategy X k)
    (q : CopStrategy X k) :
    gameOutcome τ s q ≤ Metric.diam (Set.univ : Set X) :=
  gameOutcomeFrom_le_diam s.initR s.initC τ s.moveStrat q

/-- If the cops catch the robber under `(s, q)`, then `gameOutcome τ s q = 0`. -/
theorem gameOutcome_eq_zero_of_copsCatch {τ : ℕ → ℝ} {s : RobberStrategy X k}
    {q : CopStrategy X k} (hcatch : CopsCatch τ s q) :
    gameOutcome τ s q = 0 :=
  gameOutcomeFrom_eq_zero_of_copsCatchFrom hcatch

end OutcomeNeZero

end TrajectoryAndOutcome

/-! ### 4. Guaranteed Outcomes and Weak Minimax -/

section GuaranteedOutcomes

private lemma iSup_iInf_le_iInf_iSup {α β : Type*} [Nonempty α] [Nonempty β]
    {f : α → β → ℝ} (hbddBelow : ∀ a, BddBelow (Set.range (f a)))
    (hbddAbove : ∀ b, BddAbove (Set.range fun a ↦ f a b)) :
    (⨆ a : α, ⨅ b : β, f a b) ≤ ⨅ b : β, ⨆ a : α, f a b :=
  ciSup_le fun a ↦ le_ciInf fun b ↦ (ciInf_le (hbddBelow a) b).trans (le_ciSup (hbddAbove b) a)

section FixedStart

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]

/-- Cop-guaranteed value `sup_s inf_q v_τ(r₀, c₀; s, q)` for fixed initial position `(r₀, c₀)`
and agility `τ`. -/
noncomputable def valCFrom (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) : ℝ :=
  ⨆ s : RobberMoveStrategy X k, ⨅ q : CopStrategy X k, gameOutcomeFrom r₀ c₀ τ s q

/-- Robber-guaranteed value `inf_q sup_s v_τ(r₀, c₀; s, q)` for fixed initial position
`(r₀, c₀)` and agility `τ`. -/
noncomputable def valRFrom (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) : ℝ :=
  ⨅ q : CopStrategy X k, ⨆ s : RobberMoveStrategy X k, gameOutcomeFrom r₀ c₀ τ s q

lemma valCFrom_def (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) :
    valCFrom r₀ c₀ τ =
      ⨆ s : RobberMoveStrategy X k, ⨅ q : CopStrategy X k, gameOutcomeFrom r₀ c₀ τ s q :=
  rfl

lemma valRFrom_def (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) :
    valRFrom r₀ c₀ τ =
      ⨅ q : CopStrategy X k, ⨆ s : RobberMoveStrategy X k, gameOutcomeFrom r₀ c₀ τ s q :=
  rfl

private lemma bddBelow_gameOutcomeFrom_cops (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (s : RobberMoveStrategy X k) :
    BddBelow (Set.range fun q : CopStrategy X k ↦ gameOutcomeFrom r₀ c₀ τ s q) :=
  ⟨0, Set.forall_mem_range.2 fun q ↦ gameOutcomeFrom_nonneg r₀ c₀ τ s q⟩

private lemma bddAbove_gameOutcomeFrom_robber (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (q : CopStrategy X k) :
    BddAbove (Set.range fun s : RobberMoveStrategy X k ↦ gameOutcomeFrom r₀ c₀ τ s q) :=
  ⟨copDist r₀ c₀, Set.forall_mem_range.2 fun s ↦ gameOutcomeFrom_le_copDist_zero r₀ c₀ τ s q⟩

private lemma bddAbove_iInf_gameOutcomeFrom (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) :
    BddAbove (Set.range fun s : RobberMoveStrategy X k ↦
      ⨅ q : CopStrategy X k, gameOutcomeFrom r₀ c₀ τ s q) :=
  ⟨copDist r₀ c₀, Set.forall_mem_range.2 fun s ↦
    (ciInf_le (bddBelow_gameOutcomeFrom_cops r₀ c₀ τ s) (CopStrategy.stay X k)).trans
      (gameOutcomeFrom_le_copDist_zero r₀ c₀ τ s (CopStrategy.stay X k))⟩

private lemma bddBelow_iSup_gameOutcomeFrom (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) :
    BddBelow (Set.range fun q : CopStrategy X k ↦
      ⨆ s : RobberMoveStrategy X k, gameOutcomeFrom r₀ c₀ τ s q) :=
  ⟨0, Set.forall_mem_range.2 fun q ↦
    (gameOutcomeFrom_nonneg r₀ c₀ τ (RobberMoveStrategy.stay X k) q).trans
      (le_ciSup (bddAbove_gameOutcomeFrom_robber r₀ c₀ τ q) (RobberMoveStrategy.stay X k))⟩

theorem valCFrom_nonneg (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) : 0 ≤ valCFrom r₀ c₀ τ :=
  (le_ciInf fun q ↦ gameOutcomeFrom_nonneg r₀ c₀ τ (RobberMoveStrategy.stay X k) q).trans
    (le_ciSup (bddAbove_iInf_gameOutcomeFrom r₀ c₀ τ) (RobberMoveStrategy.stay X k))

theorem valRFrom_nonneg (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) : 0 ≤ valRFrom r₀ c₀ τ :=
  le_ciInf fun q ↦ (gameOutcomeFrom_nonneg r₀ c₀ τ (RobberMoveStrategy.stay X k) q).trans
    (le_ciSup (bddAbove_gameOutcomeFrom_robber r₀ c₀ τ q) (RobberMoveStrategy.stay X k))

theorem valCFrom_le_copDist (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) :
    valCFrom r₀ c₀ τ ≤ copDist r₀ c₀ :=
  ciSup_le fun s ↦ (ciInf_le (bddBelow_gameOutcomeFrom_cops r₀ c₀ τ s) (CopStrategy.stay X k)).trans
    (gameOutcomeFrom_le_copDist_zero r₀ c₀ τ s (CopStrategy.stay X k))

theorem valRFrom_le_copDist (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) :
    valRFrom r₀ c₀ τ ≤ copDist r₀ c₀ :=
  (ciInf_le (bddBelow_iSup_gameOutcomeFrom r₀ c₀ τ) (CopStrategy.stay X k)).trans
    (ciSup_le fun s ↦ gameOutcomeFrom_le_copDist_zero r₀ c₀ τ s (CopStrategy.stay X k))

theorem valCFrom_le_diam [CompactSpace X] (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) :
    valCFrom r₀ c₀ τ ≤ Metric.diam (Set.univ : Set X) :=
  (valCFrom_le_copDist r₀ c₀ τ).trans (copDist_le_diam r₀ c₀)

theorem valRFrom_le_diam [CompactSpace X] (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) :
    valRFrom r₀ c₀ τ ≤ Metric.diam (Set.univ : Set X) :=
  (valRFrom_le_copDist r₀ c₀ τ).trans (copDist_le_diam r₀ c₀)

/-- Weak minimax for fixed initial position `(r₀, c₀)`: `valCFrom r₀ c₀ τ ≤ valRFrom r₀ c₀ τ`. -/
theorem valCFrom_le_valRFrom (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) :
    valCFrom r₀ c₀ τ ≤ valRFrom r₀ c₀ τ :=
  iSup_iInf_le_iInf_iSup (bddBelow_gameOutcomeFrom_cops r₀ c₀ τ)
    (bddAbove_gameOutcomeFrom_robber r₀ c₀ τ)

theorem le_valCFrom_of_strategy {r₀ : X} {c₀ : Fin k → X} {τ : ℕ → ℝ} {v : ℝ}
    (s : RobberMoveStrategy X k) (hs : ∀ q : CopStrategy X k, v ≤ gameOutcomeFrom r₀ c₀ τ s q) :
    v ≤ valCFrom r₀ c₀ τ :=
  (le_ciInf hs).trans (le_ciSup (bddAbove_iInf_gameOutcomeFrom r₀ c₀ τ) s)

theorem valRFrom_le_of_strategy {r₀ : X} {c₀ : Fin k → X} {τ : ℕ → ℝ} {v : ℝ}
    (q : CopStrategy X k) (hq : ∀ s : RobberMoveStrategy X k, gameOutcomeFrom r₀ c₀ τ s q ≤ v) :
    valRFrom r₀ c₀ τ ≤ v :=
  (ciInf_le (bddBelow_iSup_gameOutcomeFrom r₀ c₀ τ) q).trans (ciSup_le hq)

end FixedStart

section FixedAgilityAndStandard

/-- Lower (cop-guaranteed) value `\underline{\mathrm{Val}}_C(\tau)` for fixed agility `τ` in
the standard game (where the robber chooses `(r₀, c₀)`). -/
noncomputable def valCAt (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k]
    (τ : ℕ → ℝ) : ℝ :=
  ⨆ s : RobberStrategy X k, ⨅ q : CopStrategy X k, gameOutcome τ s q

/-- Upper (robber-guaranteed) value `\overline{\mathrm{Val}}_R(\tau)` for fixed agility `τ` in
the standard game. -/
noncomputable def valRAt (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k]
    (τ : ℕ → ℝ) : ℝ :=
  ⨅ q : CopStrategy X k, ⨆ s : RobberStrategy X k, gameOutcome τ s q

/-- Standard-game lower value `\underline{\mathrm{Val}}_C = \sup_{\tau \in \Sigma^0}
\underline{\mathrm{Val}}_C(\tau)`. -/
noncomputable def valC (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] : ℝ :=
  sSup (valCAt X k '' {τ | IsAgility τ})

/-- Standard-game upper value `\overline{\mathrm{Val}}_R = \sup_{\tau \in \Sigma^0}
\overline{\mathrm{Val}}_R(\tau)`. -/
noncomputable def valR (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] : ℝ :=
  sSup (valRAt X k '' {τ | IsAgility τ})

lemma valCAt_def (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (τ : ℕ → ℝ) :
    valCAt X k τ = ⨆ s : RobberStrategy X k, ⨅ q : CopStrategy X k, gameOutcome τ s q := rfl

lemma valRAt_def (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (τ : ℕ → ℝ) :
    valRAt X k τ = ⨅ q : CopStrategy X k, ⨆ s : RobberStrategy X k, gameOutcome τ s q := rfl

lemma valC_def (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] :
    valC X k = sSup (valCAt X k '' {τ | IsAgility τ}) := rfl

lemma valR_def (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] :
    valR X k = sSup (valRAt X k '' {τ | IsAgility τ}) := rfl

/-- The set of standard agility functions is nonempty. -/
theorem nonempty_agility : {τ : ℕ → ℝ | IsAgility τ}.Nonempty :=
  ⟨constAgility 1, isAgility_constAgility one_pos⟩

/-- Subtype-indexed supremum form of `valC`. -/
theorem valC_eq_iSup (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] :
    valC X k = ⨆ τ : {τ // IsAgility τ}, valCAt X k τ.1 := by
  rw [valC_def]; congr 1; ext x; simp

/-- Subtype-indexed supremum form of `valR`. -/
theorem valR_eq_iSup (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] :
    valR X k = ⨆ τ : {τ // IsAgility τ}, valRAt X k τ.1 := by
  rw [valR_def]; congr 1; ext x; simp

private lemma bddBelow_gameOutcome_cops {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]
    (τ : ℕ → ℝ) (s : RobberStrategy X k) :
    BddBelow (Set.range fun q : CopStrategy X k ↦ gameOutcome τ s q) :=
  ⟨0, Set.forall_mem_range.2 fun q ↦ gameOutcome_nonneg τ s q⟩

private lemma bddAbove_gameOutcome_robber {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {k : ℕ} [NeZero k] (τ : ℕ → ℝ) (q : CopStrategy X k) :
    BddAbove (Set.range fun s : RobberStrategy X k ↦ gameOutcome τ s q) :=
  ⟨Metric.diam (Set.univ : Set X), Set.forall_mem_range.2 fun s ↦ gameOutcome_le_diam τ s q⟩

private lemma bddAbove_iInf_gameOutcome {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {k : ℕ} [NeZero k] (τ : ℕ → ℝ) :
    BddAbove (Set.range fun s : RobberStrategy X k ↦
      ⨅ q : CopStrategy X k, gameOutcome τ s q) :=
  ⟨Metric.diam (Set.univ : Set X), Set.forall_mem_range.2 fun s ↦
    (ciInf_le (bddBelow_gameOutcome_cops τ s) (CopStrategy.stay X k)).trans
      (gameOutcome_le_diam τ s (CopStrategy.stay X k))⟩

/-- If `v < valCAt X k τ`, there is a robber strategy `s` guaranteeing strictly more than `v`
against every cop strategy `q`. -/
theorem exists_robberStrategy_of_lt_valCAt {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {k : ℕ} [NeZero k] {τ : ℕ → ℝ} {v : ℝ} (hv : v < valCAt X k τ) :
    ∃ s : RobberStrategy X k, ∀ q : CopStrategy X k, v < gameOutcome τ s q := by
  by_contra h
  push Not at h
  have hle : valCAt X k τ ≤ v := ciSup_le fun s ↦ by
    obtain ⟨q, hq⟩ := h s
    exact (ciInf_le (bddBelow_gameOutcome_cops τ s) q).trans hq
  linarith

/-- If `valRAt X k τ < v`, there is a cop strategy `q` guaranteeing strictly less than `v` against
every robber strategy `s`. -/
theorem exists_copStrategy_of_valRAt_lt {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {k : ℕ} [NeZero k] {τ : ℕ → ℝ} {v : ℝ} (hv : valRAt X k τ < v) :
    ∃ q : CopStrategy X k, ∀ s : RobberStrategy X k, gameOutcome τ s q < v := by
  by_contra h
  push Not at h
  have hle : v ≤ valRAt X k τ := le_ciInf fun q ↦ by
    obtain ⟨s, hs⟩ := h q
    exact hs.trans (le_ciSup (bddAbove_gameOutcome_robber τ q) s)
  linarith

/-- Lower-bound introduction for `valCAt`: any robber strategy `s` guaranteeing `≥ v` against all
cop strategies proves `v ≤ valCAt X k τ`. -/
theorem le_valCAt_of_strategy {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {k : ℕ}
    [NeZero k] {τ : ℕ → ℝ} {v : ℝ} (s : RobberStrategy X k)
    (hs : ∀ q : CopStrategy X k, v ≤ gameOutcome τ s q) : v ≤ valCAt X k τ :=
  (le_ciInf hs).trans (le_ciSup (bddAbove_iInf_gameOutcome τ) s)

section CompactNonempty

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X] {k : ℕ} [NeZero k]

private lemma bddBelow_iSup_gameOutcome (τ : ℕ → ℝ) :
    BddBelow (Set.range fun q : CopStrategy X k ↦
      ⨆ s : RobberStrategy X k, gameOutcome τ s q) :=
  let s₀ : RobberStrategy X k := Classical.arbitrary _
  ⟨0, Set.forall_mem_range.2 fun q ↦
    (gameOutcome_nonneg τ s₀ q).trans (le_ciSup (bddAbove_gameOutcome_robber τ q) s₀)⟩

theorem valCAt_nonneg (τ : ℕ → ℝ) : 0 ≤ valCAt X k τ :=
  let s₀ : RobberStrategy X k := Classical.arbitrary _
  (le_ciInf fun q ↦ gameOutcome_nonneg τ s₀ q).trans (le_ciSup (bddAbove_iInf_gameOutcome τ) s₀)

theorem valRAt_nonneg (τ : ℕ → ℝ) : 0 ≤ valRAt X k τ :=
  let s₀ : RobberStrategy X k := Classical.arbitrary _
  le_ciInf fun q ↦
    (gameOutcome_nonneg τ s₀ q).trans (le_ciSup (bddAbove_gameOutcome_robber τ q) s₀)

theorem valCAt_le_diam (τ : ℕ → ℝ) : valCAt X k τ ≤ Metric.diam (Set.univ : Set X) :=
  ciSup_le fun s ↦
    (ciInf_le (bddBelow_gameOutcome_cops τ s) (CopStrategy.stay X k)).trans
      (gameOutcome_le_diam τ s (CopStrategy.stay X k))

theorem valRAt_le_diam (τ : ℕ → ℝ) : valRAt X k τ ≤ Metric.diam (Set.univ : Set X) :=
  (ciInf_le (bddBelow_iSup_gameOutcome τ) (CopStrategy.stay X k)).trans
    (ciSup_le fun s ↦ gameOutcome_le_diam τ s (CopStrategy.stay X k))

/-- Weak minimax for fixed agility `τ`: `\underline{\mathrm{Val}}_C(\tau) \le
\overline{\mathrm{Val}}_R(\tau)`. -/
theorem valCAt_le_valRAt (τ : ℕ → ℝ) : valCAt X k τ ≤ valRAt X k τ :=
  iSup_iInf_le_iInf_iSup (bddBelow_gameOutcome_cops τ) (bddAbove_gameOutcome_robber τ)

/-- `valCAt X k τ` equals the supremum of `valCFrom p.1 p.2 τ` over initial positions
`p : X × (Fin k → X)`. -/
theorem valCAt_eq_iSup_valCFrom (τ : ℕ → ℝ) :
    valCAt X k τ = ⨆ p : X × (Fin k → X), valCFrom p.1 p.2 τ := by
  have hbddP : BddAbove (Set.range fun p : X × (Fin k → X) ↦ valCFrom p.1 p.2 τ) :=
    ⟨Metric.diam (Set.univ : Set X), Set.forall_mem_range.2 fun p ↦ valCFrom_le_diam p.1 p.2 τ⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun s ↦ ?_
    refine le_trans ?_ (le_ciSup hbddP (s.initR, s.initC))
    exact le_ciSup (bddAbove_iInf_gameOutcomeFrom s.initR s.initC τ) s.moveStrat
  · refine ciSup_le fun p ↦ ciSup_le fun sM ↦ ?_
    exact le_ciSup (bddAbove_iInf_gameOutcome τ) ⟨p.1, p.2, sM⟩

/-- The supremum of `valRFrom p.1 p.2 τ` over initial positions is at most `valRAt X k τ`. -/
theorem iSup_valRFrom_le_valRAt (τ : ℕ → ℝ) :
    (⨆ p : X × (Fin k → X), valRFrom p.1 p.2 τ) ≤ valRAt X k τ := by
  refine ciSup_le fun p ↦ le_ciInf fun q ↦ ?_
  refine (ciInf_le (bddBelow_iSup_gameOutcomeFrom p.1 p.2 τ) q).trans ?_
  exact ciSup_le fun sM ↦ le_ciSup (bddAbove_gameOutcome_robber τ q) ⟨p.1, p.2, sM⟩

/-- Upper-bound introduction for `valRAt`: any cop strategy `q` guaranteeing `≤ v` against all
robber strategies proves `valRAt X k τ ≤ v`. -/
theorem valRAt_le_of_strategy {τ : ℕ → ℝ} {v : ℝ} (q : CopStrategy X k)
    (hq : ∀ s : RobberStrategy X k, gameOutcome τ s q ≤ v) :
    valRAt X k τ ≤ v :=
  (ciInf_le (bddBelow_iSup_gameOutcome τ) q).trans (ciSup_le hq)

theorem valCAt_le_iff {τ : ℕ → ℝ} {b : ℝ} :
    valCAt X k τ ≤ b ↔ ∀ s : RobberStrategy X k, (⨅ q : CopStrategy X k, gameOutcome τ s q) ≤ b :=
  ciSup_le_iff (bddAbove_iInf_gameOutcome τ)

theorem le_valRAt_iff {τ : ℕ → ℝ} {a : ℝ} :
    a ≤ valRAt X k τ ↔ ∀ q : CopStrategy X k, a ≤ ⨆ s : RobberStrategy X k, gameOutcome τ s q :=
  le_ciInf_iff (bddBelow_iSup_gameOutcome τ)

theorem bddAbove_valCAt_image : BddAbove (valCAt X k '' {τ | IsAgility τ}) :=
  ⟨Metric.diam (Set.univ : Set X), by rintro _ ⟨τ, _, rfl⟩; exact valCAt_le_diam τ⟩

theorem bddAbove_valRAt_image : BddAbove (valRAt X k '' {τ | IsAgility τ}) :=
  ⟨Metric.diam (Set.univ : Set X), by rintro _ ⟨τ, _, rfl⟩; exact valRAt_le_diam τ⟩

theorem valC_nonneg : 0 ≤ valC X k := by
  obtain ⟨τ₀, hτ₀⟩ := nonempty_agility
  exact (valCAt_nonneg τ₀).trans (le_csSup bddAbove_valCAt_image ⟨τ₀, hτ₀, rfl⟩)

theorem valR_nonneg : 0 ≤ valR X k := by
  obtain ⟨τ₀, hτ₀⟩ := nonempty_agility
  exact (valRAt_nonneg τ₀).trans (le_csSup bddAbove_valRAt_image ⟨τ₀, hτ₀, rfl⟩)

theorem valC_le_diam : valC X k ≤ Metric.diam (Set.univ : Set X) :=
  csSup_le (nonempty_agility.image _) (by rintro _ ⟨τ, _, rfl⟩; exact valCAt_le_diam τ)

theorem valR_le_diam : valR X k ≤ Metric.diam (Set.univ : Set X) :=
  csSup_le (nonempty_agility.image _) (by rintro _ ⟨τ, _, rfl⟩; exact valRAt_le_diam τ)

theorem le_valC_of_agility {τ : ℕ → ℝ} (hτ : IsAgility τ) : valCAt X k τ ≤ valC X k :=
  le_csSup bddAbove_valCAt_image ⟨τ, hτ, rfl⟩

theorem le_valR_of_agility {τ : ℕ → ℝ} (hτ : IsAgility τ) : valRAt X k τ ≤ valR X k :=
  le_csSup bddAbove_valRAt_image ⟨τ, hτ, rfl⟩

/-- Weak minimax for the standard game: `\underline{\mathrm{Val}}_C \le
\overline{\mathrm{Val}}_R`. -/
theorem valC_le_valR : valC X k ≤ valR X k :=
  csSup_le (nonempty_agility.image _) (by
    rintro _ ⟨τ, hτ, rfl⟩
    exact (valCAt_le_valRAt τ).trans (le_valR_of_agility hτ))

theorem valC_le_iff {b : ℝ} : valC X k ≤ b ↔ ∀ τ, IsAgility τ → valCAt X k τ ≤ b :=
  ⟨fun h τ hτ ↦ (le_valC_of_agility hτ).trans h, fun h ↦
    csSup_le (nonempty_agility.image _) (by rintro _ ⟨τ, hτ, rfl⟩; exact h τ hτ)⟩

theorem valR_le_iff {b : ℝ} : valR X k ≤ b ↔ ∀ τ, IsAgility τ → valRAt X k τ ≤ b :=
  ⟨fun h τ hτ ↦ (le_valR_of_agility hτ).trans h, fun h ↦
    csSup_le (nonempty_agility.image _) (by rintro _ ⟨τ, hτ, rfl⟩; exact h τ hτ)⟩

theorem exists_agility_of_lt_valC {v : ℝ} (hv : v < valC X k) :
    ∃ τ, IsAgility τ ∧ v < valCAt X k τ := by
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hlt⟩ :=
    (lt_csSup_iff bddAbove_valCAt_image (nonempty_agility.image _)).mp hv
  exact ⟨τ, hτ, hlt⟩

theorem exists_agility_of_lt_valR {v : ℝ} (hv : v < valR X k) :
    ∃ τ, IsAgility τ ∧ v < valRAt X k τ := by
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hlt⟩ :=
    (lt_csSup_iff bddAbove_valRAt_image (nonempty_agility.image _)).mp hv
  exact ⟨τ, hτ, hlt⟩

end CompactNonempty

section MonotonicityInK

variable {X : Type*} [PseudoMetricSpace X]

private def extendCopStrategy {k k' : ℕ} (hkk' : k ≤ k') (q : CopStrategy X k) :
    CopStrategy X k' where
  move r' c' τ j :=
    if hj : j.val < k then q.move r' (fun i ↦ c' (Fin.castLE hkk' i)) τ ⟨j.val, hj⟩
    else c' j
  dist_move_le r' c' τ hτ j := by
    split_ifs with hj
    · exact q.dist_move_le r' (fun i ↦ c' (Fin.castLE hkk' i)) τ hτ ⟨j.val, hj⟩
    · simpa only [dist_self] using hτ

private def restrictRobberStrategy {k k' : ℕ} (hkk' : k ≤ k') (s' : RobberStrategy X k') :
    RobberStrategy X k where
  initR := s'.initR
  initC i := s'.initC (Fin.castLE hkk' i)
  moveStrat :=
    { move := fun r c τ ↦
        s'.moveStrat.move r (fun j ↦ if hj : j.val < k then c ⟨j.val, hj⟩ else s'.initC j) τ
      dist_move_le := fun r c τ hτ ↦
        s'.moveStrat.dist_move_le r
          (fun j ↦ if hj : j.val < k then c ⟨j.val, hj⟩ else s'.initC j) τ hτ }

private lemma trajectory_restrict_eq {k k' : ℕ} (hkk' : k ≤ k') (s' : RobberStrategy X k')
    (q : CopStrategy X k) (τ : ℕ → ℝ) (n : ℕ) :
    let t := trajectory (restrictRobberStrategy hkk' s').initR
      (restrictRobberStrategy hkk' s').initC τ (restrictRobberStrategy hkk' s').moveStrat q n
    let t' := trajectory s'.initR s'.initC τ s'.moveStrat (extendCopStrategy hkk' q) n
    t.1 = t'.1 ∧ (∀ i : Fin k, t.2 i = t'.2 (Fin.castLE hkk' i)) ∧
      (∀ j : Fin k', ¬ j.val < k → t'.2 j = s'.initC j) := by
  induction n with
  | zero => exact ⟨rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ n ih =>
    rcases ih with ⟨ihR, ihC, ihIdle⟩
    set t := trajectory (restrictRobberStrategy hkk' s').initR
      (restrictRobberStrategy hkk' s').initC τ (restrictRobberStrategy hkk' s').moveStrat q n
    set t' := trajectory s'.initR s'.initC τ s'.moveStrat (extendCopStrategy hkk' q) n
    have hc_eq : (fun j : Fin k' ↦ if hj : j.val < k then t.2 ⟨j.val, hj⟩ else s'.initC j) =
        t'.2 := by
      funext j
      split_ifs with hj
      · exact ihC ⟨j.val, hj⟩
      · exact (ihIdle j hj).symm
    have hR : (trajectory (restrictRobberStrategy hkk' s').initR
        (restrictRobberStrategy hkk' s').initC τ (restrictRobberStrategy hkk' s').moveStrat q
        (n + 1)).1 =
        (trajectory s'.initR s'.initC τ s'.moveStrat (extendCopStrategy hkk' q) (n + 1)).1 := by
      change s'.moveStrat.move t.1
          (fun j : Fin k' ↦ if hj : j.val < k then t.2 ⟨j.val, hj⟩ else s'.initC j)
          (shift^[n] τ) =
        s'.moveStrat.move t'.1 t'.2 (shift^[n] τ)
      rw [ihR, hc_eq]
    have hR' : (restrictRobberStrategy hkk' s').moveStrat.move t.1 t.2 (shift^[n] τ) =
        s'.moveStrat.move t'.1 t'.2 (shift^[n] τ) := hR
    refine ⟨hR, fun i ↦ ?_, fun j hj ↦ ?_⟩
    · change q.move ((restrictRobberStrategy hkk' s').moveStrat.move t.1 t.2 (shift^[n] τ))
          t.2 (shift^[n] τ) i =
        (extendCopStrategy hkk' q).move (s'.moveStrat.move t'.1 t'.2 (shift^[n] τ))
          t'.2 (shift^[n] τ) (Fin.castLE hkk' i)
      dsimp only [extendCopStrategy]
      rw [dite_eq_left (show (Fin.castLE hkk' i).val < k from i.2), hR']
      congr 1
      funext a
      exact ihC a
    · change (extendCopStrategy hkk' q).move _ t'.2 (shift^[n] τ) j = s'.initC j
      dsimp only [extendCopStrategy]
      rw [dite_eq_right hj]
      exact ihIdle j hj

private lemma gameOutcome_extend_le {k k' : ℕ} [NeZero k] [NeZero k'] (hkk' : k ≤ k')
    (s' : RobberStrategy X k') (q : CopStrategy X k) (τ : ℕ → ℝ) :
    gameOutcome τ s' (extendCopStrategy hkk' q) ≤
      gameOutcome τ (restrictRobberStrategy hkk' s') q := by
  refine le_gameOutcomeFrom_iff.2 fun n ↦ ?_
  obtain ⟨hR, hC, _⟩ := trajectory_restrict_eq hkk' s' q τ n
  refine le_trans (gameOutcomeFrom_le_step _ _ _ _ _ n) ?_
  rw [le_copDist_iff]
  intro i
  rw [hR, hC i]
  exact copDist_le _ _ (Fin.castLE hkk' i)

section MonotonicityCompact

variable [CompactSpace X] [Nonempty X] {k k' : ℕ} [NeZero k] [NeZero k']

/-- Adding more cops never increases `valCAt`. -/
theorem valCAt_antitone_of_le (hkk' : k ≤ k') (τ : ℕ → ℝ) :
    valCAt X k' τ ≤ valCAt X k τ := by
  refine ciSup_le fun s' ↦ ?_
  have h1 : (⨅ q' : CopStrategy X k', gameOutcome τ s' q') ≤
      ⨅ q : CopStrategy X k, gameOutcome τ (restrictRobberStrategy hkk' s') q :=
    le_ciInf fun q ↦ (ciInf_le (bddBelow_gameOutcome_cops τ s') (extendCopStrategy hkk' q)).trans
      (gameOutcome_extend_le hkk' s' q τ)
  exact h1.trans (le_ciSup (bddAbove_iInf_gameOutcome τ) (restrictRobberStrategy hkk' s'))

/-- Adding more cops never increases `valRAt`. -/
theorem valRAt_antitone_of_le (hkk' : k ≤ k') (τ : ℕ → ℝ) :
    valRAt X k' τ ≤ valRAt X k τ := by
  refine le_ciInf fun q ↦ ?_
  refine (ciInf_le (bddBelow_iSup_gameOutcome τ) (extendCopStrategy hkk' q)).trans ?_
  refine ciSup_le fun s' ↦ ?_
  exact (gameOutcome_extend_le hkk' s' q τ).trans
    (le_ciSup (bddAbove_gameOutcome_robber τ q) (restrictRobberStrategy hkk' s'))

/-- Adding more cops never increases `valC`. -/
theorem valC_antitone_of_le (hkk' : k ≤ k') : valC X k' ≤ valC X k :=
  valC_le_iff.2 fun τ hτ ↦ (valCAt_antitone_of_le hkk' τ).trans (le_valC_of_agility hτ)

/-- Adding more cops never increases `valR`. -/
theorem valR_antitone_of_le (hkk' : k ≤ k') : valR X k' ≤ valR X k :=
  valR_le_iff.2 fun τ hτ ↦ (valRAt_antitone_of_le hkk' τ).trans (le_valR_of_agility hτ)

end MonotonicityCompact

end MonotonicityInK

end FixedAgilityAndStandard

end GuaranteedOutcomes

/-! ### 5. Winning Predicates, Cop Relocation, Compactness Covering Bound, and Cop Numbers -/

section WinningAndCopNumbers

section Predicates

/-- The cops win the game with `k` cops on `X` if `\underline{\mathrm{Val}}_C = 0`. -/
def CopsWin (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] : Prop :=
  valC X k = 0

lemma copsWin_def (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] :
    CopsWin X k ↔ valC X k = 0 :=
  Iff.rfl

/-- The robber wins the game with `k` cops on `X` if `0 < \overline{\mathrm{Val}}_R`. -/
def RobberWins (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] : Prop :=
  0 < valR X k

lemma robberWins_def (X : Type*) [PseudoMetricSpace X] (k : ℕ) [NeZero k] :
    RobberWins X k ↔ 0 < valR X k :=
  Iff.rfl

/-- `k` cops can always catch the robber on `X` if for every standard agility `τ`, there is a
cop strategy `q` that catches the robber against every robber strategy `s`. -/
def CopsAlwaysCatch (X : Type*) [PseudoMetricSpace X] (k : ℕ) : Prop :=
  ∀ τ, IsAgility τ → ∃ q : CopStrategy X k, ∀ s : RobberStrategy X k, CopsCatch τ s q

lemma copsAlwaysCatch_def (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    CopsAlwaysCatch X k ↔
      ∀ τ, IsAgility τ → ∃ q : CopStrategy X k, ∀ s : RobberStrategy X k, CopsCatch τ s q :=
  Iff.rfl

/-- Monotonicity of `CopsAlwaysCatch` in the number of cops `k`. -/
theorem CopsAlwaysCatch.mono {X : Type*} [PseudoMetricSpace X] {k k' : ℕ} (hkk' : k ≤ k')
    (h : CopsAlwaysCatch X k) : CopsAlwaysCatch X k' := by
  intro τ hτ
  obtain ⟨q, hq⟩ := h τ hτ
  refine ⟨extendCopStrategy hkk' q, fun s' ↦ ?_⟩
  obtain ⟨n, i, hi⟩ := hq (restrictRobberStrategy hkk' s')
  obtain ⟨hR, hC, _⟩ := trajectory_restrict_eq hkk' s' q τ n
  refine ⟨n, Fin.castLE hkk' i, ?_⟩
  rw [← hR, ← hC i, hi]

section CompactNonempty

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]

theorem copsWin_iff_forall_valCAt_eq_zero {k : ℕ} [NeZero k] :
    CopsWin X k ↔ ∀ τ, IsAgility τ → valCAt X k τ = 0 := by
  rw [copsWin_def]
  constructor
  · intro h τ hτ
    exact le_antisymm ((le_valC_of_agility hτ).trans h.le) (valCAt_nonneg τ)
  · intro h
    exact le_antisymm (valC_le_iff.2 fun τ hτ ↦ (h τ hτ).le) valC_nonneg

/-- If `valR X k = 0`, then `k` cops win the game (`CopsWin X k`). -/
theorem copsWin_of_valR_eq_zero {k : ℕ} [NeZero k] (h : valR X k = 0) : CopsWin X k :=
  le_antisymm (valC_le_valR.trans h.le) valC_nonneg

/-- If `0 < valC X k`, then the robber wins the game (`RobberWins X k`). -/
theorem robberWins_of_valC_pos {k : ℕ} [NeZero k] (h : 0 < valC X k) : RobberWins X k :=
  lt_of_lt_of_le h valC_le_valR

/-- Monotonicity of `CopsWin` in the number of cops `k`. -/
theorem CopsWin.mono {k k' : ℕ} [NeZero k] [NeZero k'] (hkk' : k ≤ k') (h : CopsWin X k) :
    CopsWin X k' :=
  le_antisymm ((valC_antitone_of_le hkk').trans h.le) valC_nonneg

/-- If `k` cops can always catch the robber, then `valR X k = 0`. -/
theorem valR_eq_zero_of_copsAlwaysCatch {k : ℕ} [NeZero k] (h : CopsAlwaysCatch X k) :
    valR X k = 0 := by
  refine le_antisymm (valR_le_iff.2 fun τ hτ ↦ ?_) valR_nonneg
  obtain ⟨q, hq⟩ := h τ hτ
  exact valRAt_le_of_strategy q fun s ↦ (gameOutcome_eq_zero_of_copsCatch (hq s)).le

/-- If `k` cops can always catch the robber, then `k` cops win the game (`CopsWin X k`). -/
theorem CopsAlwaysCatch.copsWin {k : ℕ} [NeZero k] (h : CopsAlwaysCatch X k) : CopsWin X k :=
  copsWin_of_valR_eq_zero (valR_eq_zero_of_copsAlwaysCatch h)

end CompactNonempty

end Predicates

section CopRelocation

variable {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]

/-- Cop relocation strategy that moves along geodesics towards a desired initial cop tuple
`cTarget` while the current step length satisfies `τ₀ > threshold`, and plays `qTarget` once
`τ₀ ≤ threshold`. When the agility `τ` is strictly decreasing and `N` satisfies
`diam univ ≤ partialSum τ N` with `threshold = τ N`, every trajectory reaches `cTarget` at step
`N` and follows `qTarget` thereafter. -/
noncomputable def copRelocStrategy {k : ℕ} (cTarget : Fin k → X) (threshold : ℝ)
    (qTarget : CopStrategy X k) : CopStrategy X k where
  move r' c σ :=
    let := Classical.propDecidable
    if threshold < σ 0 then fun i ↦ geodesicStep (c i) (cTarget i) (σ 0)
    else qTarget.move r' c σ
  dist_move_le r' c σ hσ i := by
    dsimp only
    split_ifs
    · exact dist_geodesicStep_left hσ
    · exact qTarget.dist_move_le r' c σ hσ i

/-- Under a strictly decreasing agility `τ` and `N` with `Metric.diam univ ≤ partialSum τ N`,
`copRelocStrategy cTarget (τ N) qTarget` brings the cops from any initial `(r₀, c₀)` to
`cTarget` at step `N` and follows `qTarget` from `(r^N, cTarget)` with agility `shift^[N] τ` at
all later steps. -/
theorem copRelocStrategy_trajectory [CompactSpace X] {k : ℕ}
    (cTarget : Fin k → X) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ)
    {N : ℕ} (hN : Metric.diam (Set.univ : Set X) ≤ partialSum τ N)
    (qTarget : CopStrategy X k) (r₀ : X) (c₀ : Fin k → X) (s : RobberMoveStrategy X k) :
    let q := copRelocStrategy cTarget (τ N) qTarget
    (trajectory r₀ c₀ τ s q N).2 = cTarget ∧
      ∀ m : ℕ, trajectory r₀ c₀ τ s q (N + m) =
        trajectory (trajectory r₀ c₀ τ s q N).1 cTarget (shift^[N] τ) s qTarget m := by
  let q := copRelocStrategy cTarget (τ N) qTarget
  have hlt : ∀ n < N, τ N < (shift^[n] τ) 0 := fun n hn ↦ by
    simpa [shift_iterate] using hτ.strictAnti hn
  have hge : ∀ m : ℕ, ¬ τ N < (shift^[N + m] τ) 0 := fun m ↦ by
    have hle : τ (N + m) ≤ τ N := hτ.strictAnti.antitone (Nat.le_add_right N m)
    simpa [shift_iterate] using hle
  have hcN : (trajectory r₀ c₀ τ s q N).2 = cTarget := by
    funext i
    have hstep : ∀ n < N, (trajectory r₀ c₀ τ s q (n + 1)).2 i =
        geodesicStep ((trajectory r₀ c₀ τ s q n).2 i) (cTarget i) (τ n) := fun n hn ↦ by
      rw [trajectory_succ]
      dsimp only [q, copRelocStrategy]
      rw [ite_eq_left (hlt n hn)]
      simp [shift_iterate]
    have hdist_le := dist_geodesicStep_iterate_le (cTarget i) hτ.isAgility.nonneg
      (fun n ↦ (trajectory r₀ c₀ τ s q n).2 i) hstep (le_refl N)
    simp only [trajectory_zero] at hdist_le
    have hdiam : dist (c₀ i) (cTarget i) ≤ Metric.diam (Set.univ : Set X) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
    have hzero : dist ((trajectory r₀ c₀ τ s q N).2 i) (cTarget i) ≤ 0 :=
      hdist_le.trans (max_le (le_refl 0) (by linarith))
    exact dist_eq_zero.mp (le_antisymm hzero dist_nonneg)
  refine ⟨hcN, fun m ↦ ?_⟩
  induction m with
  | zero => exact Prod.ext rfl hcN
  | succ m ih =>
    rw [← Nat.add_assoc, trajectory_succ, trajectory_succ, ih]
    dsimp only [q, copRelocStrategy]
    rw [ite_eq_right (hge m), Nat.add_comm N m, Function.iterate_add_apply]

/-- Bound on `gameOutcomeFrom` under `copRelocStrategy` for a strictly decreasing agility. -/
theorem gameOutcomeFrom_copRelocStrategy_le [CompactSpace X] {k : ℕ} [NeZero k]
    (cTarget : Fin k → X) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ)
    {N : ℕ} (hN : Metric.diam (Set.univ : Set X) ≤ partialSum τ N)
    (qTarget : CopStrategy X k) (r₀ : X) (c₀ : Fin k → X) (s : RobberMoveStrategy X k) :
    gameOutcomeFrom r₀ c₀ τ s (copRelocStrategy cTarget (τ N) qTarget) ≤
      gameOutcomeFrom (trajectory r₀ c₀ τ s (copRelocStrategy cTarget (τ N) qTarget) N).1
        cTarget (shift^[N] τ) s qTarget := by
  obtain ⟨_, htraj⟩ := copRelocStrategy_trajectory cTarget hτ hN qTarget r₀ c₀ s
  refine le_gameOutcomeFrom_iff.2 fun m ↦ ?_
  rw [← htraj m]
  exact gameOutcomeFrom_le_step r₀ c₀ τ s (copRelocStrategy cTarget (τ N) qTarget) (N + m)

/-- **Traditional initial-placement upper bound**: for any strictly decreasing agility `τ`, any
desired cop starting tuple `cTarget`, and any `N` with `diam univ ≤ partialSum τ N`,
`valRAt X k τ` is at most the value when the cops start at `cTarget` with shifted agility
`shift^[N] τ`. -/
theorem valRAt_le_fixedCops_shift [CompactSpace X] [Nonempty X] {k : ℕ} [NeZero k]
    (cTarget : Fin k → X) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ)
    {N : ℕ} (hN : Metric.diam (Set.univ : Set X) ≤ partialSum τ N) :
    valRAt X k τ ≤
      ⨅ qTarget : CopStrategy X k, ⨆ r₀ : X, ⨆ s : RobberMoveStrategy X k,
        gameOutcomeFrom r₀ cTarget (shift^[N] τ) s qTarget := by
  refine le_ciInf fun qTarget ↦ ?_
  refine valRAt_le_of_strategy (copRelocStrategy cTarget (τ N) qTarget) fun s ↦ ?_
  have h1 := gameOutcomeFrom_copRelocStrategy_le cTarget hτ hN qTarget s.initR s.initC s.moveStrat
  have hbddR : ∀ r₀ : X, BddAbove (Set.range fun sM : RobberMoveStrategy X k ↦
      gameOutcomeFrom r₀ cTarget (shift^[N] τ) sM qTarget) := fun r₀ ↦
    ⟨Metric.diam (Set.univ : Set X),
      Set.forall_mem_range.2 fun sM ↦ gameOutcomeFrom_le_diam r₀ cTarget (shift^[N] τ) sM qTarget⟩
  have hbddAll : BddAbove (Set.range fun r₀ : X ↦
      ⨆ sM : RobberMoveStrategy X k, gameOutcomeFrom r₀ cTarget (shift^[N] τ) sM qTarget) :=
    ⟨Metric.diam (Set.univ : Set X), Set.forall_mem_range.2 fun r₀ ↦
      ciSup_le fun sM ↦ gameOutcomeFrom_le_diam r₀ cTarget (shift^[N] τ) sM qTarget⟩
  refine h1.trans ?_
  set rN := (trajectory s.initR s.initC τ s.moveStrat (copRelocStrategy cTarget (τ N) qTarget) N).1
  exact (le_ciSup (hbddR rN) s.moveStrat).trans (le_ciSup hbddAll rN)

end CopRelocation

/-- In the opposite direction, for every `cTarget` and every `τ`, the value with cops starting at
`cTarget` is at most `valRAt X k τ`. -/
theorem fixedCops_le_valRAt {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    {k : ℕ} [NeZero k] (cTarget : Fin k → X) (τ : ℕ → ℝ) :
    (⨅ q : CopStrategy X k, ⨆ r₀ : X, ⨆ s : RobberMoveStrategy X k,
      gameOutcomeFrom r₀ cTarget τ s q) ≤ valRAt X k τ := by
  have hbddQ : BddBelow (Set.range fun q : CopStrategy X k ↦
      ⨆ r₀ : X, ⨆ s : RobberMoveStrategy X k, gameOutcomeFrom r₀ cTarget τ s q) :=
    let r₀ : X := Classical.arbitrary X
    ⟨0, Set.forall_mem_range.2 fun q ↦
      (gameOutcomeFrom_nonneg r₀ cTarget τ (RobberMoveStrategy.stay X k) q).trans
        ((le_ciSup (bddAbove_gameOutcomeFrom_robber r₀ cTarget τ q)
          (RobberMoveStrategy.stay X k)).trans
          (le_ciSup ⟨Metric.diam (Set.univ : Set X), Set.forall_mem_range.2 fun r ↦
            ciSup_le fun sM ↦ gameOutcomeFrom_le_diam r cTarget τ sM q⟩ r₀))⟩
  refine le_ciInf fun q ↦ ?_
  refine (ciInf_le hbddQ q).trans ?_
  exact ciSup_le fun r₀ ↦ ciSup_le fun sM ↦
    le_ciSup (bddAbove_gameOutcome_robber τ q) ⟨r₀, cTarget, sM⟩

section CompactnessCoveringBound

/-- **Compactness covering bound**: on any compact nonempty geodesic space, for every `ε > 0`,
there exists `k ≥ 1` such that `k` cops guarantee `\overline{\mathrm{Val}}_R < \varepsilon`. -/
theorem exists_cops_valR_lt {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    [TauCeti.IsGeodesicSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (hk : NeZero k), @valR X _ k hk < ε := by
  classical
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (ε / 2) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x (ε / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    let x₀ : X := Classical.arbitrary X
    have hx₀ : x₀ ∈ ⋃ x ∈ t, Metric.ball x (ε / 2) := ht (Set.mem_univ x₀)
    rw [Set.mem_iUnion₂] at hx₀
    obtain ⟨y, hy, _⟩ := hx₀
    exact ⟨y, hy⟩
  let k : ℕ := t.card
  have hk : NeZero k := ⟨Nat.pos_iff_ne_zero.mp ht_ne.card_pos⟩
  let e : t ≃ Fin k := t.equivFin
  let z : Fin k → X := fun i ↦ (e.symm i).1
  have hz_cov : ∀ x : X, ∃ i : Fin k, dist x (z i) < ε / 2 := by
    intro x
    have hx : x ∈ ⋃ y ∈ t, Metric.ball y (ε / 2) := ht (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    refine ⟨e ⟨y, hy⟩, ?_⟩
    simpa [z, Metric.mem_ball] using hxy
  let q : CopStrategy X k :=
    { move := fun _ c τ i ↦ geodesicStep (c i) (z i) (τ 0)
      dist_move_le := fun _ c τ hτ i ↦ dist_geodesicStep_left hτ }
  have hval : @valR X _ k hk ≤ ε / 2 := by
    refine valR_le_iff.2 fun τ hτ ↦ valRAt_le_of_strategy q fun s ↦ ?_
    obtain ⟨N, hN⟩ := hτ.exists_partialSum_ge (Metric.diam (Set.univ : Set X))
    let rN := (trajectory s.initR s.initC τ s.moveStrat q N).1
    let cN := (trajectory s.initR s.initC τ s.moveStrat q N).2
    obtain ⟨i, hi⟩ := hz_cov rN
    have hci : ∀ n < N, (trajectory s.initR s.initC τ s.moveStrat q (n + 1)).2 i =
        geodesicStep ((trajectory s.initR s.initC τ s.moveStrat q n).2 i) (z i) (τ n) :=
      fun n _ ↦ by
        rw [trajectory_succ]
        simp [q, shift_iterate]
    have hdist_cN : dist (cN i) (z i) ≤ max 0 (dist (s.initC i) (z i) - partialSum τ N) :=
      dist_geodesicStep_iterate_le (z i) hτ.nonneg
        (fun n ↦ (trajectory s.initR s.initC τ s.moveStrat q n).2 i) hci (le_refl N)
    have hdiam : dist (s.initC i) (z i) ≤ Metric.diam (Set.univ : Set X) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
    have hdist0 : dist (cN i) (z i) = 0 :=
      le_antisymm (hdist_cN.trans (max_le (le_refl 0) (by linarith))) dist_nonneg
    calc
      gameOutcome τ s q ≤ copDist rN cN := gameOutcomeFrom_le_step _ _ _ _ _ N
      _ ≤ dist rN (cN i) := copDist_le rN cN i
      _ ≤ dist rN (z i) + dist (z i) (cN i) := dist_triangle rN (z i) (cN i)
      _ = dist rN (z i) := by rw [dist_comm (z i) (cN i), hdist0, add_zero]
      _ ≤ ε / 2 := hi.le
  exact ⟨k, hk, hval.trans_lt (half_lt_self hε)⟩

/-- As the number of cops `k` grows (`k : ℕ+`), `valR X k → 0`. -/
theorem tendsto_valR_atTop_zero {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    [TauCeti.IsGeodesicSpace X] :
    Filter.Tendsto (fun k : ℕ+ ↦ valR X k) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀, hval₀⟩ := exists_cops_valR_lt (X := X) hε
  let k₀' : ℕ+ := ⟨k₀, Nat.pos_of_ne_zero (NeZero.ne k₀)⟩
  refine ⟨k₀', fun k hk ↦ ?_⟩
  have hle : valR X k ≤ @valR X _ k₀ hk₀ := valR_antitone_of_le (k := k₀) (k' := k) hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg valR_nonneg]
  exact hle.trans_lt hval₀

end CompactnessCoveringBound

section CopNumberDefs

/-- The cop number `c(X)` of `X`: the minimum positive integer `k` such that `k` cops win the
game on `X`, or `⊤` (`∞`) if no finite number of cops wins. -/
noncomputable def copNumber (X : Type*) [PseudoMetricSpace X] : ℕ∞ :=
  ⨅ (k : ℕ) (hk : NeZero k) (_ : @CopsWin X _ k hk), (k : ℕ∞)

/-- The strong cop number `c₁(X)` of `X`: the minimum positive integer `k` such that `k` cops
can always catch the robber on `X`, or `⊤` (`∞`) if no such `k` exists. -/
noncomputable def strongCopNumber (X : Type*) [PseudoMetricSpace X] : ℕ∞ :=
  ⨅ (k : ℕ) (_ : NeZero k) (_ : CopsAlwaysCatch X k), (k : ℕ∞)

lemma copNumber_def (X : Type*) [PseudoMetricSpace X] :
    copNumber X = ⨅ (k : ℕ) (hk : NeZero k) (_ : @CopsWin X _ k hk), (k : ℕ∞) := rfl

lemma strongCopNumber_def (X : Type*) [PseudoMetricSpace X] :
    strongCopNumber X = ⨅ (k : ℕ) (_ : NeZero k) (_ : CopsAlwaysCatch X k), (k : ℕ∞) := rfl

/-- Every space has cop number at least `1`. -/
theorem one_le_copNumber (X : Type*) [PseudoMetricSpace X] : (1 : ℕ∞) ≤ copNumber X := by
  refine le_iInf fun k ↦ le_iInf fun hk ↦ le_iInf fun _ ↦ ?_
  exact_mod_cast Nat.pos_of_ne_zero hk.ne

/-- Every space has strong cop number at least `1`. -/
theorem one_le_strongCopNumber (X : Type*) [PseudoMetricSpace X] :
    (1 : ℕ∞) ≤ strongCopNumber X := by
  refine le_iInf fun k ↦ le_iInf fun hk ↦ le_iInf fun _ ↦ ?_
  exact_mod_cast Nat.pos_of_ne_zero hk.ne

variable {X : Type*} [PseudoMetricSpace X]

/-- If `k` cops win on `X`, then `copNumber X ≤ k`. -/
theorem copNumber_le_of_copsWin {k : ℕ} [hk : NeZero k] (h : CopsWin X k) :
    copNumber X ≤ k :=
  (iInf₂_le k hk).trans (iInf_le _ h)

/-- If `k` cops can always catch the robber on `X`, then `strongCopNumber X ≤ k`. -/
theorem strongCopNumber_le_of_copsAlwaysCatch {k : ℕ} [hk : NeZero k] (h : CopsAlwaysCatch X k) :
    strongCopNumber X ≤ k :=
  (iInf₂_le k hk).trans (iInf_le _ h)

theorem le_copNumber_of_forall {n : ℕ∞}
    (h : ∀ (k : ℕ) (hk : NeZero k), @CopsWin X _ k hk → n ≤ (k : ℕ∞)) :
    n ≤ copNumber X :=
  le_iInf fun k ↦ le_iInf fun hk ↦ le_iInf fun hw ↦ h k hk hw

theorem le_strongCopNumber_of_forall {n : ℕ∞}
    (h : ∀ (k : ℕ) (_ : NeZero k), CopsAlwaysCatch X k → n ≤ (k : ℕ∞)) :
    n ≤ strongCopNumber X :=
  le_iInf fun k ↦ le_iInf fun hk ↦ le_iInf fun hc ↦ h k hk hc

theorem copNumber_eq_top_iff :
    copNumber X = ⊤ ↔ ∀ (k : ℕ) (hk : NeZero k), ¬ @CopsWin X _ k hk := by
  simp only [copNumber_def, iInf_eq_top, ENat.natCast_ne_top, imp_false]

theorem strongCopNumber_eq_top_iff :
    strongCopNumber X = ⊤ ↔ ∀ (k : ℕ) (_ : NeZero k), ¬ CopsAlwaysCatch X k := by
  simp only [strongCopNumber_def, iInf_eq_top, ENat.natCast_ne_top, imp_false]

/-- If `copNumber X = k` for a natural number `k`, then `NeZero k` and `k` cops win on `X`. -/
theorem copsWin_of_copNumber_eq_coe {k : ℕ} (hk_eq : copNumber X = k) :
    ∃ hk : NeZero k, @CopsWin X _ k hk := by
  have hk_pos : 1 ≤ k := by
    have h1 : (1 : ℕ∞) ≤ (k : ℕ∞) := hk_eq ▸ one_le_copNumber X
    exact_mod_cast h1
  have hk : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk_pos⟩
  refine ⟨hk, ?_⟩
  by_contra hnot
  have hle : (k + 1 : ℕ∞) ≤ copNumber X := by
    refine le_copNumber_of_forall fun m hm hwin ↦ ?_
    have hm_ne : m ≠ k := fun heq ↦ hnot (heq ▸ hwin)
    have hkm : (k : ℕ∞) ≤ m := hk_eq ▸ copNumber_le_of_copsWin hwin
    have hkm_nat : k ≤ m := by exact_mod_cast hkm
    have hlt : k + 1 ≤ m := Nat.lt_of_le_of_ne hkm_nat hm_ne.symm
    exact_mod_cast hlt
  rw [hk_eq] at hle
  have hnat : k + 1 ≤ k := by exact_mod_cast hle
  omega

/-- If `strongCopNumber X = k` for a natural number `k`, then `CopsAlwaysCatch X k`. -/
theorem copsAlwaysCatch_of_strongCopNumber_eq_coe {k : ℕ} (hk_eq : strongCopNumber X = k) :
    CopsAlwaysCatch X k := by
  by_contra hnot
  have hle : (k + 1 : ℕ∞) ≤ strongCopNumber X := by
    refine le_strongCopNumber_of_forall fun m _ hcatch ↦ ?_
    have hm_ne : m ≠ k := fun heq ↦ hnot (heq ▸ hcatch)
    have hkm : (k : ℕ∞) ≤ m := hk_eq ▸ strongCopNumber_le_of_copsAlwaysCatch hcatch
    have hkm_nat : k ≤ m := by exact_mod_cast hkm
    have hlt : k + 1 ≤ m := Nat.lt_of_le_of_ne hkm_nat hm_ne.symm
    exact_mod_cast hlt
  rw [hk_eq] at hle
  have hnat : k + 1 ≤ k := by exact_mod_cast hle
  omega

/-- For every compact nonempty space `X`, `c(X) ≤ c₁(X)`. -/
theorem copNumber_le_strongCopNumber [CompactSpace X] [Nonempty X] :
    copNumber X ≤ strongCopNumber X :=
  le_strongCopNumber_of_forall fun _ _ hcatch ↦ copNumber_le_of_copsWin hcatch.copsWin

/-- If `1` cop wins on `X`, then `copNumber X = 1`. -/
theorem copNumber_eq_one_of_copsWin (h : CopsWin X 1) : copNumber X = 1 :=
  le_antisymm (copNumber_le_of_copsWin h) (one_le_copNumber X)

/-- If `1` cop can always catch the robber on `X`, then `strongCopNumber X = 1`. -/
theorem strongCopNumber_eq_one_of_copsAlwaysCatch (h : CopsAlwaysCatch X 1) :
    strongCopNumber X = 1 :=
  le_antisymm (strongCopNumber_le_of_copsAlwaysCatch h) (one_le_strongCopNumber X)

end CopNumberDefs

section UnitIntervalBenchmark

private noncomputable def unitIntervalStep (c r' : unitInterval) (t : ℝ) : unitInterval :=
  let := Classical.propDecidable
  if ht : t < 0 then c
  else if hreach : |(c : ℝ) - (r' : ℝ)| ≤ t then r'
  else if hlt : (c : ℝ) < (r' : ℝ) then
    ⟨(c : ℝ) + t,
      add_nonneg (unitInterval.nonneg c) (not_lt.mp ht),
      by
        have hgt : t < |(c : ℝ) - (r' : ℝ)| := not_le.mp hreach
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgt
        linarith [unitInterval.le_one r']⟩
  else
    ⟨(c : ℝ) - t,
      by
        have hgt : t < |(c : ℝ) - (r' : ℝ)| := not_le.mp hreach
        rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))] at hgt
        linarith [unitInterval.nonneg r'],
      by linarith [not_lt.mp ht, unitInterval.le_one c]⟩

private lemma dist_unitIntervalStep_le (c r' : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    dist c (unitIntervalStep c r' t) ≤ t := by
  dsimp only [unitIntervalStep]
  rw [dite_eq_right (not_lt.mpr ht)]
  split_ifs with hreach hlt
  · simpa [Subtype.dist_eq, Real.dist_eq] using hreach
  · rw [Subtype.dist_eq, Real.dist_eq]
    simp [abs_of_nonneg ht]
  · rw [Subtype.dist_eq, Real.dist_eq]
    simp [abs_of_nonneg ht]

private noncomputable def unitIntervalCopStrategy : CopStrategy unitInterval 1 where
  move r' c τ _ := unitIntervalStep (c 0) r' (τ 0)
  dist_move_le r' c τ hτ i := by
    rw [Fin.eq_zero i]
    exact dist_unitIntervalStep_le (c 0) r' hτ

/-- One cop can always catch the robber on the unit interval `[0, 1]`. -/
theorem copsAlwaysCatch_unitInterval_one : CopsAlwaysCatch unitInterval 1 := by
  intro τ hτ
  refine ⟨unitIntervalCopStrategy, fun s ↦ ?_⟩
  by_contra hnot
  let r : ℕ → unitInterval :=
    fun n ↦ (trajectory s.initR s.initC τ s.moveStrat unitIntervalCopStrategy n).1
  let c : ℕ → unitInterval :=
    fun n ↦ (trajectory s.initR s.initC τ s.moveStrat unitIntervalCopStrategy n).2 0
  have hne : ∀ n, c n ≠ r n := fun n heq ↦ hnot ⟨n, 0, heq⟩
  have hstep_r : ∀ n, |(r n : ℝ) - (r (n + 1) : ℝ)| ≤ τ n := fun n ↦ by
    simpa [r, Subtype.dist_eq, Real.dist_eq] using trajectory_robber_dist_le s.initR s.initC
      s.moveStrat unitIntervalCopStrategy (hτ.nonneg n) (n := n)
  have hnot_reach : ∀ n, τ n < |(c n : ℝ) - (r (n + 1) : ℝ)| := fun n ↦ by
    by_contra hle
    have hreach : |(c n : ℝ) - (r (n + 1) : ℝ)| ≤ τ n := not_lt.mp hle
    have hcatch : c (n + 1) = r (n + 1) := by
      change unitIntervalStep (c n) (r (n + 1)) ((shift^[n] τ) 0) = r (n + 1)
      rw [show (shift^[n] τ) 0 = τ n by simp [shift_iterate]]
      dsimp only [unitIntervalStep]
      rw [dite_eq_right (not_lt.mpr (hτ.nonneg n)), dite_eq_left hreach]
    exact hne (n + 1) hcatch
  rcases lt_trichotomy (c 0 : ℝ) (r 0 : ℝ) with hlt | heq | hgt
  · have hinv : ∀ n, (c n : ℝ) < (r n : ℝ) ∧ (c n : ℝ) = (c 0 : ℝ) + partialSum τ n := by
      intro n; induction n with
      | zero => simp [hlt]
      | succ n ih =>
        have hr_ge : (r n : ℝ) - τ n ≤ (r (n + 1) : ℝ) := by
          linarith [(abs_sub_le_iff.mp (hstep_r n)).1]
        have hcr : (c n : ℝ) < (r (n + 1) : ℝ) := by
          rcases lt_or_ge (c n : ℝ) (r (n + 1) : ℝ) with h | h
          · exact h
          · have hnr := hnot_reach n; rw [abs_of_nonneg (sub_nonneg.mpr h)] at hnr; linarith [ih.1]
        have hcn1 : (c (n + 1) : ℝ) = (c n : ℝ) + τ n := by
          change (unitIntervalStep (c n) (r (n + 1)) ((shift^[n] τ) 0) : ℝ) = (c n : ℝ) + τ n
          rw [show (shift^[n] τ) 0 = τ n by simp [shift_iterate]]; dsimp only [unitIntervalStep]
          rw [dite_eq_right (not_lt.mpr (hτ.nonneg n)),
            dite_eq_right (not_le.mpr (hnot_reach n)), dite_eq_left hcr]
        have hgt' : τ n < (r (n + 1) : ℝ) - (c n : ℝ) := by
          have hnr := hnot_reach n; rwa [abs_of_neg (sub_neg.mpr hcr), neg_sub] at hnr
        exact ⟨by linarith, by rw [hcn1, ih.2, partialSum_succ]; ring⟩
    obtain ⟨N, hN⟩ := hτ.exists_partialSum_ge 2
    have hlt1 : (c 0 : ℝ) + partialSum τ N < (r N : ℝ) := by rw [← (hinv N).2]; exact (hinv N).1
    linarith [unitInterval.nonneg (c 0), unitInterval.le_one (r N)]
  · exact absurd (Subtype.ext heq) (hne 0)
  · have hinv : ∀ n, (r n : ℝ) < (c n : ℝ) ∧ (c n : ℝ) = (c 0 : ℝ) - partialSum τ n := by
      intro n; induction n with
      | zero => simp [hgt]
      | succ n ih =>
        have hr_le : (r (n + 1) : ℝ) ≤ (r n : ℝ) + τ n := by
          linarith [(abs_sub_le_iff.mp (hstep_r n)).2]
        have hrc : (r (n + 1) : ℝ) < (c n : ℝ) := by
          rcases lt_or_ge (r (n + 1) : ℝ) (c n : ℝ) with h | h
          · exact h
          · have hnr := hnot_reach n
            rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hnr; linarith [ih.1]
        have hcn1 : (c (n + 1) : ℝ) = (c n : ℝ) - τ n := by
          change (unitIntervalStep (c n) (r (n + 1)) ((shift^[n] τ) 0) : ℝ) = (c n : ℝ) - τ n
          rw [show (shift^[n] τ) 0 = τ n by simp [shift_iterate]]; dsimp only [unitIntervalStep]
          rw [dite_eq_right (not_lt.mpr (hτ.nonneg n)),
            dite_eq_right (not_le.mpr (hnot_reach n)), dite_eq_right (not_lt.mpr hrc.le)]
        have hgt' : τ n < (c n : ℝ) - (r (n + 1) : ℝ) := by
          have hnr := hnot_reach n; rwa [abs_of_nonneg (sub_nonneg.mpr hrc.le)] at hnr
        exact ⟨by linarith, by rw [hcn1, ih.2, partialSum_succ]; ring⟩
    obtain ⟨N, hN⟩ := hτ.exists_partialSum_ge 2
    have hlt1 : (r N : ℝ) < (c 0 : ℝ) - partialSum τ N := by rw [← (hinv N).2]; exact (hinv N).1
    linarith [unitInterval.nonneg (r N), unitInterval.le_one (c 0)]

/-- The strong cop number of `[0, 1]` is `1`. -/
theorem strongCopNumber_unitInterval : strongCopNumber unitInterval = 1 :=
  strongCopNumber_eq_one_of_copsAlwaysCatch copsAlwaysCatch_unitInterval_one

/-- The cop number of `[0, 1]` is `1`. -/
theorem copNumber_unitInterval : copNumber unitInterval = 1 :=
  copNumber_eq_one_of_copsWin copsAlwaysCatch_unitInterval_one.copsWin

end UnitIntervalBenchmark

end WinningAndCopNumbers

end Papers.arxiv_2112_03018

end
