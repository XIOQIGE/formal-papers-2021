module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Zhou, "Multiagent based state
   transition algorithm for global optimization", arXiv:2103.03497v1,
   https://arxiv.org/abs/2103.03497. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_03497.Basic
public import Papers.arxiv_2103_03497.Operators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max

/-!
# Leader-Follower Multiagent Dynamics and the MASTA Algorithm

This module formalizes Sections III.C–III.D of Xiaojun Zhou, *Multiagent based state transition
algorithm for global optimization* (`arXiv:2103.03497v1`): leader-follower population selection,
greedy state-transition candidate sampling (`SE` candidate solutions per agent) using the basic
STA operators and the normalized rotation transformation, the $CF$-iteration communication loop,
exponential parameter decay (`expDecayParam`) for alleviating premature convergence, the stagnation
stopping criterion, full MASTA generation dynamics, and concrete non-vacuous intended-domain
examples on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.«arxiv-2103.03497».bestAgentIndex`, `bestAgent`, `bestFitness`: incumbent leader
  selection (`gbest`) from a nonempty finite population `Fin N → X`.
* `Papers.«arxiv-2103.03497».greedySelectCandidate`, `greedyCandidatePopStep`,
  `greedyStaRotationPopStep`, `greedyMastaRotationPopStep`: greedy $SE$-sample candidate selection
  updating each agent only on strict/weak improvement, instantiated on `Basic.staRotationOp` and
  `Operators.rotationStep`, with unconditional `bestFitness` non-increase.
* `Papers.«arxiv-2103.03497».mastaCommStep`, `mastaCommLoop`,
  `tendsto_mastaCommLoop_exam_fixed`, and `tendsto_mastaCommLoop_exam_varying`: multiagent
  communication update, $CF$-fold communication iteration preserving or improving best fitness,
  and dynamic-leader population convergence for Examples 1–2.
* `Papers.«arxiv-2103.03497».expDecayParam`, `stagnantCount`, and `hasNoImprovementAfter`:
  exponential decay schedule `α_0 / b^t` (`b = 2` in Section IV.B) and stagnation stopping
  predicate.
* `Papers.«arxiv-2103.03497».mastaGenerationStep`, `mastaTrajectory`,
  `antitone_bestFitness_mastaTrajectory`, and `tendsto_bestFitness_mastaTrajectory`: concrete
  multi-generation MASTA trajectory combining greedy normalized-rotation STA sampling scaled by
  `expDecayParam` with $CF$ inner communication steps, and unconditional monotone best-fitness
  convergence.
* `Papers.«arxiv-2103.03497».MASTAState`, `mastaStagnationStep`,
  `mastaStagnationTrajectory`, `antitone_bestFitness_mastaStagnationTrajectory`,
  `tendsto_bestFitness_mastaStagnationTrajectory`, and
  `tendsto_alpha_mastaStagnationTrajectory_zero_of_no_improvement`: stagnation-triggered
  parameter decay MASTA trajectory faithfully modeling Section III.C.1 (`MASTA.tex:896–898`).
* `Papers.«arxiv-2103.03497».examNonOptimalPop`,
  `mastaTrajectory_examNonOptimalPop_strict_improve`, and
  `mastaStagnationTrajectory_examNonOptimalPop_strict_improve`: concrete non-optimal initial
  population (`bestFitness = 1 > 0`) on `EuclideanSpace ℝ (Fin 2)` achieving strict best-fitness
  descent under both schedules with `CF = 50`.

## Source correspondence

* `MASTA.tex` (`arXiv:2103.03497v1`, Section II.A candidate sampling `MASTA.tex:542`,
  Section III.A.1–2 Examples 1–2 lines 628–678, Section III.C lines 892–901,
  Section III.D flowchart lines 902–913, and Section IV.B parameter decay `MASTA.tex:1421`).

## Formalization notes

* None in Sections III.C–III.D.
-/

public section

noncomputable section

open Filter

open scoped Topology

namespace Papers.arxiv_2103_03497

section LeaderSelection

variable {X : Type*}

/-- Index of an agent with minimum objective value in a nonempty population `pop : Fin N → X`
(choosing the canonical smallest index among minimizers). -/
def bestAgentIndex {N : ℕ} [NeZero N] (f : X → ℝ) (pop : Fin N → X) : Fin N :=
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin N)),
      ∀ j ∈ (Finset.univ : Finset (Fin N)), f (pop i) ≤ f (pop j) :=
    Finset.exists_min_image Finset.univ (fun j ↦ f (pop j)) Finset.univ_nonempty
  Finset.min'
    (Finset.univ.filter fun i : Fin N ↦ ∀ j : Fin N, f (pop i) ≤ f (pop j))
    (by
      obtain ⟨i, _, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩)

/-- `bestAgentIndex f pop` achieves the minimum objective value across the population. -/
theorem bestAgentIndex_le {N : ℕ} [NeZero N] (f : X → ℝ) (pop : Fin N → X) (j : Fin N) :
    f (pop (bestAgentIndex f pop)) ≤ f (pop j) := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun i : Fin N ↦ ∀ k : Fin N, f (pop i) ≤ f (pop k))
    (by
      obtain ⟨i, _, hi⟩ :=
        Finset.exists_min_image Finset.univ (fun k ↦ f (pop k)) Finset.univ_nonempty
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k ↦ hi k (Finset.mem_univ k)⟩⟩)
  exact (Finset.mem_filter.mp hmem).2 j

/-- Incumbent best agent (`Best` / `gbest`) in a nonempty population `pop : Fin N → X`. -/
def bestAgent {N : ℕ} [NeZero N] (f : X → ℝ) (pop : Fin N → X) : X :=
  pop (bestAgentIndex f pop)

theorem bestAgent_def {N : ℕ} [NeZero N] (f : X → ℝ) (pop : Fin N → X) :
    bestAgent f pop = pop (bestAgentIndex f pop) := by
  rw [bestAgent]

/-- Fitness value `f (bestAgent f pop)` of the incumbent leader. -/
def bestFitness {N : ℕ} [NeZero N] (f : X → ℝ) (pop : Fin N → X) : ℝ :=
  f (bestAgent f pop)

theorem bestFitness_def {N : ℕ} [NeZero N] (f : X → ℝ) (pop : Fin N → X) :
    bestFitness f pop = f (bestAgent f pop) := by
  rw [bestFitness]

/-- Every agent in `pop` has fitness at least `bestFitness f pop`. -/
theorem bestFitness_le {N : ℕ} [NeZero N] (f : X → ℝ) (pop : Fin N → X) (i : Fin N) :
    bestFitness f pop ≤ f (pop i) := by
  rw [bestFitness_def, bestAgent_def]
  exact bestAgentIndex_le f pop i

/-- Replacing an incumbent best point with a strictly or weakly better candidate cannot worsen
`bestFitness`. -/
theorem bestFitness_le_of_exists_le {N : ℕ} [NeZero N] (f : X → ℝ) (pop : Fin N → X)
    {y : X} (hy : ∃ i : Fin N, f (pop i) ≤ f y) :
    bestFitness f pop ≤ f y := by
  obtain ⟨i, hi⟩ := hy
  exact (bestFitness_le f pop i).trans hi

/-- If a global minimizer `xStar` of `f` is present in `pop`, then `bestFitness f pop = f xStar`. -/
theorem bestFitness_eq_of_isMinOn {N : ℕ} [NeZero N] {f : X → ℝ} {xStar : X}
    (hmin : IsMinOn f Set.univ xStar) {pop : Fin N → X} (hmem : ∃ i : Fin N, pop i = xStar) :
    bestFitness f pop = f xStar := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, rfl⟩ := hmem
    exact bestFitness_le f pop i
  · rw [bestFitness_def]
    exact hmin (Set.mem_univ _)

/-- Greedy candidate selection for a single individual (`MASTA.tex:542`): compares the current
state `x` against `SE` sampled candidate states `cand : Fin SE → X` by bundling `(0 : Fin (SE + 1))`
as `x` and `s.succ` as `cand s`, returning a state with minimum objective value. -/
def greedySelectCandidate {SE : ℕ} (f : X → ℝ) (x : X) (cand : Fin SE → X) : X :=
  bestAgent f (Fin.cases x cand)

theorem greedySelectCandidate_def {SE : ℕ} (f : X → ℝ) (x : X) (cand : Fin SE → X) :
    greedySelectCandidate f x cand = bestAgent f (Fin.cases x cand) := by
  rw [greedySelectCandidate]

/-- Greedy selection never worsens an individual's objective value (`f x' ≤ f x`). -/
theorem apply_greedySelectCandidate_le_self {SE : ℕ} (f : X → ℝ) (x : X) (cand : Fin SE → X) :
    f (greedySelectCandidate f x cand) ≤ f x := by
  rw [greedySelectCandidate_def, ← bestFitness_def f (Fin.cases x cand)]
  simpa using bestFitness_le f (Fin.cases x cand) 0

/-- Greedy selection achieves objective value at most that of every sampled candidate `cand s`. -/
theorem apply_greedySelectCandidate_le_cand {SE : ℕ} (f : X → ℝ) (x : X) (cand : Fin SE → X)
    (s : Fin SE) :
    f (greedySelectCandidate f x cand) ≤ f (cand s) := by
  rw [greedySelectCandidate_def, ← bestFitness_def f (Fin.cases x cand)]
  simpa using bestFitness_le f (Fin.cases x cand) s.succ

/-- Population-level greedy state-transition step: each agent `i` evaluates `SE` candidate states
`cands pop i` and retains a state minimizing `f` among `pop i` and its `SE` candidates. -/
def greedyCandidatePopStep {N SE : ℕ} (f : X → ℝ)
    (cands : (Fin N → X) → Fin N → Fin SE → X) (pop : Fin N → X) : Fin N → X :=
  fun i ↦ greedySelectCandidate f (pop i) (cands pop i)

theorem greedyCandidatePopStep_apply {N SE : ℕ} (f : X → ℝ)
    (cands : (Fin N → X) → Fin N → Fin SE → X) (pop : Fin N → X) (i : Fin N) :
    greedyCandidatePopStep f cands pop i = greedySelectCandidate f (pop i) (cands pop i) := by
  rw [greedyCandidatePopStep]

/-- Every greedy candidate-sampling population step unconditionally preserves or improves the
population's best fitness (`bestFitness`). -/
theorem bestFitness_greedyCandidatePopStep_le {N SE : ℕ} [NeZero N] (f : X → ℝ)
    (cands : (Fin N → X) → Fin N → Fin SE → X) (pop : Fin N → X) :
    bestFitness f (greedyCandidatePopStep f cands pop) ≤ bestFitness f pop := by
  calc
    bestFitness f (greedyCandidatePopStep f cands pop)
      ≤ f (greedyCandidatePopStep f cands pop (bestAgentIndex f pop)) :=
        bestFitness_le f (greedyCandidatePopStep f cands pop) (bestAgentIndex f pop)
    _ ≤ f (pop (bestAgentIndex f pop)) := by
        rw [greedyCandidatePopStep_apply]
        exact apply_greedySelectCandidate_le_self f _ _
    _ = bestFitness f pop := by
        rw [bestFitness_def, bestAgent_def]

end LeaderSelection

section ConcreteSTAOperators

/-- Population-level greedy basic-STA rotation step (`MASTA.tex:542, 565`), generating `SE`
candidate states per agent via `staRotationOp α (R i s) (pop i)`. -/
def greedyStaRotationPopStep {n N SE : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin n)) : Fin N → EuclideanSpace ℝ (Fin n) :=
  greedyCandidatePopStep f (fun p i s ↦ staRotationOp α (R i s) (p i)) pop

theorem greedyStaRotationPopStep_def {n N SE : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin n)) :
    greedyStaRotationPopStep f α R pop =
      greedyCandidatePopStep f (fun p i s ↦ staRotationOp α (R i s) (p i)) pop := by
  rw [greedyStaRotationPopStep]

theorem bestFitness_greedyStaRotationPopStep_le {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin n)) :
    bestFitness f (greedyStaRotationPopStep f α R pop) ≤ bestFitness f pop := by
  rw [greedyStaRotationPopStep_def]
  exact bestFitness_greedyCandidatePopStep_le f _ pop

/-- Population-level greedy normalized-rotation STA step focused in Section III.C
(`MASTA.tex:894, 903`): each agent `i` samples `SE` candidate solutions around the incumbent
leader `bestAgent f pop` via `rotationStep α (R i s) (pop i) (bestAgent f pop)`. -/
def greedyMastaRotationPopStep {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℝ) (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin n)) : Fin N → EuclideanSpace ℝ (Fin n) :=
  greedyCandidatePopStep f (fun p i s ↦ rotationStep α (R i s) (p i) (bestAgent f p)) pop

theorem greedyMastaRotationPopStep_def {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin n)) :
    greedyMastaRotationPopStep f α R pop =
      greedyCandidatePopStep f (fun p i s ↦ rotationStep α (R i s) (p i) (bestAgent f p)) pop := by
  rw [greedyMastaRotationPopStep]

theorem bestFitness_greedyMastaRotationPopStep_le {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin n)) :
    bestFitness f (greedyMastaRotationPopStep f α R pop) ≤ bestFitness f pop := by
  rw [greedyMastaRotationPopStep_def]
  exact bestFitness_greedyCandidatePopStep_le f _ pop

/-- If candidate `(i, s)` improves strictly or weakly upon some threshold `v`, then
`bestFitness` after `greedyMastaRotationPopStep` is at most `v`. -/
theorem bestFitness_greedyMastaRotationPopStep_le_cand {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) (s : Fin SE) :
    bestFitness f (greedyMastaRotationPopStep f α R pop) ≤
      f (rotationStep α (R i s) (pop i) (bestAgent f pop)) := by
  calc
    bestFitness f (greedyMastaRotationPopStep f α R pop)
      ≤ f (greedyMastaRotationPopStep f α R pop i) :=
        bestFitness_le f (greedyMastaRotationPopStep f α R pop) i
    _ ≤ f (rotationStep α (R i s) (pop i) (bestAgent f pop)) := by
        rw [greedyMastaRotationPopStep_def, greedyCandidatePopStep_apply]
        exact apply_greedySelectCandidate_le_cand f (pop i) _ s

end ConcreteSTAOperators

section CommunicationAndDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One leader-follower communication step: the leader `best = bestAgent f pop` stays fixed
at its index `iBest = bestAgentIndex f pop`, while every other agent `i ≠ iBest` updates via
`η i • pop i + (1 - η i) • best`. -/
def mastaCommStep {N : ℕ} [NeZero N] (f : E → ℝ) (η : Fin N → ℝ) (pop : Fin N → E) :
    Fin N → E :=
  fun i ↦ if i = bestAgentIndex f pop then pop i
    else η i • pop i + (1 - η i) • bestAgent f pop

theorem mastaCommStep_apply_best {N : ℕ} [NeZero N] (f : E → ℝ) (η : Fin N → ℝ)
    (pop : Fin N → E) :
    mastaCommStep f η pop (bestAgentIndex f pop) = bestAgent f pop := by
  rw [mastaCommStep]
  simp [bestAgent_def]

theorem mastaCommStep_apply_of_ne {N : ℕ} [NeZero N] (f : E → ℝ) (η : Fin N → ℝ)
    (pop : Fin N → E) {i : Fin N} (hi : i ≠ bestAgentIndex f pop) :
    mastaCommStep f η pop i = η i • pop i + (1 - η i) • bestAgent f pop := by
  rw [mastaCommStep]
  simp [hi]

/-- One communication step never worsens the population's best fitness because the incumbent
leader remains in the population. -/
theorem bestFitness_mastaCommStep_le {N : ℕ} [NeZero N] (f : E → ℝ) (η : Fin N → ℝ)
    (pop : Fin N → E) :
    bestFitness f (mastaCommStep f η pop) ≤ bestFitness f pop := by
  calc
    bestFitness f (mastaCommStep f η pop)
      ≤ f (mastaCommStep f η pop (bestAgentIndex f pop)) :=
        bestFitness_le f (mastaCommStep f η pop) (bestAgentIndex f pop)
    _ = bestFitness f pop := by
        rw [mastaCommStep_apply_best, bestFitness_def]

/-- `CF`-fold inner communication loop of MASTA (`MASTA.tex`, Section III.D). -/
def mastaCommLoop {N : ℕ} [NeZero N] (f : E → ℝ) (η : ℕ → Fin N → ℝ) :
    ℕ → (Fin N → E) → (Fin N → E)
  | 0, pop => pop
  | cf + 1, pop => mastaCommStep f (η cf) (mastaCommLoop f η cf pop)

@[simp]
theorem mastaCommLoop_zero {N : ℕ} [NeZero N] (f : E → ℝ) (η : ℕ → Fin N → ℝ)
    (pop : Fin N → E) :
    mastaCommLoop f η 0 pop = pop := by
  rw [mastaCommLoop]

@[simp]
theorem mastaCommLoop_succ {N : ℕ} [NeZero N] (f : E → ℝ) (η : ℕ → Fin N → ℝ)
    (cf : ℕ) (pop : Fin N → E) :
    mastaCommLoop f η (cf + 1) pop =
      mastaCommStep f (η cf) (mastaCommLoop f η cf pop) := by
  rw [mastaCommLoop]

/-- Best fitness is monotone non-increasing across all `CF` inner communication iterations. -/
theorem bestFitness_mastaCommLoop_le {N : ℕ} [NeZero N] (f : E → ℝ) (η : ℕ → Fin N → ℝ)
    (cf : ℕ) (pop : Fin N → E) :
    bestFitness f (mastaCommLoop f η cf pop) ≤ bestFitness f pop := by
  induction cf with
  | zero => rw [mastaCommLoop_zero]
  | succ cf ih =>
      rw [mastaCommLoop_succ]
      exact (bestFitness_mastaCommStep_le f (η cf) _).trans ih

/-- Exponential parameter decay schedule `α_0 / b^t` (`MASTA.tex`, Section III.C.1 &
Section IV.B, where `b = 2` is used). -/
def expDecayParam (α₀ b : ℝ) (t : ℕ) : ℝ :=
  α₀ / (b ^ t)

theorem expDecayParam_def (α₀ b : ℝ) (t : ℕ) :
    expDecayParam α₀ b t = α₀ / (b ^ t) := by
  rw [expDecayParam]

@[simp]
theorem expDecayParam_zero_right (α₀ b : ℝ) :
    expDecayParam α₀ b 0 = α₀ := by
  rw [expDecayParam_def, pow_zero, div_one]

theorem expDecayParam_pos {α₀ b : ℝ} (hα : 0 < α₀) (hb : 0 < b) (t : ℕ) :
    0 < expDecayParam α₀ b t := by
  rw [expDecayParam_def]
  exact div_pos hα (pow_pos hb t)

theorem expDecayParam_antitone {α₀ b : ℝ} (hα : 0 ≤ α₀) (hb : 1 ≤ b) :
    Antitone (expDecayParam α₀ b) := by
  intro s t hst
  rw [expDecayParam_def, expDecayParam_def]
  have hpow_pos : 0 < b ^ s := pow_pos (zero_lt_one.trans_le hb) s
  exact div_le_div_of_nonneg_left hα hpow_pos (pow_le_pow_right₀ hb hst)

theorem tendsto_expDecayParam_zero (α₀ : ℝ) {b : ℝ} (hb : 1 < b) :
    Tendsto (expDecayParam α₀ b) atTop (𝓝 0) := by
  have hb_inv : |(b⁻¹ : ℝ)| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans hb))]
    exact inv_lt_one_of_one_lt₀ hb
  have hpow : Tendsto (fun t : ℕ ↦ (b⁻¹) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb_inv
  have hmul : Tendsto (fun t : ℕ ↦ α₀ * (b⁻¹) ^ t) atTop (𝓝 (α₀ * 0)) :=
    tendsto_const_nhds.mul hpow
  rw [mul_zero] at hmul
  refine hmul.congr fun t ↦ ?_
  rw [expDecayParam_def, div_eq_mul_inv, inv_pow]

/-- Number of consecutive generations up to `g` during which the best fitness has not strictly
improved (`MASTA.tex`, Section III.C.1–2). -/
def stagnantCount (bestVal : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | g + 1 => if bestVal (g + 1) < bestVal g then 0 else stagnantCount bestVal g + 1

@[simp]
theorem stagnantCount_zero (bestVal : ℕ → ℝ) :
    stagnantCount bestVal 0 = 0 := by
  rw [stagnantCount]

@[simp]
theorem stagnantCount_succ (bestVal : ℕ → ℝ) (g : ℕ) :
    stagnantCount bestVal (g + 1) =
      if bestVal (g + 1) < bestVal g then 0 else stagnantCount bestVal g + 1 := by
  rw [stagnantCount]

/-- Stagnation stopping predicate (`MASTA.tex`, Section III.C.2): no strict improvement occurs
for `M` consecutive generations starting at generation `g₀`. -/
def hasNoImprovementAfter (bestVal : ℕ → ℝ) (g₀ M : ℕ) : Prop :=
  ∀ m < M, ¬ (bestVal (g₀ + m + 1) < bestVal (g₀ + m))

theorem hasNoImprovementAfter_iff (bestVal : ℕ → ℝ) (g₀ M : ℕ) :
    hasNoImprovementAfter bestVal g₀ M ↔
      ∀ m < M, ¬ (bestVal (g₀ + m + 1) < bestVal (g₀ + m)) := by
  rw [hasNoImprovementAfter]

theorem stagnantCount_add_eq {bestVal : ℕ → ℝ} {g₀ M : ℕ}
    (hstag : hasNoImprovementAfter bestVal g₀ M) :
    ∀ m ≤ M, stagnantCount bestVal (g₀ + m) = stagnantCount bestVal g₀ + m := by
  rw [hasNoImprovementAfter_iff] at hstag
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
      have hno : ¬ (bestVal (g₀ + m + 1) < bestVal (g₀ + m)) := hstag m hm
      have heq : g₀ + (m + 1) = (g₀ + m) + 1 := by omega
      rw [heq, stagnantCount_succ, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hno),
        ih (Nat.le_of_succ_le hm)]
      omega

end CommunicationAndDecay

section FullMASTATrajectory

/-- One outer generation of the proposed MASTA algorithm (`MASTA.tex`, Sections III.C–III.D):
from population `pop`, apply the greedy normalized-rotation STA candidate transition
`greedyMastaRotationPopStep f α R` (`SE` candidate states per agent) followed by `cf` inner
leader-follower communication iterations `mastaCommLoop`. -/
def mastaGenerationStep {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℝ) (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → Fin N → ℝ) (cf : ℕ)
    (pop : Fin N → EuclideanSpace ℝ (Fin n)) : Fin N → EuclideanSpace ℝ (Fin n) :=
  mastaCommLoop f commRate cf (greedyMastaRotationPopStep f α R pop)

theorem mastaGenerationStep_def {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℝ) (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → Fin N → ℝ) (cf : ℕ)
    (pop : Fin N → EuclideanSpace ℝ (Fin n)) :
    mastaGenerationStep f α R commRate cf pop =
      mastaCommLoop f commRate cf (greedyMastaRotationPopStep f α R pop) := by
  rw [mastaGenerationStep]

theorem bestFitness_mastaGenerationStep_le {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → Fin N → ℝ) (cf : ℕ)
    (pop : Fin N → EuclideanSpace ℝ (Fin n)) :
    bestFitness f (mastaGenerationStep f α R commRate cf pop) ≤ bestFitness f pop := by
  rw [mastaGenerationStep_def]
  exact (bestFitness_mastaCommLoop_le f commRate cf _).trans
    (bestFitness_greedyMastaRotationPopStep_le f α R pop)

/-- Multi-generation MASTA population trajectory `{P_g}_{g=0}^∞` (`MASTA.tex`, Sections III.C–D
and IV.B): generation `g` uses exponential step-size decay `expDecayParam α₀ b g` inside the
greedy normalized-rotation STA stage followed by `cf` inner communication steps. -/
def mastaTrajectory {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α₀ b : ℝ) (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) : ℕ → (Fin N → EuclideanSpace ℝ (Fin n))
  | 0 => pop₀
  | g + 1 =>
      mastaGenerationStep f (expDecayParam α₀ b g) (R g) (commRate g) cf
        (mastaTrajectory f α₀ b R commRate cf pop₀ g)

@[simp]
theorem mastaTrajectory_zero {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α₀ b : ℝ) (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) :
    mastaTrajectory f α₀ b R commRate cf pop₀ 0 = pop₀ := by
  rw [mastaTrajectory]

@[simp]
theorem mastaTrajectory_succ {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α₀ b : ℝ) (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) (g : ℕ) :
    mastaTrajectory f α₀ b R commRate cf pop₀ (g + 1) =
      mastaGenerationStep f (expDecayParam α₀ b g) (R g) (commRate g) cf
        (mastaTrajectory f α₀ b R commRate cf pop₀ g) := by
  rw [mastaTrajectory]

/-- Unconditional monotone non-increasing best-fitness theorem for MASTA (`MASTA.tex`,
Section III.D): for every parameter schedule `(α₀, b)`, rotation-matrix sequence `R`,
communication-rate sequence `commRate`, and communication frequency `cf`, the incumbent global
best fitness `g ↦ bestFitness f (mastaTrajectory f α₀ b R commRate cf pop₀ g)` is antitone. -/
theorem antitone_bestFitness_mastaTrajectory {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α₀ b : ℝ)
    (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) :
    Antitone (fun g ↦ bestFitness f (mastaTrajectory f α₀ b R commRate cf pop₀ g)) := by
  refine antitone_nat_of_succ_le fun g ↦ ?_
  rw [mastaTrajectory_succ]
  exact bestFitness_mastaGenerationStep_le f (expDecayParam α₀ b g) (R g) (commRate g) cf _

/-- Unconditional best-fitness convergence theorem for MASTA: whenever `f` is bounded below by
`fMin`, the incumbent global best fitness sequence converges to its infimum. -/
theorem tendsto_bestFitness_mastaTrajectory {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {fMin : ℝ}
    (hlow : ∀ x : EuclideanSpace ℝ (Fin n), fMin ≤ f x)
    (α₀ b : ℝ) (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∃ L : ℝ, fMin ≤ L ∧
      Tendsto (fun g ↦ bestFitness f (mastaTrajectory f α₀ b R commRate cf pop₀ g))
        atTop (𝓝 L) := by
  have hant : Antitone (fun g ↦ bestFitness f (mastaTrajectory f α₀ b R commRate cf pop₀ g)) :=
    antitone_bestFitness_mastaTrajectory f α₀ b R commRate cf pop₀
  have hbdd :
      BddBelow
        (Set.range (fun g ↦ bestFitness f (mastaTrajectory f α₀ b R commRate cf pop₀ g))) :=
    ⟨fMin, by rintro _ ⟨g, rfl⟩; exact hlow _⟩
  refine ⟨⨅ g, bestFitness f (mastaTrajectory f α₀ b R commRate cf pop₀ g), ?_,
    tendsto_atTop_ciInf hant hbdd⟩
  exact le_ciInf fun g ↦ hlow _

end FullMASTATrajectory

section DynamicLeaderExamples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- If `xStar` is the unique global minimizer of `f` and appears in `pop`, then `bestAgent f pop`
equals `xStar`. -/
theorem bestAgent_eq_of_unique_isMinOn {N : ℕ} [NeZero N] {f : E → ℝ} {xStar : E}
    (huniq : ∀ x, f x ≤ f xStar → x = xStar) {pop : Fin N → E} (hmem : ∃ i : Fin N, pop i = xStar) :
    bestAgent f pop = xStar := by
  obtain ⟨i, hi⟩ := hmem
  refine huniq (bestAgent f pop) ?_
  rw [← hi, bestAgent_def]
  exact bestAgentIndex_le f pop i

/-- Under a unique global minimizer `xStar` present in `pop`, one communication step preserves
`xStar` in the population and updates every coordinate via `η i • pop i + (1 - η i) • xStar`. -/
theorem mastaCommStep_of_unique_isMinOn {N : ℕ} [NeZero N] {f : E → ℝ} {xStar : E}
    (huniq : ∀ x, f x ≤ f xStar → x = xStar) (η : Fin N → ℝ) {pop : Fin N → E}
    (hmem : ∃ i : Fin N, pop i = xStar) :
    bestAgent f (mastaCommStep f η pop) = xStar ∧
      ∀ i : Fin N, mastaCommStep f η pop i = η i • pop i + (1 - η i) • xStar := by
  have hbest : bestAgent f pop = xStar := bestAgent_eq_of_unique_isMinOn huniq hmem
  have hmem' : ∃ j : Fin N, mastaCommStep f η pop j = xStar :=
    ⟨bestAgentIndex f pop, by rw [mastaCommStep_apply_best, hbest]⟩
  refine ⟨bestAgent_eq_of_unique_isMinOn huniq hmem', fun i ↦ ?_⟩
  by_cases hi : i = bestAgentIndex f pop
  · subst hi
    rw [mastaCommStep_apply_best, hbest]
    change xStar =
      η (bestAgentIndex f pop) • bestAgent f pop + (1 - η (bestAgentIndex f pop)) • xStar
    rw [hbest]
    module
  · rw [mastaCommStep_apply_of_ne f η pop hi, hbest]

/-- Across all iterations of `mastaCommLoop`, a unique global minimizer `xStar` present in `pop₀`
remains the incumbent leader and every agent follows `varyingRateSeq` around `xStar`. -/
theorem mastaCommLoop_eq_varyingRateSeq_of_unique_isMinOn {N : ℕ} [NeZero N] {f : E → ℝ} {xStar : E}
    (huniq : ∀ x, f x ≤ f xStar → x = xStar) (η : ℕ → Fin N → ℝ) {pop₀ : Fin N → E}
    (hmem : ∃ i : Fin N, pop₀ i = xStar) (cf : ℕ) :
    (∃ i : Fin N, mastaCommLoop f η cf pop₀ i = xStar) ∧
      bestAgent f (mastaCommLoop f η cf pop₀) = xStar ∧
      ∀ i : Fin N,
        mastaCommLoop f η cf pop₀ i = varyingRateSeq (fun k ↦ η k i) xStar (pop₀ i) cf := by
  induction cf with
  | zero =>
      refine ⟨hmem, bestAgent_eq_of_unique_isMinOn huniq hmem, fun i ↦ ?_⟩
      simp
  | succ cf ih =>
      obtain ⟨hmem_cf, hbest_cf, hseq_cf⟩ := ih
      have hstep := mastaCommStep_of_unique_isMinOn huniq (η cf) hmem_cf
      have hmem_succ : ∃ j : Fin N, mastaCommLoop f η (cf + 1) pop₀ j = xStar := by
        refine ⟨bestAgentIndex f (mastaCommLoop f η cf pop₀), ?_⟩
        rw [mastaCommLoop_succ, mastaCommStep_apply_best]
        exact hbest_cf
      refine ⟨hmem_succ, ?_, fun i ↦ ?_⟩
      · rw [mastaCommLoop_succ]
        exact hstep.1
      · rw [mastaCommLoop_succ, hstep.2 i, hseq_cf i, varyingRateSeq_succ]

/-- Dynamic-leader population convergence for Example 1 (`MASTA.tex:628–647`): for any
population containing `examBest`, under `η = -0.5` the leader remains `examBest` at every
communication iteration and every agent converges to `examBest`. -/
theorem tendsto_mastaCommLoop_exam_fixed {N : ℕ} [NeZero N]
    {pop₀ : Fin N → EuclideanSpace ℝ (Fin 2)} (hmem : ∃ i : Fin N, pop₀ i = examBest) :
    (∀ cf,
      bestAgent examObjective (mastaCommLoop examObjective (fun _ _ ↦ (-1 / 2 : ℝ)) cf pop₀) =
        examBest) ∧
    ∀ i : Fin N,
      Tendsto (fun cf ↦ mastaCommLoop examObjective (fun _ _ ↦ (-1 / 2 : ℝ)) cf pop₀ i)
        atTop (𝓝 examBest) := by
  have huniq : ∀ x, examObjective x ≤ examObjective examBest → x = examBest := by
    intro x hx
    rw [examObjective_examBest] at hx
    exact (examObjective_eq_zero_iff x).mp (le_antisymm hx (examObjective_nonneg x))
  refine ⟨fun cf ↦ (mastaCommLoop_eq_varyingRateSeq_of_unique_isMinOn huniq _ hmem cf).2.1, ?_⟩
  intro i
  have hcongr : ∀ cf,
      mastaCommLoop examObjective (fun _ _ ↦ (-1 / 2 : ℝ)) cf pop₀ i =
        fixedRateSeq (-1 / 2 : ℝ) examBest (pop₀ i) cf := by
    intro cf
    rw [(mastaCommLoop_eq_varyingRateSeq_of_unique_isMinOn huniq _ hmem cf).2.2 i]
    induction cf with
    | zero => simp
    | succ cf ih => rw [varyingRateSeq_succ, fixedRateSeq_succ, ih]
  exact (tendsto_fixedRateSeq_exam (pop₀ i)).congr (fun cf ↦ (hcongr cf).symm)

/-- Dynamic-leader population convergence for Example 2 (`MASTA.tex:664–678`): for any
population containing `examBest`, under the linearly increasing schedule `linearVaryingSchedule K`
the leader remains `examBest` at every iteration and every agent converges to `examBest`. -/
theorem tendsto_mastaCommLoop_exam_varying {N : ℕ} [NeZero N] (K : ℕ)
    {pop₀ : Fin N → EuclideanSpace ℝ (Fin 2)} (hmem : ∃ i : Fin N, pop₀ i = examBest) :
    (∀ cf,
      bestAgent examObjective
        (mastaCommLoop examObjective (fun k _ ↦ linearVaryingSchedule K k) cf pop₀) = examBest) ∧
    ∀ i : Fin N,
      Tendsto (fun cf ↦ mastaCommLoop examObjective (fun k _ ↦ linearVaryingSchedule K k) cf pop₀ i)
        atTop (𝓝 examBest) := by
  have huniq : ∀ x, examObjective x ≤ examObjective examBest → x = examBest := by
    intro x hx
    rw [examObjective_examBest] at hx
    exact (examObjective_eq_zero_iff x).mp (le_antisymm hx (examObjective_nonneg x))
  refine ⟨fun cf ↦ (mastaCommLoop_eq_varyingRateSeq_of_unique_isMinOn huniq _ hmem cf).2.1, ?_⟩
  intro i
  have hcongr : ∀ cf,
      mastaCommLoop examObjective (fun k _ ↦ linearVaryingSchedule K k) cf pop₀ i =
        varyingRateSeq (linearVaryingSchedule K) examBest (pop₀ i) cf :=
    fun cf ↦ (mastaCommLoop_eq_varyingRateSeq_of_unique_isMinOn huniq _ hmem cf).2.2 i
  exact (tendsto_varyingRateSeq_exam K (pop₀ i)).congr (fun cf ↦ (hcongr cf).symm)

end DynamicLeaderExamples

section StagnationTriggeredTrajectory

/-- State of the MASTA algorithm with stagnation-triggered parameter decay (`MASTA.tex`,
Section III.C.1 `MASTA.tex:896–898`, Section III.D): holds the population `pop`, current rotation
step-size parameter `alpha`, and consecutive non-improvement counter `stagnant`. -/
@[ext]
structure MASTAState (n N : ℕ) where
  /-- Current population of `N` candidate-solution agents. -/
  pop : Fin N → EuclideanSpace ℝ (Fin n)
  /-- Current rotation step-size parameter `α`. -/
  alpha : ℝ
  /-- Consecutive generations without strict `bestFitness` improvement. -/
  stagnant : ℕ

/-- One outer generation of MASTA with stagnation-triggered exponential parameter decay
(`MASTA.tex`, Section III.C.1–2, Section III.D): advances `pop` via `mastaGenerationStep`; if
`bestFitness` strictly improves, `stagnant` resets to `0` and `alpha` stays unchanged; otherwise
`stagnant` increments by `1` and once `T ≤ stagnant + 1`, `alpha` decays to `alpha / b`. -/
def mastaStagnationStep {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : ℝ) (T : ℕ) (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → Fin N → ℝ) (cf : ℕ) (s : MASTAState n N) : MASTAState n N :=
  let pop' := mastaGenerationStep f s.alpha R commRate cf s.pop
  if bestFitness f pop' < bestFitness f s.pop then
    ⟨pop', s.alpha, 0⟩
  else
    let stag' := s.stagnant + 1
    ⟨pop', if T ≤ stag' then s.alpha / b else s.alpha, stag'⟩

theorem mastaStagnationStep_def {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : ℝ) (T : ℕ) (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → Fin N → ℝ) (cf : ℕ) (s : MASTAState n N) :
    mastaStagnationStep f b T R commRate cf s =
      let pop' := mastaGenerationStep f s.alpha R commRate cf s.pop
      if bestFitness f pop' < bestFitness f s.pop then
        ⟨pop', s.alpha, 0⟩
      else
        let stag' := s.stagnant + 1
        ⟨pop', if T ≤ stag' then s.alpha / b else s.alpha, stag'⟩ := by
  rw [mastaStagnationStep]

@[simp]
theorem mastaStagnationStep_pop {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : ℝ) (T : ℕ) (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → Fin N → ℝ) (cf : ℕ) (s : MASTAState n N) :
    (mastaStagnationStep f b T R commRate cf s).pop =
      mastaGenerationStep f s.alpha R commRate cf s.pop := by
  rw [mastaStagnationStep_def f b T R commRate cf s]
  dsimp only
  split_ifs <;> rfl

theorem mastaStagnationStep_of_lt {n N SE : ℕ} [NeZero N] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (b : ℝ) (T : ℕ) {R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ}
    {commRate : ℕ → Fin N → ℝ} {cf : ℕ} {s : MASTAState n N}
    (hlt : bestFitness f (mastaGenerationStep f s.alpha R commRate cf s.pop) <
      bestFitness f s.pop) :
    mastaStagnationStep f b T R commRate cf s =
      ⟨mastaGenerationStep f s.alpha R commRate cf s.pop, s.alpha, 0⟩ := by
  rw [mastaStagnationStep_def]
  dsimp only
  split_ifs
  rfl

theorem mastaStagnationStep_of_not_lt_of_le {n N SE : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (b : ℝ) {T : ℕ}
    {R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ} {commRate : ℕ → Fin N → ℝ} {cf : ℕ}
    {s : MASTAState n N}
    (hnot : ¬ (bestFitness f (mastaGenerationStep f s.alpha R commRate cf s.pop) <
      bestFitness f s.pop))
    (hle : T ≤ s.stagnant + 1) :
    mastaStagnationStep f b T R commRate cf s =
      ⟨mastaGenerationStep f s.alpha R commRate cf s.pop, s.alpha / b, s.stagnant + 1⟩ := by
  rw [mastaStagnationStep_def]
  dsimp only
  split_ifs
  rfl

theorem mastaStagnationStep_of_not_lt_of_lt {n N SE : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (b : ℝ) {T : ℕ}
    {R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ} {commRate : ℕ → Fin N → ℝ} {cf : ℕ}
    {s : MASTAState n N}
    (hnot : ¬ (bestFitness f (mastaGenerationStep f s.alpha R commRate cf s.pop) <
      bestFitness f s.pop))
    (hlt : s.stagnant + 1 < T) :
    mastaStagnationStep f b T R commRate cf s =
      ⟨mastaGenerationStep f s.alpha R commRate cf s.pop, s.alpha, s.stagnant + 1⟩ := by
  rw [mastaStagnationStep_def]
  dsimp only
  split_ifs
  · exact absurd hlt (not_lt_of_ge ‹_›)
  · rfl

theorem bestFitness_mastaStagnationStep_le {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (b : ℝ) (T : ℕ)
    (R : Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → Fin N → ℝ) (cf : ℕ) (s : MASTAState n N) :
    bestFitness f (mastaStagnationStep f b T R commRate cf s).pop ≤ bestFitness f s.pop := by
  rw [mastaStagnationStep_pop]
  exact bestFitness_mastaGenerationStep_le f s.alpha R commRate cf s.pop

/-- Multi-generation MASTA trajectory with stagnation-triggered parameter decay
(`MASTA.tex`, Sections III.C.1–2, III.D, and IV.B). -/
def mastaStagnationTrajectory {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α₀ b : ℝ) (T : ℕ) (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) : ℕ → MASTAState n N
  | 0 => ⟨pop₀, α₀, 0⟩
  | g + 1 =>
      mastaStagnationStep f b T (R g) (commRate g) cf
        (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g)

@[simp]
theorem mastaStagnationTrajectory_zero {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α₀ b : ℝ) (T : ℕ) (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) :
    mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ 0 = ⟨pop₀, α₀, 0⟩ := by
  rw [mastaStagnationTrajectory]

@[simp]
theorem mastaStagnationTrajectory_succ {n N SE : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α₀ b : ℝ) (T : ℕ) (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) (g : ℕ) :
    mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ (g + 1) =
      mastaStagnationStep f b T (R g) (commRate g) cf
        (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g) := by
  rw [mastaStagnationTrajectory]

/-- The `stagnant` field of `mastaStagnationTrajectory` matches `stagnantCount` of the
best-fitness sequence at every generation `g`. -/
theorem stagnant_mastaStagnationTrajectory_eq {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α₀ b : ℝ) (T : ℕ)
    (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) (g : ℕ) :
    (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g).stagnant =
      stagnantCount
        (fun k ↦ bestFitness f (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ k).pop)
        g := by
  induction g with
  | zero => simp
  | succ g ih =>
      rw [mastaStagnationTrajectory_succ, stagnantCount_succ]
      conv_rhs => rw [mastaStagnationTrajectory_succ, mastaStagnationStep_pop]
      rw [mastaStagnationStep_def]
      dsimp only
      split_ifs <;> first | rfl | exact congrArg (· + 1) ih

/-- Unconditional monotone non-increasing best-fitness theorem for `mastaStagnationTrajectory`. -/
theorem antitone_bestFitness_mastaStagnationTrajectory {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α₀ b : ℝ) (T : ℕ)
    (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) :
    Antitone
      (fun g ↦ bestFitness f (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g).pop) := by
  refine antitone_nat_of_succ_le fun g ↦ ?_
  rw [mastaStagnationTrajectory_succ]
  exact bestFitness_mastaStagnationStep_le f b T (R g) (commRate g) cf _

/-- Unconditional best-fitness convergence theorem for `mastaStagnationTrajectory` when `f` is
bounded below by `fMin`. -/
theorem tendsto_bestFitness_mastaStagnationTrajectory {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {fMin : ℝ}
    (hlow : ∀ x : EuclideanSpace ℝ (Fin n), fMin ≤ f x)
    (α₀ b : ℝ) (T : ℕ) (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∃ L : ℝ, fMin ≤ L ∧
      Tendsto
        (fun g ↦ bestFitness f (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g).pop)
        atTop (𝓝 L) := by
  have hant := antitone_bestFitness_mastaStagnationTrajectory f α₀ b T R commRate cf pop₀
  have hbdd :
      BddBelow
        (Set.range
          (fun g ↦ bestFitness f (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g).pop)) :=
    ⟨fMin, by rintro _ ⟨g, rfl⟩; exact hlow _⟩
  refine ⟨⨅ g, bestFitness f (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g).pop, ?_,
    tendsto_atTop_ciInf hant hbdd⟩
  exact le_ciInf fun g ↦ hlow _

theorem alpha_mastaStagnationTrajectory_nonneg {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {α₀ b : ℝ} (hα : 0 ≤ α₀) (hb : 0 ≤ b) (T : ℕ)
    (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) (g : ℕ) :
    0 ≤ (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g).alpha := by
  induction g with
  | zero => simp [hα]
  | succ g ih =>
      rw [mastaStagnationTrajectory_succ, mastaStagnationStep_def]
      dsimp only
      split_ifs
      · exact ih
      · exact div_nonneg ih hb
      · exact ih

theorem antitone_alpha_mastaStagnationTrajectory {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {α₀ b : ℝ} (hα : 0 ≤ α₀) (hb : 1 ≤ b) (T : ℕ)
    (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) :
    Antitone (fun g ↦ (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g).alpha) := by
  refine antitone_nat_of_succ_le fun g ↦ ?_
  have hnonneg : 0 ≤ (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g).alpha :=
    alpha_mastaStagnationTrajectory_nonneg f hα (zero_le_one.trans hb) T R commRate cf pop₀ g
  rw [mastaStagnationTrajectory_succ, mastaStagnationStep_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact div_le_self hnonneg hb
  · exact le_rfl

/-- Once stagnation reaches threshold `T` at generation `g₀` and no improvement occurs for `M`
consecutive generations, the parameter `alpha` decays geometrically by `b` at each step. -/
theorem alpha_mastaStagnationTrajectory_decay_of_hasNoImprovementAfter {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α₀ b : ℝ) (T : ℕ)
    (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) {g₀ M : ℕ}
    (hstag : T ≤ (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g₀).stagnant)
    (hno :
      hasNoImprovementAfter
        (fun k ↦ bestFitness f (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ k).pop)
        g₀ M) :
    ∀ m ≤ M,
      (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ (g₀ + m)).alpha =
        (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g₀).alpha / b ^ m := by
  let traj := mastaStagnationTrajectory f α₀ b T R commRate cf pop₀
  have hstag_eq := stagnant_mastaStagnationTrajectory_eq f α₀ b T R commRate cf pop₀
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
      have hm_le : m ≤ M := Nat.le_of_succ_le hm
      have hno_m : ¬ (bestFitness f (traj (g₀ + m + 1)).pop <
          bestFitness f (traj (g₀ + m)).pop) := hno m hm
      have hcnt : (traj (g₀ + m)).stagnant = (traj g₀).stagnant + m := by
        rw [hstag_eq (g₀ + m), hstag_eq g₀]
        exact stagnantCount_add_eq hno m hm_le
      have heq : g₀ + (m + 1) = (g₀ + m) + 1 := by omega
      have hnot : ¬ (bestFitness f (mastaGenerationStep f (traj (g₀ + m)).alpha (R (g₀ + m))
          (commRate (g₀ + m)) cf (traj (g₀ + m)).pop) < bestFitness f (traj (g₀ + m)).pop) := by
        simpa [traj, mastaStagnationTrajectory_succ] using hno_m
      have hgeT :
          T ≤ (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ (g₀ + m)).stagnant + 1 := by
        dsimp only [traj] at hcnt
        omega
      dsimp only [traj] at hnot ⊢
      rw [heq, mastaStagnationTrajectory_succ, mastaStagnationStep_of_not_lt_of_le b hnot hgeT]
      dsimp only
      rw [ih hm_le, div_div, pow_succ]

/-- Whenever `1 < b` and no strict improvement occurs from generation `g₀` onward, the
stagnation-triggered step-size parameter `alpha` converges to `0`. -/
theorem tendsto_alpha_mastaStagnationTrajectory_zero_of_no_improvement {n N SE : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α₀ : ℝ) {b : ℝ} (hb : 1 < b) (T : ℕ)
    (R : ℕ → Fin N → Fin SE → Matrix (Fin n) (Fin n) ℝ)
    (commRate : ℕ → ℕ → Fin N → ℝ) (cf : ℕ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin n)) (g₀ : ℕ)
    (hno : ∀ m : ℕ,
      ¬ (bestFitness f (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ (g₀ + m + 1)).pop <
        bestFitness f (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ (g₀ + m)).pop)) :
    Tendsto (fun g ↦ (mastaStagnationTrajectory f α₀ b T R commRate cf pop₀ g).alpha)
      atTop (𝓝 0) := by
  let traj := mastaStagnationTrajectory f α₀ b T R commRate cf pop₀
  have hstag_eq := stagnant_mastaStagnationTrajectory_eq f α₀ b T R commRate cf pop₀
  have hno_all : ∀ M,
      hasNoImprovementAfter (fun k ↦ bestFitness f (traj k).pop) g₀ M :=
    fun M m _ ↦ hno m
  have hT : T ≤ (traj (g₀ + T)).stagnant := by
    rw [hstag_eq (g₀ + T), stagnantCount_add_eq (hno_all T) T le_rfl]
    omega
  have hno_T : ∀ M,
      hasNoImprovementAfter (fun k ↦ bestFitness f (traj k).pop) (g₀ + T) M := by
    intro M m _
    simpa [Nat.add_assoc] using hno (T + m)
  have hdecay : ∀ k, (traj (g₀ + T + k)).alpha = (traj (g₀ + T)).alpha / b ^ k := fun k ↦
    alpha_mastaStagnationTrajectory_decay_of_hasNoImprovementAfter f α₀ b T R commRate cf pop₀
      hT (hno_T k) k le_rfl
  have hshift :
      Tendsto (fun k ↦ (traj (g₀ + T + k)).alpha) atTop (𝓝 0) := by
    refine (tendsto_expDecayParam_zero (traj (g₀ + T)).alpha hb).congr fun k ↦ ?_
    rw [expDecayParam_def, hdecay k]
  exact (tendsto_add_atTop_iff_nat (g₀ + T)).mp
    (by simpa only [Nat.add_comm (g₀ + T)] using hshift)

end StagnationTriggeredTrajectory

section IntendedDomainWitness

/-- Concrete non-optimal 3-agent initial population in `EuclideanSpace ℝ (Fin 2)` for
`examObjective`: agents at `(1, 1)`, `(0, 1)`, and `(2, 1)`, none equal to `examBest = (1, 2)`. -/
def examNonOptimalPop : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 1]

@[simp]
theorem examNonOptimalPop_zero_apply_zero : examNonOptimalPop 0 0 = 1 := by
  rw [examNonOptimalPop]
  rfl

@[simp]
theorem examNonOptimalPop_zero_apply_one : examNonOptimalPop 0 1 = 1 := by
  rw [examNonOptimalPop]
  rfl

theorem bestFitness_examNonOptimalPop : bestFitness examObjective examNonOptimalPop = 1 := by
  have h0 : examObjective (examNonOptimalPop 0) = 1 := by
    rw [examObjective_def, examNonOptimalPop_zero_apply_zero, examNonOptimalPop_zero_apply_one]
    norm_num
  have h1 : examObjective (examNonOptimalPop 1) = 2 := by
    have h10 : examNonOptimalPop 1 0 = 0 := by rw [examNonOptimalPop]; rfl
    have h11 : examNonOptimalPop 1 1 = 1 := by rw [examNonOptimalPop]; rfl
    rw [examObjective_def, h10, h11]
    norm_num
  have h2 : examObjective (examNonOptimalPop 2) = 50 := by
    have h20 : examNonOptimalPop 2 0 = 2 := by rw [examNonOptimalPop]; rfl
    have h21 : examNonOptimalPop 2 1 = 1 := by rw [examNonOptimalPop]; rfl
    rw [examObjective_def, h20, h21]
    norm_num
  refine le_antisymm ?_ ?_
  · calc
      bestFitness examObjective examNonOptimalPop ≤ examObjective (examNonOptimalPop 0) :=
        bestFitness_le examObjective examNonOptimalPop 0
      _ = 1 := h0
  · rw [bestFitness_def, bestAgent_def]
    have hall : ∀ idx : Fin 3, 1 ≤ examObjective (examNonOptimalPop idx) := by
      intro idx
      fin_cases idx
      · change 1 ≤ examObjective (examNonOptimalPop 0)
        linarith
      · change 1 ≤ examObjective (examNonOptimalPop 1)
        linarith
      · change 1 ≤ examObjective (examNonOptimalPop 2)
        linarith
    exact hall _

theorem bestAgentIndex_examNonOptimalPop :
    bestAgentIndex examObjective examNonOptimalPop = 0 := by
  have hbf := bestFitness_examNonOptimalPop
  rw [bestFitness_def, bestAgent_def] at hbf
  have h1 : examObjective (examNonOptimalPop 1) = 2 := by
    have h10 : examNonOptimalPop 1 0 = 0 := by rw [examNonOptimalPop]; rfl
    have h11 : examNonOptimalPop 1 1 = 1 := by rw [examNonOptimalPop]; rfl
    rw [examObjective_def, h10, h11]
    norm_num
  have h2 : examObjective (examNonOptimalPop 2) = 50 := by
    have h20 : examNonOptimalPop 2 0 = 2 := by rw [examNonOptimalPop]; rfl
    have h21 : examNonOptimalPop 2 1 = 1 := by rw [examNonOptimalPop]; rfl
    rw [examObjective_def, h20, h21]
    norm_num
  have hcases : ∀ idx : Fin 3, examObjective (examNonOptimalPop idx) = 1 → idx = 0 := by
    intro idx hval
    fin_cases idx
    · rfl
    · change examObjective (examNonOptimalPop 1) = 1 at hval
      linarith
    · change examObjective (examNonOptimalPop 2) = 1 at hval
      linarith
  exact hcases _ hbf

/-- Concrete `2 × 2` quarter-turn rotation matrix `[[0, -1], [1, 0]]` used in the intended-domain
MASTA witness. -/
def quarterTurnMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

private lemma toEuclideanCLM_quarterTurnMatrix_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) quarterTurnMatrix x) 0 = -x 1 ∧
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) quarterTurnMatrix x) 1 = x 0 := by
  constructor
  · rw [show (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) quarterTurnMatrix x) 0 =
        quarterTurnMatrix.mulVec x.ofLp 0 from
        congr_fun (Matrix.ofLp_toEuclideanCLM quarterTurnMatrix x) 0]
    simp [quarterTurnMatrix, Matrix.mulVec, dotProduct]
  · rw [show (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) quarterTurnMatrix x) 1 =
        quarterTurnMatrix.mulVec x.ofLp 1 from
        congr_fun (Matrix.ofLp_toEuclideanCLM quarterTurnMatrix x) 1]
    simp [quarterTurnMatrix, Matrix.mulVec, dotProduct]

private lemma norm_toEuclideanCLM_quarterTurnMatrix :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) quarterTurnMatrix‖ = 1 := by
  set T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) quarterTurnMatrix
  have hnorm_apply : ∀ x : EuclideanSpace ℝ (Fin 2), ‖T x‖ = ‖x‖ := by
    intro x
    obtain ⟨h0, h1⟩ := toEuclideanCLM_quarterTurnMatrix_apply x
    have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      change ‖(T x) 0‖ ^ 2 + ‖(T x) 1‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
      rw [h0, h1]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [hnorm_apply, one_mul]
  · let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have he00 : e₀ 0 = 1 := rfl
        have he01 : e₀ 1 = 0 := rfl
        rw [he00, he01]
        norm_num
      nlinarith [norm_nonneg e₀]
    calc
      (1 : ℝ) = ‖T e₀‖ := by rw [hnorm_apply, he₀]
      _ ≤ ‖T‖ * ‖e₀‖ := T.le_opNorm e₀
      _ = ‖T‖ := by rw [he₀, mul_one]

/-- Concrete intended-domain execution witness for the proposed MASTA algorithm with
`SE = 20` candidate states, `CF = 50` communication steps, and exponential parameter decay
`expDecayParam 1 2` (`α₀ = 1`, `b = 2`, matching Section IV.B `MASTA.tex:1421`): starting from
the strictly non-optimal population `examNonOptimalPop` (`bestFitness = 1 > 0`), generation `1`
rotates follower `2` from `(2, 1)` around the incumbent leader `(1, 1)` to the exact global
minimizer `examBest = (1, 2)`, achieving `bestFitness = 0` for all `g ≥ 1` and satisfying the
stagnation stopping predicate `hasNoImprovementAfter` from `g₀ = 1` onward. -/
theorem mastaTrajectory_examNonOptimalPop_strict_improve
    (commRate : ℕ → ℕ → Fin 3 → ℝ) (M : ℕ) :
    bestFitness examObjective examNonOptimalPop = 1 ∧
    (∀ g ≥ 1, bestFitness examObjective
      (mastaTrajectory examObjective 1 2
        (fun _ (_ : Fin 3) (_ : Fin 20) ↦ quarterTurnMatrix) commRate 50
        examNonOptimalPop g) = 0) ∧
    hasNoImprovementAfter
      (fun g ↦ bestFitness examObjective
        (mastaTrajectory examObjective 1 2
          (fun _ (_ : Fin 3) (_ : Fin 20) ↦ quarterTurnMatrix) commRate 50
          examNonOptimalPop g)) 1 M := by
  set Rseq : ℕ → Fin 3 → Fin 20 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ (_ : Fin 3) (_ : Fin 20) ↦ quarterTurnMatrix
  have hbest0 : bestAgent examObjective examNonOptimalPop = examNonOptimalPop 0 := by
    rw [bestAgent_def, bestAgentIndex_examNonOptimalPop]
  have hrot : rotationStep (expDecayParam 1 2 0) quarterTurnMatrix (examNonOptimalPop 2)
      (bestAgent examObjective examNonOptimalPop) = examBest := by
    rw [hbest0, expDecayParam_zero_right, rotationStep_def, norm_toEuclideanCLM_quarterTurnMatrix,
      div_one, one_smul]
    obtain ⟨hm0, hm1⟩ :=
      toEuclideanCLM_quarterTurnMatrix_apply (examNonOptimalPop 2 - examNonOptimalPop 0)
    have hd0 : (examNonOptimalPop 2 - examNonOptimalPop 0) 0 = 1 := by
      change examNonOptimalPop 2 0 - examNonOptimalPop 0 0 = 1
      have h20 : examNonOptimalPop 2 0 = 2 := by rw [examNonOptimalPop]; rfl
      rw [h20, examNonOptimalPop_zero_apply_zero]
      norm_num
    have hd1 : (examNonOptimalPop 2 - examNonOptimalPop 0) 1 = 0 := by
      change examNonOptimalPop 2 1 - examNonOptimalPop 0 1 = 0
      have h21 : examNonOptimalPop 2 1 = 1 := by rw [examNonOptimalPop]; rfl
      rw [h21, examNonOptimalPop_zero_apply_one]
      norm_num
    ext d
    fin_cases d
    · change examNonOptimalPop 0 0 +
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) quarterTurnMatrix
          (examNonOptimalPop 2 - examNonOptimalPop 0)) 0 = examBest 0
      rw [examNonOptimalPop_zero_apply_zero, hm0, hd1, examBest_apply_zero]
      norm_num
    · change examNonOptimalPop 0 1 +
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) quarterTurnMatrix
          (examNonOptimalPop 2 - examNonOptimalPop 0)) 1 = examBest 1
      rw [examNonOptimalPop_zero_apply_one, hm1, hd0, examBest_apply_one]
      norm_num
  have hgen1 : bestFitness examObjective
      (mastaTrajectory examObjective 1 2 Rseq commRate 50 examNonOptimalPop 1) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [mastaTrajectory_succ, mastaTrajectory_zero, mastaGenerationStep_def]
      calc
        bestFitness examObjective
            (mastaCommLoop examObjective (commRate 0) 50
              (greedyMastaRotationPopStep examObjective (expDecayParam 1 2 0) (Rseq 0)
                examNonOptimalPop))
          ≤ bestFitness examObjective
              (greedyMastaRotationPopStep examObjective (expDecayParam 1 2 0) (Rseq 0)
                examNonOptimalPop) :=
            bestFitness_mastaCommLoop_le examObjective (commRate 0) 50 _
        _ ≤ examObjective (rotationStep (expDecayParam 1 2 0) (Rseq 0 2 0)
              (examNonOptimalPop 2) (bestAgent examObjective examNonOptimalPop)) :=
            bestFitness_greedyMastaRotationPopStep_le_cand examObjective (expDecayParam 1 2 0)
              (Rseq 0) examNonOptimalPop 2 0
        _ = 0 := by
            change examObjective (rotationStep (expDecayParam 1 2 0) quarterTurnMatrix
              (examNonOptimalPop 2) (bestAgent examObjective examNonOptimalPop)) = 0
            rw [hrot, examObjective_examBest]
    · rw [bestFitness_def]
      exact examObjective_nonneg _
  have hzero : ∀ g ≥ 1, bestFitness examObjective
      (mastaTrajectory examObjective 1 2 Rseq commRate 50 examNonOptimalPop g) = 0 := by
    intro g hg
    refine le_antisymm ?_ ?_
    · calc
        bestFitness examObjective
            (mastaTrajectory examObjective 1 2 Rseq commRate 50 examNonOptimalPop g)
          ≤ bestFitness examObjective
              (mastaTrajectory examObjective 1 2 Rseq commRate 50 examNonOptimalPop 1) :=
            antitone_bestFitness_mastaTrajectory examObjective 1 2 Rseq commRate 50
              examNonOptimalPop hg
        _ = 0 := hgen1
    · rw [bestFitness_def]
      exact examObjective_nonneg _
  refine ⟨bestFitness_examNonOptimalPop, hzero, ?_⟩
  rw [hasNoImprovementAfter_iff]
  intro m _ hlt
  change bestFitness examObjective
      (mastaTrajectory examObjective 1 2 Rseq commRate 50 examNonOptimalPop (1 + m + 1)) <
    bestFitness examObjective
      (mastaTrajectory examObjective 1 2 Rseq commRate 50 examNonOptimalPop (1 + m)) at hlt
  rw [hzero (1 + m + 1) (by omega), hzero (1 + m) (by omega)] at hlt
  exact lt_irrefl 0 hlt

/-- Concrete intended-domain execution witness for `mastaStagnationTrajectory` (`MASTA.tex`,
Sections III.C.1–2, III.D, and IV.B): starting from `examNonOptimalPop` (`bestFitness = 1 > 0`)
with `α₀ = 1`, `b = 2`, `SE = 20`, `CF = 50`, and any stagnation threshold `1 ≤ T`, generation `1`
discovers `examBest` (`bestFitness = 0`) without premature parameter decay (`alpha = 1`,
`stagnant = 0`), after which `alpha` stays `1` for `T - 1` stagnant steps and then decays
exponentially (`1 / 2^(k+1) → 0`). -/
theorem mastaStagnationTrajectory_examNonOptimalPop_strict_improve
    (commRate : ℕ → ℕ → Fin 3 → ℝ) {T : ℕ} (hT : 1 ≤ T) (M : ℕ) :
    let Rseq : ℕ → Fin 3 → Fin 20 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ (_ : Fin 3) (_ : Fin 20) ↦ quarterTurnMatrix
    let traj := mastaStagnationTrajectory examObjective 1 2 T Rseq commRate 50 examNonOptimalPop
    bestFitness examObjective (traj 0).pop = 1 ∧
    (∀ g ≥ 1, bestFitness examObjective (traj g).pop = 0) ∧
    (traj 1).alpha = 1 ∧
    (traj 1).stagnant = 0 ∧
    hasNoImprovementAfter (fun g ↦ bestFitness examObjective (traj g).pop) 1 M ∧
    (∀ k, (traj (1 + T + k)).alpha = 1 / (2 : ℝ) ^ (k + 1)) ∧
    Tendsto (fun g ↦ (traj g).alpha) atTop (𝓝 0) := by
  intro Rseq traj
  have hmain := mastaTrajectory_examNonOptimalPop_strict_improve commRate M
  have hpop1 :
      (traj 1).pop =
        mastaTrajectory examObjective 1 2 Rseq commRate 50 examNonOptimalPop 1 := by
    simp [traj, Rseq, mastaStagnationTrajectory_succ, mastaStagnationTrajectory_zero,
      mastaStagnationStep_pop, mastaTrajectory_succ, mastaTrajectory_zero, expDecayParam_zero_right]
  have hfit1 : bestFitness examObjective (traj 1).pop = 0 := by
    rw [hpop1]
    exact hmain.2.1 1 le_rfl
  have hzero : ∀ g ≥ 1, bestFitness examObjective (traj g).pop = 0 := by
    intro g hg
    refine le_antisymm ?_ ?_
    · calc
        bestFitness examObjective (traj g).pop
          ≤ bestFitness examObjective (traj 1).pop :=
            antitone_bestFitness_mastaStagnationTrajectory examObjective 1 2 T Rseq commRate 50
              examNonOptimalPop hg
        _ = 0 := hfit1
    · rw [bestFitness_def]
      exact examObjective_nonneg _
  have hstep1 : (traj 1).alpha = 1 ∧ (traj 1).stagnant = 0 := by
    have hlt : bestFitness examObjective
        (mastaGenerationStep examObjective 1 (Rseq 0) (commRate 0) 50 examNonOptimalPop) <
        bestFitness examObjective examNonOptimalPop := by
      have heq_pop1 :
          mastaGenerationStep examObjective 1 (Rseq 0) (commRate 0) 50 examNonOptimalPop =
            (traj 1).pop := by
        simp [traj, mastaStagnationTrajectory_succ, mastaStagnationTrajectory_zero,
          mastaStagnationStep_pop]
      rw [heq_pop1, hfit1, bestFitness_examNonOptimalPop]
      norm_num
    change (mastaStagnationStep examObjective 2 T (Rseq 0) (commRate 0) 50
        ⟨examNonOptimalPop, 1, 0⟩).alpha = 1 ∧
      (mastaStagnationStep examObjective 2 T (Rseq 0) (commRate 0) 50
        ⟨examNonOptimalPop, 1, 0⟩).stagnant = 0
    have hst := mastaStagnationStep_of_lt (s := ⟨examNonOptimalPop, 1, 0⟩) 2 T hlt
    rw [hst]
    exact ⟨rfl, rfl⟩
  have hno_all :
      ∀ k, hasNoImprovementAfter (fun g ↦ bestFitness examObjective (traj g).pop) 1 k := by
    intro k m _ hlt
    change bestFitness examObjective (traj (1 + m + 1)).pop <
      bestFitness examObjective (traj (1 + m)).pop at hlt
    rw [hzero (1 + m + 1) (by omega), hzero (1 + m) (by omega)] at hlt
    exact lt_irrefl 0 hlt
  have hpre : ∀ m ≤ T - 1, (traj (1 + m)).alpha = 1 ∧ (traj (1 + m)).stagnant = m := by
    intro m hm
    induction m with
    | zero => simpa using hstep1
    | succ m ih =>
        obtain ⟨ih_a, ih_s⟩ := ih (Nat.le_of_succ_le hm)
        have heq : 1 + (m + 1) = (1 + m) + 1 := by omega
        have hpop_succ :
            (traj ((1 + m) + 1)).pop =
              mastaGenerationStep examObjective (traj (1 + m)).alpha (Rseq (1 + m))
                (commRate (1 + m)) 50 (traj (1 + m)).pop := by
          simp [traj, mastaStagnationTrajectory_succ, mastaStagnationStep_pop]
        have hnot : ¬ (bestFitness examObjective
            (mastaGenerationStep examObjective (traj (1 + m)).alpha (Rseq (1 + m))
              (commRate (1 + m)) 50 (traj (1 + m)).pop) <
            bestFitness examObjective (traj (1 + m)).pop) := by
          rw [← hpop_succ, hzero ((1 + m) + 1) (by omega), hzero (1 + m) (by omega)]
          exact lt_irrefl 0
        have hltT : (traj (1 + m)).stagnant + 1 < T := by omega
        dsimp only [traj] at hnot hltT ⊢
        have hst := mastaStagnationStep_of_not_lt_of_lt (s := traj (1 + m)) 2 hnot hltT
        rw [heq, mastaStagnationTrajectory_succ]
        dsimp only [traj] at hst
        rw [hst]
        dsimp only [traj] at ih_s
        rw [ih_s]
        exact ⟨ih_a, rfl⟩
  obtain ⟨hTm1_a, hTm1_s⟩ := hpre (T - 1) le_rfl
  have hT_state : (traj (1 + T)).alpha = 1 / 2 ∧ (traj (1 + T)).stagnant = T := by
    have heq : 1 + T = (1 + (T - 1)) + 1 := by omega
    have hpop_T :
        (traj ((1 + (T - 1)) + 1)).pop =
          mastaGenerationStep examObjective (traj (1 + (T - 1))).alpha (Rseq (1 + (T - 1)))
            (commRate (1 + (T - 1))) 50 (traj (1 + (T - 1))).pop := by
      simp [traj, mastaStagnationTrajectory_succ, mastaStagnationStep_pop]
    have hnot : ¬ (bestFitness examObjective
        (mastaGenerationStep examObjective (traj (1 + (T - 1))).alpha (Rseq (1 + (T - 1)))
          (commRate (1 + (T - 1))) 50 (traj (1 + (T - 1))).pop) <
        bestFitness examObjective (traj (1 + (T - 1))).pop) := by
      rw [← hpop_T, hzero ((1 + (T - 1)) + 1) (by omega), hzero (1 + (T - 1)) (by omega)]
      exact lt_irrefl 0
    have hgeT : T ≤ (traj (1 + (T - 1))).stagnant + 1 := by omega
    dsimp only [traj] at hnot hgeT ⊢
    have hst := mastaStagnationStep_of_not_lt_of_le (s := traj (1 + (T - 1))) 2 hnot hgeT
    rw [heq, mastaStagnationTrajectory_succ]
    dsimp only [traj] at hst
    rw [hst]
    dsimp only
    rw [hTm1_a]
    dsimp only [traj] at hTm1_s
    rw [hTm1_s]
    exact ⟨rfl, by omega⟩
  have hdecay : ∀ k, (traj (1 + T + k)).alpha = 1 / (2 : ℝ) ^ (k + 1) := by
    intro k
    have hno_k : hasNoImprovementAfter (fun g ↦ bestFitness examObjective (traj g).pop)
        (1 + T) k := by
      intro m _ hlt
      change bestFitness examObjective (traj (1 + T + m + 1)).pop <
        bestFitness examObjective (traj (1 + T + m)).pop at hlt
      rw [hzero (1 + T + m + 1) (by omega), hzero (1 + T + m) (by omega)] at hlt
      exact lt_irrefl 0 hlt
    have hd := alpha_mastaStagnationTrajectory_decay_of_hasNoImprovementAfter
      examObjective 1 2 T Rseq commRate 50 examNonOptimalPop
      (le_of_eq hT_state.2.symm) hno_k k le_rfl
    rw [hd, hT_state.1, pow_succ']
    ring
  have htend : Tendsto (fun g ↦ (traj g).alpha) atTop (𝓝 0) := by
    refine tendsto_alpha_mastaStagnationTrajectory_zero_of_no_improvement
      examObjective 1 (by norm_num : (1 : ℝ) < 2) T Rseq commRate 50 examNonOptimalPop 1 ?_
    intro m hlt
    rw [hzero (1 + m + 1) (by omega), hzero (1 + m) (by omega)] at hlt
    exact lt_irrefl 0 hlt
  exact ⟨bestFitness_examNonOptimalPop, hzero, hstep1.1, hstep1.2, hno_all M, hdecay, htend⟩

end IntendedDomainWitness

end Papers.arxiv_2103_03497
