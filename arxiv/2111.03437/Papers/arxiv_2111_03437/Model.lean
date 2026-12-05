module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alastair J. Clements, Nabil T. Fadai,
   "Agent-based modelling of sports riots", arXiv:2111.03437 (v1),
   https://arxiv.org/abs/2111.03437, DOI: https://doi.org/10.1016/j.physa.2022.127279. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Agent-Based Model of Sports Riots

Formalizes the stochastic lattice exclusion-process agent-based model (ABM) of rioters and
bystanders from Section 2 of Clements and Fadai (`arXiv:2111.03437v1`).

## Main declarations

- `AgentKind`: the two agent sub-populations (`rioter` and `bystander`).
- `LatticeOccupancy`: single-occupancy exclusion lattice `Fin X × Fin Y → Option AgentKind`.
- `rioterAt`, `bystanderAt`, `rioterCount`, `bystanderCount`: site occupancy indicators and
  total sub-population counts, satisfying the exclusion bound `rioterAt ω s + bystanderAt ω s ≤ 1`.
- `IsVonNeumannNeighbor`, `vonNeumannNeighborCount`: four-neighbour von Neumann adjacency and
  opponent count bounded by `4`.
- `AbmTransition`, `AbmReachable`, `AbmReachable.totalCount_eq`: discrete motility, recruitment,
  and defection transitions (Algorithm 1) and exact conservation of total agent population.
- `gillespiePropensity`, `gillespieStepDuration`, `gillespieStepDuration_pos`: Gillespie
  propensity and exponentially distributed waiting time step.
- `ensembleRioterDensity`, `ensembleBystanderDensity`, `yAveragedRioterDensity`,
  `yAveragedBystanderDensity`: ensemble-averaged and `y`-averaged spatial densities.
- `mildRecruitmentRate`, `mildDefectionRate`, `moderateRecruitmentRate`, `moderateDefectionRate`,
  `severeRecruitmentRate`, `severeDefectionRate`: the three unrest parameter regimes.
- `streetBlockInitialRioter`, `streetBlockInitialBystander`: spatially-dependent block initial
  density profiles.

## Source correspondence

- `Riots_art.tex` Section 2 (lines 94–101) and Algorithm 1 (`\label{alg:ABM}`, lines 102–149).
- `Riots_art.tex` Section 2.1 (`\label{eq:ravg}`–`\label{eq:bavg2}`, lines 157–170).
- `Riots_art.tex` Section 2.2 (`\label{eq:Mild}`–`\label{eq:High}`, lines 174–195).
- `Riots_art.tex` Section 2.4 (`\label{eq:PDE_ICr}`–`\label{eq:PDE_ICb}`, lines 406–415).

## Formalization Notes

None in this module (in Algorithm 1 line 115, the printed symbol `Q_d(t)` denotes the bystander
counter `Q_b(t)` introduced on line 107).
-/

public section

namespace Papers.arxiv_2111_03437

/-- The two agent sub-populations in the sports-riot model: rioters and bystanders. -/
inductive AgentKind : Type
  | rioter
  | bystander
  deriving DecidableEq, Repr

instance : Fintype AgentKind where
  elems := {.rioter, .bystander}
  complete x := by cases x <;> simp

/-- A site on an `X × Y` discrete square lattice with exclusion (at most one agent per site). -/
abbrev LatticeOccupancy (X Y : ℕ) : Type :=
  Fin X × Fin Y → Option AgentKind

/-- Indicator `r_{i,j} ∈ {0, 1}` of whether a rioter occupies site `s`. -/
noncomputable def rioterAt {X Y : ℕ} (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) : ℝ :=
  if ω s = some .rioter then 1 else 0

/-- Indicator `b_{i,j} ∈ {0, 1}` of whether a bystander occupies site `s`. -/
noncomputable def bystanderAt {X Y : ℕ} (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) : ℝ :=
  if ω s = some .bystander then 1 else 0

@[simp]
theorem rioterAt_eq_one_iff {X Y : ℕ} (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) :
    rioterAt ω s = 1 ↔ ω s = some .rioter := by
  simp [rioterAt]

@[simp]
theorem rioterAt_eq_zero_iff {X Y : ℕ} (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) :
    rioterAt ω s = 0 ↔ ω s ≠ some .rioter := by
  simp [rioterAt]

@[simp]
theorem bystanderAt_eq_one_iff {X Y : ℕ} (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) :
    bystanderAt ω s = 1 ↔ ω s = some .bystander := by
  simp [bystanderAt]

@[simp]
theorem bystanderAt_eq_zero_iff {X Y : ℕ} (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) :
    bystanderAt ω s = 0 ↔ ω s ≠ some .bystander := by
  simp [bystanderAt]

theorem rioterAt_nonneg {X Y : ℕ} (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) :
    0 ≤ rioterAt ω s := by
  unfold rioterAt
  split_ifs <;> norm_num

theorem bystanderAt_nonneg {X Y : ℕ} (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) :
    0 ≤ bystanderAt ω s := by
  unfold bystanderAt
  split_ifs <;> norm_num

/-- Exclusion process bound: at most one agent (rioter or bystander) occupies site `s`. -/
theorem exclusion_site_bound {X Y : ℕ} (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) :
    rioterAt ω s + bystanderAt ω s ≤ 1 := by
  unfold rioterAt bystanderAt
  cases h : ω s with
  | none => norm_num
  | some k => cases k <;> norm_num

/-- Mutual exclusion at a single site: `r_{i,j} * b_{i,j} = 0`. -/
theorem exclusion_site_mul {X Y : ℕ} (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) :
    rioterAt ω s * bystanderAt ω s = 0 := by
  unfold rioterAt bystanderAt
  cases h : ω s with
  | none => norm_num
  | some k => cases k <;> norm_num

/-- Total number `Q_r` of rioters on the `X × Y` lattice. -/
def rioterCount {X Y : ℕ} (ω : LatticeOccupancy X Y) : ℕ :=
  (Finset.univ.filter fun s ↦ ω s = some .rioter).card

/-- Total number `Q_b` of bystanders on the `X × Y` lattice. -/
def bystanderCount {X Y : ℕ} (ω : LatticeOccupancy X Y) : ℕ :=
  (Finset.univ.filter fun s ↦ ω s = some .bystander).card

/-- Total occupied sites cannot exceed `X * Y` under the exclusion constraint. -/
theorem totalCount_le_card {X Y : ℕ} (ω : LatticeOccupancy X Y) :
    rioterCount ω + bystanderCount ω ≤ X * Y := by
  classical
  unfold rioterCount bystanderCount
  have hdisj : Disjoint (Finset.univ.filter fun s : Fin X × Fin Y ↦ ω s = some .rioter)
      (Finset.univ.filter fun s : Fin X × Fin Y ↦ ω s = some .bystander) := by
    rw [Finset.disjoint_filter]
    intro s _ h1 h2
    rw [h1] at h2
    cases h2
  rw [← Finset.card_union_of_disjoint hdisj]
  calc
    ((Finset.univ.filter fun s ↦ ω s = some .rioter) ∪
        (Finset.univ.filter fun s ↦ ω s = some .bystander)).card
      ≤ (Finset.univ : Finset (Fin X × Fin Y)).card := Finset.card_le_univ _
    _ = X * Y := by simp [Fintype.card_prod]

/-- Four-neighbour von Neumann adjacency (North, South, East, West) on the `X × Y` grid. -/
def IsVonNeumannNeighbor {X Y : ℕ} (s₁ s₂ : Fin X × Fin Y) : Prop :=
  ((s₁.1.val + 1 = s₂.1.val ∨ s₂.1.val + 1 = s₁.1.val) ∧ s₁.2 = s₂.2) ∨
  (s₁.1 = s₂.1 ∧ (s₁.2.val + 1 = s₂.2.val ∨ s₂.2.val + 1 = s₁.2.val))

instance {X Y : ℕ} (s₁ s₂ : Fin X × Fin Y) : Decidable (IsVonNeumannNeighbor s₁ s₂) :=
  inferInstanceAs (Decidable
    (((s₁.1.val + 1 = s₂.1.val ∨ s₂.1.val + 1 = s₁.1.val) ∧ s₁.2 = s₂.2) ∨
     (s₁.1 = s₂.1 ∧ (s₁.2.val + 1 = s₂.2.val ∨ s₂.2.val + 1 = s₁.2.val))))

theorem isVonNeumannNeighbor_symm {X Y : ℕ} {s₁ s₂ : Fin X × Fin Y}
    (h : IsVonNeumannNeighbor s₁ s₂) : IsVonNeumannNeighbor s₂ s₁ := by
  rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨Or.inr h1, h2.symm⟩
  · exact Or.inl ⟨Or.inl h1, h2.symm⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

theorem isVonNeumannNeighbor_irrefl {X Y : ℕ} (s : Fin X × Fin Y) :
    ¬ IsVonNeumannNeighbor s s := by
  unfold IsVonNeumannNeighbor
  omega

/-- Number of von Neumann neighbours of site `s` currently occupied by agents of kind `k`. -/
def vonNeumannNeighborCount {X Y : ℕ} (ω : LatticeOccupancy X Y)
    (s : Fin X × Fin Y) (k : AgentKind) : ℕ :=
  (Finset.univ.filter fun s' ↦ IsVonNeumannNeighbor s s' ∧ ω s' = some k).card

/-- Every lattice site has at most `4` von Neumann neighbours of a given sub-population. -/
theorem vonNeumannNeighborCount_le_four {X Y : ℕ} (ω : LatticeOccupancy X Y)
    (s : Fin X × Fin Y) (k : AgentKind) :
    vonNeumannNeighborCount ω s k ≤ 4 := by
  unfold vonNeumannNeighborCount
  let cand : Finset (Fin X × Fin Y) :=
    Finset.univ.filter fun s' ↦ IsVonNeumannNeighbor s s'
  have hsub : (Finset.univ.filter fun s' ↦ IsVonNeumannNeighbor s s' ∧ ω s' = some k) ⊆ cand := by
    intro s' hs'
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
    exact hs'.1
  have hbound : cand.card ≤ 4 := by
    let f : Fin 4 → Fin X × Fin Y := fun idx ↦
      match idx with
      | ⟨0, _⟩ => if h : s.1.val + 1 < X then (⟨s.1.val + 1, h⟩, s.2) else s
      | ⟨1, _⟩ => if h : 0 < s.1.val then (⟨s.1.val - 1, by omega⟩, s.2) else s
      | ⟨2, _⟩ => if h : s.2.val + 1 < Y then (s.1, ⟨s.2.val + 1, h⟩) else s
      | ⟨3, _⟩ => if h : 0 < s.2.val then (s.1, ⟨s.2.val - 1, by omega⟩) else s
    have hcover : cand ⊆ Finset.univ.image f := by
      intro s' hs'
      have hmem : IsVonNeumannNeighbor s s' := (Finset.mem_filter.mp hs').2
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rcases hmem with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
      · refine ⟨⟨0, by decide⟩, ?_⟩
        simp only [f]
        split_ifs
        · exact Prod.ext (Fin.ext h1) h2
        · omega
      · refine ⟨⟨1, by decide⟩, ?_⟩
        simp only [f]
        split_ifs
        · exact Prod.ext (Fin.ext (by simp only; omega)) h2
        · omega
      · refine ⟨⟨2, by decide⟩, ?_⟩
        simp only [f]
        split_ifs
        · exact Prod.ext h1 (Fin.ext h2)
        · omega
      · refine ⟨⟨3, by decide⟩, ?_⟩
        simp only [f]
        split_ifs
        · exact Prod.ext h1 (Fin.ext (by simp only; omega))
        · omega
    calc
      cand.card ≤ (Finset.univ.image f).card := Finset.card_le_card hcover
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  exact (Finset.card_le_card hsub).trans hbound

/-- Motility update (Algorithm 1 lines 122–127 and 135–140): move an agent from `src` to `dst`
if `src` is occupied and `dst` is empty; otherwise leave the lattice unchanged. -/
def moveAgent {X Y : ℕ} (ω : LatticeOccupancy X Y)
    (src dst : Fin X × Fin Y) : LatticeOccupancy X Y :=
  fun s ↦
    if ω src ≠ none ∧ ω dst = none then
      if s = dst then ω src else if s = src then none else ω s
    else
      ω s

/-- Recruitment update (Algorithm 1 lines 142–144): convert a bystander at `s` into a rioter. -/
def recruitAgent {X Y : ℕ} (ω : LatticeOccupancy X Y)
    (s : Fin X × Fin Y) : LatticeOccupancy X Y :=
  fun s' ↦ if ω s = some .bystander ∧ s' = s then some .rioter else ω s'

/-- Defection update (Algorithm 1 lines 129–131): convert a rioter at `s` into a bystander. -/
def defectAgent {X Y : ℕ} (ω : LatticeOccupancy X Y)
    (s : Fin X × Fin Y) : LatticeOccupancy X Y :=
  fun s' ↦ if ω s = some .rioter ∧ s' = s then some .bystander else ω s'

private lemma card_filter_move {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (src dst : α) (hsrc : p src) (hdst : ¬ p dst) :
    (Finset.univ.filter fun s ↦
      if s = dst then p src else if s = src then False else p s).card =
      (Finset.univ.filter p).card := by
  have hne : src ≠ dst := fun h ↦ hdst (h ▸ hsrc)
  have heq : (Finset.univ.filter fun s ↦
      if s = dst then p src else if s = src then False else p s) =
      insert dst ((Finset.univ.filter p).erase src) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    by_cases hsd : s = dst
    · subst hsd
      simp [hsrc, hne.symm]
    · by_cases hss : s = src
      · subst hss
        simp [hsd]
      · simp [hsd, hss]
  rw [heq, Finset.card_insert_of_notMem, Finset.card_erase_of_mem]
  · exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨src, by simp [hsrc]⟩)
  · simp [hsrc]
  · simp [hdst]

private lemma card_filter_move_neg {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (src dst : α) (hsrc : ¬ p src) (hdst : ¬ p dst) :
    (Finset.univ.filter fun s ↦
      if s = dst then p src else if s = src then False else p s).card =
      (Finset.univ.filter p).card := by
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h1 h2
  · subst h1
    simp [hsrc, hdst]
  · simp [h2, hsrc]
  · rfl

theorem rioterCount_moveAgent {X Y : ℕ} (ω : LatticeOccupancy X Y) (src dst : Fin X × Fin Y) :
    rioterCount (moveAgent ω src dst) = rioterCount ω := by
  classical
  simp only [rioterCount, moveAgent]
  split_ifs with h
  · rcases h with ⟨_, hdst⟩
    have hdst' : ω dst ≠ some .rioter := by simp [hdst]
    by_cases hsrc : ω src = some .rioter
    · convert card_filter_move (fun s ↦ ω s = some .rioter) src dst hsrc hdst' using 2
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
    · convert card_filter_move_neg (fun s ↦ ω s = some .rioter) src dst hsrc hdst' using 2
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
  · rfl

theorem bystanderCount_moveAgent {X Y : ℕ} (ω : LatticeOccupancy X Y) (src dst : Fin X × Fin Y) :
    bystanderCount (moveAgent ω src dst) = bystanderCount ω := by
  classical
  simp only [bystanderCount, moveAgent]
  split_ifs with h
  · rcases h with ⟨_, hdst⟩
    have hdst' : ω dst ≠ some .bystander := by simp [hdst]
    by_cases hsrc : ω src = some .bystander
    · convert card_filter_move (fun s ↦ ω s = some .bystander) src dst hsrc hdst' using 2
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
    · convert card_filter_move_neg (fun s ↦ ω s = some .bystander) src dst hsrc hdst' using 2
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
  · rfl

theorem rioterCount_recruitAgent {X Y : ℕ} (ω : LatticeOccupancy X Y) {s : Fin X × Fin Y}
    (hs : ω s = some .bystander) :
    rioterCount (recruitAgent ω s) = rioterCount ω + 1 := by
  classical
  simp only [rioterCount, recruitAgent]
  have heq : (Finset.univ.filter fun s' ↦
      (if ω s = some .bystander ∧ s' = s then some .rioter else ω s') = some .rioter) =
      insert s (Finset.univ.filter fun s' ↦ ω s' = some .rioter) := by
    ext s'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hss : s' = s
    · subst hss
      simp [hs]
    · simp [hss]
  calc
    (Finset.univ.filter fun s' ↦
        (if ω s = some .bystander ∧ s' = s then some .rioter else ω s') = some .rioter).card
      = (insert s (Finset.univ.filter fun s' ↦ ω s' = some .rioter)).card :=
        congr_arg Finset.card heq
    _ = (Finset.univ.filter fun s' ↦ ω s' = some .rioter).card + 1 := by
        rw [Finset.card_insert_of_notMem]
        simp [hs]

theorem bystanderCount_recruitAgent {X Y : ℕ} (ω : LatticeOccupancy X Y) {s : Fin X × Fin Y}
    (hs : ω s = some .bystander) :
    bystanderCount (recruitAgent ω s) + 1 = bystanderCount ω := by
  classical
  simp only [bystanderCount, recruitAgent]
  have heq : (Finset.univ.filter fun s' ↦
      (if ω s = some .bystander ∧ s' = s then some .rioter else ω s') = some .bystander) =
      (Finset.univ.filter fun s' ↦ ω s' = some .bystander).erase s := by
    ext s'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hss : s' = s
    · subst hss
      simp [hs]
    · simp [hss]
  calc
    (Finset.univ.filter fun s' ↦
        (if ω s = some .bystander ∧ s' = s then some .rioter else ω s') =
          some .bystander).card + 1
      = ((Finset.univ.filter fun s' ↦ ω s' = some .bystander).erase s).card + 1 := by
        rw [congr_arg Finset.card heq]
    _ = (Finset.univ.filter fun s' ↦ ω s' = some .bystander).card := by
        rw [Finset.card_erase_of_mem (by simp [hs])]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨s, by simp [hs]⟩)

theorem rioterCount_defectAgent {X Y : ℕ} (ω : LatticeOccupancy X Y) {s : Fin X × Fin Y}
    (hs : ω s = some .rioter) :
    rioterCount (defectAgent ω s) + 1 = rioterCount ω := by
  classical
  simp only [rioterCount, defectAgent]
  have heq : (Finset.univ.filter fun s' ↦
      (if ω s = some .rioter ∧ s' = s then some .bystander else ω s') = some .rioter) =
      (Finset.univ.filter fun s' ↦ ω s' = some .rioter).erase s := by
    ext s'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hss : s' = s
    · subst hss
      simp [hs]
    · simp [hss]
  calc
    (Finset.univ.filter fun s' ↦
        (if ω s = some .rioter ∧ s' = s then some .bystander else ω s') =
          some .rioter).card + 1
      = ((Finset.univ.filter fun s' ↦ ω s' = some .rioter).erase s).card + 1 := by
        rw [congr_arg Finset.card heq]
    _ = (Finset.univ.filter fun s' ↦ ω s' = some .rioter).card := by
        rw [Finset.card_erase_of_mem (by simp [hs])]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨s, by simp [hs]⟩)

theorem bystanderCount_defectAgent {X Y : ℕ} (ω : LatticeOccupancy X Y) {s : Fin X × Fin Y}
    (hs : ω s = some .rioter) :
    bystanderCount (defectAgent ω s) = bystanderCount ω + 1 := by
  classical
  simp only [bystanderCount, defectAgent]
  have heq : (Finset.univ.filter fun s' ↦
      (if ω s = some .rioter ∧ s' = s then some .bystander else ω s') = some .bystander) =
      insert s (Finset.univ.filter fun s' ↦ ω s' = some .bystander) := by
    ext s'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hss : s' = s
    · subst hss
      simp [hs]
    · simp [hss]
  calc
    (Finset.univ.filter fun s' ↦
        (if ω s = some .rioter ∧ s' = s then some .bystander else ω s') = some .bystander).card
      = (insert s (Finset.univ.filter fun s' ↦ ω s' = some .bystander)).card :=
        congr_arg Finset.card heq
    _ = (Finset.univ.filter fun s' ↦ ω s' = some .bystander).card + 1 := by
        rw [Finset.card_insert_of_notMem]
        simp [hs]

/-- Elementary single-event transition of the discrete ABM (Algorithm 1): unbiased motility to a
von Neumann neighbour, recruitment of a bystander, or defection of a rioter. -/
inductive AbmTransition {X Y : ℕ} : LatticeOccupancy X Y → LatticeOccupancy X Y → Prop
  | move (ω : LatticeOccupancy X Y) (src dst : Fin X × Fin Y)
      (hadj : IsVonNeumannNeighbor src dst) (hocc : ω src ≠ none) (hempty : ω dst = none) :
      AbmTransition ω (moveAgent ω src dst)
  | recruit (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) (hb : ω s = some .bystander) :
      AbmTransition ω (recruitAgent ω s)
  | defect (ω : LatticeOccupancy X Y) (s : Fin X × Fin Y) (hr : ω s = some .rioter) :
      AbmTransition ω (defectAgent ω s)

/-- Multi-step reachability in the discrete ABM. -/
abbrev AbmReachable {X Y : ℕ} : LatticeOccupancy X Y → LatticeOccupancy X Y → Prop :=
  Relation.ReflTransGen AbmTransition

/-- Every elementary ABM transition conserves the total agent count `Q_r + Q_b`. -/
theorem AbmTransition.totalCount_eq {X Y : ℕ} {ω ω' : LatticeOccupancy X Y}
    (h : AbmTransition ω ω') :
    rioterCount ω' + bystanderCount ω' = rioterCount ω + bystanderCount ω := by
  cases h with
  | move src dst _ _ _ =>
    rw [rioterCount_moveAgent, bystanderCount_moveAgent]
  | recruit s hb =>
    have hr := rioterCount_recruitAgent ω hb
    have hby := bystanderCount_recruitAgent ω hb
    omega
  | defect s hr =>
    have hr' := rioterCount_defectAgent ω hr
    have hby := bystanderCount_defectAgent ω hr
    omega

/-- Total agent population `Q_r(t) + Q_b(t)` is conserved along any ABM trajectory. -/
theorem AbmReachable.totalCount_eq {X Y : ℕ} {ω ω' : LatticeOccupancy X Y}
    (h : AbmReachable ω ω') :
    rioterCount ω' + bystanderCount ω' = rioterCount ω + bystanderCount ω := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact step.totalCount_eq.trans ih

/-- Total Gillespie propensity `p = (m + λ_{dn}) Q_r + (m + λ_{rn}) Q_b` (Algorithm 1 line 115). -/
def gillespiePropensity (m lamR lamD : ℝ) (qr qb : ℕ) : ℝ :=
  (m + lamD) * (qr : ℝ) + (m + lamR) * (qb : ℝ)

/-- Gillespie exponential waiting-time increment `τ = -ln(u₁) / p` (Algorithm 1 line 116). -/
noncomputable def gillespieStepDuration (u₁ p : ℝ) : ℝ :=
  -Real.log u₁ / p

/-- For positive motility `m > 0`, non-negative reaction rates, nonempty population `Q_r + Q_b > 0`,
and uniform draw `u₁ ∈ (0, 1)`, the propensity `p` and waiting time `τ` are strictly positive. -/
theorem gillespieStepDuration_pos {m lamR lamD u₁ : ℝ} {qr qb : ℕ}
    (hm : 0 < m) (hR : 0 ≤ lamR) (hD : 0 ≤ lamD) (hpop : 0 < qr + qb)
    (hu0 : 0 < u₁) (hu1 : u₁ < 1) :
    0 < gillespieStepDuration u₁ (gillespiePropensity m lamR lamD qr qb) := by
  have hp : 0 < gillespiePropensity m lamR lamD qr qb := by
    unfold gillespiePropensity
    have hqr : (0 : ℝ) ≤ qr := Nat.cast_nonneg qr
    have hqb : (0 : ℝ) ≤ qb := Nat.cast_nonneg qb
    have hsum : (0 : ℝ) < (qr : ℝ) + (qb : ℝ) := by exact_mod_cast hpop
    nlinarith
  unfold gillespieStepDuration
  apply div_pos _ hp
  have hlog : Real.log u₁ < 0 := Real.log_neg hu0 hu1
  linarith

/-- Ensemble-averaged rioter density `⟨R(t)⟩ = (1 / (P X Y)) ∑_{p=1}^P Q_{r,p}(t)` (eq. (1)). -/
noncomputable def ensembleRioterDensity {P X Y : ℕ}
    (realizations : Fin P → LatticeOccupancy X Y) : ℝ :=
  (∑ p : Fin P, (rioterCount (realizations p) : ℝ)) / ((P * X * Y : ℕ) : ℝ)

/-- Ensemble-averaged bystander density `⟨B(t)⟩ = (1 / (P X Y)) ∑_{p=1}^P Q_{b,p}(t)` (eq. (2)). -/
noncomputable def ensembleBystanderDensity {P X Y : ℕ}
    (realizations : Fin P → LatticeOccupancy X Y) : ℝ :=
  (∑ p : Fin P, (bystanderCount (realizations p) : ℝ)) / ((P * X * Y : ℕ) : ℝ)

theorem ensembleDensity_sum_le_one {P X Y : ℕ} (hP : 0 < P) (hX : 0 < X) (hY : 0 < Y)
    (realizations : Fin P → LatticeOccupancy X Y) :
    ensembleRioterDensity realizations + ensembleBystanderDensity realizations ≤ 1 := by
  unfold ensembleRioterDensity ensembleBystanderDensity
  rw [← add_div, ← Finset.sum_add_distrib]
  have hden : (0 : ℝ) < ((P * X * Y : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hP hX) hY
  rw [div_le_one hden]
  calc
    ∑ p : Fin P, ((rioterCount (realizations p) : ℝ) + (bystanderCount (realizations p) : ℝ))
      ≤ ∑ _p : Fin P, ((X * Y : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact_mod_cast totalCount_le_card (realizations p)
    _ = ((P * X * Y : ℕ) : ℝ) := by simp [Nat.mul_assoc]

/-- Ensemble- and `y`-averaged rioter density `⟨R(x, t)⟩` at column `i` (eq. (3)). -/
noncomputable def yAveragedRioterDensity {P X Y : ℕ}
    (realizations : Fin P → LatticeOccupancy X Y) (i : Fin X) : ℝ :=
  (∑ p : Fin P, ∑ j : Fin Y, rioterAt (realizations p) (i, j)) / ((P * Y : ℕ) : ℝ)

/-- Ensemble- and `y`-averaged bystander density `⟨B(x, t)⟩` at column `i` (eq. (4)). -/
noncomputable def yAveragedBystanderDensity {P X Y : ℕ}
    (realizations : Fin P → LatticeOccupancy X Y) (i : Fin X) : ℝ :=
  (∑ p : Fin P, ∑ j : Fin Y, bystanderAt (realizations p) (i, j)) / ((P * Y : ℕ) : ℝ)

theorem yAveragedDensity_sum_le_one {P X Y : ℕ} (hP : 0 < P) (hY : 0 < Y)
    (realizations : Fin P → LatticeOccupancy X Y) (i : Fin X) :
    yAveragedRioterDensity realizations i + yAveragedBystanderDensity realizations i ≤ 1 := by
  unfold yAveragedRioterDensity yAveragedBystanderDensity
  rw [← add_div, ← Finset.sum_add_distrib]
  have hden : (0 : ℝ) < ((P * Y : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hP hY
  rw [div_le_one hden]
  calc
    ∑ p : Fin P, ((∑ j : Fin Y, rioterAt (realizations p) (i, j)) +
        (∑ j : Fin Y, bystanderAt (realizations p) (i, j)))
      = ∑ p : Fin P, ∑ j : Fin Y,
          (rioterAt (realizations p) (i, j) + bystanderAt (realizations p) (i, j)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_add_distrib]
    _ ≤ ∑ _p : Fin P, ∑ _j : Fin Y, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact exclusion_site_bound (realizations p) (i, j)
    _ = ((P * Y : ℕ) : ℝ) := by simp

/-- Mild Unrest recruitment rates `λ_{rn}`: `0` for `n ∈ {0, 1}` and `1` for `n ∈ {2, 3, 4}`
(eq. (5)). -/
def mildRecruitmentRate (n : Fin 5) : ℝ :=
  if n.val ≤ 1 then 0 else 1

@[simp]
theorem mildRecruitmentRate_apply (n : Fin 5) :
    mildRecruitmentRate n = if n.val ≤ 1 then 0 else 1 := by
  unfold mildRecruitmentRate; rfl

/-- Mild Unrest defection rates `λ_{dn} ≡ 1` (eq. (5)). -/
def mildDefectionRate (_n : Fin 5) : ℝ :=
  1

@[simp]
theorem mildDefectionRate_apply (n : Fin 5) :
    mildDefectionRate n = 1 := by
  unfold mildDefectionRate; rfl

/-- Moderate Unrest recruitment rates `λ_{rn}`: `0` for `n = 0` and `1` for `n ∈ {1, 2, 3, 4}`
(eq. (6)). -/
def moderateRecruitmentRate (n : Fin 5) : ℝ :=
  if n.val = 0 then 0 else 1

@[simp]
theorem moderateRecruitmentRate_apply (n : Fin 5) :
    moderateRecruitmentRate n = if n.val = 0 then 0 else 1 := by
  unfold moderateRecruitmentRate; rfl

/-- Moderate Unrest defection rates `λ_{dn}`: `0` for `n = 0` and `1` for `n ∈ {1, 2, 3, 4}`
(eq. (6)). -/
def moderateDefectionRate (n : Fin 5) : ℝ :=
  if n.val = 0 then 0 else 1

@[simp]
theorem moderateDefectionRate_apply (n : Fin 5) :
    moderateDefectionRate n = if n.val = 0 then 0 else 1 := by
  unfold moderateDefectionRate; rfl

/-- Severe Unrest recruitment rates `λ_{rn} ≡ 1` (eq. (7)). -/
def severeRecruitmentRate (_n : Fin 5) : ℝ :=
  1

@[simp]
theorem severeRecruitmentRate_apply (n : Fin 5) :
    severeRecruitmentRate n = 1 := by
  unfold severeRecruitmentRate; rfl

/-- Severe Unrest defection rates `λ_{dn}`: `0` for `n ∈ {0, 1}` and `1` for `n ∈ {2, 3, 4}`
(eq. (7)). -/
def severeDefectionRate (n : Fin 5) : ℝ :=
  if n.val ≤ 1 then 0 else 1

@[simp]
theorem severeDefectionRate_apply (n : Fin 5) :
    severeDefectionRate n = if n.val ≤ 1 then 0 else 1 := by
  unfold severeDefectionRate; rfl

theorem mildRates_nonneg (n : Fin 5) :
    0 ≤ mildRecruitmentRate n ∧ 0 ≤ mildDefectionRate n := by
  simp only [mildRecruitmentRate_apply, mildDefectionRate_apply]
  split_ifs <;> norm_num

theorem moderateRates_nonneg (n : Fin 5) :
    0 ≤ moderateRecruitmentRate n ∧ 0 ≤ moderateDefectionRate n := by
  simp only [moderateRecruitmentRate_apply, moderateDefectionRate_apply]
  split_ifs <;> norm_num

theorem severeRates_nonneg (n : Fin 5) :
    0 ≤ severeRecruitmentRate n ∧ 0 ≤ severeDefectionRate n := by
  simp only [severeRecruitmentRate_apply, severeDefectionRate_apply]
  split_ifs <;> norm_num

/-- Spatially-dependent initial rioter block profile `r_{i,j}(0)` on the `200 × 20` street
(eq. (32)): density `r₀` on `91 ≤ i ≤ 110, 1 ≤ j ≤ 20`, and `0` otherwise. -/
def streetBlockInitialRioter (r₀ : ℝ) (i j : ℕ) : ℝ :=
  if 91 ≤ i ∧ i ≤ 110 ∧ 1 ≤ j ∧ j ≤ 20 then r₀ else 0

@[simp]
theorem streetBlockInitialRioter_apply (r₀ : ℝ) (i j : ℕ) :
    streetBlockInitialRioter r₀ i j = if 91 ≤ i ∧ i ≤ 110 ∧ 1 ≤ j ∧ j ≤ 20 then r₀ else 0 := by
  unfold streetBlockInitialRioter; rfl

/-- Spatially-dependent initial bystander flanking block profile `b_{i,j}(0)` on the `200 × 20`
street (eq. (33)): density `b₀` on `(61 ≤ i ≤ 80 ∨ 121 ≤ i ≤ 140)` and `1 ≤ j ≤ 20`. -/
def streetBlockInitialBystander (b₀ : ℝ) (i j : ℕ) : ℝ :=
  if ((61 ≤ i ∧ i ≤ 80) ∨ (121 ≤ i ∧ i ≤ 140)) ∧ 1 ≤ j ∧ j ≤ 20 then b₀ else 0

@[simp]
theorem streetBlockInitialBystander_apply (b₀ : ℝ) (i j : ℕ) :
    streetBlockInitialBystander b₀ i j =
      if ((61 ≤ i ∧ i ≤ 80) ∨ (121 ≤ i ∧ i ≤ 140)) ∧ 1 ≤ j ∧ j ≤ 20 then b₀ else 0 := by
  unfold streetBlockInitialBystander; rfl

/-- The central rioter block `[91, 110]` and flanking bystander blocks `[61, 80] ∪ [121, 140]`
are spatially disjoint, so `r_{i,j}(0) + b_{i,j}(0) ≤ 1` whenever `0 ≤ r₀, b₀ ≤ 1`. -/
theorem streetBlockInitial_sum_le_one {r₀ b₀ : ℝ} (hr₀ : r₀ ≤ 1) (hb₀ : b₀ ≤ 1) (i j : ℕ) :
    streetBlockInitialRioter r₀ i j + streetBlockInitialBystander b₀ i j ≤ 1 := by
  simp only [streetBlockInitialRioter_apply, streetBlockInitialBystander_apply]
  split_ifs with h1 h2
  · omega
  · linarith
  · linarith
  · norm_num

end Papers.arxiv_2111_03437
