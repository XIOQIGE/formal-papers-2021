module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Lapauw, Maurice Bruynooghe, Marc
   Denecker, "Justifications and a Reconstruction of Parity Game Solving Algorithms",
   arXiv:2102.01440v1, https://arxiv.org/abs/2102.01440v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.PiLex
public import Papers.arxiv_2102_01440.Justifications
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.RelClasses
import Mathlib.Tactic.Linarith

/-!
# Safe Justifications, the `Justify` Operation, Size Order, and Convergence

This module formalizes Section 4.2 and Section 4.3 (lines 412–650) of Ruben Lapauw, Maurice
Bruynooghe, and Marc Denecker, *Justifications and a Reconstruction of Parity Game Solving
Algorithms* (`arXiv:2102.01440v1`).

## Main definitions

- `Papers.arxiv_2102_01440.Justification.reaching` (`J↓_v`), `reachable` (`J↑_v`),
  `reachableParams` (`Par_J(v)`), `level` (`jl_J(v) : ENat`), and `djLevel` (`jl_J(dj) : ENat`).
- `Papers.arxiv_2102_01440.ParityGame.defaultHyp` (`H_d`) and `Justification.emptySafe`
  (`(V, ∅, H_d)`).
- `Papers.arxiv_2102_01440.Justification.Safe` (Definition `def:extdom`): safe justifications.
- `Papers.arxiv_2102_01440.Justification.Executable` and `Justification.justify`
  (Definition `def:justify`): the `Justify(J, v, dj)` operation and its preconditions.
- `Papers.arxiv_2102_01440.Justification.sizeAt`, `sizeTuple`, and `sizeLt` (Definition,
  lines 550–560): justification size and lexicographic size order `>_s`.

## Main results

- `Papers.arxiv_2102_01440.Justification.emptySafe_safe`: `(V, ∅, H_d)` is a safe justification.
- `Papers.arxiv_2102_01440.Justification.justify_safe` (Lemma 1, `theo:safe`): an executable
  `Justify` operation returns a safe justification.
- `Papers.arxiv_2102_01440.Justification.Safe.exists_executable` (Lemma 2, `theo:monotonic`):
  every safe justification with an unjustified node admits an executable `Justify` step.
- `Papers.arxiv_2102_01440.Justification.justify_sizeLt` (Lemma 3, `theo:size`): every
  executable `Justify` step strictly increases the justification size under `>_s`.
- `Papers.arxiv_2102_01440.Justification.wf_sizeGt`: the reverse size order is well-founded
  on finite parity games.
- `Papers.arxiv_2102_01440.Justification.iterate_justify_solves` and `no_infinite_justify_chain`
  (Theorem 2, `theo:basic`): any iteration of `Justify` steps from a safe justification (in
  particular `(V, ∅, H_d)`) terminates in a safe justification solving `PG`.
- `Papers.arxiv_2102_01440.ParityGame.exists_solution` and `ParamParityGame.exists_solution`:
  memoryless determinacy of finite parity games and finite parametrized parity games proved
  directly from Theorem 2 under standard Lean axioms.
- `Papers.arxiv_2102_01440.Justification.justifyWithReset_safe` and `justifyWithReset_sizeLt`:
  formalization of the larger-reset-set remark (lines 643–644).
-/

public section

namespace Papers.arxiv_2102_01440

universe u

namespace ParityGame

variable {V : Type u} (PG : ParityGame V)

/-- The default hypothesis `H_d(v) = Pr(v) mod 2` (lines 440–443). -/
def defaultHyp (v : V) : Player :=
  Player.ofPriority (PG.priority v)

theorem defaultHyp_eq (v : V) : PG.defaultHyp v = Player.ofPriority (PG.priority v) := by
  unfold defaultHyp; rfl

/-- The maximum priority of a finite parity game (`0` if `V` is empty). -/
def maxPriority [Fintype V] : ℕ :=
  Finset.univ.sup PG.priority

theorem priority_le_maxPriority [Fintype V] (v : V) : PG.priority v ≤ PG.maxPriority :=
  Finset.le_sup (f := PG.priority) (Finset.mem_univ v)

theorem maxPriority_le_iff [Fintype V] {k : ℕ} :
    PG.maxPriority ≤ k ↔ ∀ v : V, PG.priority v ≤ k := by
  simp [maxPriority]

end ParityGame

namespace Justification

variable {V : Type u} {PG : ParityGame V}

/-! ### Section 4.2: Reachability, Justification Levels, and Safe Justifications -/

/-- The set `J↓_v` of nodes reaching `v` in `J`, including `v` (lines 428–429). -/
def reaching (J : Justification PG) (v : V) : Set V :=
  { w : V | J.Reaches w v }

/-- The set `J↑_v` of nodes reachable from `v` in `J`, including `v` (lines 430–431). -/
def reachable (J : Justification PG) (v : V) : Set V :=
  { u : V | J.Reaches v u }

/-- The set `Par_J(v) = J↑_v ∩ dom(P_J)` of parameters (unjustified nodes) reachable from `v`
in `J` (lines 432–433). -/
def reachableParams (J : Justification PG) (v : V) : Set V :=
  { u : V | J.Reaches v u ∧ J.IsUnjustified u }

theorem mem_reaching_iff (J : Justification PG) (v w : V) :
    w ∈ J.reaching v ↔ J.Reaches w v :=
  Iff.rfl

theorem self_mem_reaching (J : Justification PG) (v : V) : v ∈ J.reaching v :=
  J.reaches_refl v

theorem reaching_closedUnderIncoming (J : Justification PG) (v : V) :
    J.ClosedUnderIncoming (J.reaching v) := by
  rw [closedUnderIncoming_iff]
  intro w u hu hadj
  rw [mem_reaching_iff, reaches_iff] at hu ⊢
  exact Relation.ReflTransGen.head hadj hu

theorem mem_reachableParams_iff (J : Justification PG) (v u : V) :
    u ∈ J.reachableParams v ↔ J.Reaches v u ∧ J.IsUnjustified u :=
  Iff.rfl

/-- The justification level `jl_J(v) : ENat` of node `v`: the minimum priority of all parameters
in `Par_J(v)`, or `⊤` (`+∞`) if `Par_J(v) = ∅` (lines 434–435). -/
noncomputable def level (J : Justification PG) (v : V) : ENat :=
  ⨅ u ∈ J.reachableParams v, (PG.priority u : ENat)

/-- The justification level `jl_J(dj) : ENat` of a direct justification `dj`: the minimum of
`jl_J(w)` over `w ∈ dj` (lines 436–438). -/
noncomputable def djLevel (J : Justification PG) (dj : Set V) : ENat :=
  ⨅ w ∈ dj, J.level w

theorem le_level_iff (J : Justification PG) (v : V) (x : ENat) :
    x ≤ J.level v ↔ ∀ u ∈ J.reachableParams v, x ≤ (PG.priority u : ENat) := by
  simp [level]

theorem level_eq_of_reachableParams_eq {J₁ J₂ : Justification PG} {u v : V}
    (h : J₁.reachableParams u = J₂.reachableParams v) : J₁.level u = J₂.level v := by
  simp only [level, h]

theorem level_le_of_mem_reachableParams {J : Justification PG} {v u : V}
    (hu : u ∈ J.reachableParams v) : J.level v ≤ (PG.priority u : ENat) :=
  (le_level_iff J v (J.level v)).mp le_rfl u hu

theorem level_eq_top_iff (J : Justification PG) (v : V) :
    J.level v = ⊤ ↔ J.reachableParams v = ∅ := by
  rw [eq_top_iff, le_level_iff]
  constructor
  · intro h
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    have hle := h u hu
    exact ENat.natCast_ne_top (PG.priority u) (top_le_iff.mp hle)
  · intro h u hu
    rw [h] at hu
    exact False.elim hu

theorem exists_param_of_level_eq_coe {J : Justification PG} {v : V} {p : ℕ}
    (hl : J.level v = (p : ENat)) :
    ∃ u ∈ J.reachableParams v, PG.priority u = p := by
  have hne : (J.reachableParams v).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop := (level_eq_top_iff J v).mpr hemp
    rw [hl] at htop
    exact ENat.natCast_ne_top p htop
  have hne_nat : (PG.priority '' J.reachableParams v).Nonempty := hne.image PG.priority
  let m := WellFounded.min Nat.lt_wfRel.wf (PG.priority '' J.reachableParams v) hne_nat
  have hm_mem : m ∈ PG.priority '' J.reachableParams v :=
    WellFounded.min_mem Nat.lt_wfRel.wf _ hne_nat
  obtain ⟨u, hu, hpu⟩ := hm_mem
  have hm_le : ∀ u' ∈ J.reachableParams v, m ≤ PG.priority u' := by
    intro u' hu'
    by_contra hlt
    exact WellFounded.not_lt_min Nat.lt_wfRel.wf (PG.priority '' J.reachableParams v)
      ⟨u', hu', rfl⟩ (Nat.lt_of_not_ge hlt)
  have hle1 : (m : ENat) ≤ J.level v := by
    rw [le_level_iff]
    intro u' hu'
    exact_mod_cast hm_le u' hu'
  have hle2 : J.level v ≤ (m : ENat) := by
    rw [← hpu]
    exact level_le_of_mem_reachableParams hu
  have heq : (m : ENat) = (p : ENat) := (le_antisymm hle1 hle2).trans hl
  have hmp : m = p := Nat.cast_injective heq
  exact ⟨u, hu, hpu.trans hmp⟩

theorem reaches_eq_of_isUnjustified {J : Justification PG} {v u : V}
    (hu : J.IsUnjustified v) (hreach : J.Reaches v u) : u = v := by
  rw [reaches_iff] at hreach
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hadj _ _ => exact False.elim (J.not_adj_of_isUnjustified hu _ hadj)

theorem level_of_isUnjustified {J : Justification PG} {v : V} (hu : J.IsUnjustified v) :
    J.level v = (PG.priority v : ENat) := by
  apply le_antisymm
  · exact level_le_of_mem_reachableParams ⟨J.reaches_refl v, hu⟩
  · rw [le_level_iff]
    intro u ⟨hreach, _⟩
    rw [reaches_eq_of_isUnjustified hu hreach]

theorem level_le_of_reaches {J : Justification PG} {u v : V} (h : J.Reaches u v) :
    J.level u ≤ J.level v := by
  rw [le_level_iff]
  intro x ⟨hvx, hxu⟩
  exact level_le_of_mem_reachableParams ⟨reaches_trans h hvx, hxu⟩

theorem level_le_of_adj {J : Justification PG} {u v : V} (h : J.graph.Adj u v) :
    J.level u ≤ J.level v :=
  level_le_of_reaches (J.reaches_single h)

theorem le_djLevel_iff (J : Justification PG) (dj : Set V) (x : ENat) :
    x ≤ J.djLevel dj ↔ ∀ w ∈ dj, x ≤ J.level w := by
  simp [djLevel]

theorem djLevel_le_of_mem {J : Justification PG} {dj : Set V} {w : V} (hw : w ∈ dj) :
    J.djLevel dj ≤ J.level w :=
  (le_djLevel_iff J dj (J.djLevel dj)).mp le_rfl w hw

theorem exists_mem_of_djLevel_eq_coe {J : Justification PG} {dj : Set V} {p : ℕ}
    (hne : dj.Nonempty) (hl : J.djLevel dj = (p : ENat)) :
    ∃ w ∈ dj, J.level w = (p : ENat) := by
  have hne_enat : (J.level '' dj).Nonempty := hne.image J.level
  let m := WellFounded.min (wellFounded_lt (α := ENat)) (J.level '' dj) hne_enat
  have hm_mem : m ∈ J.level '' dj :=
    WellFounded.min_mem (wellFounded_lt (α := ENat)) _ hne_enat
  obtain ⟨w, hw, hlw⟩ := hm_mem
  have hm_le : ∀ w' ∈ dj, m ≤ J.level w' := by
    intro w' hw'
    by_contra hlt
    exact WellFounded.not_lt_min (wellFounded_lt (α := ENat)) (J.level '' dj)
      ⟨w', hw', rfl⟩ (lt_of_not_ge hlt)
  have hle1 : m ≤ J.djLevel dj := (le_djLevel_iff J dj m).mpr hm_le
  have hle2 : J.djLevel dj ≤ m := hlw ▸ djLevel_le_of_mem hw
  exact ⟨w, hw, hlw.trans ((le_antisymm hle1 hle2).trans hl)⟩

/-- Definition 6 (`def:extdom`, lines 445–450): a justification `J = (V, D, H)` is *safe* iff
(i) `J` is winning, (ii) every unjustified node `v` has `H(v) = H_d(v)`, and
(iii) every node `v ∈ V` satisfies `jl_J(v) ≥ Pr(v)`. -/
structure Safe (J : Justification PG) : Prop where
  /-- (i) `J` is a winning justification. -/
  winning : J.Winning
  /-- (ii) Every unjustified node has its default winner `H_d(v)`. -/
  unjustified_hyp : ∀ v : V, J.IsUnjustified v → J.hyp v = PG.defaultHyp v
  /-- (iii) Every node has justification level at least its priority. -/
  priority_le_level : ∀ v : V, (PG.priority v : ENat) ≤ J.level v

/-- The initial empty safe justification `(V, ∅, H_d)` (line 457). -/
def emptySafe (PG : ParityGame V) : Justification PG where
  graph := ⊥
  le_game := bot_le
  hyp := PG.defaultHyp

theorem emptySafe_isUnjustified (PG : ParityGame V) (v : V) :
    (emptySafe PG).IsUnjustified v := by
  rw [isUnjustified_iff, isJustified_iff]
  rintro ⟨w, h⟩
  exact h

/-- The empty justification `(V, ∅, H_d)` is safe (lines 457, 622). -/
theorem emptySafe_safe (PG : ParityGame V) : (emptySafe PG).Safe := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [weaklyWinning_iff]
    intro v hj
    exact False.elim ((isUnjustified_iff _ _).mp (emptySafe_isUnjustified PG v) hj)
  · intro π hinf
    rw [isInfPath_iff] at hinf
    exact False.elim (hinf 0)
  · intro v _
    rfl
  · intro v
    rw [level_of_isUnjustified (emptySafe_isUnjustified PG v)]

/-! ### Section 4.3: The Operation `Justify` and Lemmas 1–3 -/

/-- Definition 7 (`def:justify`, lines 466–476): preconditions for `Justify(J, v, dj)` to be
*executable*. -/
structure Executable (J : Justification PG) (v : V) (dj : Set V) : Prop where
  /-- Precondition 1a: `J` is safe. -/
  safe : J.Safe
  /-- Precondition 1b: there exists a player `α` who wins `v` by `dj` under `H`. -/
  exists_winner : ∃ α : Player, PG.WinsBy J.hyp α v dj
  /-- Precondition 2a: if `v` is unjustified, `jl_J(dj) ≥ jl_J(v)`. -/
  le_djLevel_of_unjustified : J.IsUnjustified v → J.level v ≤ J.djLevel dj
  /-- Precondition 2b: if `v` is justified, `jl_J(dj) > jl_J(v)`. -/
  lt_djLevel_of_justified : J.IsJustified v → J.level v < J.djLevel dj

namespace Executable

variable {J : Justification PG} {v : V} {dj : Set V}

/-- The unique player `α` who wins `v` by `dj` under `J.hyp`. -/
noncomputable def winner (h : J.Executable v dj) : Player :=
  h.exists_winner.choose

theorem winsBy (h : J.Executable v dj) : PG.WinsBy J.hyp h.winner v dj :=
  h.exists_winner.choose_spec

theorem winner_eq_of_winsBy (h : J.Executable v dj) {α : Player}
    (hw : PG.WinsBy J.hyp α v dj) : h.winner = α :=
  h.winsBy.unique_player hw

theorem level_le_djLevel (h : J.Executable v dj) : J.level v ≤ J.djLevel dj := by
  by_cases hj : J.IsJustified v
  · exact le_of_lt (h.lt_djLevel_of_justified hj)
  · exact h.le_djLevel_of_unjustified ((isUnjustified_iff J v).mpr hj)

/-- If `dj` wins `v` for the opponent of `H(v)`, then `v` must be unjustified in `J`
(lines 607–608). -/
theorem isUnjustified_of_hyp_ne (h : J.Executable v dj) (hne : J.hyp v ≠ h.winner) :
    J.IsUnjustified v := by
  rw [isUnjustified_iff]
  intro hj
  have h1 := (weaklyWinning_iff J).mp h.safe.winning.weaklyWinning v hj
  exact hne (h1.unique_player h.winsBy)

/-- If `dj` wins `v` for the opponent of `H(v)`, then `jl_J(dj) > Pr(v)` strictly
(lines 609–612). -/
theorem priority_lt_djLevel_of_hyp_ne (h : J.Executable v dj) (hne : J.hyp v ≠ h.winner) :
    (PG.priority v : ENat) < J.djLevel dj := by
  have hunj := h.isUnjustified_of_hyp_ne hne
  have hle : (PG.priority v : ENat) ≤ J.djLevel dj := by
    rw [← level_of_isUnjustified hunj]
    exact h.le_djLevel_of_unjustified hunj
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨w, hw_dj, hlw⟩ := exists_mem_of_djLevel_eq_coe h.winsBy.isDJ.nonempty heq.symm
  obtain ⟨u, ⟨hreach, hu_unj⟩, hpu⟩ := exists_param_of_level_eq_coe hlw
  have hHw : J.hyp w = h.winner := h.winsBy.hyp_eq w hw_dj
  have hHu : J.hyp u = h.winner :=
    (h.safe.winning.weaklyWinning.hyp_eq_of_reaches hreach).symm.trans hHw
  have hHu_def : J.hyp u = PG.defaultHyp u := h.safe.unjustified_hyp u hu_unj
  have hHv_def : J.hyp v = PG.defaultHyp v := h.safe.unjustified_hyp v hunj
  have hdef_eq : PG.defaultHyp u = PG.defaultHyp v := by
    simp only [ParityGame.defaultHyp, hpu]
  exact hne (hHv_def.trans (hdef_eq.symm.trans (hHu_def.symm.trans hHu)))

end Executable

/-- Generalized `Justify` with a custom reset set `R` (remark on lines 641–644): when
`H(v) ≠ α`, resets `R` instead of `J↓_v`. -/
noncomputable def justifyWithReset {J : Justification PG} {v : V} {dj : Set V}
    (h : J.Executable v dj) (R : Set V) : Justification PG :=
  if J.hyp v = h.winner then
    J.update v dj (fun _ hw ↦ h.winsBy.isDJ.adj hw) (J.hyp v)
  else
    (J.resetSet R PG.defaultHyp).update v dj
      (fun _ hw ↦ h.winsBy.isDJ.adj hw) h.winner

/-- Definition 7 (`def:justify`, lines 477–483): the `Justify(J, v, dj)` operation. -/
noncomputable def justify {J : Justification PG} {v : V} {dj : Set V}
    (h : J.Executable v dj) : Justification PG :=
  justifyWithReset h (J.reaching v)

theorem justify_eq_justifyWithReset {J : Justification PG} {v : V} {dj : Set V}
    (h : J.Executable v dj) :
    justify h = justifyWithReset h (J.reaching v) := by
  unfold justify; rfl

theorem justify_eq_update_of_hyp_eq {J : Justification PG} {v : V} {dj : Set V}
    (h : J.Executable v dj) (hHv : J.hyp v = h.winner) :
    justify h = J.update v dj (fun _ hw ↦ h.winsBy.isDJ.adj hw) (J.hyp v) := by
  unfold justify justifyWithReset
  simp [hHv]

theorem justify_eq_reset_update_of_hyp_ne {J : Justification PG} {v : V} {dj : Set V}
    (h : J.Executable v dj) (hHv : J.hyp v ≠ h.winner) :
    justify h = (J.resetSet (J.reaching v) PG.defaultHyp).update v dj
      (fun _ hw ↦ h.winsBy.isDJ.adj hw) h.winner := by
  unfold justify justifyWithReset
  simp [hHv]

/-! ### Helper lemmas for paths and reachability after `update` / `resetSet` -/

/-- If `u` reaches `x` in `J.update v dj hdj α`, then either `u` reaches `x` in `J`,
or `u` reaches `v` in `J` and some `w ∈ dj` reaches `x` in `J`. -/
private theorem reaches_update_cases {J : Justification PG} {v : V} {dj : Set V}
    {hdj : ∀ w ∈ dj, PG.graph.Adj v w} {α : Player} {u x : V}
    (hreach : (J.update v dj hdj α).Reaches u x) :
    J.Reaches u x ∨ (J.Reaches u v ∧ ∃ w ∈ dj, J.Reaches w x) := by
  rw [reaches_iff] at hreach
  induction hreach with
  | refl => exact Or.inl (J.reaches_refl u)
  | @tail b c _ hadj ih =>
    rcases (update_adj_iff J v dj hdj α b c).mp hadj with ⟨rfl, hc⟩ | ⟨_, hadj_old⟩
    · rcases ih with h1 | ⟨h1, _⟩
      · exact Or.inr ⟨h1, c, hc, J.reaches_refl c⟩
      · exact Or.inr ⟨h1, c, hc, J.reaches_refl c⟩
    · rcases ih with h1 | ⟨h1, w, hw, hwx⟩
      · exact Or.inl (reaches_trans h1 (J.reaches_single hadj_old))
      · exact Or.inr ⟨h1, w, hw, reaches_trans hwx (J.reaches_single hadj_old)⟩

/-- If `x ∈ Par_{J[v : dj, α]}(u)` with `dj` nonempty, then either `x ∈ Par_J(u)` or
(`u ∈ J↓_v` and `∃ w ∈ dj, x ∈ Par_J(w)`). -/
private theorem reachableParams_update_cases {J : Justification PG} {v : V} {dj : Set V}
    {hdj : ∀ w ∈ dj, PG.graph.Adj v w} {α : Player} (hne_dj : dj.Nonempty)
    {u x : V} (hx : x ∈ (J.update v dj hdj α).reachableParams u) :
    x ∈ J.reachableParams u ∨ (J.Reaches u v ∧ ∃ w ∈ dj, x ∈ J.reachableParams w) := by
  have hx_ne : x ≠ v := by
    rintro rfl
    obtain ⟨w, hw⟩ := hne_dj
    exact (isUnjustified_iff _ _).mp hx.2
      ((isJustified_iff _ _).mpr ⟨w, (update_adj_eq_iff J x dj hdj α w).mpr hw⟩)
  have hx_unj : J.IsUnjustified x := by
    rw [isUnjustified_iff, isJustified_iff]
    rintro ⟨w, hw⟩
    exact (isUnjustified_iff _ _).mp hx.2
      ((isJustified_iff _ _).mpr ⟨w, (update_adj_ne_iff J v dj hdj α hx_ne w).mpr hw⟩)
  rcases reaches_update_cases hx.1 with h1 | ⟨h1, w, hw, hwx⟩
  · exact Or.inl ⟨h1, hx_unj⟩
  · exact Or.inr ⟨h1, w, hw, ⟨hwx, hx_unj⟩⟩

private theorem not_mem_of_reaches_of_not_mem {J : Justification PG} {R : Set V}
    (hclosed : J.ClosedUnderIncoming R) {u x : V} (hu : u ∉ R) (hreach : J.Reaches u x) :
    x ∉ R := by
  rw [reaches_iff] at hreach
  intro hx
  induction hreach with
  | refl => exact hu hx
  | tail _ hadj ih => exact ih ((closedUnderIncoming_iff J R).mp hclosed hx hadj)

/-- For a set `R` closed under incoming edges in `J`, any node `u ∉ R` reaches the exact same
nodes in `J.resetSet R Hf` as in `J`. -/
private theorem reaches_resetSet_of_not_mem {J : Justification PG} {R : Set V}
    (hclosed : J.ClosedUnderIncoming R) (Hf : V → Player) {u x : V} (hu : u ∉ R) :
    (J.resetSet R Hf).Reaches u x ↔ J.Reaches u x := by
  rw [reaches_iff, reaches_iff]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih => exact ih.tail ((resetSet_adj_iff J R Hf _ _).mp hadj).2
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hreach hadj ih =>
      have hb_not : b ∉ R :=
        not_mem_of_reaches_of_not_mem hclosed hu ((reaches_iff J u b).mpr hreach)
      exact ih.tail ((resetSet_adj_iff J R Hf b c).mpr ⟨hb_not, hadj⟩)

private theorem level_resetSet_of_not_mem {J : Justification PG} {R : Set V}
    (hclosed : J.ClosedUnderIncoming R) (Hf : V → Player) {u : V} (hu : u ∉ R) :
    (J.resetSet R Hf).level u = J.level u := by
  have hparams : (J.resetSet R Hf).reachableParams u = J.reachableParams u := by
    ext x
    simp only [mem_reachableParams_iff, reaches_resetSet_of_not_mem hclosed Hf hu]
    constructor
    · rintro ⟨hreach, hunj⟩
      have hx_not := not_mem_of_reaches_of_not_mem hclosed hu hreach
      refine ⟨hreach, (isUnjustified_iff J x).mpr ?_⟩
      intro hj
      obtain ⟨w, hw⟩ := (isJustified_iff J x).mp hj
      exact (isUnjustified_iff _ _).mp hunj
        ((isJustified_iff _ _).mpr ⟨w, (resetSet_adj_iff J R Hf x w).mpr ⟨hx_not, hw⟩⟩)
    · rintro ⟨hreach, hunj⟩
      refine ⟨hreach, (isUnjustified_iff _ x).mpr ?_⟩
      intro hj
      obtain ⟨w, hw⟩ := (isJustified_iff _ x).mp hj
      exact (isUnjustified_iff J x).mp hunj
        ((isJustified_iff J x).mpr ⟨w, ((resetSet_adj_iff J R Hf x w).mp hw).2⟩)
  simp only [level, hparams]

/-- When `R` is closed under incoming edges and `v ∈ R`, any node `w ∉ R` preserves its
justified status and justification level across `(J.resetSet R Hf).update v dj hdj α`. -/
private theorem isJustified_and_level_update_resetSet_of_not_mem
    {J : Justification PG} {R : Set V} {v : V} {dj : Set V}
    {hdj : ∀ w ∈ dj, PG.graph.Adj v w} {α : Player} (Hf : V → Player)
    (hclosed : J.ClosedUnderIncoming R) (hv_mem_R : v ∈ R) (hdj_ne : dj.Nonempty)
    {w : V} (hwR : w ∉ R) :
    let J' := (J.resetSet R Hf).update v dj hdj α
    (J'.IsJustified w ↔ J.IsJustified w) ∧ J'.level w = J.level w := by
  intro J'
  set J₁ := J.resetSet R Hf
  have hwv : w ≠ v := fun heq ↦ hwR (heq ▸ hv_mem_R)
  constructor
  · rw [isJustified_iff, isJustified_iff]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, ((resetSet_adj_iff J R Hf w u).mp
        ((update_adj_ne_iff J₁ v dj hdj α hwv u).mp hu)).2⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (update_adj_ne_iff J₁ v dj hdj α hwv u).mpr
        ((resetSet_adj_iff J R Hf w u).mpr ⟨hwR, hu⟩)⟩
  · rw [← level_resetSet_of_not_mem hclosed Hf hwR]
    have hparams : J'.reachableParams w = J₁.reachableParams w := by
      ext x
      constructor
      · intro hx
        rcases reachableParams_update_cases hdj_ne hx with h1 | ⟨hreach_v, _⟩
        · exact h1
        · have hreach_J := (reaches_resetSet_of_not_mem hclosed Hf hwR).mp hreach_v
          exact False.elim (not_mem_of_reaches_of_not_mem hclosed hwR hreach_J hv_mem_R)
      · intro hx
        have hreach' : J'.Reaches w x := by
          have hwalk := (reaches_iff J₁ w x).mp hx.1
          clear hx
          rw [reaches_iff]
          induction hwalk with
          | refl => exact Relation.ReflTransGen.refl
          | @tail b c _ hadj ih =>
            have hb_not_v : b ≠ v := by
              rintro rfl
              exact ((resetSet_adj_iff J R Hf _ _).mp hadj).1 hv_mem_R
            exact ih.tail ((update_adj_ne_iff J₁ v dj hdj α hb_not_v c).mpr hadj)
        have hx_not_v : x ≠ v := by
          rintro rfl
          have hreach_J := (reaches_resetSet_of_not_mem hclosed Hf hwR).mp hx.1
          exact not_mem_of_reaches_of_not_mem hclosed hwR hreach_J hv_mem_R
        refine ⟨hreach', (isUnjustified_iff J' x).mpr ?_⟩
        intro hj
        obtain ⟨u, hu⟩ := (isJustified_iff J' x).mp hj
        exact (isUnjustified_iff J₁ x).mp hx.2
          ((isJustified_iff J₁ x).mpr
            ⟨u, (update_adj_ne_iff J₁ v dj hdj α hx_not_v u).mp hu⟩)
    change (⨅ u ∈ J'.reachableParams w, (PG.priority u : ENat)) =
      ⨅ u ∈ J₁.reachableParams w, (PG.priority u : ENat)
    rw [hparams]

/-! ### Lemma 1 (`theo:safe`, lines 491–525) and Larger-Reset-Set Safety (lines 643–644) -/

/-- Generalized Lemma 1 (covering both Lemma 1 `theo:safe` when `R = J↓_v` and the remark on
lines 643–644 for any incoming-closed `R` with `J↓_v ⊆ R` and `jl_J(w) < jl_J(dj)` on `R` when
`H(v) ≠ α`). -/
theorem justifyWithReset_safe [Finite V] {J : Justification PG} {v : V} {dj : Set V}
    (h : J.Executable v dj) {R : Set V}
    (hclosed : J.ClosedUnderIncoming R)
    (hreach_sub : J.reaching v ⊆ R)
    (hR_lt : J.hyp v ≠ h.winner → ∀ w ∈ R, J.level w < J.djLevel dj) :
    (justifyWithReset h R).Safe := by
  set α := h.winner
  have hwins : PG.WinsBy J.hyp α v dj := h.winsBy
  have hdj_adj : ∀ w ∈ dj, PG.graph.Adj v w := fun _ hw ↦ hwins.isDJ.adj hw
  have hdj_ne : dj.Nonempty := hwins.isDJ.nonempty
  unfold justifyWithReset
  split_ifs with hHv
  · -- Case (a): `H(v) = α`, so `J' = J[v : dj, H(v)]`.
    set J' := J.update v dj hdj_adj (J.hyp v)
    have hwins_Hv : PG.WinsBy J.hyp (J.hyp v) v dj := by
      have heq : J.hyp v = α := hHv
      rw [heq]; exact hwins
    have hww' : J'.WeaklyWinning := (prop_operations_iii h.safe.winning.weaklyWinning rfl
      hwins_Hv).1
    have hhyp' : J'.hyp = J.hyp := by
      funext u
      by_cases huv : u = v
      · subst huv; exact update_hyp_eq _ _ _ _ _
      · exact update_hyp_ne _ _ _ _ _ huv
    -- Prove `J'` is winning (every infinite path in `J'` is won by `H'(π 0)`).
    have hwin' : J'.Winning := by
      refine ⟨hww', fun π hinf ↦ ?_⟩
      have hinf_adj : ∀ i : ℕ, J'.graph.Adj (π i) (π (i + 1)) := (isInfPath_iff J' π).mp hinf
      by_cases hfreq : ∃ᶠ i in Filter.atTop, π i = v
      · -- `π` visits `v` infinitely often: `v` must be unjustified in `J`, and every node on
        -- `π` reaches `v` in `J`.
        have hv_unj : J.IsUnjustified v := by
          rw [isUnjustified_iff]
          intro hj
          obtain ⟨i₀, hi₀⟩ := hfreq.exists
          have hstep0 : J'.graph.Adj (π i₀) (π (i₀ + 1)) := hinf_adj i₀
          rw [hi₀, update_adj_eq_iff] at hstep0
          have hnext : ∃ k : ℕ, π (i₀ + 1 + k) = v := by
            obtain ⟨m, hm, hmv⟩ := Filter.frequently_atTop.mp hfreq (i₀ + 1)
            exact ⟨m - (i₀ + 1), by
              have : i₀ + 1 + (m - (i₀ + 1)) = m := by omega
              rw [this]; exact hmv⟩
          classical
          set m := Nat.find hnext
          have hm_eq : π (i₀ + 1 + m) = v := Nat.find_spec hnext
          have hreach_w : J.Reaches (π (i₀ + 1)) v := by
            have hwalk : ∀ t ≤ m, J.Reaches (π (i₀ + 1)) (π (i₀ + 1 + t)) := by
              intro t ht
              induction t with
              | zero => exact J.reaches_refl _
              | succ s ih =>
                have hs_lt : s < m := Nat.lt_of_succ_le ht
                have hne : π (i₀ + 1 + s) ≠ v := Nat.find_min hnext hs_lt
                have hadj := (update_adj_ne_iff J v dj hdj_adj (J.hyp v) hne _).mp
                  (hinf_adj (i₀ + 1 + s))
                have hidx : i₀ + 1 + (s + 1) = i₀ + 1 + s + 1 := by omega
                rw [hidx]
                exact reaches_trans (ih (Nat.le_of_lt hs_lt)) (J.reaches_single hadj)
            rw [← hm_eq]
            exact hwalk m le_rfl
          have h1 : J.level (π (i₀ + 1)) ≤ J.level v := level_le_of_reaches hreach_w
          have h2 : J.level v < J.djLevel dj := h.lt_djLevel_of_justified hj
          have h3 : J.djLevel dj ≤ J.level (π (i₀ + 1)) := djLevel_le_of_mem hstep0
          exact not_lt_of_ge (le_trans h3 h1) h2
        have hle_tail : ∀ i : ℕ, PG.priority (π i) ≤ PG.priority v := by
          intro i
          have hnext : ∃ k : ℕ, π (i + k) = v := by
            obtain ⟨m, hm, hmv⟩ := Filter.frequently_atTop.mp hfreq i
            exact ⟨m - i, by
              have : i + (m - i) = m := by omega
              rw [this]; exact hmv⟩
          classical
          set m := Nat.find hnext
          have hm_eq : π (i + m) = v := Nat.find_spec hnext
          have hreach_i : J.Reaches (π i) v := by
            have hwalk : ∀ t ≤ m, J.Reaches (π i) (π (i + t)) := by
              intro t ht
              induction t with
              | zero => exact J.reaches_refl _
              | succ s ih =>
                have hs_lt : s < m := Nat.lt_of_succ_le ht
                have hne : π (i + s) ≠ v := Nat.find_min hnext hs_lt
                have hadj := (update_adj_ne_iff J v dj hdj_adj (J.hyp v) hne _).mp
                  (hinf_adj (i + s))
                have hidx : i + (s + 1) = i + s + 1 := by omega
                rw [hidx]
                exact reaches_trans (ih (Nat.le_of_lt hs_lt)) (J.reaches_single hadj)
            rw [← hm_eq]
            exact hwalk m le_rfl
          have h1 : (PG.priority (π i) : ENat) ≤ J.level (π i) :=
            h.safe.priority_le_level (π i)
          have h2 : J.level (π i) ≤ J.level v := level_le_of_reaches hreach_i
          have h3 : J.level v = (PG.priority v : ENat) := level_of_isUnjustified hv_unj
          have h4 : (PG.priority (π i) : ENat) ≤ (PG.priority v : ENat) :=
            le_trans h1 (h3 ▸ h2)
          exact Nat.cast_le.mp h4
        have hmax : PG.maxInfPriority π = PG.priority v := by
          rw [PG.maxInfPriority_eq_iff]
          exact ⟨hfreq.mono fun i hi ↦ by rw [hi], Filter.Eventually.of_forall hle_tail⟩
        obtain ⟨i₀, hi₀⟩ := hfreq.exists
        have hhyp_eq : J'.hyp (π 0) = J.hyp v := by
          have := hww'.hyp_eq_along_infPath hinf i₀
          rw [hi₀, hhyp'] at this
          rw [hhyp']
          exact this.symm
        have hHv_def : J.hyp v = PG.defaultHyp v := h.safe.unjustified_hyp v hv_unj
        rw [PG.playWinner_eq, hmax, hhyp_eq, hHv_def, ParityGame.defaultHyp]
      · -- `π` visits `v` only finitely often: it has an infinite tail in `J`.
        rw [Filter.not_frequently] at hfreq
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfreq
        have htail_inf : J.IsInfPath (π.drop N) := by
          rw [isInfPath_iff]
          intro k
          have hne : π (k + N) ≠ v := hN (k + N) (by omega)
          have hadj := hinf_adj (k + N)
          have hidx : k + 1 + N = k + N + 1 := by omega
          change J.graph.Adj (π (k + N)) (π (k + 1 + N))
          rw [hidx]
          exact (update_adj_ne_iff J v dj hdj_adj (J.hyp v) hne _).mp hadj
        have htail_win : PG.playWinner (π.drop N) = J.hyp (π N) := by
          have := h.safe.winning.infPath_winner (π.drop N) htail_inf
          have hdrop0 : (π.drop N) 0 = π N := by
            change π (0 + N) = π N; simp
          rwa [hdrop0] at this
        have hhyp_N : J'.hyp (π N) = J'.hyp (π 0) := hww'.hyp_eq_along_infPath hinf N
        rw [← PG.playWinner_drop π N, htail_win, ← hhyp_N, hhyp']
    -- Prove safety conditions (ii) and (iii) for `J'`.
    refine ⟨hwin', ?_, ?_⟩
    · intro u hu_unj
      have hne : u ≠ v := by
        rintro rfl
        obtain ⟨w, hw⟩ := hdj_ne
        exact (isUnjustified_iff _ _).mp hu_unj
          ((isJustified_iff _ _).mpr ⟨w, (update_adj_eq_iff J u dj hdj_adj (J.hyp u) w).mpr hw⟩)
      rw [hhyp']
      apply h.safe.unjustified_hyp u
      rw [isUnjustified_iff, isJustified_iff]
      rintro ⟨w, hw⟩
      exact (isUnjustified_iff _ _).mp hu_unj
        ((isJustified_iff _ _).mpr ⟨w, (update_adj_ne_iff J v dj hdj_adj (J.hyp v) hne w).mpr hw⟩)
    · intro w
      have hmono : J.level w ≤ J'.level w := by
        rw [le_level_iff]
        intro x hx
        rcases reachableParams_update_cases hdj_ne hx with h1 | ⟨hreach, u, hu_dj, hxu⟩
        · exact level_le_of_mem_reachableParams h1
        · exact le_trans (level_le_of_reaches hreach)
            (le_trans h.level_le_djLevel
              (le_trans (djLevel_le_of_mem hu_dj) (level_le_of_mem_reachableParams hxu)))
      exact le_trans (h.safe.priority_le_level w) hmono
  · -- Case (b): `H(v) ≠ α`, so `J₁ = J.resetSet R H_d` and `J' = J₁[v : dj, α]`.
    have hv_unj : J.IsUnjustified v := h.isUnjustified_of_hyp_ne hHv
    have hv_mem_R : v ∈ R := hreach_sub (J.self_mem_reaching v)
    have hdj_disj : ∀ w ∈ dj, w ∉ R := by
      intro w hw_dj hw_R
      have h1 : J.level w < J.djLevel dj := hR_lt hHv w hw_R
      have h2 : J.djLevel dj ≤ J.level w := djLevel_le_of_mem hw_dj
      exact not_lt_of_ge h2 h1
    set J₁ := J.resetSet R PG.defaultHyp
    set J' := J₁.update v dj hdj_adj α
    have hww₁ : J₁.WeaklyWinning := (prop_operations_ii h.safe.winning.weaklyWinning hclosed _).1
    have hH₁_v : J₁.hyp v = α.opponent := by
      rw [resetSet_hyp_mem J R PG.defaultHyp hv_mem_R, ← h.safe.unjustified_hyp v hv_unj]
      exact Player.eq_opponent_of_ne hHv
    have hnoin₁ : ∀ u : V, ¬ J₁.graph.Adj u v := by
      intro u hadj
      obtain ⟨hu_not, hadj_J⟩ := (resetSet_adj_iff J R PG.defaultHyp u v).mp hadj
      exact hu_not ((closedUnderIncoming_iff J R).mp hclosed hv_mem_R hadj_J)
    have hwins₁ : PG.WinsBy J₁.hyp α v dj := by
      refine ⟨hwins.isDJ, fun w hw ↦ ?_⟩
      rw [resetSet_hyp_not_mem J R PG.defaultHyp (hdj_disj w hw)]
      exact hwins.hyp_eq w hw
    have hop_i := prop_operations_i hww₁ hH₁_v hnoin₁ hwins₁
    have hww' : J'.WeaklyWinning := hop_i.1
    have hnoin' : ∀ u : V, ¬ J'.graph.Adj u v := by
      intro u hadj
      rcases (update_adj_iff J₁ v dj hdj_adj α u v).mp hadj with ⟨_, hv_dj⟩ | ⟨_, hadj₁⟩
      · exact hdj_disj v hv_dj hv_mem_R
      · exact hnoin₁ u hadj₁
    have hwin' : J'.Winning := by
      refine ⟨hww', fun π hinf ↦ ?_⟩
      have hinf_adj := (isInfPath_iff J' π).mp hinf
      have htail_not_v : ∀ k : ℕ, π (k + 1) ≠ v := by
        intro k heq
        exact hnoin' (π k) (heq ▸ hinf_adj k)
      have htail_J : J.IsInfPath (π.drop 1) := by
        rw [isInfPath_iff]
        intro k
        change J.graph.Adj (π (k + 1)) (π (k + 1 + 1))
        have hadj' := hinf_adj (k + 1)
        have hadj₁ := (update_adj_ne_iff J₁ v dj hdj_adj α (htail_not_v k) _).mp hadj'
        exact ((resetSet_adj_iff J R PG.defaultHyp _ _).mp hadj₁).2
      have htail_win : PG.playWinner (π.drop 1) = J.hyp (π 1) := by
        have := h.safe.winning.infPath_winner (π.drop 1) htail_J
        have hdrop0 : (π.drop 1) 0 = π 1 := rfl
        rwa [hdrop0] at this
      have h1_not_R : π 1 ∉ R := by
        have hadj₁ := (update_adj_ne_iff J₁ v dj hdj_adj α (htail_not_v 0) _).mp (hinf_adj 1)
        exact ((resetSet_adj_iff J R PG.defaultHyp _ _).mp hadj₁).1
      have hH'_1 : J'.hyp (π 1) = J.hyp (π 1) := by
        rw [update_hyp_ne J₁ v dj hdj_adj α (htail_not_v 0),
          resetSet_hyp_not_mem J R PG.defaultHyp h1_not_R]
      have hH'_01 : J'.hyp (π 1) = J'.hyp (π 0) := hww'.hyp_eq_along_infPath hinf 1
      rw [← PG.playWinner_drop π 1, htail_win, ← hH'_1, hH'_01]
    refine ⟨hwin', ?_, ?_⟩
    · intro u hu_unj
      have hne : u ≠ v := by
        rintro rfl
        obtain ⟨w, hw⟩ := hdj_ne
        exact (isUnjustified_iff _ _).mp hu_unj
          ((isJustified_iff _ _).mpr ⟨w, (update_adj_eq_iff J₁ u dj hdj_adj α w).mpr hw⟩)
      rw [update_hyp_ne J₁ v dj hdj_adj α hne]
      by_cases huR : u ∈ R
      · exact resetSet_hyp_mem J R PG.defaultHyp huR
      · rw [resetSet_hyp_not_mem J R PG.defaultHyp huR]
        apply h.safe.unjustified_hyp u
        rw [isUnjustified_iff, isJustified_iff]
        rintro ⟨w, hw⟩
        exact (isUnjustified_iff _ _).mp hu_unj
          ((isJustified_iff _ _).mpr ⟨w, (update_adj_ne_iff J₁ v dj hdj_adj α hne w).mpr
            ((resetSet_adj_iff J R PG.defaultHyp u w).mpr ⟨huR, hw⟩)⟩)
    · intro w
      by_cases hwv : w = v
      · subst hwv
        have hle : J.djLevel dj ≤ J'.level w := by
          rw [le_level_iff]
          intro x hx
          rcases reachableParams_update_cases hdj_ne hx with h1 | ⟨_, u, hu_dj, hxu⟩
          · have hx_eq : x = w :=
              reaches_eq_of_isUnjustified (resetSet_isUnjustified_of_mem J R PG.defaultHyp hv_mem_R)
                h1.1
            subst hx_eq
            obtain ⟨u, hu⟩ := hdj_ne
            exact False.elim ((isUnjustified_iff _ _).mp hx.2
              ((isJustified_iff _ _).mpr ⟨u, (update_adj_eq_iff J₁ x dj hdj_adj α u).mpr hu⟩))
          · have hu_not_R : u ∉ R := hdj_disj u hu_dj
            have hlev_eq : J₁.level u = J.level u := level_resetSet_of_not_mem hclosed _ hu_not_R
            exact le_trans (djLevel_le_of_mem hu_dj)
              (hlev_eq ▸ level_le_of_mem_reachableParams hxu)
        exact le_trans (h.safe.priority_le_level w) (le_trans h.level_le_djLevel hle)
      · by_cases hwR : w ∈ R
        · have hw_unj : J'.IsUnjustified w := by
            rw [isUnjustified_iff, isJustified_iff]
            rintro ⟨u, hu⟩
            have hu₁ := (update_adj_ne_iff J₁ v dj hdj_adj α hwv u).mp hu
            exact ((resetSet_adj_iff J R PG.defaultHyp w u).mp hu₁).1 hwR
          rw [level_of_isUnjustified hw_unj]
        · rw [(isJustified_and_level_update_resetSet_of_not_mem PG.defaultHyp hclosed hv_mem_R
            hdj_ne hwR).2]
          exact h.safe.priority_le_level w

/-- Lemma 1 (`theo:safe`, lines 491–525): an executable operation `Justify(J, v, dj)` returns a
safe justification. -/
theorem justify_safe [Finite V] {J : Justification PG} {v : V} {dj : Set V}
    (h : J.Executable v dj) : (justify h).Safe := by
  rw [justify_eq_justifyWithReset]
  refine justifyWithReset_safe h (J.reaching_closedUnderIncoming v) Set.Subset.rfl ?_
  intro hne w hw
  have h1 : J.level w ≤ J.level v := level_le_of_reaches hw
  have h2 : J.level v = (PG.priority v : ENat) :=
    level_of_isUnjustified (h.isUnjustified_of_hyp_ne hne)
  exact lt_of_le_of_lt (h2 ▸ h1) (h.priority_lt_djLevel_of_hyp_ne hne)

/-! ### Lemma 2 (`theo:monotonic`, lines 527–545) -/

/-- Any unjustified node `v` of minimal priority among all unjustified nodes of a safe
justification `J` is justifiable (proof of Lemma 2, lines 535–544; also used by Algorithm 1). -/
theorem Safe.exists_executable_of_min_priority {J : Justification PG} (hs : J.Safe)
    {v : V} (hv : J.IsUnjustified v)
    (hmin : ∀ u : V, J.IsUnjustified u → PG.priority v ≤ PG.priority u) :
    ∃ dj : Set V, J.Executable v dj := by
  obtain ⟨α, dj, hwins⟩ := PG.exists_winsBy J.hyp v
  refine ⟨dj, hs, ⟨α, hwins⟩, ?_, fun hj ↦ absurd hj ((isUnjustified_iff J v).mp hv)⟩
  intro _
  rw [level_of_isUnjustified hv, le_djLevel_iff]
  intro w _
  rw [le_level_iff]
  intro u ⟨_, hu_unj⟩
  exact_mod_cast hmin u hu_unj

/-- Lemma 2 (`theo:monotonic`, lines 527–531): for any safe justification `J`, unless all nodes
are justified (i.e. `J` defines `PG_∅ = PG`), there exist `v` and `dj` such that
`Justify(J, v, dj)` is executable. -/
theorem Safe.exists_executable {J : Justification PG} (hs : J.Safe)
    (hun : ∃ u : V, J.IsUnjustified u) :
    ∃ (v : V) (dj : Set V), J.Executable v dj := by
  have hne : (PG.priority '' { u : V | J.IsUnjustified u }).Nonempty := by
    obtain ⟨u, hu⟩ := hun
    exact ⟨PG.priority u, u, hu, rfl⟩
  let p := WellFounded.min Nat.lt_wfRel.wf (PG.priority '' { u : V | J.IsUnjustified u }) hne
  obtain ⟨v, hv, hpv⟩ := WellFounded.min_mem Nat.lt_wfRel.wf _ hne
  have hmin : ∀ u : V, J.IsUnjustified u → PG.priority v ≤ PG.priority u := by
    intro u hu
    rw [hpv]
    by_contra hlt
    exact WellFounded.not_lt_min Nat.lt_wfRel.wf (PG.priority '' { u : V | J.IsUnjustified u })
      ⟨u, hu, rfl⟩ (Nat.lt_of_not_ge hlt)
  obtain ⟨dj, hex⟩ := hs.exists_executable_of_min_priority hv hmin
  exact ⟨v, dj, hex⟩

/-! ### Justification Size, Lexicographic Order, and Lemma 3 (`theo:size`, lines 550–615) -/

/-- The number `s_i(J)` of justified nodes in `J` with justification level `i : ENat`
(Definition, lines 550–555). -/
noncomputable def sizeAt [Fintype V] (J : Justification PG) (i : ENat) : ℕ := by
  classical
  exact (Finset.univ.filter fun v ↦ J.IsJustified v ∧ J.level v = i).card

/-- Cumulative count of justified nodes with justification level `≥ i`. -/
noncomputable def sizeGe [Fintype V] (J : Justification PG) (i : ENat) : ℕ := by
  classical
  exact (Finset.univ.filter fun v ↦ J.IsJustified v ∧ i ≤ J.level v).card

/-- The tuple `s(J) = (s_{+∞}(J), s_n(J), ..., s_0(J))` indexed by `Fin (PG.maxPriority + 2)`
in descending order of level (Definition, lines 554–555). -/
noncomputable def sizeTuple [Fintype V] (J : Justification PG) : Fin (PG.maxPriority + 2) → ℕ :=
  fun idx ↦
    match idx.val with
    | 0 => J.sizeAt ⊤
    | k + 1 => J.sizeAt ((PG.maxPriority - k : ℕ) : ENat)

private theorem enat_eq_top_or_coe (x : ENat) : x = ⊤ ∨ ∃ p : ℕ, x = (p : ENat) := by
  cases x with
  | top => exact Or.inl rfl
  | coe p => exact Or.inr ⟨p, rfl⟩

/-- Every justification level of a node in `PG` is either `⊤` or `≤ PG.maxPriority`. -/
theorem level_le_maxPriority_or_eq_top [Fintype V] (J : Justification PG) (v : V) :
    J.level v = ⊤ ∨ ∃ p ≤ PG.maxPriority, J.level v = (p : ENat) := by
  rcases enat_eq_top_or_coe (J.level v) with htop | ⟨p, hl⟩
  · exact Or.inl htop
  · obtain ⟨u, _, hpu⟩ := exists_param_of_level_eq_coe hl
    exact Or.inr ⟨p, hpu ▸ PG.priority_le_maxPriority u, hl⟩

/-- Map an index in `Fin (PG.maxPriority + 2)` to the corresponding level in `ENat` in strictly
descending order (`0 ↦ ⊤`, `k + 1 ↦ maxPriority - k`). -/
def idxToLevel [Fintype V] (PG : ParityGame V) (idx : Fin (PG.maxPriority + 2)) : ENat :=
  match idx.val with
  | 0 => ⊤
  | k + 1 => ((PG.maxPriority - k : ℕ) : ENat)

theorem idxToLevel_strictAnti [Fintype V] (PG : ParityGame V) :
    StrictAnti (idxToLevel PG) := by
  intro i j hij
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  have hlt : iv < jv := hij
  cases iv with
  | zero =>
    cases jv with
    | zero => omega
    | succ k =>
      simp only [idxToLevel]
      exact WithTop.coe_lt_top _
  | succ k₁ =>
    cases jv with
    | zero => omega
    | succ k₂ =>
      simp only [idxToLevel]
      exact WithTop.coe_lt_coe.mpr (by omega)

theorem exists_idxToLevel_eq [Fintype V] (PG : ParityGame V) {l : ENat}
    (hl : l = ⊤ ∨ ∃ p ≤ PG.maxPriority, l = (p : ENat)) :
    ∃ idx : Fin (PG.maxPriority + 2), idxToLevel PG idx = l := by
  rcases hl with rfl | ⟨p, hp, rfl⟩
  · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
  · refine ⟨⟨PG.maxPriority - p + 1, by omega⟩, ?_⟩
    simp only [idxToLevel]
    congr 1
    omega

/-- The strict lexicographic order `J₁ <_s J₂` over justifications (Definition, lines 557–560):
there exists a level `i : ENat` with `s_i(J₁) < s_i(J₂)` and `s_j(J₁) = s_j(J₂)` for all `j > i`. -/
def sizeLt [Fintype V] (J₁ J₂ : Justification PG) : Prop :=
  ∃ i : ENat, J₁.sizeAt i < J₂.sizeAt i ∧ ∀ j : ENat, i < j → J₁.sizeAt j = J₂.sizeAt j

theorem sizeAt_eq_zero_of_gt_maxPriority [Fintype V] (J : Justification PG) {i : ENat}
    (hi_top : i ≠ ⊤) (hi_gt : (PG.maxPriority : ENat) < i) : J.sizeAt i = 0 := by
  classical
  unfold sizeAt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ ⟨_, hlv⟩
  rcases J.level_le_maxPriority_or_eq_top v with htop | ⟨p, hp, hpeq⟩
  · exact hi_top (hlv.symm.trans htop)
  · rw [hpeq] at hlv
    rw [← hlv] at hi_gt
    exact not_lt_of_ge (Nat.cast_le.mpr hp) hi_gt

/-- Equivalence between `sizeLt` and the standard lexicographic order on `sizeTuple`. -/
theorem sizeLt_iff_lex [Fintype V] (J₁ J₂ : Justification PG) :
    J₁.sizeLt J₂ ↔ toLex J₁.sizeTuple < toLex J₂.sizeTuple := by
  have htuple : ∀ (J : Justification PG) (k : Fin (PG.maxPriority + 2)),
      J.sizeTuple k = J.sizeAt (idxToLevel PG k) := by
    intro J k
    cases hkv : k.val <;> simp [sizeTuple, idxToLevel, hkv]
  constructor
  · rintro ⟨i, hlt, heq⟩
    have hi_valid : i = ⊤ ∨ ∃ p ≤ PG.maxPriority, i = (p : ENat) := by
      rcases enat_eq_top_or_coe i with rfl | ⟨p, rfl⟩
      · exact Or.inl rfl
      · by_cases hp : p ≤ PG.maxPriority
        · exact Or.inr ⟨p, hp, rfl⟩
        · exfalso
          have hgt : (PG.maxPriority : ENat) < (p : ENat) :=
            WithTop.coe_lt_coe.mpr (Nat.lt_of_not_ge hp)
          have h0 : J₂.sizeAt (p : ENat) = 0 :=
            sizeAt_eq_zero_of_gt_maxPriority J₂ (ENat.natCast_ne_top p) hgt
          rw [h0] at hlt
          exact Nat.not_lt_zero _ hlt
    obtain ⟨idx, hidx⟩ := exists_idxToLevel_eq PG hi_valid
    refine ⟨idx, ?_, ?_⟩
    · intro k hk
      change J₁.sizeTuple k = J₂.sizeTuple k
      rw [htuple J₁ k, htuple J₂ k]
      exact heq _ (hidx ▸ idxToLevel_strictAnti PG hk)
    · change J₁.sizeTuple idx < J₂.sizeTuple idx
      rw [htuple J₁ idx, htuple J₂ idx, hidx]
      exact hlt
  · rintro ⟨idx, heq, hlt⟩
    refine ⟨idxToLevel PG idx, ?_, ?_⟩
    · rw [← htuple J₁ idx, ← htuple J₂ idx]
      exact hlt
    · intro j hj
      by_cases hj_valid : j = ⊤ ∨ ∃ p ≤ PG.maxPriority, j = (p : ENat)
      · obtain ⟨k, hk⟩ := exists_idxToLevel_eq PG hj_valid
        have hk_lt : k < idx := by
          by_contra hnot
          rcases eq_or_lt_of_le (le_of_not_gt hnot) with rfl | hgt
          · exact lt_irrefl _ (hk ▸ hj)
          · exact not_lt_of_gt (idxToLevel_strictAnti PG hgt) (hk ▸ hj)
        rw [← hk, ← htuple J₁ k, ← htuple J₂ k]
        exact heq k hk_lt
      · rcases enat_eq_top_or_coe j with rfl | ⟨p, rfl⟩
        · exact False.elim (hj_valid (Or.inl rfl))
        · have hgt : (PG.maxPriority : ENat) < (p : ENat) := by
            apply WithTop.coe_lt_coe.mpr
            by_contra hle
            exact hj_valid (Or.inr ⟨p, le_of_not_gt hle, rfl⟩)
          rw [sizeAt_eq_zero_of_gt_maxPriority J₁ (ENat.natCast_ne_top p) hgt,
            sizeAt_eq_zero_of_gt_maxPriority J₂ (ENat.natCast_ne_top p) hgt]

theorem sizeAt_le_card [Fintype V] (J : Justification PG) (i : ENat) :
    J.sizeAt i ≤ Fintype.card V := by
  classical
  unfold sizeAt
  exact Finset.card_filter_le _ _

/-- Boundedness of the size tuple: `∑_i s_i(J) ≤ |V|` (line 561). -/
theorem sum_sizeTuple_le_card [Fintype V] (J : Justification PG) :
    ∑ idx : Fin (PG.maxPriority + 2), J.sizeTuple idx ≤ Fintype.card V := by
  classical
  have hdisj :
      ∀ i ∈ (Finset.univ : Finset (Fin (PG.maxPriority + 2))),
      ∀ j ∈ (Finset.univ : Finset (Fin (PG.maxPriority + 2))),
      i ≠ j →
        Disjoint
          (Finset.univ.filter fun v ↦ J.IsJustified v ∧ J.level v = idxToLevel PG i)
          (Finset.univ.filter fun v ↦ J.IsJustified v ∧ J.level v = idxToLevel PG j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_filter]
    intro v _ ⟨_, h1⟩ ⟨_, h2⟩
    exact hij ((idxToLevel_strictAnti PG).injective (h1.symm.trans h2))
  have hsum :
      ∑ idx : Fin (PG.maxPriority + 2), J.sizeTuple idx =
        (Finset.univ.biUnion fun idx : Fin (PG.maxPriority + 2) ↦
          Finset.univ.filter fun v ↦ J.IsJustified v ∧ J.level v = idxToLevel PG idx).card := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    cases hv : idx.val <;> simp only [sizeTuple, idxToLevel, sizeAt, hv]
  rw [hsum]
  exact Finset.card_le_univ _

theorem sizeLt_irrefl [Fintype V] (J : Justification PG) : ¬ J.sizeLt J := by
  rw [sizeLt_iff_lex]
  exact lt_irrefl _

theorem sizeLt_trans [Fintype V] {J₁ J₂ J₃ : Justification PG}
    (h12 : J₁.sizeLt J₂) (h23 : J₂.sizeLt J₃) : J₁.sizeLt J₃ := by
  rw [sizeLt_iff_lex] at h12 h23 ⊢
  exact lt_trans h12 h23

/-- The size order is bounded above and well-founded in the increasing direction: there is no
infinite strictly increasing chain `J_0 <_s J_1 <_s ...` (lines 561, 631). -/
theorem wf_sizeGt [Fintype V] (PG : ParityGame V) :
    WellFounded (fun J₂ J₁ : Justification PG ↦ J₁.sizeLt J₂) := by
  let enc : Justification PG →
      Lex (Fin (PG.maxPriority + 2) → Fin (Fintype.card V + 1)) :=
    fun J ↦ toLex fun idx ↦
      ⟨J.sizeTuple idx, Nat.lt_succ_of_le (by
        cases hv : idx.val <;> simp only [sizeTuple, hv] <;> exact J.sizeAt_le_card _)⟩
  have hmono : ∀ {J₁ J₂ : Justification PG}, J₁.sizeLt J₂ → enc J₁ < enc J₂ := by
    intro J₁ J₂ hlt
    rw [sizeLt_iff_lex] at hlt
    rcases hlt with ⟨idx, heq, hidx⟩
    refine ⟨idx, fun k hk ↦ ?_, hidx⟩
    exact Fin.ext (heq k hk)
  have hwf : WellFounded (fun a b : Lex (Fin (PG.maxPriority + 2) → Fin (Fintype.card V + 1)) ↦
      b < a) :=
    Finite.wellFounded_of_trans_of_irrefl (· > ·)
  exact Subrelation.wf (fun h ↦ hmono h) (InvImage.wf enc hwf)

private theorem sizeGe_eq_sum_prefix [Fintype V] (J : Justification PG)
    (idx : Fin (PG.maxPriority + 2)) :
    J.sizeGe (idxToLevel PG idx) = ∑ k ∈ Finset.univ.filter (· ≤ idx), J.sizeTuple k := by
  classical
  have hset :
      (Finset.univ.filter fun v ↦ J.IsJustified v ∧ idxToLevel PG idx ≤ J.level v) =
        (Finset.univ.filter (· ≤ idx)).biUnion fun k ↦
          Finset.univ.filter fun v ↦ J.IsJustified v ∧ J.level v = idxToLevel PG k := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hj, hlev⟩
      obtain ⟨k, hk⟩ := exists_idxToLevel_eq PG (J.level_le_maxPriority_or_eq_top v)
      refine ⟨k, ?_, hj, hk.symm⟩
      by_contra hnot
      have hgt : idx < k := lt_of_not_ge hnot
      have hlt' : idxToLevel PG k < idxToLevel PG idx := idxToLevel_strictAnti PG hgt
      exact not_lt_of_ge hlev (hk ▸ hlt')
    · rintro ⟨k, hk, hj, hlev⟩
      refine ⟨hj, ?_⟩
      rw [hlev]
      exact (idxToLevel_strictAnti PG).antitone hk
  have hdisj :
      ∀ i ∈ Finset.univ.filter (· ≤ idx), ∀ j ∈ Finset.univ.filter (· ≤ idx), i ≠ j →
        Disjoint
          (Finset.univ.filter fun v ↦ J.IsJustified v ∧ J.level v = idxToLevel PG i)
          (Finset.univ.filter fun v ↦ J.IsJustified v ∧ J.level v = idxToLevel PG j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_filter]
    intro v _ ⟨_, h1⟩ ⟨_, h2⟩
    exact hij ((idxToLevel_strictAnti PG).injective (h1.symm.trans h2))
  unfold sizeGe
  rw [hset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases hv : k.val <;> simp only [sizeTuple, idxToLevel, sizeAt, hv]

/-- Key cumulative-count helper for Lemma 3: if `J₁.sizeGe p ≤ J₂.sizeGe p` for every `p` and
strictly `<` for some `p₀`, then `J₁.sizeLt J₂`. -/
private theorem sizeLt_of_sizeGe_le [Fintype V] {J₁ J₂ : Justification PG}
    (hle : ∀ p : ENat, J₁.sizeGe p ≤ J₂.sizeGe p)
    (hlt : ∃ p₀ : ENat, J₁.sizeGe p₀ < J₂.sizeGe p₀) :
    J₁.sizeLt J₂ := by
  classical
  have hne : J₁.sizeTuple ≠ J₂.sizeTuple := by
    intro heq
    obtain ⟨p₀, hp₀⟩ := hlt
    have hsame : J₁.sizeGe p₀ = J₂.sizeGe p₀ := by
      by_cases hvalid : p₀ = ⊤ ∨ ∃ p ≤ PG.maxPriority, p₀ = (p : ENat)
      · obtain ⟨idx, rfl⟩ := exists_idxToLevel_eq PG hvalid
        rw [sizeGe_eq_sum_prefix J₁ idx, sizeGe_eq_sum_prefix J₂ idx, heq]
      · have hp_gt : (PG.maxPriority : ENat) < p₀ := by
          rcases enat_eq_top_or_coe p₀ with rfl | ⟨p, rfl⟩
          · exact False.elim (hvalid (Or.inl rfl))
          · apply WithTop.coe_lt_coe.mpr
            by_contra hle'
            exact hvalid (Or.inr ⟨p, le_of_not_gt hle', rfl⟩)
        have htop_eq : ∀ J : Justification PG,
            J.sizeGe p₀ = J.sizeTuple ⟨0, Nat.zero_lt_succ _⟩ := by
          intro J
          simp only [sizeGe, sizeTuple, sizeAt]
          congr 1
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hj, hlev⟩
            refine ⟨hj, ?_⟩
            rcases J.level_le_maxPriority_or_eq_top v with htop | ⟨p, hp, hpeq⟩
            · exact htop
            · exfalso
              rw [hpeq] at hlev
              exact not_lt_of_ge (le_trans hlev (Nat.cast_le.mpr hp)) hp_gt
          · rintro ⟨hj, htop⟩
            exact ⟨hj, htop ▸ le_top⟩
        rw [htop_eq J₁, htop_eq J₂, heq]
    exact ne_of_lt hp₀ hsame
  rw [sizeLt_iff_lex]
  have hex : ({ k : Fin (PG.maxPriority + 2) | J₁.sizeTuple k ≠ J₂.sizeTuple k }).Nonempty := by
    by_contra hall
    rw [Set.not_nonempty_iff_eq_empty] at hall
    apply hne
    funext k
    by_contra hkne
    have hk : k ∈ ({ k : Fin (PG.maxPriority + 2) | J₁.sizeTuple k ≠ J₂.sizeTuple k }) := hkne
    rw [hall] at hk
    exact hk
  let idx := WellFounded.min (wellFounded_lt (α := Fin (PG.maxPriority + 2)))
    { k | J₁.sizeTuple k ≠ J₂.sizeTuple k } hex
  have hidx_ne : J₁.sizeTuple idx ≠ J₂.sizeTuple idx :=
    WellFounded.min_mem (wellFounded_lt (α := Fin (PG.maxPriority + 2)))
      { k | J₁.sizeTuple k ≠ J₂.sizeTuple k } hex
  have hprev : ∀ k < idx, J₁.sizeTuple k = J₂.sizeTuple k := by
    intro k hk
    by_contra hkne
    exact WellFounded.not_lt_min (wellFounded_lt (α := Fin (PG.maxPriority + 2)))
      { k | J₁.sizeTuple k ≠ J₂.sizeTuple k } hkne hk
  refine ⟨idx, hprev, ?_⟩
  have hsum_le :
      ∑ k ∈ Finset.univ.filter (· ≤ idx), J₁.sizeTuple k ≤
        ∑ k ∈ Finset.univ.filter (· ≤ idx), J₂.sizeTuple k := by
    rw [← sizeGe_eq_sum_prefix J₁ idx, ← sizeGe_eq_sum_prefix J₂ idx]
    exact hle (idxToLevel PG idx)
  have hsplit : ∀ f : Fin (PG.maxPriority + 2) → ℕ,
      ∑ k ∈ Finset.univ.filter (· ≤ idx), f k =
        (∑ k ∈ Finset.univ.filter (· < idx), f k) + f idx := by
    intro f
    have hunion : Finset.univ.filter (· ≤ idx) =
        insert idx (Finset.univ.filter (· < idx)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    rw [hunion, Finset.sum_insert (by simp), add_comm]
  rw [hsplit J₁.sizeTuple, hsplit J₂.sizeTuple] at hsum_le
  have hlt_sum_eq :
      ∑ k ∈ Finset.univ.filter (· < idx), J₁.sizeTuple k =
        ∑ k ∈ Finset.univ.filter (· < idx), J₂.sizeTuple k :=
    Finset.sum_congr rfl fun k hk ↦ hprev k (Finset.mem_filter.mp hk).2
  rw [hlt_sum_eq] at hsum_le
  change J₁.sizeTuple idx < J₂.sizeTuple idx
  omega

/-- Generalized Lemma 3 (covering both Lemma 3 `theo:size` when `R = J↓_v` and the remark on
lines 643–644 for any incoming-closed `R` with `J↓_v ⊆ R ⊆ {w | jl_J(w) < jl_J(dj)}`). -/
theorem justifyWithReset_sizeLt [Fintype V] {J : Justification PG} {v : V} {dj : Set V}
    (h : J.Executable v dj) {R : Set V}
    (hclosed : J.ClosedUnderIncoming R)
    (hreach_sub : J.reaching v ⊆ R)
    (hR_lt : J.hyp v ≠ h.winner → ∀ w ∈ R, J.level w < J.djLevel dj) :
    J.sizeLt (justifyWithReset h R) := by
  classical
  set α := h.winner
  have hwins : PG.WinsBy J.hyp α v dj := h.winsBy
  have hdj_adj : ∀ w ∈ dj, PG.graph.Adj v w := fun _ hw ↦ hwins.isDJ.adj hw
  have hdj_ne : dj.Nonempty := hwins.isDJ.nonempty
  unfold justifyWithReset
  split_ifs with hHv
  · -- Case (a): `H(v) = α`, so `J' = J[v : dj, H(v)]`.
    set J' := J.update v dj hdj_adj (J.hyp v)
    have hjust_mono : ∀ w : V, J.IsJustified w → J'.IsJustified w := by
      intro w hw
      rw [isJustified_iff] at hw ⊢
      by_cases hwv : w = v
      · subst hwv
        obtain ⟨u, hu⟩ := hdj_ne
        exact ⟨u, (update_adj_eq_iff J w dj hdj_adj (J.hyp w) u).mpr hu⟩
      · obtain ⟨u, hu⟩ := hw
        exact ⟨u, (update_adj_ne_iff J v dj hdj_adj (J.hyp v) hwv u).mpr hu⟩
    have hlev_mono : ∀ w : V, J.level w ≤ J'.level w := by
      intro w
      rw [le_level_iff]
      intro x hx
      rcases reachableParams_update_cases hdj_ne hx with h1 | ⟨hreach, u, hu_dj, hxu⟩
      · exact level_le_of_mem_reachableParams h1
      · exact le_trans (level_le_of_reaches hreach)
          (le_trans h.level_le_djLevel
            (le_trans (djLevel_le_of_mem hu_dj) (level_le_of_mem_reachableParams hxu)))
    have hge_le : ∀ p : ENat, J.sizeGe p ≤ J'.sizeGe p := by
      intro p
      unfold sizeGe
      refine Finset.card_le_card ?_
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hjust_mono w hw.1, le_trans hw.2 (hlev_mono w)⟩
    have hv_just' : J'.IsJustified v := by
      rw [isJustified_iff]
      obtain ⟨u, hu⟩ := hdj_ne
      exact ⟨u, (update_adj_eq_iff J v dj hdj_adj (J.hyp v) u).mpr hu⟩
    have hv_lev' : J.djLevel dj ≤ J'.level v := by
      rw [le_level_iff]
      intro x hx
      rcases reachableParams_update_cases hdj_ne hx with _ | ⟨_, u, hu_dj, hxu⟩
      · have hx_ne : x ≠ v := by
          rintro rfl
          exact (isUnjustified_iff _ _).mp hx.2 hv_just'
        have hstep_v : ∃ u ∈ dj, J.Reaches u x := by
          have hgen : ∀ ⦃y : V⦄, J'.Reaches v y → y ≠ v → ∃ u ∈ dj, J.Reaches u y := by
            intro y hy hne
            rw [reaches_iff] at hy
            induction hy with
            | refl => exact absurd rfl hne
            | @tail b c _ hadj ih =>
              rcases (update_adj_iff J v dj hdj_adj (J.hyp v) b c).mp hadj with
                ⟨rfl, hc⟩ | ⟨hb_ne, hadj_old⟩
              · exact ⟨c, hc, J.reaches_refl c⟩
              · obtain ⟨u, hu_dj, hub⟩ := ih hb_ne
                exact ⟨u, hu_dj, reaches_trans hub (J.reaches_single hadj_old)⟩
          exact hgen hx.1 hx_ne
        obtain ⟨u, hu_dj, hux⟩ := hstep_v
        have hx_unj : J.IsUnjustified x := by
          rw [isUnjustified_iff, isJustified_iff]
          rintro ⟨y, hy⟩
          exact (isUnjustified_iff _ _).mp hx.2
            ((isJustified_iff _ _).mpr
              ⟨y, (update_adj_ne_iff J v dj hdj_adj (J.hyp v) hx_ne y).mpr hy⟩)
        exact le_trans (djLevel_le_of_mem hu_dj) (level_le_of_mem_reachableParams ⟨hux, hx_unj⟩)
      · exact le_trans (djLevel_le_of_mem hu_dj) (level_le_of_mem_reachableParams hxu)
    apply sizeLt_of_sizeGe_le hge_le
    refine ⟨J'.level v, ?_⟩
    unfold sizeGe
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hjust_mono w hw.1, le_trans hw.2 (hlev_mono w)⟩
    · intro heq
      have hv_in :
          v ∈ Finset.univ.filter fun w ↦ J'.IsJustified w ∧ J'.level v ≤ J'.level w := by
        simp [hv_just']
      rw [← heq, Finset.mem_filter] at hv_in
      by_cases hj : J.IsJustified v
      · have hlt := h.lt_djLevel_of_justified hj
        exact not_lt_of_ge (le_trans hv_lev' hv_in.2.2) hlt
      · exact hj hv_in.2.1
  · -- Case (b): `H(v) ≠ α`, so `J₁ = J.resetSet R H_d` and `J' = J₁[v : dj, α]`.
    have hv_unj : J.IsUnjustified v := h.isUnjustified_of_hyp_ne hHv
    have hv_not_just : ¬ J.IsJustified v := (isUnjustified_iff J v).mp hv_unj
    have hv_mem_R : v ∈ R := hreach_sub (J.self_mem_reaching v)
    have hdj_disj : ∀ w ∈ dj, w ∉ R := by
      intro w hw_dj hw_R
      exact not_lt_of_ge (djLevel_le_of_mem hw_dj) (hR_lt hHv w hw_R)
    set J₁ := J.resetSet R PG.defaultHyp
    set J' := J₁.update v dj hdj_adj α
    have hout_eq : ∀ w ∉ R, (J'.IsJustified w ↔ J.IsJustified w) ∧ J'.level w = J.level w :=
      fun _ hwR ↦ isJustified_and_level_update_resetSet_of_not_mem PG.defaultHyp hclosed hv_mem_R
        hdj_ne hwR
    have hv_just' : J'.IsJustified v := by
      rw [isJustified_iff]
      obtain ⟨u, hu⟩ := hdj_ne
      exact ⟨u, (update_adj_eq_iff J₁ v dj hdj_adj α u).mpr hu⟩
    have hv_lev' : J'.level v = J.djLevel dj := by
      apply le_antisymm
      · rw [le_djLevel_iff]
        intro u hu_dj
        have hu_not_R : u ∉ R := hdj_disj u hu_dj
        rw [← (hout_eq u hu_not_R).2]
        exact level_le_of_adj ((update_adj_eq_iff J₁ v dj hdj_adj α u).mpr hu_dj)
      · rw [le_level_iff]
        intro x hx
        rcases reachableParams_update_cases hdj_ne hx with h1 | ⟨_, u, hu_dj, hxu⟩
        · have hx_eq :=
            reaches_eq_of_isUnjustified (resetSet_isUnjustified_of_mem J R PG.defaultHyp hv_mem_R)
              h1.1
          subst hx_eq
          exact False.elim ((isUnjustified_iff _ _).mp hx.2 hv_just')
        · have hu_not_R : u ∉ R := hdj_disj u hu_dj
          have hlev_eq := level_resetSet_of_not_mem hclosed PG.defaultHyp hu_not_R
          exact le_trans (djLevel_le_of_mem hu_dj)
            (hlev_eq ▸ level_le_of_mem_reachableParams hxu)
    have hreset_not_just : ∀ w ∈ R, w ≠ v → ¬ J'.IsJustified w := by
      intro w hwR hwv hj
      obtain ⟨u, hu⟩ := (isJustified_iff J' w).mp hj
      exact ((resetSet_adj_iff J R PG.defaultHyp w u).mp
        ((update_adj_ne_iff J₁ v dj hdj_adj α hwv u).mp hu)).1 hwR
    refine ⟨J.djLevel dj, ?_, ?_⟩
    · unfold sizeAt
      have hset :
          (Finset.univ.filter fun w ↦ J'.IsJustified w ∧ J'.level w = J.djLevel dj) =
            insert v (Finset.univ.filter fun w ↦ J.IsJustified w ∧ J.level w = J.djLevel dj) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hwv : w = v
        · subst hwv
          simp [hv_just', hv_lev']
        · by_cases hwR : w ∈ R
          · have h1 := hreset_not_just w hwR hwv
            have h2 : J.level w ≠ J.djLevel dj := ne_of_lt (hR_lt hHv w hwR)
            simp [hwv, h1, h2]
          · simp [hwv, (hout_eq w hwR).1, (hout_eq w hwR).2]
      have hv_not_in :
          v ∉ Finset.univ.filter fun w ↦ J.IsJustified w ∧ J.level w = J.djLevel dj := by
        simp [hv_not_just]
      rw [hset, Finset.card_insert_of_notMem hv_not_in]
      exact Nat.lt_succ_self _
    · intro j hj
      unfold sizeAt
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hwv : w = v
      · subst hwv
        have hne_j : J.djLevel dj ≠ j := ne_of_lt hj
        simp [hv_not_just, hv_lev', hne_j]
      · by_cases hwR : w ∈ R
        · have h1 := hreset_not_just w hwR hwv
          have h2 : J.level w ≠ j := ne_of_lt (lt_trans (hR_lt hHv w hwR) hj)
          simp [h1, h2]
        · rw [(hout_eq w hwR).1, (hout_eq w hwR).2]

/-- Lemma 3 (`theo:size`, lines 586–615): an executable `Justify(J, v, dj)` step strictly
increases the justification size `s(J') >_s s(J)`. -/
theorem justify_sizeLt [Fintype V] {J : Justification PG} {v : V} {dj : Set V}
    (h : J.Executable v dj) : J.sizeLt (justify h) := by
  rw [justify_eq_justifyWithReset]
  refine justifyWithReset_sizeLt h (J.reaching_closedUnderIncoming v) Set.Subset.rfl ?_
  intro hne w hw
  have h1 : J.level w ≤ J.level v := level_le_of_reaches hw
  have h2 : J.level v = (PG.priority v : ENat) :=
    level_of_isUnjustified (h.isUnjustified_of_hyp_ne hne)
  exact lt_of_le_of_lt (h2 ▸ h1) (h.priority_lt_djLevel_of_hyp_ne hne)

/-! ### Theorem 2 (`theo:basic`, lines 617–633) and Memoryless Determinacy -/

/-- A step-selection policy for the nondeterministic `Justify` algorithm: given any safe
justification with an unjustified node, picks an arbitrary executable `(v, dj)`. -/
abbrev StepPolicy (PG : ParityGame V) : Type u :=
  ∀ (J : Justification PG), J.Safe → (∃ u : V, J.IsUnjustified u) →
    { p : V × Set V // J.Executable p.1 p.2 }

/-- Theorem 2 (`theo:basic`, termination of arbitrary sequences): there is no infinite sequence
of executable `Justify` steps on a finite parity game. -/
theorem no_infinite_justify_chain [Finite V] (J : ℕ → Justification PG)
    (v : ℕ → V) (dj : ℕ → Set V)
    (hex : ∀ k : ℕ, (J k).Executable (v k) (dj k))
    (hstep : ∀ k : ℕ, J (k + 1) = justify (hex k)) : False := by
  have _ : Fintype V := Fintype.ofFinite V
  have hwf := wf_sizeGt PG
  have hnot_acc : ∀ x : Justification PG,
      (∃ k : ℕ, J k = x) → ¬ Acc (fun J₂ J₁ : Justification PG ↦ J₁.sizeLt J₂) x := by
    intro x hx hacc_x
    induction hacc_x with
    | intro y _ ih =>
      obtain ⟨k, rfl⟩ := hx
      have hlt : (J k).sizeLt (J (k + 1)) := by
        rw [hstep k]
        exact justify_sizeLt (hex k)
      exact ih (J (k + 1)) hlt ⟨k + 1, rfl⟩
  exact hnot_acc (J 0) ⟨0, rfl⟩ (hwf.apply (J 0))

/-- Iterating a nondeterministic `Justify` policy from a safe justification, terminating at a
completely justified safe justification solving `PG`. -/
noncomputable def iterateJustify [Fintype V] (policy : StepPolicy PG)
    (J : Justification PG) (hs : J.Safe) :
    { J' : Justification PG // J'.Safe ∧ (∀ v : V, J'.IsJustified v) ∧
      (J' = J ∨ J.sizeLt J') } := by
  classical
  let C : Justification PG → Type u := fun J ↦
    J.Safe → { J' : Justification PG // J'.Safe ∧ (∀ v : V, J'.IsJustified v) ∧
      (J' = J ∨ J.sizeLt J') }
  exact WellFounded.fix (C := C) (wf_sizeGt PG)
    (fun J ih hs ↦
      if hun : ∃ u : V, J.IsUnjustified u then
        let step := policy J hs hun
        let J₁ := justify step.2
        have hlt : J.sizeLt J₁ := justify_sizeLt step.2
        have hs₁ : J₁.Safe := justify_safe step.2
        let res := ih J₁ hlt hs₁
        ⟨res.1, res.2.1, res.2.2.1, Or.inr (by
          rcases res.2.2.2 with heq | hlt2
          · rw [heq]; exact hlt
          · exact sizeLt_trans hlt hlt2)⟩
      else
        ⟨J, hs, fun v ↦ by
          by_contra hnv
          exact hun ⟨v, (isUnjustified_iff J v).mpr hnv⟩, Or.inl rfl⟩)
    J hs

/-- Theorem 2 (`theo:basic`, lines 617–620): any iteration of `Justify` steps from a safe
justification `J₀` eventually produces a safe justification with no unjustified nodes, hence
solves `PG`. -/
theorem iterate_justify_solves [Fintype V] (policy : StepPolicy PG)
    (J₀ : Justification PG) (hs₀ : J₀.Safe) :
    let res := iterateJustify policy J₀ hs₀
    res.1.Safe ∧ (∀ v : V, res.1.IsJustified v) ∧
      PG.IsSolution res.1.hyp
        (res.1.inducedStrategy res.2.1.winning.weaklyWinning .even)
        (res.1.inducedStrategy res.2.1.winning.weaklyWinning .odd) := by
  set res := iterateJustify policy J₀ hs₀
  exact ⟨res.2.1, res.2.2.1, res.2.1.winning.solves_game res.2.2.1⟩

/-- Theorem 2 (`theo:basic`, starting from `(V, ∅, H_d)`): iterating `Justify` from the empty
safe justification `(V, ∅, H_d)` under any step policy solves `PG`. -/
theorem iterate_justify_from_empty_solves [Fintype V] (policy : StepPolicy PG) :
    let res := iterateJustify policy (emptySafe PG) (emptySafe_safe PG)
    res.1.Safe ∧ (∀ v : V, res.1.IsJustified v) ∧
      PG.IsSolution res.1.hyp
        (res.1.inducedStrategy res.2.1.winning.weaklyWinning .even)
        (res.1.inducedStrategy res.2.1.winning.weaklyWinning .odd) :=
  iterate_justify_solves policy (emptySafe PG) (emptySafe_safe PG)

end Justification

namespace ParityGame

variable {V : Type u}

/-- Memoryless determinacy of finite parity games (Emerson–Jutla 1991, cited line 210), proved
directly from Theorem 2 (`theo:basic`) under standard Lean axioms. -/
theorem exists_solution [Finite V] (PG : ParityGame V) :
    ∃ (W : V → Player) (σ₀ : Strategy PG .even) (σ₁ : Strategy PG .odd),
      PG.IsSolution W σ₀ σ₁ := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let policy : Justification.StepPolicy PG := fun J hs hun ↦
    let hex := hs.exists_executable hun
    ⟨(hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec⟩
  let res := Justification.iterateJustify policy (Justification.emptySafe PG)
    (Justification.emptySafe_safe PG)
  exact ⟨res.1.hyp,
    res.1.inducedStrategy res.2.1.winning.weaklyWinning .even,
    res.1.inducedStrategy res.2.1.winning.weaklyWinning .odd,
    res.2.1.winning.solves_game res.2.2.1⟩

end ParityGame

namespace ParamParityGame

variable {V : Type u}

/-- Every finite parametrized parity game has a memoryless solution `(W, σ₀, σ₁)` with
`dom(σ_α) = (W_α \ P_α) ∩ O_α` (Section 3, lines 249–250), proved via the PPG-to-PG reduction
and `ParityGame.exists_solution`. -/
theorem exists_solution [Finite V] (PPG : ParamParityGame V) :
    ∃ (W : V → Player) (σ₀ : Strategy PPG.game .even) (σ₁ : Strategy PPG.game .odd),
      PPG.IsSolution W σ₀ σ₁ := by
  obtain ⟨W, τ₀, τ₁, hsol⟩ := PPG.toParityGame.exists_solution
  have hdom : ∀ {α : Player} (τ : Strategy PPG.toParityGame α),
      τ.domain = { v | W v = α ∧ PPG.toParityGame.owner v = α } →
      (PPG.restrictStrategy τ).domain =
        { v | W v = α ∧ PPG.param v = none ∧ PPG.game.owner v = α } := by
    intro α τ hτ
    ext v
    rw [Strategy.mem_domain_iff, Set.mem_ofPred_eq]
    have hv := Set.ext_iff.mp hτ v
    rw [Strategy.mem_domain_iff, Set.mem_ofPred_eq, PPG.toParityGame_owner] at hv
    cases hp : PPG.param v with
    | some β => simp [PPG.restrictStrategy_choose_of_some τ hp]
    | none => simp only [PPG.restrictStrategy_choose_of_none τ hp, true_and]; exact hv
  have hwin : ∀ {α : Player} (τ : Strategy PPG.toParityGame α),
      (∀ v, W v = α → τ.IsWinningFrom v) →
      ∀ v, W v = α → PPG.IsWinningStrategy (PPG.restrictStrategy τ) v := by
    intro α τ hτ v hv
    rw [PPG.isWinningStrategy_iff_liftStrategy, Strategy.isWinningFrom_iff]
    intro seq hplay hcons
    refine (Strategy.isWinningFrom_iff _ _).mp (hτ v hv) seq hplay ?_
    rw [Strategy.playConsistent_iff] at hcons ⊢
    intro i w hw
    cases hp : PPG.param (seq i) with
    | some β =>
      have h1 : w = seq i := (PPG.toParityGame_adj_of_some hp).mp (τ.adj_of_eq (seq i) w hw)
      have h2 : seq (i + 1) = seq i := (PPG.toParityGame_adj_of_some hp).mp
        ((ParityGame.isPlay_iff _ _).mp ((ParityGame.isPlayFrom_iff _ _ _).mp hplay).2 i)
      exact h2.trans h1.symm
    | none =>
      exact hcons i w (by
        rw [PPG.liftStrategy_choose_of_none _ hp, PPG.restrictStrategy_choose_of_none _ hp]
        exact hw)
  exact ⟨W, PPG.restrictStrategy τ₀, PPG.restrictStrategy τ₁,
    hdom τ₀ hsol.dom_even, hdom τ₁ hsol.dom_odd,
    hwin τ₀ hsol.win_even, hwin τ₁ hsol.win_odd⟩

end ParamParityGame

end Papers.arxiv_2102_01440
