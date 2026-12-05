module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margaret-Ellen Messinger, Spencer Yarnell,
   "The Pyro game: a slow intelligent fire", arXiv:2108.00101, https://arxiv.org/abs/2108.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.BoundaryConnectivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Pyro Game and Firefighter Problem

Formalizes the two-player `k`-Pyro game (`playPyro`, `PyroContained`, `PyroCanContain`, `msvPyro`)
and the deterministic `k`-Firefighter problem (`playFirefighter`, `FirefighterContained`,
`FirefighterCanContain`) on arbitrary simple graphs `SimpleGraph V`, along with monotonicity,
disjointness, cardinality bounds, finite-graph termination, and graph-isomorphism invariance.

## Main declarations

- `Papers.arxiv_2108_00101.CanSpread`, `Papers.arxiv_2108_00101.pt2`: spreadability predicate
  on `(G, B, P)` and canonical 2D lattice point constructor.
- `Papers.arxiv_2108_00101.PyroState`, `Papers.arxiv_2108_00101.PyroFFStrategy`,
  `Papers.arxiv_2108_00101.PyroAdvStrategy`, `Papers.arxiv_2108_00101.stepPyro`,
  `Papers.arxiv_2108_00101.playPyro`: state, player strategies, and step/trajectory semantics of
  the two-player `k`-Pyro game.
- `Papers.arxiv_2108_00101.PyroContained`, `Papers.arxiv_2108_00101.PyroCanContain`,
  `Papers.arxiv_2108_00101.savedPyro`, `Papers.arxiv_2108_00101.msvPyro`: containment
  predicates and maximum saved vertices (`MSV`) in the Pyro game on finite graphs.
- `Papers.arxiv_2108_00101.FirefighterState`, `Papers.arxiv_2108_00101.FirefighterStrategy`,
  `Papers.arxiv_2108_00101.stepFirefighter`, `Papers.arxiv_2108_00101.playFirefighter`,
  `Papers.arxiv_2108_00101.FirefighterContained`,
  `Papers.arxiv_2108_00101.FirefighterCanContain`: state, strategy, trajectory, and containment
  semantics of the deterministic `k`-Firefighter problem.

## Source correspondence

- `NewFFandPyro.tex`:
  - Section 1 (`\label{sec:intro}`, lines 46–69): definitions of the Firefighter problem, the Pyro
    game, containment on infinite graphs, and maximum saved vertices on finite graphs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_00101

section Common

/-- `CanSpread G B P` holds when some burned vertex `u ∈ B` has an unburned, unprotected neighbor
`v` in `G`. -/
def CanSpread {V : Type*} (G : SimpleGraph V) (B P : Set V) : Prop :=
  ∃ u ∈ B, ∃ v : V, G.Adj u v ∧ v ∉ B ∧ v ∉ P

lemma canSpread_def {V : Type*} (G : SimpleGraph V) (B P : Set V) :
    CanSpread G B P = (∃ u ∈ B, ∃ v : V, G.Adj u v ∧ v ∉ B ∧ v ∉ P) := by rfl

@[simp] lemma canSpread_iff {V : Type*} {G : SimpleGraph V} {B P : Set V} :
    CanSpread G B P ↔ ∃ u ∈ B, ∃ v : V, G.Adj u v ∧ v ∉ B ∧ v ∉ P := by rfl

/-- Graph isomorphism preserves `CanSpread`. -/
lemma canSpread_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B P : Set V) :
    CanSpread H (e '' B) (e '' P) ↔ CanSpread G B P := by
  constructor
  · rintro ⟨u', ⟨u, hu, rfl⟩, v', hadj, hvB, hvP⟩
    refine ⟨u, hu, e.symm v', ?_, ?_, ?_⟩
    · exact e.map_rel_iff.mp (by rwa [e.apply_symm_apply])
    · intro hmem; exact hvB ⟨e.symm v', hmem, e.apply_symm_apply v'⟩
    · intro hmem; exact hvP ⟨e.symm v', hmem, e.apply_symm_apply v'⟩
  · rintro ⟨u, hu, v, hadj, hvB, hvP⟩
    refine ⟨e u, ⟨u, hu, rfl⟩, e v, e.map_rel_iff.mpr hadj, ?_, ?_⟩
    · rintro ⟨w, hw, heq⟩; exact hvB ((e.injective heq) ▸ hw)
    · rintro ⟨w, hw, heq⟩; exact hvP ((e.injective heq) ▸ hw)

/-- Canonical lattice point `![x, y] : Fin 2 → ℤ`. -/
def pt2 (x y : ℤ) : Fin 2 → ℤ := ![x, y]

lemma pt2_def (x y : ℤ) : pt2 x y = ![x, y] := by rfl

@[simp] lemma pt2_zero (x y : ℤ) : pt2 x y 0 = x := by rfl

@[simp] lemma pt2_one (x y : ℤ) : pt2 x y 1 = y := by rfl

lemma pt2_eta (p : Fin 2 → ℤ) : pt2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

lemma pt2_inj {x₁ y₁ x₂ y₂ : ℤ} : pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

end Common

section PyroGame

/-- State of the Pyro game after `step` rounds. -/
structure PyroState (V : Type*) where
  /-- Set of burned vertices. -/
  burned : Set V
  /-- Set of protected vertices. -/
  prot : Set V
  /-- Number of completed time steps. -/
  step : ℕ
  /-- Vertex from which the pyro spread on the last step, if any. -/
  lastPyro : Option V
  /-- Full move history `(F, u_opt)` in reverse chronological order. -/
  history : List (Finset V × Option V)

/-- Firefighter strategy in the `k`-Pyro game: at each state, selects at most `k` unburned
vertices to protect. -/
structure PyroFFStrategy {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- Choice of vertices protected on the next step. -/
  protect : PyroState V → Finset V
  /-- At most `k` vertices are protected per step. -/
  card_le : ∀ s, (protect s).card ≤ k
  /-- Every chosen vertex is currently unburned. -/
  unburned : ∀ s, ∀ v ∈ protect s, v ∉ s.burned

/-- Pyro player strategy in the Pyro game on `G`: whenever fire can spread from some burned vertex
given the newly protected set `P'`, selects an active burned vertex with an unprotected unburned
neighbor. -/
structure PyroAdvStrategy {V : Type*} (G : SimpleGraph V) where
  /-- Choice of active burned vertex to spread from. -/
  igniteFrom : (s : PyroState V) → (P' : Set V) → CanSpread G s.burned P' → V
  /-- The chosen vertex is burned. -/
  mem_burned : ∀ s P' (h : CanSpread G s.burned P'), igniteFrom s P' h ∈ s.burned
  /-- The chosen vertex has at least one unburned, unprotected neighbor. -/
  has_unprotected_nbr : ∀ s P' (h : CanSpread G s.burned P'),
    ∃ v, G.Adj (igniteFrom s P' h) v ∧ v ∉ s.burned ∧ v ∉ P'

/-- One step of the `k`-Pyro game under firefighter strategy `σ` and pyro strategy `τ`. -/
noncomputable def stepPyro {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (s : PyroState V) : PyroState V :=
  let F := σ.protect s
  let P' := s.prot ∪ (F : Set V)
  have : Decidable (CanSpread G s.burned P') := Classical.propDecidable _
  if h : CanSpread G s.burned P' then
    let u := τ.igniteFrom s P' h
    ⟨s.burned ∪ {v | G.Adj u v ∧ v ∉ P'}, P', s.step + 1, some u,
      (F, some u) :: s.history⟩
  else
    ⟨s.burned, P', s.step + 1, none, (F, none) :: s.history⟩

lemma stepPyro_def {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (s : PyroState V) :
    stepPyro G k σ τ s =
      (let F := σ.protect s
       let P' := s.prot ∪ (F : Set V)
       let : Decidable (CanSpread G s.burned P') := Classical.propDecidable _
       if h : CanSpread G s.burned P' then
         let u := τ.igniteFrom s P' h
         ⟨s.burned ∪ {v | G.Adj u v ∧ v ∉ P'}, P', s.step + 1, some u,
           (F, some u) :: s.history⟩
       else
         ⟨s.burned, P', s.step + 1, none, (F, none) :: s.history⟩) := by rfl

@[simp] lemma stepPyro_prot {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (s : PyroState V) :
    (stepPyro G k σ τ s).prot = s.prot ∪ ((σ.protect s : Finset V) : Set V) := by
  rw [stepPyro_def]
  dsimp only
  split_ifs <;> rfl

@[simp] lemma stepPyro_step {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (s : PyroState V) :
    (stepPyro G k σ τ s).step = s.step + 1 := by
  rw [stepPyro_def]
  dsimp only
  split_ifs <;> rfl

lemma burned_subset_stepPyro {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (s : PyroState V) :
    s.burned ⊆ (stepPyro G k σ τ s).burned := by
  rw [stepPyro_def]
  dsimp only
  split_ifs
  · exact Set.subset_union_left
  · exact Set.Subset.rfl

lemma stepPyro_burned_eq_of_not_canSpread {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (s : PyroState V)
    (h : ¬ CanSpread G s.burned (s.prot ∪ (σ.protect s : Set V))) :
    (stepPyro G k σ τ s).burned = s.burned := by
  rw [stepPyro_def]
  dsimp only
  split_ifs
  rfl

lemma stepPyro_burned_eq_of_canSpread {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (s : PyroState V)
    (h : CanSpread G s.burned (s.prot ∪ (σ.protect s : Set V))) :
    (stepPyro G k σ τ s).burned =
      s.burned ∪ {v | G.Adj (τ.igniteFrom s _ h) v ∧
        v ∉ s.prot ∪ (σ.protect s : Set V)} := by
  rw [stepPyro_def]
  dsimp only
  split_ifs
  rfl

lemma stepPyro_lastPyro_eq_of_canSpread {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (s : PyroState V)
    (h : CanSpread G s.burned (s.prot ∪ (σ.protect s : Set V))) :
    (stepPyro G k σ τ s).lastPyro = some (τ.igniteFrom s _ h) := by
  rw [stepPyro_def]
  dsimp only
  split_ifs
  rfl

lemma stepPyro_lastPyro_eq_of_not_canSpread {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (s : PyroState V)
    (h : ¬ CanSpread G s.burned (s.prot ∪ (σ.protect s : Set V))) :
    (stepPyro G k σ τ s).lastPyro = none := by
  rw [stepPyro_def]
  dsimp only
  split_ifs
  rfl

/-- Full evolution of the `k`-Pyro game from initial burned vertex `r` under `(σ, τ)`. -/
noncomputable def playPyro {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) : ℕ → PyroState V
  | 0 => ⟨{r}, ∅, 0, none, []⟩
  | n + 1 => stepPyro G k σ τ (playPyro G k r σ τ n)

@[simp] lemma playPyro_zero {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) :
    playPyro G k r σ τ 0 = ⟨{r}, ∅, 0, none, []⟩ := by rfl

@[simp] lemma playPyro_succ {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (n : ℕ) :
    playPyro G k r σ τ (n + 1) = stepPyro G k σ τ (playPyro G k r σ τ n) := by rfl

@[simp] lemma playPyro_step_eq {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (n : ℕ) :
    (playPyro G k r σ τ n).step = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

lemma playPyro_burned_mono {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) {m n : ℕ} (hmn : m ≤ n) :
    (playPyro G k r σ τ m).burned ⊆ (playPyro G k r σ τ n).burned := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact Set.Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · exact LE.le.trans (ih (Nat.lt_succ_iff.mp hlt)) (burned_subset_stepPyro ..)

lemma playPyro_prot_mono {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) {m n : ℕ} (hmn : m ≤ n) :
    (playPyro G k r σ τ m).prot ⊆ (playPyro G k r σ τ n).prot := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact Set.Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · exact LE.le.trans (ih (Nat.lt_succ_iff.mp hlt)) (by simp)

lemma mem_playPyro_burned_self {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (n : ℕ) :
    r ∈ (playPyro G k r σ τ n).burned :=
  playPyro_burned_mono G k r σ τ (Nat.zero_le n) (by simp)

lemma playPyro_disjoint {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (n : ℕ) :
    Disjoint (playPyro G k r σ τ n).burned (playPyro G k r σ τ n).prot := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [playPyro_succ, stepPyro_prot]
    have hdisjF : Disjoint (playPyro G k r σ τ n).burned
        ((σ.protect (playPyro G k r σ τ n) : Finset V) : Set V) :=
      Set.disjoint_left.mpr fun v hvB hvF ↦ σ.unburned _ v hvF hvB
    have hdisjP' : Disjoint (playPyro G k r σ τ n).burned
        ((playPyro G k r σ τ n).prot ∪
          ((σ.protect (playPyro G k r σ τ n) : Finset V) : Set V)) :=
      ih.union_right hdisjF
    by_cases h : CanSpread G (playPyro G k r σ τ n).burned
        ((playPyro G k r σ τ n).prot ∪
          ((σ.protect (playPyro G k r σ τ n) : Finset V) : Set V))
    · rw [stepPyro_burned_eq_of_canSpread _ _ _ _ _ h]
      exact hdisjP'.union_left (Set.disjoint_left.mpr fun v hv hvP' ↦ hv.2 hvP')
    · rw [stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ h]
      exact hdisjP'

lemma playPyro_prot_finite_and_ncard_le {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (n : ℕ) :
    (playPyro G k r σ τ n).prot.Finite ∧
      (playPyro G k r σ τ n).prot.ncard ≤ k * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hfin, hcard⟩
    rw [playPyro_succ, stepPyro_prot]
    have hfinF : (((σ.protect (playPyro G k r σ τ n) : Finset V) : Set V)).Finite :=
      Finset.finite_toSet _
    refine ⟨hfin.union hfinF, ?_⟩
    calc
      ((playPyro G k r σ τ n).prot ∪
          ((σ.protect (playPyro G k r σ τ n) : Finset V) : Set V)).ncard
        ≤ (playPyro G k r σ τ n).prot.ncard +
            (((σ.protect (playPyro G k r σ τ n) : Finset V) : Set V)).ncard :=
          Set.ncard_union_le _ _
      _ ≤ k * n + (σ.protect (playPyro G k r σ τ n)).card := by
          rw [Set.ncard_coe_finset]; exact Nat.add_le_add_right hcard _
      _ ≤ k * n + k := Nat.add_le_add_left (σ.card_le _) _
      _ = k * (n + 1) := by ring

/-- Every burned vertex at step `n` in the Pyro game admits a walk of length `≤ n` from `r`. -/
lemma exists_walk_le_of_mem_playPyro_burned {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) {n : ℕ} {v : V}
    (hv : v ∈ (playPyro G k r σ τ n).burned) :
    ∃ w : G.Walk r v, w.length ≤ n := by
  induction n generalizing v with
  | zero =>
    simp only [playPyro_zero] at hv
    have heq : v = r := Set.mem_singleton_iff.mp hv
    subst heq
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | succ n ih =>
    rw [playPyro_succ] at hv
    by_cases h : CanSpread G (playPyro G k r σ τ n).burned
        ((playPyro G k r σ τ n).prot ∪
          ((σ.protect (playPyro G k r σ τ n) : Finset V) : Set V))
    · rw [stepPyro_burned_eq_of_canSpread _ _ _ _ _ h] at hv
      rcases hv with hv | ⟨hadj, _⟩
      · obtain ⟨w, hw⟩ := ih hv
        exact ⟨w, hw.trans (Nat.le_succ n)⟩
      · obtain ⟨w, hw⟩ := ih (τ.mem_burned _ _ h)
        exact ⟨w.concat hadj, by simpa using Nat.succ_le_succ hw⟩
    · rw [stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ h] at hv
      obtain ⟨w, hw⟩ := ih hv
      exact ⟨w, hw.trans (Nat.le_succ n)⟩

/-- Whenever fire cannot spread at step `n`, the burned set stabilizes forever thereafter. -/
lemma playPyro_burned_eq_of_not_canSpread_ge {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) {n : ℕ}
    (h : ¬ CanSpread G (playPyro G k r σ τ n).burned (playPyro G k r σ τ n).prot)
    {t : ℕ} (ht : n ≤ t) :
    (playPyro G k r σ τ t).burned = (playPyro G k r σ τ n).burned := by
  have hmono : ∀ m, n ≤ m →
      (playPyro G k r σ τ m).burned = (playPyro G k r σ τ n).burned := by
    intro m hm
    induction m with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hm
      rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · rfl
      · have ihm := ih (Nat.lt_succ_iff.mp hlt)
        rw [playPyro_succ, stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ ?_]
        · exact ihm
        · rw [ihm]
          rintro ⟨u, hu, v, hadj, hvB, hvP⟩
          apply h
          refine ⟨u, hu, v, hadj, hvB, fun hvPn ↦ hvP (Set.mem_union_left _ ?_)⟩
          exact playPyro_prot_mono G k r σ τ (Nat.lt_succ_iff.mp hlt) hvPn
  exact hmono t ht

/-- A firefighter strategy `σ` contains the fire in the `k`-Pyro game on `(G, r)` if against
every pyro strategy `τ`, the burned set stabilizes at some finite step. -/
def PyroContained {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) : Prop :=
  ∀ τ : PyroAdvStrategy G, ∃ T : ℕ, ∀ t ≥ T,
    (playPyro G k r σ τ t).burned = (playPyro G k r σ τ T).burned

lemma pyroContained_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) :
    PyroContained G k r σ = (∀ τ : PyroAdvStrategy G, ∃ T : ℕ, ∀ t ≥ T,
      (playPyro G k r σ τ t).burned = (playPyro G k r σ τ T).burned) := by rfl

@[simp] lemma pyroContained_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {r : V}
    {σ : PyroFFStrategy G k} :
    PyroContained G k r σ ↔ ∀ τ : PyroAdvStrategy G, ∃ T : ℕ, ∀ t ≥ T,
      (playPyro G k r σ τ t).burned = (playPyro G k r σ τ T).burned := by rfl

/-- `k` firefighters can contain the fire in the Pyro game on `(G, r)`. -/
def PyroCanContain {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V) : Prop :=
  ∃ σ : PyroFFStrategy G k, PyroContained G k r σ

lemma pyroCanContain_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V) :
    PyroCanContain G k r = (∃ σ : PyroFFStrategy G k, PyroContained G k r σ) := by rfl

@[simp] lemma pyroCanContain_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {r : V} :
    PyroCanContain G k r ↔ ∃ σ : PyroFFStrategy G k, PyroContained G k r σ := by rfl

/-- If every play against `σ` remains inside a single finite set `B_bound`, then `σ` contains the
fire in the Pyro game. -/
theorem pyroContained_of_subset_finite {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) {B_bound : Set V} (hfin : B_bound.Finite)
    (hsub : ∀ τ : PyroAdvStrategy G, ∀ t : ℕ, (playPyro G k r σ τ t).burned ⊆ B_bound) :
    PyroContained G k r σ := by
  intro τ
  classical
  have hncard : ∀ t, (playPyro G k r σ τ t).burned.ncard ≤ B_bound.ncard :=
    fun t ↦ Set.ncard_le_ncard (hsub τ t) hfin
  let S : Set ℕ := Set.range (fun t ↦ (playPyro G k r σ τ t).burned.ncard)
  have hS_ne : S.Nonempty := ⟨_, 0, rfl⟩
  have hS_bdd : BddAbove S := ⟨B_bound.ncard, by rintro _ ⟨t, rfl⟩; exact hncard t⟩
  obtain ⟨T, hT⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨T, fun t ht ↦ ?_⟩
  have hsubT : (playPyro G k r σ τ T).burned ⊆ (playPyro G k r σ τ t).burned :=
    playPyro_burned_mono G k r σ τ ht
  have hfin_t : (playPyro G k r σ τ t).burned.Finite := hfin.subset (hsub τ t)
  have hcard_le : (playPyro G k r σ τ t).burned.ncard ≤ (playPyro G k r σ τ T).burned.ncard := by
    have hT' : (playPyro G k r σ τ T).burned.ncard = sSup S := hT
    rw [hT']
    exact le_csSup hS_bdd ⟨t, rfl⟩
  exact (Set.eq_of_subset_of_ncard_le hsubT hcard_le hfin_t).symm

/-- On a finite graph, every Pyro game play stabilizes in at most `Nat.card V` steps. -/
theorem playPyro_terminates_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (r : V) (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) :
    ∃ T ≤ Nat.card V,
      ¬ CanSpread G (playPyro G k r σ τ T).burned (playPyro G k r σ τ T).prot ∧
      ∀ t ≥ T, (playPyro G k r σ τ t).burned = (playPyro G k r σ τ T).burned := by
  classical
  by_cases hex : ∃ n < Nat.card V,
      ¬ CanSpread G (playPyro G k r σ τ n).burned
          ((playPyro G k r σ τ n).prot ∪
            ((σ.protect (playPyro G k r σ τ n) : Finset V) : Set V))
  · obtain ⟨n, hn, hnc⟩ := hex
    refine ⟨n + 1, hn, ?_, fun t ht ↦ ?_⟩
    · rw [playPyro_succ, stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ hnc, stepPyro_prot]
      exact hnc
    · exact playPyro_burned_eq_of_not_canSpread_ge G k r σ τ
        (by rw [playPyro_succ, stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ hnc,
          stepPyro_prot]; exact hnc) ht
  · push Not at hex
    exfalso
    have hcard : ∀ t ≤ Nat.card V, t + 1 ≤ (playPyro G k r σ τ t).burned.ncard := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hlt : t < Nat.card V := Nat.lt_of_succ_le ht
        have hcs := hex t hlt
        have hburn := stepPyro_burned_eq_of_canSpread G k σ τ (playPyro G k r σ τ t) hcs
        obtain ⟨v, hadj, hvB, hvP'⟩ := τ.has_unprotected_nbr (playPyro G k r σ τ t) _ hcs
        have hv_new : v ∈ (playPyro G k r σ τ (t + 1)).burned := by
          rw [playPyro_succ, hburn]
          exact Or.inr ⟨hadj, hvP'⟩
        have hssub : (playPyro G k r σ τ t).burned ⊂ (playPyro G k r σ τ (t + 1)).burned :=
          Set.ssubset_iff_subset_ne.mpr ⟨burned_subset_stepPyro .., fun heq ↦ hvB (heq ▸ hv_new)⟩
        have hlt_card := Set.ncard_lt_ncard hssub (Set.toFinite _)
        have iht := ih (Nat.le_of_lt hlt)
        omega
    have hbig := hcard (Nat.card V) le_rfl
    have hle : (playPyro G k r σ τ (Nat.card V)).burned.ncard ≤ Nat.card V := by
      simpa using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    omega

/-- Set of vertices never burned during play `(σ, τ)` of the `k`-Pyro game on `(G, r)`. -/
noncomputable def pyroSavedVertices {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) : Set V :=
  (⋃ n : ℕ, (playPyro G k r σ τ n).burned)ᶜ

lemma pyroSavedVertices_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) :
    pyroSavedVertices G k r σ τ = (⋃ n : ℕ, (playPyro G k r σ τ n).burned)ᶜ := by rfl

lemma mem_pyroSavedVertices_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {r : V}
    {σ : PyroFFStrategy G k} {τ : PyroAdvStrategy G} {v : V} :
    v ∈ pyroSavedVertices G k r σ τ ↔ ∀ n : ℕ, v ∉ (playPyro G k r σ τ n).burned := by
  simp [pyroSavedVertices]

/-- On any graph, every vertex protected at some step `n` belongs to `pyroSavedVertices`. -/
lemma prot_subset_pyroSavedVertices {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (n : ℕ) :
    (playPyro G k r σ τ n).prot ⊆ pyroSavedVertices G k r σ τ := by
  intro v hvP
  rw [mem_pyroSavedVertices_iff]
  intro m hvBm
  have hvPm : v ∈ (playPyro G k r σ τ (max n m)).prot :=
    playPyro_prot_mono G k r σ τ (le_max_left n m) hvP
  have hvBm' : v ∈ (playPyro G k r σ τ (max n m)).burned :=
    playPyro_burned_mono G k r σ τ (le_max_right n m) hvBm
  exact (Set.disjoint_left.mp (playPyro_disjoint G k r σ τ (max n m))) hvBm' hvPm

/-- Maximum number of saved vertices `MSV_p(G, r)` in the 1-firefighter Pyro game on a finite
graph `(G, r)`. -/
noncomputable def msvPyro {V : Type*} (G : SimpleGraph V) (r : V) : ℕ :=
  sSup {m : ℕ | ∃ σ : PyroFFStrategy G 1, ∀ τ : PyroAdvStrategy G,
    m ≤ (pyroSavedVertices G 1 r σ τ).ncard}

lemma msvPyro_def {V : Type*} (G : SimpleGraph V) (r : V) :
    msvPyro G r = sSup {m : ℕ | ∃ σ : PyroFFStrategy G 1, ∀ τ : PyroAdvStrategy G,
      m ≤ (pyroSavedVertices G 1 r σ τ).ncard} := by rfl

lemma le_msvPyro_iff {V : Type*} [Finite V] {G : SimpleGraph V} {r : V} {m : ℕ} :
    m ≤ msvPyro G r ↔
      ∃ σ : PyroFFStrategy G 1, ∀ τ : PyroAdvStrategy G,
        m ≤ (pyroSavedVertices G 1 r σ τ).ncard := by
  let S : Set ℕ :=
    {m : ℕ | ∃ σ : PyroFFStrategy G 1, ∀ τ : PyroAdvStrategy G,
      m ≤ (pyroSavedVertices G 1 r σ τ).ncard}
  have hS_ne : S.Nonempty := by
    refine ⟨0, ⟨fun _ ↦ ∅, fun _ ↦ by simp, fun _ _ h ↦ by simp at h⟩, fun _ ↦ Nat.zero_le _⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Nat.card V, ?_⟩
    rintro k ⟨σ, hk⟩
    let τ₀ : PyroAdvStrategy G :=
      { igniteFrom := fun s P' h ↦ Classical.choose h
        mem_burned := fun s P' h ↦ (Classical.choose_spec h).1
        has_unprotected_nbr := fun s P' h ↦ (Classical.choose_spec h).2 }
    have hle := hk τ₀
    have hcard : (pyroSavedVertices G 1 r σ τ₀).ncard ≤ Nat.card V := by
      simpa using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    exact hle.trans hcard
  constructor
  · intro hm
    obtain ⟨σ, hσ⟩ := Nat.sSup_mem hS_ne hS_bdd
    exact ⟨σ, fun τ ↦ hm.trans (hσ τ)⟩
  · intro hm
    exact le_csSup hS_bdd hm

private noncomputable def mapPyroState {V W : Type*} (e : V ≃ W) (s : PyroState V) :
    PyroState W :=
  ⟨e '' s.burned, e '' s.prot, s.step, s.lastPyro.map e,
    s.history.map (fun p ↦ (p.1.map e.toEmbedding, p.2.map e))⟩

private noncomputable def mapPyroFFStrategy {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} (σ : PyroFFStrategy G k) :
    PyroFFStrategy H k where
  protect s := (σ.protect (mapPyroState e.toEquiv.symm s)).map e.toEquiv.toEmbedding
  card_le s := by simp [σ.card_le]
  unburned s w hw hwB := by
    rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    refine σ.unburned (mapPyroState e.toEquiv.symm s) v hv ?_
    refine ⟨e v, hwB, ?_⟩
    exact e.symm_apply_apply v

private noncomputable def unmapPyroAdvStrategy {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (τ : PyroAdvStrategy H) :
    PyroAdvStrategy G where
  igniteFrom s P' h := e.symm (τ.igniteFrom (mapPyroState e.toEquiv s) (e '' P')
    ((canSpread_map_iso e s.burned P').mpr h))
  mem_burned s P' h := by
    have hm := τ.mem_burned (mapPyroState e.toEquiv s) (e '' P')
      ((canSpread_map_iso e s.burned P').mpr h)
    rcases hm with ⟨u, hu, heq⟩
    simpa [← heq] using hu
  has_unprotected_nbr s P' h := by
    obtain ⟨w, hadj, hwB, hwP'⟩ := τ.has_unprotected_nbr (mapPyroState e.toEquiv s) (e '' P')
      ((canSpread_map_iso e s.burned P').mpr h)
    refine ⟨e.symm w, ?_, ?_, ?_⟩
    · exact e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using hadj)
    · intro hmem; exact hwB ⟨e.symm w, hmem, e.apply_symm_apply w⟩
    · intro hmem; exact hwP' ⟨e.symm w, hmem, e.apply_symm_apply w⟩

private lemma mapPyroState_symm_cancel {V W : Type*} (e : V ≃ W) (s : PyroState V) :
    mapPyroState e.symm (mapPyroState e s) = s := by
  cases s with
  | mk burned prot step lastPyro history =>
    simp only [mapPyroState]
    congr 1
    · ext x; simp
    · ext x; simp
    · simp [Option.map_map]
    · simp only [List.map_map]
      induction history with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
        refine ⟨Prod.ext ?_ ?_, ih⟩
        · ext y; simp
        · cases a.2 <;> simp

/-- Graph isomorphism invariance of `PyroCanContain`. -/
theorem pyroCanContain_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {r : V} :
    PyroCanContain G k r → PyroCanContain H k (e r) := by
  rintro ⟨σ, hσ⟩
  refine ⟨mapPyroFFStrategy e σ, fun τ ↦ ?_⟩
  let τ' := unmapPyroAdvStrategy e τ
  have hstate : ∀ n : ℕ,
      playPyro H k (e r) (mapPyroFFStrategy e σ) τ n =
        mapPyroState e.toEquiv (playPyro G k r σ τ' n) := by
    intro n
    induction n with
    | zero => simp [mapPyroState]
    | succ n ih =>
      rw [playPyro_succ, ih, playPyro_succ]
      set s := playPyro G k r σ τ' n
      have hF : (mapPyroFFStrategy e σ).protect (mapPyroState e.toEquiv s) =
          (σ.protect s).map e.toEquiv.toEmbedding := by
        simp [mapPyroFFStrategy, mapPyroState_symm_cancel]
      have hP' : (mapPyroState e.toEquiv s).prot ∪
          (((mapPyroFFStrategy e σ).protect (mapPyroState e.toEquiv s) : Finset W) : Set W) =
          e '' (s.prot ∪ (σ.protect s : Set V)) := by
        rw [hF]
        ext w
        simp only [mapPyroState, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_map,
          Equiv.coe_toEmbedding]
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
          · exact ⟨x, Or.inl hx, rfl⟩
          · exact ⟨x, Or.inr hx, rfl⟩
        · rintro ⟨x, hx | hx, rfl⟩
          · exact Or.inl ⟨x, hx, rfl⟩
          · exact Or.inr ⟨x, hx, rfl⟩
      rw [stepPyro_def, stepPyro_def]
      dsimp only
      split_ifs with hcs' hcs hcs
      · have hu : τ.igniteFrom (mapPyroState e.toEquiv s)
            ((mapPyroState e.toEquiv s).prot ∪
              (((mapPyroFFStrategy e σ).protect (mapPyroState e.toEquiv s) : Finset W) :
                Set W)) hcs' =
            e (τ'.igniteFrom s (s.prot ∪ (σ.protect s : Set V)) hcs) := by
          simp only [τ', unmapPyroAdvStrategy, e.apply_symm_apply]
          congr 1
        simp only [mapPyroState] at hF hP' hu ⊢
        simp only [Option.map_some, List.map_cons, PyroState.mk.injEq]
        refine ⟨?_, ?_, trivial, ?_, ?_⟩
        · ext x
          simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨y, hy, rfl⟩ | ⟨hadj, hxP'⟩)
            · exact ⟨y, Or.inl hy, rfl⟩
            · refine ⟨e.symm x, Or.inr ⟨?_, ?_⟩, e.apply_symm_apply x⟩
              · rw [hu] at hadj
                exact e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using hadj)
              · intro hmem
                apply hxP'
                have hmem' : x ∈ e '' (s.prot ∪ (σ.protect s : Set V)) :=
                  ⟨e.symm x, hmem, e.apply_symm_apply x⟩
                rw [← hP'] at hmem'
                simpa only [Set.mem_union, Set.mem_image] using hmem'
          · rintro ⟨y, hy | ⟨hadj, hyP'⟩, rfl⟩
            · exact Or.inl ⟨y, hy, rfl⟩
            · refine Or.inr ⟨?_, ?_⟩
              · rw [hu]; exact e.map_rel_iff.mpr hadj
              · intro hmem
                have hmem' : e y ∈ e '' (s.prot ∪ (σ.protect s : Set V)) := by
                  rw [← hP']
                  simpa using hmem
                rcases hmem' with ⟨z, hz, heq⟩
                exact hyP' (e.injective heq ▸ hz)
        · exact hP'
        · exact congrArg some hu
        · rw [hu]; exact congrArg (· :: _) (Prod.ext hF rfl)
      · exfalso
        have hcsG : CanSpread G s.burned (s.prot ∪ (σ.protect s : Set V)) := by
          rw [← canSpread_map_iso e s.burned _, ← hP']
          exact hcs'
        exact hcs hcsG
      · exfalso
        have hcsH : CanSpread H (mapPyroState e.toEquiv s).burned
            ((mapPyroState e.toEquiv s).prot ∪
              (((mapPyroFFStrategy e σ).protect (mapPyroState e.toEquiv s) : Finset W) :
                Set W)) := by
          rw [hP']
          exact (canSpread_map_iso e s.burned _).mpr hcs
        exact hcs' hcsH
      · simp only [mapPyroState] at hF hP' ⊢
        simp only [Option.map_none, List.map_cons, PyroState.mk.injEq]
        refine ⟨trivial, hP', trivial, trivial, ?_⟩
        exact congrArg (· :: _) (Prod.ext hF rfl)
  obtain ⟨T, hT⟩ := hσ τ'
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [hstate t, hstate T]
  simp only [mapPyroState]
  rw [hT t ht]

/-- Graph isomorphism equivalence for `PyroCanContain`. -/
theorem pyroCanContain_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {r : V} :
    PyroCanContain G k r ↔ PyroCanContain H k (e r) :=
  ⟨pyroCanContain_map_iso e, fun h ↦
    by simpa [e.symm_apply_apply] using pyroCanContain_map_iso e.symm h⟩

end PyroGame

section FirefighterProblem

/-- State of the deterministic Firefighter problem after `step` rounds. -/
structure FirefighterState (V : Type*) where
  /-- Set of burned vertices. -/
  burned : Set V
  /-- Set of protected vertices. -/
  prot : Set V
  /-- Number of completed time steps. -/
  step : ℕ
  /-- History of firefighter moves in reverse chronological order. -/
  history : List (Finset V)

/-- Firefighter strategy in the `k`-Firefighter problem: selects at most `k` unburned vertices at
each step. -/
structure FirefighterStrategy {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- Choice of vertices protected on the next step. -/
  protect : FirefighterState V → Finset V
  /-- At most `k` vertices are protected per step. -/
  card_le : ∀ s, (protect s).card ≤ k
  /-- Every chosen vertex is currently unburned. -/
  unburned : ∀ s, ∀ v ∈ protect s, v ∉ s.burned

/-- One step of the `k`-Firefighter problem under strategy `σ`: firefighters protect `σ.protect s`
and then fire spreads from every burned vertex to all unprotected neighbors. -/
def stepFirefighter {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : FirefighterStrategy G k) (s : FirefighterState V) : FirefighterState V :=
  let F := σ.protect s
  let P' := s.prot ∪ (F : Set V)
  ⟨s.burned ∪ {v | ∃ u ∈ s.burned, G.Adj u v ∧ v ∉ P'}, P', s.step + 1, F :: s.history⟩

lemma stepFirefighter_def {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : FirefighterStrategy G k) (s : FirefighterState V) :
    stepFirefighter G k σ s =
      (let F := σ.protect s
       let P' := s.prot ∪ (F : Set V)
       ⟨s.burned ∪ {v | ∃ u ∈ s.burned, G.Adj u v ∧ v ∉ P'}, P', s.step + 1,
         F :: s.history⟩) := by rfl

@[simp] lemma stepFirefighter_burned {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : FirefighterStrategy G k) (s : FirefighterState V) :
    (stepFirefighter G k σ s).burned =
      s.burned ∪ {v | ∃ u ∈ s.burned, G.Adj u v ∧
        v ∉ s.prot ∪ ((σ.protect s : Finset V) : Set V)} := by rfl

@[simp] lemma stepFirefighter_prot {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : FirefighterStrategy G k) (s : FirefighterState V) :
    (stepFirefighter G k σ s).prot =
      s.prot ∪ ((σ.protect s : Finset V) : Set V) := by rfl

@[simp] lemma stepFirefighter_step {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (σ : FirefighterStrategy G k) (s : FirefighterState V) :
    (stepFirefighter G k σ s).step = s.step + 1 := by rfl

/-- Full evolution of the `k`-Firefighter problem from initial burned vertex `r` under `σ`. -/
def playFirefighter {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) : ℕ → FirefighterState V
  | 0 => ⟨{r}, ∅, 0, []⟩
  | n + 1 => stepFirefighter G k σ (playFirefighter G k r σ n)

@[simp] lemma playFirefighter_zero {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) :
    playFirefighter G k r σ 0 = ⟨{r}, ∅, 0, []⟩ := by rfl

@[simp] lemma playFirefighter_succ {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) (n : ℕ) :
    playFirefighter G k r σ (n + 1) = stepFirefighter G k σ (playFirefighter G k r σ n) := by rfl

@[simp] lemma playFirefighter_step_eq {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) (n : ℕ) :
    (playFirefighter G k r σ n).step = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

lemma playFirefighter_burned_mono {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) {m n : ℕ} (hmn : m ≤ n) :
    (playFirefighter G k r σ m).burned ⊆ (playFirefighter G k r σ n).burned := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact Set.Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · exact LE.le.trans (ih (Nat.lt_succ_iff.mp hlt))
        (by rw [playFirefighter_succ, stepFirefighter_burned]; exact Set.subset_union_left)

lemma playFirefighter_prot_mono {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) {m n : ℕ} (hmn : m ≤ n) :
    (playFirefighter G k r σ m).prot ⊆ (playFirefighter G k r σ n).prot := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact Set.Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · exact LE.le.trans (ih (Nat.lt_succ_iff.mp hlt)) (by simp)

lemma mem_playFirefighter_burned_self {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) (n : ℕ) :
    r ∈ (playFirefighter G k r σ n).burned :=
  playFirefighter_burned_mono G k r σ (Nat.zero_le n) (by simp)

lemma playFirefighter_disjoint {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) (n : ℕ) :
    Disjoint (playFirefighter G k r σ n).burned (playFirefighter G k r σ n).prot := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [playFirefighter_succ, stepFirefighter_burned, stepFirefighter_prot]
    have hdisjF : Disjoint (playFirefighter G k r σ n).burned
        ((σ.protect (playFirefighter G k r σ n) : Finset V) : Set V) :=
      Set.disjoint_left.mpr fun v hvB hvF ↦ σ.unburned _ v hvF hvB
    have hdisjP' := ih.union_right hdisjF
    exact hdisjP'.union_left (Set.disjoint_left.mpr fun v hv hvP' ↦ hv.choose_spec.2.2 hvP')

lemma playFirefighter_prot_finite_and_ncard_le {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (r : V) (σ : FirefighterStrategy G k) (n : ℕ) :
    (playFirefighter G k r σ n).prot.Finite ∧
      (playFirefighter G k r σ n).prot.ncard ≤ k * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hfin, hcard⟩
    rw [playFirefighter_succ, stepFirefighter_prot]
    have hfinF : (((σ.protect (playFirefighter G k r σ n) : Finset V) : Set V)).Finite :=
      Finset.finite_toSet _
    refine ⟨hfin.union hfinF, ?_⟩
    calc
      ((playFirefighter G k r σ n).prot ∪
          ((σ.protect (playFirefighter G k r σ n) : Finset V) : Set V)).ncard
        ≤ (playFirefighter G k r σ n).prot.ncard +
            (((σ.protect (playFirefighter G k r σ n) : Finset V) : Set V)).ncard :=
          Set.ncard_union_le _ _
      _ ≤ k * n + (σ.protect (playFirefighter G k r σ n)).card := by
          rw [Set.ncard_coe_finset]; exact Nat.add_le_add_right hcard _
      _ ≤ k * n + k := Nat.add_le_add_left (σ.card_le _) _
      _ = k * (n + 1) := by ring

/-- Every burned vertex at step `n` in the Firefighter problem admits a walk of length `≤ n`
from `r`. -/
lemma exists_walk_le_of_mem_playFirefighter_burned {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (r : V) (σ : FirefighterStrategy G k) {n : ℕ} {v : V}
    (hv : v ∈ (playFirefighter G k r σ n).burned) :
    ∃ w : G.Walk r v, w.length ≤ n := by
  induction n generalizing v with
  | zero =>
    simp only [playFirefighter_zero] at hv
    have heq : v = r := Set.mem_singleton_iff.mp hv
    subst heq
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | succ n ih =>
    rw [playFirefighter_succ, stepFirefighter_burned] at hv
    rcases hv with hv | ⟨u, hu, hadj, _⟩
    · obtain ⟨w, hw⟩ := ih hv
      exact ⟨w, hw.trans (Nat.le_succ n)⟩
    · obtain ⟨w, hw⟩ := ih hu
      exact ⟨w.concat hadj, by simpa using Nat.succ_le_succ hw⟩

/-- At step `n`, `burned` is connected in `G` (every vertex in `burned` has a walk to `r`
staying inside `burned`). -/
lemma playFirefighter_burned_connected {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) (n : ℕ) {v : V}
    (hv : v ∈ (playFirefighter G k r σ n).burned) :
    ∃ w : G.Walk r v, ∀ x ∈ w.support, x ∈ (playFirefighter G k r σ n).burned := by
  induction n generalizing v with
  | zero =>
    simp only [playFirefighter_zero] at hv
    have heq : v = r := Set.mem_singleton_iff.mp hv
    subst heq
    exact ⟨SimpleGraph.Walk.nil, fun x hx ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      simp [hx]⟩
  | succ n ih =>
    rw [playFirefighter_succ, stepFirefighter_burned] at hv
    rcases hv with hv | ⟨u, hu, hadj, hvP'⟩
    · obtain ⟨w, hw⟩ := ih hv
      exact ⟨w, fun x hx ↦ by
        rw [playFirefighter_succ, stepFirefighter_burned]; exact Or.inl (hw x hx)⟩
    · obtain ⟨w, hw⟩ := ih hu
      refine ⟨w.concat hadj, fun x hx ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rw [playFirefighter_succ, stepFirefighter_burned]
      rcases hx with hx | rfl
      · exact Or.inl (hw x hx)
      · exact Or.inr ⟨u, hu, hadj, hvP'⟩

/-- A firefighter strategy `σ` contains the fire in the `k`-Firefighter problem on `(G, r)` if
the burned set stabilizes at some finite step. -/
def FirefighterContained {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, (playFirefighter G k r σ t).burned = (playFirefighter G k r σ T).burned

lemma firefighterContained_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) :
    FirefighterContained G k r σ =
      (∃ T : ℕ, ∀ t ≥ T, (playFirefighter G k r σ t).burned =
        (playFirefighter G k r σ T).burned) := by rfl

@[simp] lemma firefighterContained_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {r : V}
    {σ : FirefighterStrategy G k} :
    FirefighterContained G k r σ ↔
      ∃ T : ℕ, ∀ t ≥ T, (playFirefighter G k r σ t).burned =
        (playFirefighter G k r σ T).burned := by rfl

/-- `k` firefighters can contain the fire in the Firefighter problem on `(G, r)`. -/
def FirefighterCanContain {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V) : Prop :=
  ∃ σ : FirefighterStrategy G k, FirefighterContained G k r σ

lemma firefighterCanContain_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V) :
    FirefighterCanContain G k r =
      (∃ σ : FirefighterStrategy G k, FirefighterContained G k r σ) := by rfl

@[simp] lemma firefighterCanContain_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {r : V} :
    FirefighterCanContain G k r ↔
      ∃ σ : FirefighterStrategy G k, FirefighterContained G k r σ := by rfl

/-- If all burned sets under `σ` stay inside a fixed finite set `B_bound`, then `σ` contains the
fire in the `k`-Firefighter problem. -/
theorem firefighterContained_of_subset_finite {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) {B_bound : Set V} (hfin : B_bound.Finite)
    (hsub : ∀ t : ℕ, (playFirefighter G k r σ t).burned ⊆ B_bound) :
    FirefighterContained G k r σ := by
  have hncard : ∀ t, (playFirefighter G k r σ t).burned.ncard ≤ B_bound.ncard :=
    fun t ↦ Set.ncard_le_ncard (hsub t) hfin
  let S : Set ℕ := Set.range (fun t ↦ (playFirefighter G k r σ t).burned.ncard)
  have hS_ne : S.Nonempty := ⟨_, 0, rfl⟩
  have hS_bdd : BddAbove S := ⟨B_bound.ncard, by rintro _ ⟨t, rfl⟩; exact hncard t⟩
  obtain ⟨T, hT⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨T, fun t ht ↦ ?_⟩
  have hsubT : (playFirefighter G k r σ T).burned ⊆ (playFirefighter G k r σ t).burned :=
    playFirefighter_burned_mono G k r σ ht
  have hfin_t : (playFirefighter G k r σ t).burned.Finite := hfin.subset (hsub t)
  have hcard_le : (playFirefighter G k r σ t).burned.ncard ≤
      (playFirefighter G k r σ T).burned.ncard := by
    have hT' : (playFirefighter G k r σ T).burned.ncard = sSup S := hT
    rw [hT']
    exact le_csSup hS_bdd ⟨t, rfl⟩
  exact (Set.eq_of_subset_of_ncard_le hsubT hcard_le hfin_t).symm

/-- If `σ` stabilizes at `T`, then at `T + 1` every neighbor of a burned vertex at step `T`
is either burned at `T` or protected by step `T + 1`. -/
lemma firefighterContained_boundary {V : Type*} {G : SimpleGraph V} {k : ℕ} {r : V}
    {σ : FirefighterStrategy G k} {T : ℕ}
    (hT : ∀ t ≥ T, (playFirefighter G k r σ t).burned = (playFirefighter G k r σ T).burned) :
    ∀ u ∈ (playFirefighter G k r σ T).burned, ∀ v : V, G.Adj u v →
      v ∈ (playFirefighter G k r σ T).burned ∨
        v ∈ (playFirefighter G k r σ (T + 1)).prot := by
  intro u hu v hadj
  by_contra hnot
  push Not at hnot
  have hv_burn : v ∈ (playFirefighter G k r σ (T + 1)).burned := by
    rw [playFirefighter_succ, stepFirefighter_burned]
    exact Or.inr ⟨u, hu, hadj, hnot.2⟩
  rw [hT (T + 1) (Nat.le_succ T)] at hv_burn
  exact hnot.1 hv_burn

private noncomputable def mapFFState {V W : Type*} (e : V ≃ W) (s : FirefighterState V) :
    FirefighterState W :=
  ⟨e '' s.burned, e '' s.prot, s.step, s.history.map (Finset.map e.toEmbedding)⟩

private noncomputable def mapFFStrategy {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} (σ : FirefighterStrategy G k) :
    FirefighterStrategy H k where
  protect s := (σ.protect (mapFFState e.toEquiv.symm s)).map e.toEquiv.toEmbedding
  card_le s := by simp [σ.card_le]
  unburned s w hw hwB := by
    rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    refine σ.unburned (mapFFState e.toEquiv.symm s) v hv ?_
    refine ⟨e v, hwB, ?_⟩
    exact e.symm_apply_apply v

private lemma mapFFState_symm_cancel {V W : Type*} (e : V ≃ W) (s : FirefighterState V) :
    mapFFState e.symm (mapFFState e s) = s := by
  cases s with
  | mk burned prot step history =>
    simp only [mapFFState]
    congr 1
    · ext x; simp
    · ext x; simp
    · simp only [List.map_map]
      induction history with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
        exact ⟨Finset.ext fun y ↦ by simp, ih⟩

/-- Graph isomorphism invariance of `FirefighterCanContain`. -/
theorem firefighterCanContain_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {r : V} :
    FirefighterCanContain G k r → FirefighterCanContain H k (e r) := by
  rintro ⟨σ, T, hT⟩
  refine ⟨mapFFStrategy e σ, T, fun t ht ↦ ?_⟩
  have hstate : ∀ n : ℕ,
      playFirefighter H k (e r) (mapFFStrategy e σ) n =
        mapFFState e.toEquiv (playFirefighter G k r σ n) := by
    intro n
    induction n with
    | zero => simp [mapFFState]
    | succ n ih =>
      rw [playFirefighter_succ, ih, playFirefighter_succ]
      set s := playFirefighter G k r σ n
      have hF : (mapFFStrategy e σ).protect (mapFFState e.toEquiv s) =
          (σ.protect s).map e.toEquiv.toEmbedding := by
        simp [mapFFStrategy, mapFFState_symm_cancel]
      have hP' : (mapFFState e.toEquiv s).prot ∪
          (((mapFFStrategy e σ).protect (mapFFState e.toEquiv s) : Finset W) : Set W) =
          e '' (s.prot ∪ (σ.protect s : Set V)) := by
        rw [hF]
        ext w
        simp only [mapFFState, Set.mem_union, Set.mem_image, Finset.mem_coe,
          Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
          · exact ⟨x, Or.inl hx, rfl⟩
          · exact ⟨x, Or.inr hx, rfl⟩
        · rintro ⟨x, hx | hx, rfl⟩
          · exact Or.inl ⟨x, hx, rfl⟩
          · exact Or.inr ⟨x, hx, rfl⟩
      rw [stepFirefighter_def, stepFirefighter_def]
      dsimp only
      simp only [mapFFState] at hF hP' ⊢
      simp only [FirefighterState.mk.injEq]
      refine ⟨?_, hP', trivial, ?_⟩
      · ext w
        simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨u', ⟨u, hu, rfl⟩, hadj, hwP'⟩)
          · exact ⟨x, Or.inl hx, rfl⟩
          · refine ⟨e.symm w, Or.inr ⟨u, hu, ?_, ?_⟩, e.apply_symm_apply w⟩
            · exact e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using hadj)
            · intro hmem
              apply hwP'
              have hmem' : w ∈ e '' (s.prot ∪ (σ.protect s : Set V)) :=
                ⟨e.symm w, hmem, e.apply_symm_apply w⟩
              rw [← hP'] at hmem'
              simpa only [Set.mem_union, Set.mem_image] using hmem'
        · rintro ⟨x, hx | ⟨u, hu, hadj, hxP'⟩, rfl⟩
          · exact Or.inl ⟨x, hx, rfl⟩
          · refine Or.inr ⟨e u, ⟨u, hu, rfl⟩, e.map_rel_iff.mpr hadj, ?_⟩
            intro hmem
            have hmem' : e x ∈ e '' (s.prot ∪ (σ.protect s : Set V)) := by
              rw [← hP']
              simpa using hmem
            rcases hmem' with ⟨z, hz, heq⟩
            exact hxP' (e.injective heq ▸ hz)
      · rw [hF]; rfl
  rw [hstate t, hstate T]
  simp only [mapFFState]
  rw [hT t ht]

/-- Graph isomorphism equivalence for `FirefighterCanContain`. -/
theorem firefighterCanContain_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {r : V} :
    FirefighterCanContain G k r ↔ FirefighterCanContain H k (e r) :=
  ⟨firefighterCanContain_map_iso e, fun h ↦
    by simpa [e.symm_apply_apply] using firefighterCanContain_map_iso e.symm h⟩

end FirefighterProblem

end Papers.arxiv_2108_00101
