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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2108_00101.Defs

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Introductory Examples: Paths and the Spider-Clique Graph

Formalizes the two introductory examples from Section 1 (`NewFFandPyro.tex`, lines 53–62, and
Figure `FigS.png`) comparing the maximum number of vertices saved in the 1-Firefighter problem
(`msvFirefighter`) and the 1-Pyro game (`msvPyro`) under standard Lean axioms:

1. **Path graphs `P_n`** (`SimpleGraph.pathGraph n`, `n ≥ 2`): in both the 1-Firefighter problem
   and the 1-Pyro game, the maximum number of saved vertices is `n - 1` when the initial fire
   starts at a leaf and `n - 2` when it starts at an interior vertex.
2. **Spider-clique graph `S_m`** (`spiderCliqueGraph m`, `4 ≤ m`, `m + 9` vertices): starting
   from `root`, the 1-Firefighter problem saves exactly `5` vertices, whereas the 1-Pyro game
   saves exactly `m + 3` vertices.

## Main declarations

- `firefighterSavedVertices`, `msvFirefighter`, `le_msvFirefighter_iff`: saved-vertex set and
  maximum saved vertices `MSV_f(G, r)` for the 1-Firefighter problem.
- `msvFirefighter_pathGraph_of_leaf`, `msvPyro_pathGraph_of_leaf`,
  `msvFirefighter_pathGraph_of_nonleaf`, `msvPyro_pathGraph_of_nonleaf`: exact `MSV` on `P_n`.
- `SpiderCliqueVert`, `spiderCliqueGraph`: the `(m + 9)`-vertex spider-clique graph.
- `msvFirefighter_spiderCliqueGraph`, `msvPyro_spiderCliqueGraph`: exact `MSV` comparison on
  `spiderCliqueGraph m` for `4 ≤ m`.

## Source correspondence

- `NewFFandPyro.tex` (`arXiv:2108.00101`, Section 1, lines 53–62,
  and Figure `\ref{fig:spidey1}` / `FigS.png`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_00101

section FirefighterMSV

/-- Set of vertices never burned during play `σ` of the `k`-Firefighter problem on `(G, r)`. -/
def firefighterSavedVertices {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) : Set V :=
  (⋃ n : ℕ, (playFirefighter G k r σ n).burned)ᶜ

lemma firefighterSavedVertices_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) :
    firefighterSavedVertices G k r σ = (⋃ n : ℕ, (playFirefighter G k r σ n).burned)ᶜ := by rfl

@[simp] lemma mem_firefighterSavedVertices_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {r : V}
    {σ : FirefighterStrategy G k} {v : V} :
    v ∈ firefighterSavedVertices G k r σ ↔
      ∀ n : ℕ, v ∉ (playFirefighter G k r σ n).burned := by
  simp [firefighterSavedVertices]

/-- Maximum number of saved vertices in the 1-Firefighter problem on a finite graph `(G, r)`. -/
noncomputable def msvFirefighter {V : Type*} (G : SimpleGraph V) (r : V) : ℕ :=
  sSup {m : ℕ | ∃ σ : FirefighterStrategy G 1, m ≤ (firefighterSavedVertices G 1 r σ).ncard}

lemma msvFirefighter_def {V : Type*} (G : SimpleGraph V) (r : V) :
    msvFirefighter G r =
      sSup {m : ℕ | ∃ σ : FirefighterStrategy G 1,
        m ≤ (firefighterSavedVertices G 1 r σ).ncard} := by rfl

lemma le_msvFirefighter_iff {V : Type*} [Finite V] {G : SimpleGraph V} {r : V} {m : ℕ} :
    m ≤ msvFirefighter G r ↔
      ∃ σ : FirefighterStrategy G 1, m ≤ (firefighterSavedVertices G 1 r σ).ncard := by
  let S : Set ℕ :=
    {m : ℕ | ∃ σ : FirefighterStrategy G 1, m ≤ (firefighterSavedVertices G 1 r σ).ncard}
  have hS_ne : S.Nonempty :=
    ⟨0, ⟨fun _ ↦ ∅, fun _ ↦ by simp, fun _ _ h ↦ by simp at h⟩, Nat.zero_le _⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Nat.card V, ?_⟩
    rintro k ⟨σ, hk⟩
    have hcard : (firefighterSavedVertices G 1 r σ).ncard ≤ Nat.card V := by
      simpa using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    exact hk.trans hcard
  constructor
  · intro hm
    obtain ⟨σ, hσ⟩ := Nat.sSup_mem hS_ne hS_bdd
    exact ⟨σ, hm.trans hσ⟩
  · intro hm
    exact le_csSup hS_bdd hm

private lemma saved_add_burned_le_card {V : Type*} [Finite V] {S B : Set V}
    (hdisj : Disjoint S B) : S.ncard + B.ncard ≤ Nat.card V := by
  rw [← Set.ncard_union_eq hdisj (Set.toFinite S) (Set.toFinite B)]
  simpa using Set.ncard_le_ncard (Set.subset_univ (S ∪ B)) (Set.toFinite _)

private lemma card_sub_le_saved {V : Type*} [Finite V] {S B : Set V}
    (hsub : Bᶜ ⊆ S) : Nat.card V - B.ncard ≤ S.ncard := by
  have hcompl : Bᶜ.ncard + B.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_left (Set.toFinite Bᶜ) (Set.toFinite B),
      Set.compl_union_self, Set.ncard_univ]
  have hle : Bᶜ.ncard ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite S)
  omega

private lemma ff_saved_disj {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : FirefighterStrategy G k) (n : ℕ) :
    Disjoint (firefighterSavedVertices G k r σ) (playFirefighter G k r σ n).burned :=
  Set.disjoint_left.mpr fun _ hvS hvB ↦ (mem_firefighterSavedVertices_iff.mp hvS) n hvB

private lemma pyro_saved_disj {V : Type*} (G : SimpleGraph V) (k : ℕ) (r : V)
    (σ : PyroFFStrategy G k) (τ : PyroAdvStrategy G) (n : ℕ) :
    Disjoint (pyroSavedVertices G k r σ τ) (playPyro G k r σ τ n).burned :=
  Set.disjoint_left.mpr fun _ hvS hvB ↦ (mem_pyroSavedVertices_iff.mp hvS) n hvB

private lemma msvFirefighter_le_of_forall {V : Type*} [Finite V] {G : SimpleGraph V} {r : V}
    {c : ℕ} (h : ∀ σ : FirefighterStrategy G 1, (firefighterSavedVertices G 1 r σ).ncard ≤ c) :
    msvFirefighter G r ≤ c := by
  by_contra hlt
  obtain ⟨σ, hσ⟩ := le_msvFirefighter_iff.mp (show c + 1 ≤ msvFirefighter G r by omega)
  have := h σ
  omega

private lemma msvPyro_le_of_forall_exists {V : Type*} [Finite V] {G : SimpleGraph V} {r : V}
    {c : ℕ} (h : ∀ σ : PyroFFStrategy G 1, ∃ τ : PyroAdvStrategy G,
      (pyroSavedVertices G 1 r σ τ).ncard ≤ c) :
    msvPyro G r ≤ c := by
  by_contra hlt
  obtain ⟨σ, hσ⟩ := le_msvPyro_iff.mp (show c + 1 ≤ msvPyro G r by omega)
  obtain ⟨τ, hτ⟩ := h σ
  have := hσ τ
  omega

private noncomputable def defaultPyroAdv {V : Type*} (G : SimpleGraph V) : PyroAdvStrategy G where
  igniteFrom _ _ h := Classical.choose (canSpread_iff.mp h)
  mem_burned _ _ h := (Classical.choose_spec (canSpread_iff.mp h)).1
  has_unprotected_nbr _ _ h := (Classical.choose_spec (canSpread_iff.mp h)).2

private lemma not_mem_of_card_le_one {V : Type*} {F : Finset V} (hcard : F.card ≤ 1)
    {a b : V} (hab : a ≠ b) : a ∉ F ∨ b ∉ F := by
  by_contra h
  push Not at h
  classical
  have hsub : ({a, b} : Finset V) ⊆ F := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h.1
    · exact h.2
  have h2 : ({a, b} : Finset V).card ≤ F.card := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at h2
  omega

private noncomputable def optProt {V : Type*} (B : Set V) : Option V → Finset V
  | none => ∅
  | some v =>
    have : Decidable (v ∈ B) := Classical.propDecidable _
    if v ∈ B then ∅ else {v}

private lemma optProt_card_le {V : Type*} (B : Set V) (o : Option V) :
    (optProt B o).card ≤ 1 := by
  cases o with
  | none => simp [optProt]
  | some v => simp only [optProt]; split_ifs <;> simp

private lemma optProt_unburned {V : Type*} {B : Set V} {o : Option V} {v : V}
    (hv : v ∈ optProt B o) : v ∉ B := by
  cases o with
  | none => simp [optProt] at hv
  | some w =>
    simp only [optProt] at hv
    split_ifs at hv with h
    · simp at hv
    · exact (Finset.mem_singleton.mp hv) ▸ h

private lemma optProt_some_of_not_mem {V : Type*} {B : Set V} {v : V} (h : v ∉ B) :
    optProt B (some v) = {v} := by
  simp only [optProt, h, ↓reduceIte]

private noncomputable def scheduleFF {V : Type*} (G : SimpleGraph V) (f : ℕ → Option V) :
    FirefighterStrategy G 1 where
  protect s := optProt s.burned (f s.step)
  card_le s := optProt_card_le s.burned (f s.step)
  unburned _ _ hv := optProt_unburned hv

private noncomputable def schedulePyro {V : Type*} (G : SimpleGraph V) (f : ℕ → Option V) :
    PyroFFStrategy G 1 where
  protect s := optProt s.burned (f s.step)
  card_le s := optProt_card_le s.burned (f s.step)
  unburned _ _ hv := optProt_unburned hv

private lemma scheduleFF_protect {V : Type*} (G : SimpleGraph V) (f : ℕ → Option V)
    (s : FirefighterState V) : (scheduleFF G f).protect s = optProt s.burned (f s.step) := rfl

private lemma schedulePyro_protect {V : Type*} (G : SimpleGraph V) (f : ℕ → Option V)
    (s : PyroState V) : (schedulePyro G f).protect s = optProt s.burned (f s.step) := rfl

private lemma mem_scheduleFF_prot {V : Type*} {G : SimpleGraph V} {r v : V}
    {f : ℕ → Option V} {t : ℕ} (hf : f t = some v)
    (hnb : v ∉ (playFirefighter G 1 r (scheduleFF G f) t).burned) :
    v ∈ (playFirefighter G 1 r (scheduleFF G f) (t + 1)).prot := by
  rw [playFirefighter_succ, stepFirefighter_prot]
  refine Or.inr ?_
  rw [Finset.mem_coe, scheduleFF_protect, playFirefighter_step_eq, hf, optProt_some_of_not_mem hnb]
  exact Finset.mem_singleton_self v

private lemma playPyro_schedule_subset_ff {V : Type*} (G : SimpleGraph V) (r : V)
    (f : ℕ → Option V) (τ : PyroAdvStrategy G) (t : ℕ) :
    (playPyro G 1 r (schedulePyro G f) τ t).burned ⊆
      (playFirefighter G 1 r (scheduleFF G f) t).burned ∧
    (playFirefighter G 1 r (scheduleFF G f) t).prot ⊆
      (playPyro G 1 r (schedulePyro G f) τ t).prot := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨hB, hP⟩
    have hP' : (playFirefighter G 1 r (scheduleFF G f) (t + 1)).prot ⊆
        (playPyro G 1 r (schedulePyro G f) τ (t + 1)).prot := by
      rw [playFirefighter_succ, stepFirefighter_prot, playPyro_succ, stepPyro_prot]
      refine Set.union_subset_union hP fun v hv ↦ ?_
      rw [Finset.mem_coe, scheduleFF_protect, playFirefighter_step_eq] at hv
      rw [Finset.mem_coe, schedulePyro_protect, playPyro_step_eq]
      cases hf : f t with
      | none => simp [hf, optProt] at hv
      | some w =>
        rw [hf] at hv
        have hnb : v ∉ (playFirefighter G 1 r (scheduleFF G f) t).burned := optProt_unburned hv
        have hvw : v = w := by
          simp only [optProt] at hv
          split_ifs at hv
          · simp at hv
          · exact Finset.mem_singleton.mp hv
        subst hvw
        rw [optProt_some_of_not_mem (fun h ↦ hnb (hB h))]
        exact Finset.mem_singleton_self v
    refine ⟨?_, hP'⟩
    intro x hx
    rw [playPyro_succ] at hx
    by_cases hcs : CanSpread G (playPyro G 1 r (schedulePyro G f) τ t).burned
        ((playPyro G 1 r (schedulePyro G f) τ t).prot ∪
          ((schedulePyro G f).protect (playPyro G 1 r (schedulePyro G f) τ t) : Set V))
    · rw [stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs] at hx
      rw [playFirefighter_succ, stepFirefighter_burned]
      rcases hx with hx | ⟨hadj, hxP⟩
      · exact Or.inl (hB hx)
      · refine Or.inr ⟨_, hB (τ.mem_burned _ _ hcs), hadj, fun h ↦ hxP ?_⟩
        have h' : x ∈ (playFirefighter G 1 r (scheduleFF G f) (t + 1)).prot := by
          rw [playFirefighter_succ, stepFirefighter_prot]; exact h
        have h'' := hP' h'
        rwa [playPyro_succ, stepPyro_prot] at h''
    · rw [stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ hcs] at hx
      rw [playFirefighter_succ, stepFirefighter_burned]
      exact Or.inl (hB hx)

private lemma schedule_saved_both {V : Type*} [Finite V] {G : SimpleGraph V} {r : V}
    {f : ℕ → Option V} {m : ℕ}
    (h : m ≤ (firefighterSavedVertices G 1 r (scheduleFF G f)).ncard) :
    m ≤ msvFirefighter G r ∧ m ≤ msvPyro G r := by
  refine ⟨le_msvFirefighter_iff.mpr ⟨scheduleFF G f, h⟩,
    le_msvPyro_iff.mpr ⟨schedulePyro G f, fun τ ↦ h.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))⟩⟩
  intro v hv
  rw [mem_pyroSavedVertices_iff]
  intro n hvn
  exact (mem_firefighterSavedVertices_iff.mp hv) n ((playPyro_schedule_subset_ff G r f τ n).1 hvn)

private lemma pyro_step_burned_subset {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {σ : PyroFFStrategy G k} {τ : PyroAdvStrategy G} {s : PyroState V} {B : Set V}
    (hsB : s.burned ⊆ B)
    (hclosed : ∀ u ∈ s.burned, ∀ v, G.Adj u v →
      v ∉ s.prot ∪ ((σ.protect s : Finset V) : Set V) → v ∈ B) :
    (stepPyro G k σ τ s).burned ⊆ B := by
  intro x hx
  by_cases hcs : CanSpread G s.burned (s.prot ∪ ((σ.protect s : Finset V) : Set V))
  · rw [stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs] at hx
    rcases hx with hx | ⟨hadj, hxP⟩
    · exact hsB hx
    · exact hclosed _ (τ.mem_burned _ _ hcs) x hadj hxP
  · rw [stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ hcs] at hx
    exact hsB hx

end FirefighterMSV

section PathGraphExamples

private lemma msv_le_card_sub_one {V : Type*} [Finite V] (G : SimpleGraph V) (r : V) :
    msvFirefighter G r ≤ Nat.card V - 1 ∧ msvPyro G r ≤ Nat.card V - 1 := by
  constructor
  · apply msvFirefighter_le_of_forall; intro σ
    have h := saved_add_burned_le_card (ff_saved_disj G 1 r σ 0)
    simp only [playFirefighter_zero, Set.ncard_singleton] at h; omega
  · apply msvPyro_le_of_forall_exists; intro σ
    refine ⟨defaultPyroAdv G, ?_⟩
    have h := saved_add_burned_le_card (pyro_saved_disj G 1 r σ (defaultPyroAdv G) 0)
    simp only [playPyro_zero, Set.ncard_singleton] at h; omega

private lemma msv_le_card_sub_two_of_two_nbrs {V : Type*} [Finite V]
    {G : SimpleGraph V} {r v₁ v₂ : V} (h₁ : G.Adj r v₁) (h₂ : G.Adj r v₂) (hne : v₁ ≠ v₂) :
    msvFirefighter G r ≤ Nat.card V - 2 ∧ msvPyro G r ≤ Nat.card V - 2 := by
  constructor
  · apply msvFirefighter_le_of_forall; intro σ
    have hnot := not_mem_of_card_le_one (σ.card_le (playFirefighter G 1 r σ 0)) hne
    have hex : ∃ w, G.Adj r w ∧ w ∈ (playFirefighter G 1 r σ 1).burned := by
      rcases hnot with hw | hw
      · refine ⟨v₁, h₁, ?_⟩
        rw [playFirefighter_succ, stepFirefighter_burned]
        exact Or.inr ⟨r, by simp, h₁, fun h ↦ h.elim (by simp) hw⟩
      · refine ⟨v₂, h₂, ?_⟩
        rw [playFirefighter_succ, stepFirefighter_burned]
        exact Or.inr ⟨r, by simp, h₂, fun h ↦ h.elim (by simp) hw⟩
    obtain ⟨w, hadj, hw⟩ := hex
    have hsub : ({r, w} : Set V) ⊆ (playFirefighter G 1 r σ 1).burned := by
      intro x hx
      rcases hx with hxr | hxw
      · rw [hxr]; exact mem_playFirefighter_burned_self G 1 r σ 1
      · rw [hxw]; exact hw
    have h2 : 2 ≤ (playFirefighter G 1 r σ 1).burned.ncard :=
      (Set.ncard_pair (G.ne_of_adj hadj)) ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    have h := saved_add_burned_le_card (ff_saved_disj G 1 r σ 1)
    omega
  · apply msvPyro_le_of_forall_exists; intro σ
    let τ := defaultPyroAdv G
    refine ⟨τ, ?_⟩
    have hnot := not_mem_of_card_le_one (σ.card_le (playPyro G 1 r σ τ 0)) hne
    have hex : ∃ w, G.Adj r w ∧ w ∉ (playPyro G 1 r σ τ 0).prot ∪
        ((σ.protect (playPyro G 1 r σ τ 0) : Finset V) : Set V) := by
      rcases hnot with hw | hw
      · exact ⟨v₁, h₁, fun h ↦ h.elim (by simp) hw⟩
      · exact ⟨v₂, h₂, fun h ↦ h.elim (by simp) hw⟩
    obtain ⟨w, hadj, hwP⟩ := hex
    have hw_nb : w ∉ (playPyro G 1 r σ τ 0).burned := by
      simp only [playPyro_zero, Set.mem_singleton_iff]
      exact (G.ne_of_adj hadj).symm
    have hcs : CanSpread G (playPyro G 1 r σ τ 0).burned
        ((playPyro G 1 r σ τ 0).prot ∪ ((σ.protect (playPyro G 1 r σ τ 0) : Finset V) : Set V)) :=
      canSpread_iff.mpr ⟨r, by simp, w, hadj, hw_nb, hwP⟩
    have hign : τ.igniteFrom (playPyro G 1 r σ τ 0) _ hcs = r := by
      simpa using τ.mem_burned (playPyro G 1 r σ τ 0) _ hcs
    have hwB : w ∈ (playPyro G 1 r σ τ 1).burned := by
      rw [playPyro_succ, stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs, hign]
      exact Or.inr ⟨hadj, hwP⟩
    have hsub : ({r, w} : Set V) ⊆ (playPyro G 1 r σ τ 1).burned := by
      intro x hx
      rcases hx with hxr | hxw
      · rw [hxr]; exact mem_playPyro_burned_self G 1 r σ τ 1
      · rw [hxw]; exact hwB
    have h2 : 2 ≤ (playPyro G 1 r σ τ 1).burned.ncard :=
      (Set.ncard_pair (G.ne_of_adj hadj)) ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    have h := saved_add_burned_le_card (pyro_saved_disj G 1 r σ τ 1)
    omega

private lemma card_sub_one_le_msv_of_unique_nbr {V : Type*} [Finite V]
    {G : SimpleGraph V} {r v₁ : V} (hne : v₁ ≠ r) (huniq : ∀ v, G.Adj r v → v = v₁) :
    Nat.card V - 1 ≤ msvFirefighter G r ∧ Nat.card V - 1 ≤ msvPyro G r := by
  let f : ℕ → Option V := fun t ↦ if t = 0 then some v₁ else none
  let σ := scheduleFF G f
  have hP1 : v₁ ∈ (playFirefighter G 1 r σ 1).prot :=
    mem_scheduleFF_prot (t := 0) (by simp [f]) (by simp [hne])
  have hB : ∀ t : ℕ, (playFirefighter G 1 r σ t).burned ⊆ {r} := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro x hx
      rw [playFirefighter_succ, stepFirefighter_burned] at hx
      rcases hx with hx | ⟨u, hu, hadj, hxP'⟩
      · exact ih hx
      · have hur : u = r := ih hu
        rw [hur] at hadj
        have hvP' : v₁ ∈ (playFirefighter G 1 r σ (t + 1)).prot :=
          playFirefighter_prot_mono G 1 r σ (Nat.succ_le_succ (Nat.zero_le t)) hP1
        rw [playFirefighter_succ, stepFirefighter_prot] at hvP'
        exact False.elim (hxP' (huniq x hadj ▸ hvP'))
  have hsub : ({r} : Set V)ᶜ ⊆ firefighterSavedVertices G 1 r σ := by
    intro x hx
    rw [mem_firefighterSavedVertices_iff]
    intro n hxn
    exact hx (hB n hxn)
  exact schedule_saved_both (f := f) (by simpa using card_sub_le_saved hsub)

private lemma pathGraph_leaf_msv {n : ℕ} (hn : 2 ≤ n) (r : Fin n)
    (hleaf : r.val = 0 ∨ r.val = n - 1) :
    msvFirefighter (SimpleGraph.pathGraph n) r = n - 1 ∧
    msvPyro (SimpleGraph.pathGraph n) r = n - 1 := by
  have hup := msv_le_card_sub_one (SimpleGraph.pathGraph n) r
  have hlo : n - 1 ≤ msvFirefighter (SimpleGraph.pathGraph n) r ∧
      n - 1 ≤ msvPyro (SimpleGraph.pathGraph n) r := by
    rcases hleaf with hr0 | hrn
    · simpa using card_sub_one_le_msv_of_unique_nbr (G := SimpleGraph.pathGraph n)
        (r := r) (v₁ := ⟨1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun v hv ↦ by rw [SimpleGraph.pathGraph_adj] at hv; exact Fin.ext (by dsimp; omega))
    · simpa using card_sub_one_le_msv_of_unique_nbr (G := SimpleGraph.pathGraph n)
        (r := r) (v₁ := ⟨n - 2, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun v hv ↦ by rw [SimpleGraph.pathGraph_adj] at hv; exact Fin.ext (by dsimp; omega))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hup
  exact ⟨le_antisymm hup.1 hlo.1, le_antisymm hup.2 hlo.2⟩

/-- On the path graph `P_n` (`n ≥ 2`), starting the 1-Firefighter problem at a leaf saves
exactly `n - 1` vertices. -/
theorem msvFirefighter_pathGraph_of_leaf {n : ℕ} (hn : 2 ≤ n) (r : Fin n)
    (hleaf : r.val = 0 ∨ r.val = n - 1) :
    msvFirefighter (SimpleGraph.pathGraph n) r = n - 1 :=
  (pathGraph_leaf_msv hn r hleaf).1

/-- On the path graph `P_n` (`n ≥ 2`), starting the 1-Pyro game at a leaf saves exactly
`n - 1` vertices. -/
theorem msvPyro_pathGraph_of_leaf {n : ℕ} (hn : 2 ≤ n) (r : Fin n)
    (hleaf : r.val = 0 ∨ r.val = n - 1) :
    msvPyro (SimpleGraph.pathGraph n) r = n - 1 :=
  (pathGraph_leaf_msv hn r hleaf).2

private lemma pathGraph_nonleaf_msv {n : ℕ} (r : Fin n) (hl : 0 < r.val) (hr : r.val < n - 1) :
    msvFirefighter (SimpleGraph.pathGraph n) r = n - 2 ∧
    msvPyro (SimpleGraph.pathGraph n) r = n - 2 := by
  let vL : Fin n := ⟨r.val - 1, by omega⟩
  let vR : Fin n := ⟨r.val + 1, by omega⟩
  have hadjL : (SimpleGraph.pathGraph n).Adj r vL := by
    rw [SimpleGraph.pathGraph_adj]; right; dsimp [vL]; omega
  have hadjR : (SimpleGraph.pathGraph n).Adj r vR := by
    rw [SimpleGraph.pathGraph_adj]; left; rfl
  have hLR : vL ≠ vR := fun h ↦ by have := congrArg Fin.val h; dsimp [vL, vR] at this; omega
  have hup := msv_le_card_sub_two_of_two_nbrs hadjL hadjR hLR
  let f : ℕ → Option (Fin n) := fun t ↦
    if t = 0 then some vL
    else if t = 1 then if h : r.val + 2 < n then some ⟨r.val + 2, h⟩ else none
    else none
  let σ := scheduleFF (SimpleGraph.pathGraph n) f
  have hP1 : vL ∈ (playFirefighter (SimpleGraph.pathGraph n) 1 r σ 1).prot :=
    mem_scheduleFF_prot (t := 0) (by simp [f]) (by
      simp only [playFirefighter_zero, Set.mem_singleton_iff]
      intro h; have := congrArg Fin.val h; dsimp [vL] at this; omega)
  have hB1 : (playFirefighter (SimpleGraph.pathGraph n) 1 r σ 1).burned ⊆ {r, vR} := by
    intro x hx
    rw [playFirefighter_succ, stepFirefighter_burned] at hx
    rcases hx with hx | ⟨u, hu, hadj, hxP'⟩
    · exact Or.inl (by simpa using hx)
    · have hur : u = r := by simpa using hu
      rw [hur] at hadj
      rw [SimpleGraph.pathGraph_adj] at hadj
      rcases hadj with h1 | h1
      · exact Or.inr (Fin.ext (by dsimp [vR]; omega))
      · rw [playFirefighter_succ, stepFirefighter_prot] at hP1
        exact False.elim (hxP' ((Fin.ext (by dsimp [vL]; omega) : x = vL) ▸ hP1))
  have hP2 : ∀ h : r.val + 2 < n,
      (⟨r.val + 2, h⟩ : Fin n) ∈ (playFirefighter (SimpleGraph.pathGraph n) 1 r σ 2).prot := by
    intro h2
    refine mem_scheduleFF_prot (t := 1) (by simp [f, h2]) ?_
    intro hmem
    rcases hB1 hmem with heq | heq <;>
      (have := congrArg Fin.val heq; dsimp [vR] at this; omega)
  have hB : ∀ t : ℕ, (playFirefighter (SimpleGraph.pathGraph n) 1 r σ t).burned ⊆ {r, vR} := by
    intro t
    induction t with
    | zero => intro x hx; exact Or.inl (by simpa using hx)
    | succ t ih =>
      cases t with
      | zero => exact hB1
      | succ t =>
        intro x hx
        rw [playFirefighter_succ, stepFirefighter_burned] at hx
        rcases hx with hx | ⟨u, hu, hadj, hxP'⟩
        · exact ih hx
        · rw [SimpleGraph.pathGraph_adj] at hadj
          have hvLP : vL ∈ (playFirefighter (SimpleGraph.pathGraph n) 1 r σ (t + 2)).prot :=
            playFirefighter_prot_mono _ 1 r σ (show 1 ≤ t + 2 by omega) hP1
          rw [playFirefighter_succ, stepFirefighter_prot] at hvLP
          rcases ih hu with hur | huvR
          · rw [hur] at hadj
            rcases hadj with h1 | h1
            · exact Or.inr (Fin.ext (by dsimp [vR]; omega))
            · exact False.elim (hxP' ((Fin.ext (by dsimp [vL]; omega) : x = vL) ▸ hvLP))
          · rw [huvR] at hadj
            rcases hadj with h1 | h1
            · have h2 : r.val + 2 < n := by dsimp [vR] at h1; omega
              have hvRP : (⟨r.val + 2, h2⟩ : Fin n) ∈
                  (playFirefighter (SimpleGraph.pathGraph n) 1 r σ (t + 2)).prot :=
                playFirefighter_prot_mono _ 1 r σ (show 2 ≤ t + 2 by omega) (hP2 h2)
              rw [playFirefighter_succ, stepFirefighter_prot] at hvRP
              exact False.elim
                (hxP' ((Fin.ext (by dsimp [vR] at h1 ⊢; omega) : x = ⟨r.val + 2, h2⟩) ▸ hvRP))
            · exact Or.inl (Fin.ext (by dsimp [vR] at h1; omega))
  have hsub : ({r, vR} : Set (Fin n))ᶜ ⊆
      firefighterSavedVertices (SimpleGraph.pathGraph n) 1 r σ := by
    intro x hx
    rw [mem_firefighterSavedVertices_iff]
    intro t hxt
    exact hx (hB t hxt)
  have hpair : ({r, vR} : Set (Fin n)).ncard = 2 :=
    Set.ncard_pair (fun h ↦ by have := congrArg Fin.val h; dsimp [vR] at this; omega)
  have hcard_le : n - 2 ≤ (firefighterSavedVertices (SimpleGraph.pathGraph n) 1 r σ).ncard := by
    have hle := card_sub_le_saved hsub
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, hpair] at hle
    exact hle
  have hlo := schedule_saved_both (f := f) hcard_le
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hup
  exact ⟨le_antisymm hup.1 hlo.1, le_antisymm hup.2 hlo.2⟩

/-- On the path graph `P_n`, starting the 1-Firefighter problem at an interior vertex saves
exactly `n - 2` vertices. -/
theorem msvFirefighter_pathGraph_of_nonleaf {n : ℕ} (r : Fin n)
    (hl : 0 < r.val) (hr : r.val < n - 1) :
    msvFirefighter (SimpleGraph.pathGraph n) r = n - 2 :=
  (pathGraph_nonleaf_msv r hl hr).1

/-- On the path graph `P_n`, starting the 1-Pyro game at an interior vertex saves exactly
`n - 2` vertices. -/
theorem msvPyro_pathGraph_of_nonleaf {n : ℕ} (r : Fin n)
    (hl : 0 < r.val) (hr : r.val < n - 1) :
    msvPyro (SimpleGraph.pathGraph n) r = n - 2 :=
  (pathGraph_nonleaf_msv r hl hr).2

end PathGraphExamples

section SpiderCliqueExample

/-- Vertices of the spider-clique graph on `m + 9` vertices: a root `root`, four legs of length
two (`top i`, `mid i` for `i : Fin 4`), and an `m`-clique (`clique j` for `j : Fin m`). -/
inductive SpiderCliqueVert (m : ℕ) : Type
  | root
  | top (i : Fin 4)
  | mid (i : Fin 4)
  | clique (j : Fin m)
  deriving DecidableEq

/-- Explicit equivalence exhibiting `SpiderCliqueVert m` as a finite sum of `m + 9` vertices. -/
def spiderCliqueEquiv (m : ℕ) :
    SpiderCliqueVert m ≃ Unit ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin m where
  toFun
    | .root => Sum.inl ()
    | .top i => Sum.inr (Sum.inl i)
    | .mid i => Sum.inr (Sum.inr (Sum.inl i))
    | .clique j => Sum.inr (Sum.inr (Sum.inr j))
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl i) => .top i
    | Sum.inr (Sum.inr (Sum.inl i)) => .mid i
    | Sum.inr (Sum.inr (Sum.inr j)) => .clique j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | i | j <;> rfl

instance instFintypeSpiderCliqueVert (m : ℕ) : Fintype (SpiderCliqueVert m) :=
  Fintype.ofEquiv _ (spiderCliqueEquiv m).symm

@[simp] lemma card_spiderCliqueVert (m : ℕ) : Fintype.card (SpiderCliqueVert m) = m + 9 := by
  rw [Fintype.card_congr (spiderCliqueEquiv m)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

private def spiderCliqueAdj (m : ℕ) : SpiderCliqueVert m → SpiderCliqueVert m → Prop
  | .root, .top _ => True
  | .top _, .root => True
  | .top i, .mid j => i = j
  | .mid j, .top i => i = j
  | .mid i, .clique c => i.val = c.val
  | .clique c, .mid i => i.val = c.val
  | .clique c₁, .clique c₂ => c₁ ≠ c₂
  | _, _ => False

/-- The `(m + 9)`-vertex spider-clique graph attaching `root` via four paths of length three to
four vertices of an `m`-clique (`4 ≤ m`). -/
def spiderCliqueGraph (m : ℕ) : SimpleGraph (SpiderCliqueVert m) where
  Adj := spiderCliqueAdj m
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [spiderCliqueAdj, ne_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp [spiderCliqueAdj] at h⟩

lemma spiderCliqueGraph_adj_root_iff {m : ℕ} {v : SpiderCliqueVert m} :
    (spiderCliqueGraph m).Adj .root v ↔ ∃ i : Fin 4, v = .top i := by
  cases v <;> simp [spiderCliqueGraph, spiderCliqueAdj]

lemma spiderCliqueGraph_adj_top_iff {m : ℕ} {i : Fin 4} {v : SpiderCliqueVert m} :
    (spiderCliqueGraph m).Adj (.top i) v ↔ v = .root ∨ v = .mid i := by
  cases v <;> simp [spiderCliqueGraph, spiderCliqueAdj, eq_comm]

lemma spiderCliqueGraph_adj_mid_iff {m : ℕ} (hm : 4 ≤ m) {i : Fin 4} {v : SpiderCliqueVert m} :
    (spiderCliqueGraph m).Adj (.mid i) v ↔
      v = .top i ∨ v = .clique ⟨i.val, by omega⟩ := by
  cases v with
  | root => simp [spiderCliqueGraph, spiderCliqueAdj]
  | top j => simp [spiderCliqueGraph, spiderCliqueAdj, eq_comm]
  | mid j => simp [spiderCliqueGraph, spiderCliqueAdj]
  | clique c =>
    simp only [spiderCliqueGraph, spiderCliqueAdj, reduceCtorEq, false_or,
      SpiderCliqueVert.clique.injEq]
    exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩

lemma spiderCliqueGraph_adj_clique_clique {m : ℕ} {c₁ c₂ : Fin m} :
    (spiderCliqueGraph m).Adj (.clique c₁) (.clique c₂) ↔ c₁ ≠ c₂ := by
  rfl

private lemma ncard_le_one_of_subsingleton {V : Type*} {S : Set V} (h : S.Subsingleton) :
    S.ncard ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hsub : S ⊆ {x} := fun y hy ↦ h hy hx
    simpa using Set.ncard_le_ncard hsub (Set.finite_singleton x)

/-- In the 1-Firefighter problem on `spiderCliqueGraph m` (`4 ≤ m`) starting from `root`,
the maximum number of saved vertices is exactly `5`. -/
theorem msvFirefighter_spiderCliqueGraph {m : ℕ} (hm : 4 ≤ m) :
    msvFirefighter (spiderCliqueGraph m) .root = 5 := by
  classical
  set G := spiderCliqueGraph m
  apply le_antisymm
  · apply msvFirefighter_le_of_forall; intro σ
    set P₁ := (playFirefighter G 1 .root σ 1).prot
    set P₂ := (playFirefighter G 1 .root σ 2).prot
    set P₃ := (playFirefighter G 1 .root σ 3).prot
    set P₄ := (playFirefighter G 1 .root σ 4).prot
    set S := firefighterSavedVertices G 1 .root σ
    have hP1_card : P₁.ncard ≤ 1 := by
      have h := (playFirefighter_prot_finite_and_ncard_le G 1 .root σ 1).2; omega
    have hP3_card : P₃.ncard ≤ 3 := by
      have h := (playFirefighter_prot_finite_and_ncard_le G 1 .root σ 3).2; omega
    have hP4_card : P₄.ncard ≤ 4 := by
      have h := (playFirefighter_prot_finite_and_ncard_le G 1 .root σ 4).2; omega
    have hP13 : P₁ ⊆ P₃ := playFirefighter_prot_mono G 1 .root σ (by omega)
    have hP23 : P₂ ⊆ P₃ := playFirefighter_prot_mono G 1 .root σ (by omega)
    have hP14 : P₁ ⊆ P₄ := playFirefighter_prot_mono G 1 .root σ (by omega)
    have hP24 : P₂ ⊆ P₄ := playFirefighter_prot_mono G 1 .root σ (by omega)
    have hleg : ∃ j₀ : Fin 4,
        .top j₀ ∉ P₃ ∧ .mid j₀ ∉ P₃ ∧ .clique ⟨j₀.val, by omega⟩ ∉ P₃ := by
      by_contra hall
      push Not at hall
      have hch : ∀ i : Fin 4, ∃ v ∈ P₃,
          v = .top i ∨ v = .mid i ∨ v = .clique ⟨i.val, by omega⟩ := fun i ↦
        if h1 : .top i ∈ P₃ then ⟨.top i, h1, Or.inl rfl⟩
        else if h2 : .mid i ∈ P₃ then ⟨.mid i, h2, Or.inr (Or.inl rfl)⟩
        else ⟨.clique ⟨i.val, by omega⟩, hall i h1 h2, Or.inr (Or.inr rfl)⟩
      choose f hfP hfv using hch
      have hinj : Function.Injective f := by
        intro i j hij
        rcases hfv i with hi | hi | hi <;> rcases hfv j with hj | hj | hj <;>
          rw [hi, hj] at hij
        · exact SpiderCliqueVert.top.inj hij
        · simp at hij
        · simp at hij
        · simp at hij
        · exact SpiderCliqueVert.mid.inj hij
        · simp at hij
        · simp at hij
        · simp at hij
        · injection hij with h
          have hv : i.val = j.val := congrArg (Fin.val : Fin m → ℕ) h
          exact Fin.ext hv
      have h4 : 4 ≤ P₃.ncard := by
        have hrange : (Set.range f).ncard = 4 := by
          rw [Set.ncard_range_of_injective hinj]; simp
        exact hrange ▸ Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hfP i) (Set.toFinite _)
      omega
    obtain ⟨j₀, hj0_top, hj0_mid, hj0_cl⟩ := hleg
    have htop_burn : ∀ i : Fin 4, .top i ∉ P₁ →
        .top i ∈ (playFirefighter G 1 .root σ 1).burned := by
      intro i hi
      rw [playFirefighter_succ, stepFirefighter_burned]
      exact Or.inr ⟨.root, by simp, spiderCliqueGraph_adj_root_iff.mpr ⟨i, rfl⟩,
        by simpa [P₁, playFirefighter_succ, stepFirefighter_prot] using hi⟩
    have hmid_burn : ∀ i : Fin 4, .top i ∉ P₁ → .mid i ∉ P₂ →
        .mid i ∈ (playFirefighter G 1 .root σ 2).burned := by
      intro i ht hmid
      rw [playFirefighter_succ, stepFirefighter_burned]
      exact Or.inr ⟨.top i, htop_burn i ht, spiderCliqueGraph_adj_top_iff.mpr (Or.inr rfl),
        by simpa [P₂, playFirefighter_succ, stepFirefighter_prot] using hmid⟩
    have hcl0_burn : .clique ⟨j₀.val, by omega⟩ ∈ (playFirefighter G 1 .root σ 3).burned := by
      rw [playFirefighter_succ, stepFirefighter_burned]
      exact Or.inr ⟨.mid j₀, hmid_burn j₀ (fun h ↦ hj0_top (hP13 h)) (fun h ↦ hj0_mid (hP23 h)),
        (spiderCliqueGraph_adj_mid_iff hm).mpr (Or.inr rfl),
        by simpa [P₃, playFirefighter_succ, stepFirefighter_prot] using hj0_cl⟩
    have hcl_burn : ∀ c : Fin m, .clique c ∉ P₄ →
        .clique c ∈ (playFirefighter G 1 .root σ 4).burned := by
      intro c hc
      by_cases heq : c = ⟨j₀.val, by omega⟩
      · exact heq ▸ playFirefighter_burned_mono G 1 .root σ (by omega) hcl0_burn
      · rw [playFirefighter_succ, stepFirefighter_burned]
        exact Or.inr ⟨.clique ⟨j₀.val, by omega⟩, hcl0_burn,
          spiderCliqueGraph_adj_clique_clique.mpr (Ne.symm heq),
          by simpa [P₄, playFirefighter_succ, stepFirefighter_prot] using hc⟩
    have hdiff_sub : (S \ P₄).Subsingleton := by
      have hmid_of : ∀ v ∈ S \ P₄, ∃ i : Fin 4, v = .mid i ∧ .top i ∈ P₁ := by
        rintro v ⟨hvS, hvP4⟩
        cases v with
        | root => exact False.elim ((mem_firefighterSavedVertices_iff.mp hvS) 0 (by simp))
        | top i =>
          exact False.elim ((mem_firefighterSavedVertices_iff.mp hvS) 1
            (htop_burn i (fun h ↦ hvP4 (hP14 h))))
        | mid i =>
          refine ⟨i, rfl, ?_⟩
          by_contra hni
          exact (mem_firefighterSavedVertices_iff.mp hvS) 2
            (hmid_burn i hni (fun h ↦ hvP4 (hP24 h)))
        | clique c =>
          exact False.elim ((mem_firefighterSavedVertices_iff.mp hvS) 4 (hcl_burn c hvP4))
      intro x hx y hy
      obtain ⟨i, rfl, hi⟩ := hmid_of x hx
      obtain ⟨j, rfl, hj⟩ := hmid_of y hy
      have htop_eq : (SpiderCliqueVert.top i : SpiderCliqueVert m) = .top j := by
        by_contra hne
        have h2 : 2 ≤ P₁.ncard := by
          have hsub : ({.top i, .top j} : Set (SpiderCliqueVert m)) ⊆ P₁ := by
            rintro z (rfl | rfl) <;> assumption
          exact (Set.ncard_pair hne) ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      rw [SpiderCliqueVert.top.inj htop_eq]
    have hS_sub : S ⊆ P₄ ∪ (S \ P₄) := fun x hx ↦
      if h : x ∈ P₄ then Or.inl h else Or.inr ⟨hx, h⟩
    have h1 := Set.ncard_le_ncard hS_sub (Set.toFinite _)
    have h2 := Set.ncard_union_le P₄ (S \ P₄)
    have h3 := ncard_le_one_of_subsingleton hdiff_sub
    change S.ncard ≤ 5; omega
  · let c0 : Fin m := ⟨0, by omega⟩
    let c2 : Fin m := ⟨2, by omega⟩
    let c3 : Fin m := ⟨3, by omega⟩
    let f : ℕ → Option (SpiderCliqueVert m)
      | 0 => some (.top 0)
      | 1 => some (.mid 1)
      | 2 => some (.clique c2)
      | 3 => some (.clique c0)
      | _ => none
    let σ := scheduleFF G f
    rw [le_msvFirefighter_iff]
    refine ⟨σ, ?_⟩
    let Safe : Set (SpiderCliqueVert m) := {.top 0, .mid 0, .clique c0, .mid 1, .clique c2}
    have hP1 : .top 0 ∈ (playFirefighter G 1 .root σ 1).prot :=
      mem_scheduleFF_prot (t := 0) rfl (by simp)
    have hB1 : (playFirefighter G 1 .root σ 1).burned ⊆ {.root, .top 1, .top 2, .top 3} := by
      intro x hx
      rw [playFirefighter_succ, stepFirefighter_burned] at hx
      rcases hx with hx | ⟨u, hu, hadj, hxP'⟩
      · exact Or.inl (by simpa using hx)
      · have hur : u = .root := by simpa using hu
        subst hur
        obtain ⟨i, rfl⟩ := spiderCliqueGraph_adj_root_iff.mp hadj
        fin_cases i
        · rw [playFirefighter_succ, stepFirefighter_prot] at hP1; exact False.elim (hxP' hP1)
        · simp
        · simp
        · simp
    have hP2 : .mid 1 ∈ (playFirefighter G 1 .root σ 2).prot :=
      mem_scheduleFF_prot (t := 1) rfl (fun h ↦ by rcases hB1 h with h | h | h | h <;> simp at h)
    have hB2 : (playFirefighter G 1 .root σ 2).burned ⊆
        {.root, .top 1, .top 2, .top 3, .mid 2, .mid 3} := by
      intro x hx
      rw [playFirefighter_succ, stepFirefighter_burned] at hx
      rcases hx with hx | ⟨u, hu, hadj, hxP'⟩
      · rcases hB1 hx with rfl | rfl | rfl | rfl <;> simp
      · rcases hB1 hu with rfl | rfl | rfl | rfl
        · obtain ⟨i, rfl⟩ := spiderCliqueGraph_adj_root_iff.mp hadj
          fin_cases i
          · exact False.elim (hxP' (Or.inl hP1))
          · simp
          · simp
          · simp
        · rcases spiderCliqueGraph_adj_top_iff.mp hadj with rfl | rfl
          · simp
          · rw [playFirefighter_succ, stepFirefighter_prot] at hP2; exact False.elim (hxP' hP2)
        · rcases spiderCliqueGraph_adj_top_iff.mp hadj with rfl | rfl <;> simp
        · rcases spiderCliqueGraph_adj_top_iff.mp hadj with rfl | rfl <;> simp
    have hP3 : .clique c2 ∈ (playFirefighter G 1 .root σ 3).prot :=
      mem_scheduleFF_prot (t := 2) rfl
        (fun h ↦ by rcases hB2 h with h | h | h | h | h | h <;> simp at h)
    have hB3 : (playFirefighter G 1 .root σ 3).burned ⊆
        {.root, .top 1, .top 2, .top 3, .mid 2, .mid 3, .clique c3} := by
      intro x hx
      rw [playFirefighter_succ, stepFirefighter_burned] at hx
      rcases hx with hx | ⟨u, hu, hadj, hxP'⟩
      · rcases hB2 hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · rcases hB2 hu with rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨i, rfl⟩ := spiderCliqueGraph_adj_root_iff.mp hadj
          fin_cases i
          · exact False.elim (hxP' (Or.inl (playFirefighter_prot_mono G 1 .root σ (by omega) hP1)))
          · simp
          · simp
          · simp
        · rcases spiderCliqueGraph_adj_top_iff.mp hadj with rfl | rfl
          · simp
          · exact False.elim (hxP' (Or.inl hP2))
        · rcases spiderCliqueGraph_adj_top_iff.mp hadj with rfl | rfl <;> simp
        · rcases spiderCliqueGraph_adj_top_iff.mp hadj with rfl | rfl <;> simp
        · rcases (spiderCliqueGraph_adj_mid_iff hm).mp hadj with rfl | rfl
          · simp
          · rw [playFirefighter_succ, stepFirefighter_prot] at hP3; exact False.elim (hxP' hP3)
        · rcases (spiderCliqueGraph_adj_mid_iff hm).mp hadj with rfl | rfl <;> simp [c3]
    have hP4 : .clique c0 ∈ (playFirefighter G 1 .root σ 4).prot :=
      mem_scheduleFF_prot (t := 3) rfl (fun h ↦ by
        rcases hB3 h with h | h | h | h | h | h | h <;> simp [c0, c3, Fin.ext_iff] at h)
    have hdisj : ∀ t : ℕ, Disjoint (playFirefighter G 1 .root σ t).burned Safe := by
      intro t
      induction t with
      | zero =>
        rw [Set.disjoint_left]; intro x hx hS
        have : x = .root := by simpa using hx
        subst this; rcases hS with h | h | h | h | h <;> simp at h
      | succ t ih =>
        rw [Set.disjoint_left]; intro x hx hS
        by_cases ht : t < 3
        · have hB3' := playFirefighter_burned_mono G 1 .root σ (show t + 1 ≤ 3 by omega) hx
          rcases hB3 hB3' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (rcases hS with h | h | h | h | h <;> simp [c0, c2, c3, Fin.ext_iff] at h)
        · have hdisjP := Set.disjoint_left.mp (playFirefighter_disjoint G 1 .root σ (t + 1)) hx
          rcases hS with rfl | rfl | rfl | rfl | rfl
          · exact hdisjP (playFirefighter_prot_mono G 1 .root σ (show 1 ≤ t + 1 by omega) hP1)
          · rw [playFirefighter_succ, stepFirefighter_burned] at hx
            rcases hx with hx | ⟨u, hu, hadj, _⟩
            · exact Set.disjoint_left.mp ih hx (Or.inr (Or.inl rfl))
            · rcases (spiderCliqueGraph_adj_mid_iff hm).mp hadj.symm with rfl | rfl
              · exact Set.disjoint_left.mp ih hu (Or.inl rfl)
              · exact Set.disjoint_left.mp ih hu (Or.inr (Or.inr (Or.inl rfl)))
          · exact hdisjP (playFirefighter_prot_mono G 1 .root σ (show 4 ≤ t + 1 by omega) hP4)
          · exact hdisjP (playFirefighter_prot_mono G 1 .root σ (show 2 ≤ t + 1 by omega) hP2)
          · exact hdisjP (playFirefighter_prot_mono G 1 .root σ (show 3 ≤ t + 1 by omega) hP3)
    have hSafe_sub : Safe ⊆ firefighterSavedVertices G 1 .root σ := fun x hx ↦
      mem_firefighterSavedVertices_iff.mpr fun t hxt ↦ Set.disjoint_left.mp (hdisj t) hxt hx
    have hSafe_card : Safe.ncard = 5 := by
      have hfin : Safe = (({.top 0, .mid 0, .clique c0, .mid 1, .clique c2} :
          Finset (SpiderCliqueVert m)) : Set (SpiderCliqueVert m)) := by ext x; simp [Safe]
      rw [hfin, Set.ncard_coe_finset]; simp [c0, c2, Fin.ext_iff]
    exact hSafe_card ▸ Set.ncard_le_ncard hSafe_sub (Set.toFinite _)

private noncomputable def spiderPyroTarget (m : ℕ) (hm : 4 ≤ m)
    (s : PyroState (SpiderCliqueVert m)) : Option (SpiderCliqueVert m) :=
  let c2 : Fin m := ⟨2, by omega⟩
  let c3 : Fin m := ⟨3, by omega⟩
  have : Decidable (.mid 2 ∈ s.burned) := Classical.propDecidable _
  have : Decidable (.clique c2 ∈ s.prot) := Classical.propDecidable _
  match s.step with
  | 0 => some (.top 0)
  | 1 => some (.mid 1)
  | 2 => if .mid 2 ∈ s.burned then some (.clique c2) else some (.clique c3)
  | 3 => if .clique c2 ∉ s.prot then some (.clique c2) else some (.clique c3)
  | _ => none

private noncomputable def spiderPyroFF (m : ℕ) (hm : 4 ≤ m) :
    PyroFFStrategy (spiderCliqueGraph m) 1 where
  protect s := optProt s.burned (spiderPyroTarget m hm s)
  card_le s := optProt_card_le s.burned (spiderPyroTarget m hm s)
  unburned _ _ hv := optProt_unburned hv

private lemma spiderPyroFF_protect (m : ℕ) (hm : 4 ≤ m) (s : PyroState (SpiderCliqueVert m)) :
    (spiderPyroFF m hm).protect s = optProt s.burned (spiderPyroTarget m hm s) := rfl

/-- In the 1-Pyro game on `spiderCliqueGraph m` (`4 ≤ m`) starting from `root`, the maximum
number of saved vertices is exactly `m + 3`. -/
theorem msvPyro_spiderCliqueGraph {m : ℕ} (hm : 4 ≤ m) :
    msvPyro (spiderCliqueGraph m) .root = m + 3 := by
  classical
  set G := spiderCliqueGraph m
  apply le_antisymm
  · apply msvPyro_le_of_forall_exists; intro σ
    let good (s : PyroState (SpiderCliqueVert m)) (P' : Set (SpiderCliqueVert m)) (i : Fin 4) :
        Prop :=
      .top i ∈ s.burned ∧ .mid i ∉ s.burned ∧ .mid i ∉ P' ∧ .clique ⟨i.val, by omega⟩ ∉ P'
    let τ : PyroAdvStrategy G :=
      { igniteFrom := fun s P' h ↦
          if hg : ∃ i : Fin 4, good s P' i then .top (Classical.choose hg)
          else Classical.choose (canSpread_iff.mp h)
        mem_burned := fun s P' h ↦ by
          split_ifs with hg
          · exact (Classical.choose_spec hg).1
          · exact (Classical.choose_spec (canSpread_iff.mp h)).1
        has_unprotected_nbr := fun s P' h ↦ by
          split_ifs with hg
          · exact ⟨.mid (Classical.choose hg), spiderCliqueGraph_adj_top_iff.mpr (Or.inr rfl),
              (Classical.choose_spec hg).2.1, (Classical.choose_spec hg).2.2.1⟩
          · exact (Classical.choose_spec (canSpread_iff.mp h)).2 }
    refine ⟨τ, ?_⟩
    set s₀ := playPyro G 1 .root σ τ 0
    set s₁ := playPyro G 1 .root σ τ 1
    set s₂ := playPyro G 1 .root σ τ 2
    set s₃ := playPyro G 1 .root σ τ 3
    set P₁ := s₁.prot
    set P₂ := s₂.prot
    have hP1_eq : P₁ = ((σ.protect s₀ : Finset (SpiderCliqueVert m)) :
        Set (SpiderCliqueVert m)) := by simp [P₁, s₁, s₀]
    have hP1_card : P₁.ncard ≤ 1 := by
      have h := (playPyro_prot_finite_and_ncard_le G 1 .root σ τ 1).2; omega
    have hP2_card : P₂.ncard ≤ 2 := by
      have h := (playPyro_prot_finite_and_ncard_le G 1 .root σ τ 2).2; omega
    have hcs0 : CanSpread G s₀.burned (s₀.prot ∪ (σ.protect s₀ : Set (SpiderCliqueVert m))) := by
      have hne01 : (SpiderCliqueVert.top 0 : SpiderCliqueVert m) ≠ .top 1 := by simp
      rcases not_mem_of_card_le_one (σ.card_le s₀) hne01 with h0 | h1
      · exact canSpread_iff.mpr ⟨.root, by simp [s₀], .top 0,
          spiderCliqueGraph_adj_root_iff.mpr ⟨0, rfl⟩, by simp [s₀],
          fun h ↦ h.elim (by simp [s₀]) h0⟩
      · exact canSpread_iff.mpr ⟨.root, by simp [s₀], .top 1,
          spiderCliqueGraph_adj_root_iff.mpr ⟨1, rfl⟩, by simp [s₀],
          fun h ↦ h.elim (by simp [s₀]) h1⟩
    have hign0 : τ.igniteFrom s₀ _ hcs0 = .root := by
      simpa [s₀] using τ.mem_burned s₀ _ hcs0
    have hB1_eq : s₁.burned = {.root} ∪ {v | ∃ i : Fin 4, v = .top i ∧ .top i ∉ P₁} := by
      change (playPyro G 1 .root σ τ 1).burned = _
      rw [playPyro_succ, stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs0, hign0]
      ext v
      simp only [s₀, playPyro_zero, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        hP1_eq, Set.empty_union, Finset.mem_coe]
      constructor
      · rintro (rfl | ⟨hadj, hv⟩)
        · exact Or.inl rfl
        · obtain ⟨i, rfl⟩ := spiderCliqueGraph_adj_root_iff.mp hadj
          exact Or.inr ⟨i, rfl, hv⟩
      · rintro (rfl | ⟨i, rfl, hv⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨spiderCliqueGraph_adj_root_iff.mpr ⟨i, rfl⟩, hv⟩
    have h6 : 6 ≤ s₃.burned.ncard := by
      by_cases htop : ∃ i₀ : Fin 4, .top i₀ ∈ P₁
      · obtain ⟨i₀, hi₀⟩ := htop
        have hP1_sing : P₁ = {.top i₀} :=
          (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hi₀)
            (by rw [Set.ncard_singleton]; exact hP1_card) (Set.toFinite _)).symm
        have hB1_card : s₁.burned.ncard = 4 := by
          have hfin : s₁.burned = (({.root} ∪ (Finset.univ.erase i₀).image SpiderCliqueVert.top :
              Finset (SpiderCliqueVert m)) : Set (SpiderCliqueVert m)) := by
            rw [hB1_eq, hP1_sing]; ext v
            simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.coe_union,
              Finset.coe_singleton, Finset.coe_image, Set.mem_image, Finset.mem_coe,
              Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro (rfl | ⟨i, rfl, hne⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨i, fun h ↦ hne (congrArg SpiderCliqueVert.top h), rfl⟩
            · rintro (rfl | ⟨i, hne, rfl⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨i, rfl, fun h ↦ hne (SpiderCliqueVert.top.inj h)⟩
          rw [hfin, Set.ncard_coe_finset, Finset.card_union_of_disjoint
            (Finset.disjoint_singleton_left.mpr (by simp)), Finset.card_singleton,
            Finset.card_image_of_injective _ (fun _ _ h ↦ SpiderCliqueVert.top.inj h),
            Finset.card_erase_of_mem (Finset.mem_univ i₀)]
          simp
        let bad (i : Fin 4) : Prop := .mid i ∈ P₂ ∨ .clique ⟨i.val, by omega⟩ ∈ P₂
        have hbad_sub : (Finset.univ.filter bad).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          rw [Finset.mem_filter] at ha hb
          by_contra hne
          have hP2_eq : P₂ = P₁ ∪ ((σ.protect s₁ : Finset (SpiderCliqueVert m)) :
              Set (SpiderCliqueVert m)) := by simp [P₂, P₁, s₂, s₁]
          have hmemF : ∀ i : Fin 4, bad i → ∃ v ∈ σ.protect s₁,
              v = .mid i ∨ v = .clique ⟨i.val, by omega⟩ := by
            intro i hbi
            rcases hbi with h | h <;> rw [hP2_eq, hP1_sing] at h <;>
              rcases h with h | h
            · simp at h
            · exact ⟨.mid i, h, Or.inl rfl⟩
            · simp at h
            · exact ⟨.clique ⟨i.val, by omega⟩, h, Or.inr rfl⟩
          obtain ⟨va, hvaF, hva⟩ := hmemF a ha.2
          obtain ⟨vb, hvbF, hvb⟩ := hmemF b hb.2
          have hvne : va ≠ vb := by
            rcases hva with rfl | rfl <;> rcases hvb with rfl | rfl
            · exact fun h ↦ hne (SpiderCliqueVert.mid.inj h)
            · simp
            · simp
            · intro h
              injection h with h'
              have hv : a.val = b.val := congrArg (Fin.val : Fin m → ℕ) h'
              exact hne (Fin.ext hv)
          rcases not_mem_of_card_le_one (σ.card_le s₁) hvne with h | h
          · exact h hvaF
          · exact h hvbF
        let goodSet := Finset.univ.filter (fun i : Fin 4 ↦ i ≠ i₀ ∧ ¬ bad i)
        have hgood_card : 2 ≤ goodSet.card := by
          have hsub : (Finset.univ : Finset (Fin 4)) ⊆
              ({i₀} ∪ Finset.univ.filter bad) ∪ goodSet := fun i _ ↦ by
            by_cases h1 : i = i₀
            · simp [h1]
            · by_cases h2 : bad i <;> simp [goodSet, h1, h2]
          have hle := Finset.card_le_card hsub
          have hu1 := Finset.card_union_le ({i₀} ∪ Finset.univ.filter bad) goodSet
          have hu2 := Finset.card_union_le {i₀} (Finset.univ.filter bad)
          simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hle hu2
          omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < goodSet.card)
        rw [Finset.mem_filter] at hj₁ hj₂
        have hg_ex : ∃ i : Fin 4,
            good s₁ (s₁.prot ∪ (σ.protect s₁ : Set (SpiderCliqueVert m))) i := by
          refine ⟨j₁, ?_, ?_, ?_, ?_⟩
          · rw [hB1_eq, hP1_sing]
            exact Or.inr ⟨j₁, rfl, fun h ↦ hj₁.2.1 (SpiderCliqueVert.top.inj h)⟩
          · rw [hB1_eq]; rintro (h | ⟨_, h, _⟩) <;> simp at h
          · exact fun h ↦ hj₁.2.2 (Or.inl (by simpa [P₂, s₂, s₁] using h))
          · exact fun h ↦ hj₁.2.2 (Or.inr (by simpa [P₂, s₂, s₁] using h))
        set k := Classical.choose hg_ex
        have hk : good s₁ (s₁.prot ∪ (σ.protect s₁ : Set (SpiderCliqueVert m))) k :=
          Classical.choose_spec hg_ex
        have hcs1 : CanSpread G s₁.burned (s₁.prot ∪ (σ.protect s₁ : Set (SpiderCliqueVert m))) :=
          canSpread_iff.mpr ⟨.top k, hk.1, .mid k, spiderCliqueGraph_adj_top_iff.mpr (Or.inr rfl),
            hk.2.1, hk.2.2.1⟩
        have hign1 : τ.igniteFrom s₁ _ hcs1 = .top k := by simp [τ, hg_ex, k]
        have hB2_eq : s₂.burned = s₁.burned ∪ {.mid k} := by
          change (playPyro G 1 .root σ τ 2).burned = _
          rw [playPyro_succ, stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs1, hign1]
          ext v
          simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro (hv | ⟨hadj, _⟩)
            · exact Or.inl hv
            · rcases spiderCliqueGraph_adj_top_iff.mp hadj with rfl | rfl
              · exact Or.inl (mem_playPyro_burned_self G 1 .root σ τ 1)
              · exact Or.inr rfl
          · rintro (hv | rfl)
            · exact Or.inl hv
            · exact Or.inr ⟨spiderCliqueGraph_adj_top_iff.mpr (Or.inr rfl), hk.2.2.1⟩
        have hB2_card : s₂.burned.ncard = 5 := by
          rw [hB2_eq, Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hk.2.1)
            (Set.toFinite _) (Set.toFinite _), hB1_card, Set.ncard_singleton]
        have hj_ex : ∃ j : Fin 4, j ≠ i₀ ∧ j ≠ k ∧ ¬ bad j :=
          if h1 : j₁ = k then ⟨j₂, hj₂.2.1, fun h ↦ hj12 (h1.trans h.symm), hj₂.2.2⟩
          else ⟨j₁, hj₁.2.1, h1, hj₁.2.2⟩
        obtain ⟨j, hji0, hjk, hjbad⟩ := hj_ex
        have hcs2 : CanSpread G s₂.burned
            (s₂.prot ∪ (σ.protect s₂ : Set (SpiderCliqueVert m))) := by
          have hne_cm : (SpiderCliqueVert.clique ⟨k.val, by omega⟩ : SpiderCliqueVert m) ≠
              .mid j := by simp
          rcases not_mem_of_card_le_one (σ.card_le s₂) hne_cm with hcl | hmj
          · refine canSpread_iff.mpr ⟨.mid k, by rw [hB2_eq]; exact Or.inr rfl,
              .clique ⟨k.val, by omega⟩,
              (spiderCliqueGraph_adj_mid_iff hm).mpr (Or.inr rfl), ?_, ?_⟩
            · rw [hB2_eq, hB1_eq]; rintro ((h | ⟨_, h, _⟩) | h) <;> simp at h
            · rintro (h | h)
              · have hs2 : s₂ = stepPyro G 1 σ τ s₁ := playPyro_succ G 1 .root σ τ 1
                rw [hs2, stepPyro_prot] at h
                exact hk.2.2.2 h
              · exact hcl h
          · refine canSpread_iff.mpr ⟨.top j, ?_, .mid j,
              spiderCliqueGraph_adj_top_iff.mpr (Or.inr rfl), ?_, ?_⟩
            · rw [hB2_eq, hB1_eq, hP1_sing]
              exact Or.inl (Or.inr ⟨j, rfl, fun h ↦ hji0 (SpiderCliqueVert.top.inj h)⟩)
            · rw [hB2_eq, hB1_eq]
              rintro ((h | ⟨_, h, _⟩) | h)
              · simp at h
              · simp at h
              · exact hjk (SpiderCliqueVert.mid.inj h)
            · rintro (h | h)
              · exact hjbad (Or.inl h)
              · exact hmj h
        obtain ⟨v, hadj, hvB, hvP'⟩ := τ.has_unprotected_nbr s₂ _ hcs2
        have hv3 : v ∈ s₃.burned := by
          change v ∈ (playPyro G 1 .root σ τ 3).burned
          rw [playPyro_succ, stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs2]
          exact Or.inr ⟨hadj, hvP'⟩
        have hlt : s₂.burned.ncard < s₃.burned.ncard := Set.ncard_lt_ncard
          (Set.ssubset_iff_subset_ne.mpr
            ⟨playPyro_burned_mono G 1 .root σ τ (show 2 ≤ 3 by omega), fun heq ↦ hvB (heq ▸ hv3)⟩)
          (Set.toFinite _)
        omega
      · push Not at htop
        have hB1_card : s₁.burned.ncard = 5 := by
          have hfin : s₁.burned = (({.root} ∪ Finset.univ.image SpiderCliqueVert.top :
              Finset (SpiderCliqueVert m)) : Set (SpiderCliqueVert m)) := by
            rw [hB1_eq]; ext v
            simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.coe_union,
              Finset.coe_singleton, Finset.coe_image, Set.mem_image, Finset.mem_coe,
              Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨i, rfl, _⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨i, rfl⟩
            · rintro (rfl | ⟨i, rfl⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨i, rfl, htop i⟩
          rw [hfin, Set.ncard_coe_finset, Finset.card_union_of_disjoint
            (Finset.disjoint_singleton_left.mpr (by simp)), Finset.card_singleton,
            Finset.card_image_of_injective _ (fun _ _ h ↦ SpiderCliqueVert.top.inj h)]
          simp
        have hmid_ex : ∃ i : Fin 4, .mid i ∉ P₂ := by
          by_contra hall; push Not at hall
          have h4 : 4 ≤ P₂.ncard := by
            have hrange : (Set.range (SpiderCliqueVert.mid : Fin 4 → SpiderCliqueVert m)).ncard =
                4 := by
              rw [Set.ncard_range_of_injective (fun _ _ h ↦ SpiderCliqueVert.mid.inj h)]
              simp
            exact hrange ▸ Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hall i) (Set.toFinite _)
          omega
        obtain ⟨i, hi⟩ := hmid_ex
        have hcs1 : CanSpread G s₁.burned (s₁.prot ∪ (σ.protect s₁ : Set (SpiderCliqueVert m))) :=
          canSpread_iff.mpr ⟨.top i, by rw [hB1_eq]; exact Or.inr ⟨i, rfl, htop i⟩, .mid i,
            spiderCliqueGraph_adj_top_iff.mpr (Or.inr rfl),
            by rw [hB1_eq]; rintro (h | ⟨_, h, _⟩) <;> simp at h, by simpa [P₂, s₂, s₁] using hi⟩
        obtain ⟨v, hadj, hvB, hvP'⟩ := τ.has_unprotected_nbr s₁ _ hcs1
        have hv2 : v ∈ s₂.burned := by
          change v ∈ (playPyro G 1 .root σ τ 2).burned
          rw [playPyro_succ, stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs1]
          exact Or.inr ⟨hadj, hvP'⟩
        have hlt : s₁.burned.ncard < s₂.burned.ncard := Set.ncard_lt_ncard
          (Set.ssubset_iff_subset_ne.mpr
            ⟨playPyro_burned_mono G 1 .root σ τ (show 1 ≤ 2 by omega), fun heq ↦ hvB (heq ▸ hv2)⟩)
          (Set.toFinite _)
        have hle23 : s₂.burned.ncard ≤ s₃.burned.ncard := Set.ncard_le_ncard
          (playPyro_burned_mono G 1 .root σ τ (show 2 ≤ 3 by omega)) (Set.toFinite _)
        omega
    have hdisj : (pyroSavedVertices G 1 .root σ τ).ncard + s₃.burned.ncard ≤
        Nat.card (SpiderCliqueVert m) :=
      saved_add_burned_le_card (pyro_saved_disj G 1 .root σ τ 3)
    have hcard : Nat.card (SpiderCliqueVert m) = m + 9 := by
      rw [Nat.card_eq_fintype_card, card_spiderCliqueVert]
    omega
  · let c2 : Fin m := ⟨2, by omega⟩
    let c3 : Fin m := ⟨3, by omega⟩
    let σ := spiderPyroFF m hm
    rw [le_msvPyro_iff]
    refine ⟨σ, fun τ ↦ ?_⟩
    let Bad : Set (SpiderCliqueVert m) := {.root, .top 1, .top 2, .top 3, .mid 2, .mid 3}
    have hBad_closed : ∀ (s : PyroState (SpiderCliqueVert m)), s.burned ⊆ Bad →
        .top 0 ∈ s.prot ∪ (σ.protect s : Set (SpiderCliqueVert m)) →
        .mid 1 ∈ s.prot ∪ (σ.protect s : Set (SpiderCliqueVert m)) →
        (.mid 2 ∈ s.burned → .clique c2 ∈ s.prot ∪ (σ.protect s : Set (SpiderCliqueVert m))) →
        (.mid 3 ∈ s.burned → .clique c3 ∈ s.prot ∪ (σ.protect s : Set (SpiderCliqueVert m))) →
        (stepPyro G 1 σ τ s).burned ⊆ Bad := by
      intro s hsB h0 h1 h2 h3
      refine pyro_step_burned_subset hsB fun u hu v hadj hvP' ↦ ?_
      rcases hsB hu with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨i, rfl⟩ := spiderCliqueGraph_adj_root_iff.mp hadj
        fin_cases i
        · exact False.elim (hvP' h0)
        · simp [Bad]
        · simp [Bad]
        · simp [Bad]
      · rcases spiderCliqueGraph_adj_top_iff.mp hadj with rfl | rfl
        · simp [Bad]
        · exact False.elim (hvP' h1)
      · rcases spiderCliqueGraph_adj_top_iff.mp hadj with rfl | rfl <;> simp [Bad]
      · rcases spiderCliqueGraph_adj_top_iff.mp hadj with rfl | rfl <;> simp [Bad]
      · rcases (spiderCliqueGraph_adj_mid_iff hm).mp hadj with rfl | rfl
        · simp [Bad]
        · exact False.elim (hvP' (h2 hu))
      · rcases (spiderCliqueGraph_adj_mid_iff hm).mp hadj with rfl | rfl
        · simp [Bad]
        · exact False.elim (hvP' (h3 hu))
    have hP0_eq : (playPyro G 1 .root σ τ 1).prot = {.top 0} := by
      rw [playPyro_succ, stepPyro_prot, spiderPyroFF_protect]
      have hnb : (.top 0 : SpiderCliqueVert m) ∉ (playPyro G 1 .root σ τ 0).burned := by simp
      have htgt : spiderPyroTarget m hm (playPyro G 1 .root σ τ 0) = some (.top 0) := by
        simp [spiderPyroTarget]
      rw [htgt, optProt_some_of_not_mem hnb]
      simp
    have hP1 : .top 0 ∈ (playPyro G 1 .root σ τ 1).prot := by rw [hP0_eq]; exact rfl
    have hB1 : (playPyro G 1 .root σ τ 1).burned ⊆ {.root, .top 1, .top 2, .top 3} := by
      rw [playPyro_succ]
      refine pyro_step_burned_subset (by simp) fun u hu v hadj hvP' ↦ ?_
      have hur : u = .root := by simpa using hu
      subst hur
      obtain ⟨i, rfl⟩ := spiderCliqueGraph_adj_root_iff.mp hadj
      fin_cases i
      · rw [playPyro_succ, stepPyro_prot] at hP1; exact False.elim (hvP' hP1)
      · simp
      · simp
      · simp
    have hP2_eq : (playPyro G 1 .root σ τ 2).prot = {.top 0, .mid 1} := by
      rw [playPyro_succ, stepPyro_prot, spiderPyroFF_protect]
      have hnb : (.mid 1 : SpiderCliqueVert m) ∉ (playPyro G 1 .root σ τ 1).burned := fun h ↦ by
        rcases hB1 h with h | h | h | h <;> simp at h
      have htgt : spiderPyroTarget m hm (playPyro G 1 .root σ τ 1) = some (.mid 1) := by
        simp [spiderPyroTarget]
      rw [htgt, optProt_some_of_not_mem hnb, hP0_eq]
      ext x; simp [or_comm]
    have hP2 : .mid 1 ∈ (playPyro G 1 .root σ τ 2).prot := by rw [hP2_eq]; simp
    have hB2_sub : (playPyro G 1 .root σ τ 2).burned ⊆ Bad := by
      rw [playPyro_succ]
      refine hBad_closed _ (fun x hx ↦ by rcases hB1 hx with rfl | rfl | rfl | rfl <;> simp [Bad])
        (by rw [← stepPyro_prot, ← playPyro_succ, hP2_eq]; simp)
        (by rw [← stepPyro_prot, ← playPyro_succ, hP2_eq]; simp)
        (fun h ↦ by rcases hB1 h with h | h | h | h <;> simp at h)
        (fun h ↦ by rcases hB1 h with h | h | h | h <;> simp at h)
    have hB2_notboth : .mid 2 ∉ (playPyro G 1 .root σ τ 2).burned ∨
        .mid 3 ∉ (playPyro G 1 .root σ τ 2).burned := by
      by_cases hcs : CanSpread G (playPyro G 1 .root σ τ 1).burned
          ((playPyro G 1 .root σ τ 1).prot ∪
            ((σ.protect (playPyro G 1 .root σ τ 1) : Finset (SpiderCliqueVert m)) :
              Set (SpiderCliqueVert m)))
      · have hburn := stepPyro_burned_eq_of_canSpread G 1 σ τ (playPyro G 1 .root σ τ 1) hcs
        have hu := hB1 (τ.mem_burned _ _ hcs)
        rcases hu with hu | hu | hu | hu
        · left; rw [playPyro_succ, hburn]; rintro (h | ⟨hadj, _⟩)
          · rcases hB1 h with h | h | h | h <;> simp at h
          · rw [hu] at hadj; exact absurd (spiderCliqueGraph_adj_root_iff.mp hadj) (by simp)
        · left; rw [playPyro_succ, hburn]; rintro (h | ⟨hadj, _⟩)
          · rcases hB1 h with h | h | h | h <;> simp at h
          · rw [hu] at hadj; rcases spiderCliqueGraph_adj_top_iff.mp hadj with h | h <;> simp at h
        · right; rw [playPyro_succ, hburn]; rintro (h | ⟨hadj, _⟩)
          · rcases hB1 h with h | h | h | h <;> simp at h
          · rw [hu] at hadj; rcases spiderCliqueGraph_adj_top_iff.mp hadj with h | h <;> simp at h
        · left; rw [playPyro_succ, hburn]; rintro (h | ⟨hadj, _⟩)
          · rcases hB1 h with h | h | h | h <;> simp at h
          · rw [hu] at hadj; rcases spiderCliqueGraph_adj_top_iff.mp hadj with h | h <;> simp at h
      · left; rw [playPyro_succ, stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ hcs]
        intro h; rcases hB1 h with h | h | h | h <;> simp at h
    have hBad_no_cl : ∀ c : Fin m, .clique c ∉ (playPyro G 1 .root σ τ 2).burned := fun c hc ↦ by
      rcases hB2_sub hc with h | h | h | h | h | h <;> simp at h
    have hstep34 : (playPyro G 1 .root σ τ 3).burned ⊆ Bad ∧
        .clique c2 ∈ (playPyro G 1 .root σ τ 4).prot ∧
        .clique c3 ∈ (playPyro G 1 .root σ τ 4).prot := by
      by_cases hm2 : .mid 2 ∈ (playPyro G 1 .root σ τ 2).burned
      · have hm3 : .mid 3 ∉ (playPyro G 1 .root σ τ 2).burned :=
          hB2_notboth.resolve_left (not_not.mpr hm2)
        have hP3c2 : .clique c2 ∈ (playPyro G 1 .root σ τ 3).prot := by
          rw [playPyro_succ, stepPyro_prot, spiderPyroFF_protect]
          refine Or.inr ?_
          have htgt : spiderPyroTarget m hm (playPyro G 1 .root σ τ 2) = some (.clique c2) := by
            rw [spiderPyroTarget]; simp only [playPyro_step_eq, hm2, ↓reduceIte]; rfl
          rw [htgt, optProt_some_of_not_mem (hBad_no_cl c2)]
          simp
        have hB3 : (playPyro G 1 .root σ τ 3).burned ⊆ Bad := by
          rw [playPyro_succ]
          refine hBad_closed _ hB2_sub
            (Or.inl (playPyro_prot_mono G 1 .root σ τ (show 1 ≤ 2 by omega) hP1)) (Or.inl hP2)
            (fun _ ↦ by rw [← stepPyro_prot, ← playPyro_succ]; exact hP3c2)
            (fun h ↦ False.elim (hm3 h))
        have hP4c3 : .clique c3 ∈ (playPyro G 1 .root σ τ 4).prot := by
          rw [playPyro_succ, stepPyro_prot, spiderPyroFF_protect]
          refine Or.inr ?_
          have hnb : .clique c3 ∉ (playPyro G 1 .root σ τ 3).burned := fun h ↦ by
            rcases hB3 h with h | h | h | h | h | h <;> simp at h
          have htgt : spiderPyroTarget m hm (playPyro G 1 .root σ τ 3) = some (.clique c3) := by
            rw [spiderPyroTarget]
            simp only [playPyro_step_eq, show (⟨2, by omega⟩ : Fin m) = c2 from rfl, hP3c2,
              not_true_eq_false, ↓reduceIte]
            rfl
          rw [htgt, optProt_some_of_not_mem hnb]
          simp
        exact ⟨hB3, playPyro_prot_mono G 1 .root σ τ (show 3 ≤ 4 by omega) hP3c2, hP4c3⟩
      · have hP3_eq : (playPyro G 1 .root σ τ 3).prot = {.top 0, .mid 1, .clique c3} := by
          rw [playPyro_succ, stepPyro_prot, spiderPyroFF_protect]
          have htgt : spiderPyroTarget m hm (playPyro G 1 .root σ τ 2) = some (.clique c3) := by
            rw [spiderPyroTarget]; simp only [playPyro_step_eq, hm2, ↓reduceIte]; rfl
          rw [htgt, optProt_some_of_not_mem (hBad_no_cl c3), hP2_eq]
          ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Finset.coe_singleton]; tauto
        have hP3c3 : .clique c3 ∈ (playPyro G 1 .root σ τ 3).prot := by rw [hP3_eq]; simp
        have hB3 : (playPyro G 1 .root σ τ 3).burned ⊆ Bad := by
          rw [playPyro_succ]
          refine hBad_closed _ hB2_sub
            (Or.inl (playPyro_prot_mono G 1 .root σ τ (show 1 ≤ 2 by omega) hP1)) (Or.inl hP2)
            (fun h ↦ False.elim (hm2 h))
            (fun _ ↦ by rw [← stepPyro_prot, ← playPyro_succ]; exact hP3c3)
        have hP4c2 : .clique c2 ∈ (playPyro G 1 .root σ τ 4).prot := by
          rw [playPyro_succ, stepPyro_prot, spiderPyroFF_protect]
          refine Or.inr ?_
          have hnb : .clique c2 ∉ (playPyro G 1 .root σ τ 3).burned := fun h ↦ by
            rcases hB3 h with h | h | h | h | h | h <;> simp at h
          have hnp : .clique c2 ∉ (playPyro G 1 .root σ τ 3).prot := by
            rw [hP3_eq]; simp [c2, c3, Fin.ext_iff]
          have htgt : spiderPyroTarget m hm (playPyro G 1 .root σ τ 3) = some (.clique c2) := by
            rw [spiderPyroTarget]
            simp only [playPyro_step_eq, show (⟨2, by omega⟩ : Fin m) = c2 from rfl, hnp,
              not_false_eq_true, ↓reduceIte]
          rw [htgt, optProt_some_of_not_mem hnb]
          simp
        exact ⟨hB3, hP4c2, playPyro_prot_mono G 1 .root σ τ (show 3 ≤ 4 by omega) hP3c3⟩
    obtain ⟨hB3, hP4c2, hP4c3⟩ := hstep34
    have hBad_all : ∀ t : ℕ, (playPyro G 1 .root σ τ t).burned ⊆ Bad := by
      intro t
      induction t with
      | zero => intro x hx; exact Or.inl (by simpa using hx)
      | succ t ih =>
        by_cases ht : t < 3
        · exact (playPyro_burned_mono G 1 .root σ τ (show t + 1 ≤ 3 by omega)).trans hB3
        · rw [playPyro_succ]
          have hP4_sub : (playPyro G 1 .root σ τ 4).prot ⊆
              (playPyro G 1 .root σ τ t).prot ∪
                ((σ.protect (playPyro G 1 .root σ τ t) : Finset (SpiderCliqueVert m)) :
                  Set (SpiderCliqueVert m)) := by
            simpa [playPyro_succ, stepPyro_prot] using
              playPyro_prot_mono G 1 .root σ τ (show 4 ≤ t + 1 by omega)
          exact hBad_closed _ ih
            (hP4_sub (playPyro_prot_mono G 1 .root σ τ (show 1 ≤ 4 by omega) hP1))
            (hP4_sub (playPyro_prot_mono G 1 .root σ τ (show 2 ≤ 4 by omega) hP2))
            (fun _ ↦ hP4_sub hP4c2) (fun _ ↦ hP4_sub hP4c3)
    have hsub : Badᶜ ⊆ pyroSavedVertices G 1 .root σ τ := fun x hx ↦
      mem_pyroSavedVertices_iff.mpr fun t hxt ↦ hx (hBad_all t hxt)
    have hBad_card : Bad.ncard = 6 := by
      have hfin : Bad = (({.root, .top 1, .top 2, .top 3, .mid 2, .mid 3} :
          Finset (SpiderCliqueVert m)) : Set (SpiderCliqueVert m)) := by ext x; simp [Bad]
      rw [hfin, Set.ncard_coe_finset]; simp
    have hle := card_sub_le_saved hsub
    have hcard : Nat.card (SpiderCliqueVert m) = m + 9 := by
      rw [Nat.card_eq_fintype_card, card_spiderCliqueVert]
    omega

end SpiderCliqueExample

end Papers.arxiv_2108_00101
