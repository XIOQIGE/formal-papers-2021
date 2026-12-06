module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhananjay Raju, Rüdiger Ehlers, Ufuk Topcu,
   "Adapting to the Behavior of Environments with Bounded Memory", arXiv:2109.08316,
   https://arxiv.org/abs/2109.08316, DOI: https://doi.org/10.4204/EPTCS.346.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Data.Fintype.Card
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# Parity, Büchi, and Reachability Games with Bounded-Memory Environments

This module formalizes Section 2 (`sec:prelims`, Definitions 1–4 and Problem Statement 1) and
Definition 5 (`def:klive`) of Dhananjay Raju, Rüdiger Ehlers, and Ufuk Topcu,
*Adapting to the Behavior of Environments with Bounded Memory* (`arXiv:2109.08316`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2109_08316.ParityGame`: alternating two-player parity games with total
  transition functions (`def:bgame`), together with plays and parity, Büchi, and reachability
  winning conditions.
* `Papers.arxiv_2109_08316.P1Strategy`, `Papers.arxiv_2109_08316.P2Strategy`,
  `Papers.arxiv_2109_08316.outcome`: action-history strategies and their unique generated play.
* `Papers.arxiv_2109_08316.FiniteTransducer`, `Papers.arxiv_2109_08316.KTransducer`:
  Moore-type transducers extending `Cslib.Automata.DA` (`def:trans`), their extended labeling
  function, and agreement predicates (`def:agree`).
* `Papers.arxiv_2109_08316.ParityGame.kTransducerLangParity`: the `k`-transducer language
  `ℒ_k(G)` (`def:klang`).
* `Papers.arxiv_2109_08316.ParityGame.P2WinsAgainstKParity`: bounded-environment reactive
  synthesis (`Problem Statement 1`).
* `Papers.arxiv_2109_08316.ParityGame.IsKTransducerLiveParity`: `k`-transducer liveness
  (`def:klive`), together with Büchi and reachability variants.

## Main results

* Prefix-independence of parity and Büchi winning, equivalence of parity/Büchi/reachability
  conditions on Büchi games with absorbing target states, and step-color characterization of
  parity winning.
* Equivalence of `KTransducer Act₁ Act₂ k` (`Fin k`-indexed) with arbitrary finite state spaces of
  cardinality `≤ k` (for `k ≥ 1`).
* Absolute liveness plus `k`-transducer winning implies `k`-transducer liveness (Introduction).
-/

public section

namespace Papers.arxiv_2109_08316

open Filter Cslib Cslib.ωSequence

/-- Membership in `ωSequence.infOcc` as frequent occurrence at top. -/
theorem mem_infOcc_iff {α : Type*} (s : ωSequence α) (x : α) :
    x ∈ s.infOcc ↔ ∃ᶠ n in Filter.atTop, s n = x :=
  Iff.rfl

/-! ### Definition 1: Parity, Büchi, and Reachability Games -/

/-- An alternating two-player parity game `G = ⟨V₁ ⊎ V₂, Act₁, Act₂, E, ι, F⟩` (`def:bgame`,
`main.tex:209-230`) with total transition functions `e₁ : V₁ → Act₁ → V₂` and
`e₂ : V₂ → Act₂ → V₁`, initial `P₁`-vertex `init : V₁`, and vertex coloring `color₁`, `color₂`. -/
@[ext]
structure ParityGame (V₁ V₂ Act₁ Act₂ : Type*) where
  /-- Transition function from `P₁` vertices on `P₁` actions. -/
  e₁ : V₁ → Act₁ → V₂
  /-- Transition function from `P₂` vertices on `P₂` actions. -/
  e₂ : V₂ → Act₂ → V₁
  /-- Initial `P₁` vertex `ι ∈ V₁`. -/
  init : V₁
  /-- Coloring function on `P₁` vertices. -/
  color₁ : V₁ → ℕ
  /-- Coloring function on `P₂` vertices. -/
  color₂ : V₂ → ℕ

namespace ParityGame

variable {V₁ V₂ Act₁ Act₂ : Type*}

/-- The combined vertex coloring `F : V₁ ⊕ V₂ → ℕ`. -/
@[expose]
def color (G : ParityGame V₁ V₂ Act₁ Act₂) : V₁ ⊕ V₂ → ℕ :=
  Sum.elim G.color₁ G.color₂

@[simp]
theorem color_inl (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) : G.color (.inl u) = G.color₁ u := rfl

@[simp]
theorem color_inr (G : ParityGame V₁ V₂ Act₁ Act₂) (v : V₂) : G.color (.inr v) = G.color₂ v := rfl

/-- A parity game is a Büchi game if every vertex has color `1` or `2` (`main.tex:232`). -/
def IsBuchiGame (G : ParityGame V₁ V₂ Act₁ Act₂) : Prop :=
  (∀ u, G.color₁ u = 1 ∨ G.color₁ u = 2) ∧ (∀ v, G.color₂ v = 1 ∨ G.color₂ v = 2)

/-- Characterization of `IsBuchiGame`. -/
theorem isBuchiGame_iff (G : ParityGame V₁ V₂ Act₁ Act₂) :
    G.IsBuchiGame ↔
      (∀ u, G.color₁ u = 1 ∨ G.color₁ u = 2) ∧ (∀ v, G.color₂ v = 1 ∨ G.color₂ v = 2) :=
  Iff.rfl

/-- A game has absorbing color-`2` targets if every transition out of a color-`2` vertex stays in
color-`2` vertices. On Büchi games with absorbing targets, reachability, Büchi, and parity
winning coincide. -/
def IsAbsorbingTarget (G : ParityGame V₁ V₂ Act₁ Act₂) : Prop :=
  (∀ u a, G.color₁ u = 2 → G.color₂ (G.e₁ u a) = 2) ∧
  (∀ v b, G.color₂ v = 2 → G.color₁ (G.e₂ v b) = 2)

/-- Characterization of `IsAbsorbingTarget`. -/
theorem isAbsorbingTarget_iff (G : ParityGame V₁ V₂ Act₁ Act₂) :
    G.IsAbsorbingTarget ↔
      (∀ u a, G.color₁ u = 2 → G.color₂ (G.e₁ u a) = 2) ∧
      (∀ v b, G.color₂ v = 2 → G.color₁ (G.e₂ v b) = 2) :=
  Iff.rfl

/-- One full alternating round `(u, (a, b)) ↦ E₂(E₁(u, a), b)` starting at a `P₁` vertex. -/
@[expose]
def step₁ (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (ab : Act₁ × Act₂) : V₁ :=
  G.e₂ (G.e₁ u ab.1) ab.2

/-- Explicit action-pair form of `step₁`. -/
theorem step₁_eq_e₂ (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (ab : Act₁ × Act₂) :
    G.step₁ u ab = G.e₂ (G.e₁ u ab.1) ab.2 := rfl

/-- The `P₁` vertex reached from `u` after executing a finite action-pair sequence
`w ∈ (Act₁ × Act₂)*`. -/
@[expose]
def runFrom₁ (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (w : List (Act₁ × Act₂)) : V₁ :=
  w.foldl G.step₁ u

@[simp]
theorem runFrom₁_nil (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) : G.runFrom₁ u [] = u := rfl

@[simp]
theorem runFrom₁_cons (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (ab : Act₁ × Act₂)
    (w : List (Act₁ × Act₂)) :
    G.runFrom₁ u (ab :: w) = G.runFrom₁ (G.step₁ u ab) w := rfl

@[simp]
theorem runFrom₁_append (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (w₁ w₂ : List (Act₁ × Act₂)) :
    G.runFrom₁ u (w₁ ++ w₂) = G.runFrom₁ (G.runFrom₁ u w₁) w₂ :=
  List.foldl_append

/-- The maximum color seen during a single round from `u` on `P₁`-action `a`. -/
@[expose]
def stepColor (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (a : Act₁) : ℕ :=
  max (G.color₁ u) (G.color₂ (G.e₁ u a))

/-- Explicit max-color formula for `stepColor`. -/
theorem stepColor_eq_max (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (a : Act₁) :
    G.stepColor u a = max (G.color₁ u) (G.color₂ (G.e₁ u a)) := rfl

/-- The infinite alternating play `u₀ v₀ u₁ v₁ …` generated from `u` by `w ∈ (Act₁ × Act₂)^ω`. -/
def playFrom (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (w : ωSequence (Act₁ × Act₂)) :
    ωSequence (V₁ ⊕ V₂) :=
  ⟨fun n =>
    if n % 2 = 0 then
      Sum.inl (G.runFrom₁ u (w.take (n / 2)))
    else
      Sum.inr (G.e₁ (G.runFrom₁ u (w.take (n / 2))) (w (n / 2)).1)⟩

/-- The infinite play starting at the initial vertex `G.init` generated by
`w ∈ (Act₁ × Act₂)^ω`. -/
@[expose]
def play (G : ParityGame V₁ V₂ Act₁ Act₂) (w : ωSequence (Act₁ × Act₂)) : ωSequence (V₁ ⊕ V₂) :=
  G.playFrom G.init w

/-- Express `play` via `playFrom` starting at `G.init`. -/
theorem play_eq_playFrom (G : ParityGame V₁ V₂ Act₁ Act₂) (w : ωSequence (Act₁ × Act₂)) :
    G.play w = G.playFrom G.init w := rfl

@[simp]
theorem playFrom_even (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (w : ωSequence (Act₁ × Act₂))
    (n : ℕ) :
    G.playFrom u w (2 * n) = Sum.inl (G.runFrom₁ u (w.take n)) := by
  change (if (2 * n) % 2 = 0 then _ else _) = _
  simp [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

@[simp]
theorem playFrom_odd (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (w : ωSequence (Act₁ × Act₂))
    (n : ℕ) :
    G.playFrom u w (2 * n + 1) = Sum.inr (G.e₁ (G.runFrom₁ u (w.take n)) (w n).1) := by
  change (if (2 * n + 1) % 2 = 0 then _ else _) = _
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hmod, hdiv]

theorem playFrom_append_drop (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁)
    (α : List (Act₁ × Act₂)) (β : ωSequence (Act₁ × Act₂)) :
    (G.playFrom u (α ++ω β)).drop (2 * α.length) =
      G.playFrom (G.runFrom₁ u α) β := by
  ext k
  change G.playFrom u (α ++ω β) (k + 2 * α.length) = G.playFrom (G.runFrom₁ u α) β k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : m + m + 2 * α.length = 2 * (α.length + m) := by omega
    have h2 : m + m = 2 * m := by omega
    rw [h1, h2, playFrom_even, playFrom_even]
    congr 1
    rw [← ωSequence.append_take, runFrom₁_append]
  · have h1 : 2 * m + 1 + 2 * α.length = 2 * (α.length + m) + 1 := by omega
    rw [h1, playFrom_odd, playFrom_odd]
    congr 1
    rw [← ωSequence.append_take, runFrom₁_append, ωSequence.get_append_right]

/-- Parity winning condition for `P₂`: the maximum color occurring infinitely often along `ρ`
exists and is even (`main.tex:232`). -/
def ParityWins (G : ParityGame V₁ V₂ Act₁ Act₂) (ρ : ωSequence (V₁ ⊕ V₂)) : Prop :=
  ∃ c, Even c ∧ c ∈ (ρ.map G.color).infOcc ∧ ∀ c' ∈ (ρ.map G.color).infOcc, c' ≤ c

/-- Characterization of `ParityWins`. -/
theorem parityWins_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (ρ : ωSequence (V₁ ⊕ V₂)) :
    G.ParityWins ρ ↔
      ∃ c, Even c ∧ c ∈ (ρ.map G.color).infOcc ∧ ∀ c' ∈ (ρ.map G.color).infOcc, c' ≤ c :=
  Iff.rfl

/-- Büchi winning condition for `P₂`: color `2` occurs infinitely often along `ρ`
(`main.tex:238`). -/
def BuchiWins (G : ParityGame V₁ V₂ Act₁ Act₂) (ρ : ωSequence (V₁ ⊕ V₂)) : Prop :=
  2 ∈ (ρ.map G.color).infOcc

/-- Characterization of `BuchiWins`. -/
theorem buchiWins_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (ρ : ωSequence (V₁ ⊕ V₂)) :
    G.BuchiWins ρ ↔ 2 ∈ (ρ.map G.color).infOcc :=
  Iff.rfl

/-- Reachability winning condition for `P₂`: some vertex of color `2` is visited along `ρ`
(`main.tex:240`). -/
def ReachWins (G : ParityGame V₁ V₂ Act₁ Act₂) (ρ : ωSequence (V₁ ⊕ V₂)) : Prop :=
  ∃ n, G.color (ρ n) = 2

/-- Characterization of `ReachWins`. -/
theorem reachWins_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (ρ : ωSequence (V₁ ⊕ V₂)) :
    G.ReachWins ρ ↔ ∃ n, G.color (ρ n) = 2 :=
  Iff.rfl

private theorem infOcc_drop_eq {α : Type*} (s : ωSequence α) (k : ℕ) :
    (s.drop k).infOcc = s.infOcc := by
  ext x
  simp only [mem_infOcc_iff, Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨n, hn, hxn⟩ := h N
    exact ⟨n + k, by omega, hxn⟩
  · intro h N
    obtain ⟨n, hn, hxn⟩ := h (N + k)
    refine ⟨n - k, by omega, ?_⟩
    change s (n - k + k) = x
    rwa [Nat.sub_add_cancel (by omega)]

/-- Parity winning depends only on the infinite tail of a play. -/
theorem parityWins_drop_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (ρ : ωSequence (V₁ ⊕ V₂)) (k : ℕ) :
    G.ParityWins (ρ.drop k) ↔ G.ParityWins ρ := by
  have hmap : (ρ.drop k).map G.color = (ρ.map G.color).drop k := rfl
  simp only [ParityWins, hmap, infOcc_drop_eq]

/-- Büchi winning depends only on the infinite tail of a play. -/
theorem buchiWins_drop_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (ρ : ωSequence (V₁ ⊕ V₂)) (k : ℕ) :
    G.BuchiWins (ρ.drop k) ↔ G.BuchiWins ρ := by
  have hmap : (ρ.drop k).map G.color = (ρ.map G.color).drop k := rfl
  simp only [BuchiWins, hmap, infOcc_drop_eq]

/-- Prefix-independence of parity winning along `playFrom`. -/
theorem parityWins_playFrom_append_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁)
    (α : List (Act₁ × Act₂)) (β : ωSequence (Act₁ × Act₂)) :
    G.ParityWins (G.playFrom u (α ++ω β)) ↔ G.ParityWins (G.playFrom (G.runFrom₁ u α) β) := by
  rw [← playFrom_append_drop, parityWins_drop_iff]

/-- Prefix-independence of Büchi winning along `playFrom`. -/
theorem buchiWins_playFrom_append_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁)
    (α : List (Act₁ × Act₂)) (β : ωSequence (Act₁ × Act₂)) :
    G.BuchiWins (G.playFrom u (α ++ω β)) ↔ G.BuchiWins (G.playFrom (G.runFrom₁ u α) β) := by
  rw [← playFrom_append_drop, buchiWins_drop_iff]

/-- On a Büchi game (`F : V → {1, 2}`), the parity and Büchi winning conditions coincide. -/
theorem parityWins_iff_buchiWins_of_isBuchi (G : ParityGame V₁ V₂ Act₁ Act₂)
    (hB : G.IsBuchiGame) (ρ : ωSequence (V₁ ⊕ V₂)) :
    G.ParityWins ρ ↔ G.BuchiWins ρ := by
  have hcol : ∀ n, G.color (ρ n) = 1 ∨ G.color (ρ n) = 2 := fun n => by
    cases h : ρ n with
    | inl u => exact hB.1 u
    | inr v => exact hB.2 v
  constructor
  · rintro ⟨c, hcEven, hcInf, hcMax⟩
    have hc12 : c = 1 ∨ c = 2 := by
      obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hcInf 0
      change G.color (ρ n) = c at hn
      exact hn ▸ hcol n
    rcases hc12 with rfl | rfl
    · exact absurd hcEven (by decide)
    · exact hcInf
  · intro h2
    refine ⟨2, by decide, h2, fun c' hc' => ?_⟩
    obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hc' 0
    change G.color (ρ n) = c' at hn
    rcases hn ▸ hcol n with rfl | rfl <;> omega

private theorem color_eq_two_of_le_of_absorbing (G : ParityGame V₁ V₂ Act₁ Act₂)
    (hAbs : G.IsAbsorbingTarget) (u : V₁) (w : ωSequence (Act₁ × Act₂))
    {m n : ℕ} (hmn : m ≤ n) (hm : G.color (G.playFrom u w m) = 2) :
    G.color (G.playFrom u w n) = 2 := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact hm
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hm
    · have hprev := ih (by omega)
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k = 2 * k := by omega
        rw [h2k] at hprev ⊢
        rw [playFrom_even, color_inl] at hprev
        rw [playFrom_odd, color_inr]
        exact hAbs.1 _ _ hprev
      · rw [playFrom_odd, color_inr] at hprev
        have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [hsucc, playFrom_even, color_inl]
        rw [ωSequence.take_succ', runFrom₁_append, runFrom₁_cons, runFrom₁_nil]
        exact hAbs.2 _ _ hprev

/-- On a Büchi game with absorbing color-`2` targets, Büchi winning equals reachability winning. -/
theorem buchiWins_playFrom_iff_reachWins_of_absorbing (G : ParityGame V₁ V₂ Act₁ Act₂)
    (hAbs : G.IsAbsorbingTarget) (u : V₁) (w : ωSequence (Act₁ × Act₂)) :
    G.BuchiWins (G.playFrom u w) ↔ G.ReachWins (G.playFrom u w) := by
  constructor
  · intro h
    obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp h 0
    exact ⟨n, hn⟩
  · rintro ⟨m, hm⟩
    rw [BuchiWins, mem_infOcc_iff, Filter.frequently_atTop]
    intro N
    exact ⟨max m N, le_max_right _ _,
      color_eq_two_of_le_of_absorbing G hAbs u w (le_max_left _ _) hm⟩

/-- On a Büchi game with absorbing color-`2` targets, parity winning equals reachability winning. -/
theorem parityWins_playFrom_iff_reachWins_of_absorbing (G : ParityGame V₁ V₂ Act₁ Act₂)
    (hB : G.IsBuchiGame) (hAbs : G.IsAbsorbingTarget) (u : V₁) (w : ωSequence (Act₁ × Act₂)) :
    G.ParityWins (G.playFrom u w) ↔ G.ReachWins (G.playFrom u w) := by
  rw [parityWins_iff_buchiWins_of_isBuchi G hB,
    buchiWins_playFrom_iff_reachWins_of_absorbing G hAbs]

private theorem eventually_le_of_finite_range (s : ωSequence ℕ)
    (hfin : (Set.range (fun n => s n)).Finite) {B : ℕ}
    (hB : ∀ c' ∈ s.infOcc, c' ≤ B) :
    ∃ N, ∀ n ≥ N, s n ≤ B := by
  classical
  let S : Set ℕ := {c | c ∈ Set.range (fun n => s n) ∧ B < c}
  have hSfin : S.Finite := hfin.subset fun _ hc => hc.1
  have hnot : ∀ c ∈ S, ∃ N, ∀ n ≥ N, s n ≠ c := by
    intro c hc
    by_contra h
    push Not at h
    have hinf : c ∈ s.infOcc := by
      rw [mem_infOcc_iff, Filter.frequently_atTop]
      intro M
      obtain ⟨n, hn, hne⟩ := h M
      exact ⟨n, hn, hne⟩
    have hle := hB c hinf
    have hgt := hc.2
    omega
  choose f hf using hnot
  let g : ℕ → ℕ := fun c => if h : c ∈ S then f c h else 0
  refine ⟨hSfin.toFinset.sup g, fun n hn => ?_⟩
  by_contra hgt
  push Not at hgt
  have hmem : s n ∈ S := ⟨⟨n, rfl⟩, hgt⟩
  have hmemF : s n ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr hmem
  have hle : g (s n) ≤ hSfin.toFinset.sup g := Finset.le_sup (f := g) hmemF
  have hg : g (s n) = f (s n) hmem := by simp [g, hmem]
  rw [hg] at hle
  exact hf (s n) hmem n (hle.trans hn) rfl

/-- The sequence of per-round maximum colors `max (F₁(uₙ)) (F₂(vₙ))` along a play from `u`. -/
def stepColorSeq (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (w : ωSequence (Act₁ × Act₂)) :
    ωSequence ℕ :=
  ⟨fun n => G.stepColor (G.runFrom₁ u (w.take n)) (w n).1⟩

@[simp]
theorem stepColorSeq_apply (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁)
    (w : ωSequence (Act₁ × Act₂)) (n : ℕ) :
    G.stepColorSeq u w n = G.stepColor (G.runFrom₁ u (w.take n)) (w n).1 := by rfl

/-- The parity winning condition along `playFrom G u w` is equivalent to the maximum color
occurring infinitely often in the per-round sequence `stepColorSeq G u w` being even. -/
theorem parityWins_playFrom_iff_stepColor [Finite V₁] [Finite V₂]
    (G : ParityGame V₁ V₂ Act₁ Act₂) (u : V₁) (w : ωSequence (Act₁ × Act₂)) :
    G.ParityWins (G.playFrom u w) ↔
      ∃ c, Even c ∧ c ∈ (G.stepColorSeq u w).infOcc ∧
        ∀ c' ∈ (G.stepColorSeq u w).infOcc, c' ≤ c := by
  have hstep_eq : ∀ n, G.stepColorSeq u w n =
      max (G.color (G.playFrom u w (2 * n))) (G.color (G.playFrom u w (2 * n + 1))) := fun n => by
    simp [stepColorSeq, stepColor, playFrom_even, playFrom_odd]
  have hfin_col : (Set.range (fun n => ((G.playFrom u w).map G.color) n)).Finite :=
    (Set.finite_range G.color).subset fun _ ⟨n, hn⟩ => ⟨G.playFrom u w n, hn⟩
  have hfin_step : (Set.range (fun n => G.stepColorSeq u w n)).Finite := by
    have hsub : Set.range (fun n => G.stepColorSeq u w n) ⊆
        (fun p : ℕ × ℕ => max p.1 p.2) '' (Set.range G.color ×ˢ Set.range G.color) := by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hstep_eq n]
      exact ⟨(_, _), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, rfl⟩
    exact (((Set.finite_range G.color).prod (Set.finite_range G.color)).image _).subset hsub
  constructor
  · rintro ⟨c, hcEven, hcInf, hcMax⟩
    obtain ⟨N, hN⟩ := eventually_le_of_finite_range ((G.playFrom u w).map G.color) hfin_col hcMax
    refine ⟨c, hcEven, ?_, ?_⟩
    · rw [mem_infOcc_iff, Filter.frequently_atTop]
      intro M
      obtain ⟨m, hm, hmc⟩ := Filter.frequently_atTop.mp hcInf (max (2 * M) (2 * N))
      change G.color (G.playFrom u w m) = c at hmc
      refine ⟨m / 2, by omega, ?_⟩
      have h0 : G.color (G.playFrom u w (2 * (m / 2))) ≤ c := hN _ (by omega)
      have h1 : G.color (G.playFrom u w (2 * (m / 2) + 1)) ≤ c := hN _ (by omega)
      rw [hstep_eq]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : 2 * ((k + k) / 2) = k + k := by omega
        rw [heq] at h0 h1 ⊢
        omega
      · have heq : 2 * ((2 * k + 1) / 2) + 1 = 2 * k + 1 := by omega
        rw [heq] at h1 ⊢
        omega
    · intro c' hc'
      obtain ⟨m, hm, hmc'⟩ := Filter.frequently_atTop.mp hc' N
      rw [← hmc', hstep_eq]
      exact max_le (hN _ (by omega)) (hN _ (by omega))
  · rintro ⟨c, hcEven, hcInf, hcMax⟩
    obtain ⟨N, hN⟩ := eventually_le_of_finite_range (G.stepColorSeq u w) hfin_step hcMax
    refine ⟨c, hcEven, ?_, ?_⟩
    · rw [mem_infOcc_iff, Filter.frequently_atTop]
      intro M
      obtain ⟨m, hm, hmc⟩ := Filter.frequently_atTop.mp hcInf (max M N)
      have hmax : max (G.color (G.playFrom u w (2 * m)))
          (G.color (G.playFrom u w (2 * m + 1))) = c := by
        rw [← hstep_eq]; exact hmc
      rcases max_choice (G.color (G.playFrom u w (2 * m)))
          (G.color (G.playFrom u w (2 * m + 1))) with heq | heq
      · exact ⟨2 * m, by omega, heq.symm.trans hmax⟩
      · exact ⟨2 * m + 1, by omega, heq.symm.trans hmax⟩
    · intro c' hc'
      obtain ⟨m, hm, hmc'⟩ := Filter.frequently_atTop.mp hc' (2 * N)
      change G.color (G.playFrom u w m) = c' at hmc'
      have hle := hN (m / 2) (by omega)
      rw [hstep_eq] at hle
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : 2 * ((k + k) / 2) = k + k := by omega
        rw [heq, hmc'] at hle
        exact (le_max_left _ _).trans hle
      · have heq : 2 * ((2 * k + 1) / 2) + 1 = 2 * k + 1 := by omega
        rw [heq, hmc'] at hle
        exact (le_max_right _ _).trans hle

end ParityGame

/-! ### Strategies and Outcomes -/

/-- A strategy for `P₁` (environment) maps every finite round history `w ∈ (Act₁ × Act₂)*` to a
next action in `Act₁` (`main.tex:244`). -/
abbrev P1Strategy (Act₁ Act₂ : Type*) := List (Act₁ × Act₂) → Act₁

/-- A strategy for `P₂` (system) maps every finite round history `w ∈ (Act₁ × Act₂)*` and current
`P₁` action `a ∈ Act₁` to a response in `Act₂` (`main.tex:244`). -/
abbrev P2Strategy (Act₁ Act₂ : Type*) := List (Act₁ × Act₂) → Act₁ → Act₂

/-- The `n`-round finite action prefix generated when `σ₁` plays against `σ₂`. -/
def outcomePrefix {Act₁ Act₂ : Type*} (σ₁ : P1Strategy Act₁ Act₂) (σ₂ : P2Strategy Act₁ Act₂) :
    ℕ → List (Act₁ × Act₂)
  | 0 => []
  | n + 1 =>
    let p := outcomePrefix σ₁ σ₂ n
    let a := σ₁ p
    p ++ [(a, σ₂ p a)]

@[simp]
theorem outcomePrefix_zero {Act₁ Act₂ : Type*} (σ₁ : P1Strategy Act₁ Act₂)
    (σ₂ : P2Strategy Act₁ Act₂) :
    outcomePrefix σ₁ σ₂ 0 = [] := by rfl

@[simp]
theorem outcomePrefix_succ {Act₁ Act₂ : Type*} (σ₁ : P1Strategy Act₁ Act₂)
    (σ₂ : P2Strategy Act₁ Act₂) (n : ℕ) :
    outcomePrefix σ₁ σ₂ (n + 1) =
      outcomePrefix σ₁ σ₂ n ++
        [(σ₁ (outcomePrefix σ₁ σ₂ n),
          σ₂ (outcomePrefix σ₁ σ₂ n) (σ₁ (outcomePrefix σ₁ σ₂ n)))] := by rfl

@[simp]
theorem outcomePrefix_length {Act₁ Act₂ : Type*} (σ₁ : P1Strategy Act₁ Act₂)
    (σ₂ : P2Strategy Act₁ Act₂) (n : ℕ) :
    (outcomePrefix σ₁ σ₂ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [outcomePrefix, ih]

/-- The unique infinite action sequence `w ∈ (Act₁ × Act₂)^ω` generated when `σ₁` plays against
`σ₂`. -/
def outcome {Act₁ Act₂ : Type*} (σ₁ : P1Strategy Act₁ Act₂) (σ₂ : P2Strategy Act₁ Act₂) :
    ωSequence (Act₁ × Act₂) :=
  ⟨fun n =>
    let p := outcomePrefix σ₁ σ₂ n
    let a := σ₁ p
    (a, σ₂ p a)⟩

@[simp]
theorem outcome_apply {Act₁ Act₂ : Type*} (σ₁ : P1Strategy Act₁ Act₂) (σ₂ : P2Strategy Act₁ Act₂)
    (n : ℕ) :
    outcome σ₁ σ₂ n =
      (σ₁ (outcomePrefix σ₁ σ₂ n),
        σ₂ (outcomePrefix σ₁ σ₂ n) (σ₁ (outcomePrefix σ₁ σ₂ n))) := by rfl

@[simp]
theorem take_outcome {Act₁ Act₂ : Type*} (σ₁ : P1Strategy Act₁ Act₂) (σ₂ : P2Strategy Act₁ Act₂)
    (n : ℕ) :
    (outcome σ₁ σ₂).take n = outcomePrefix σ₁ σ₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ωSequence.take_succ', ih, outcome_apply, outcomePrefix_succ]

/-- An infinite action sequence `w` agrees with `P₁`-strategy `σ₁`. -/
def AgreesWithP1 {Act₁ Act₂ : Type*} (w : ωSequence (Act₁ × Act₂))
    (σ₁ : P1Strategy Act₁ Act₂) : Prop :=
  ∀ n, (w n).1 = σ₁ (w.take n)

/-- Characterization of `AgreesWithP1`. -/
theorem agreesWithP1_iff {Act₁ Act₂ : Type*} (w : ωSequence (Act₁ × Act₂))
    (σ₁ : P1Strategy Act₁ Act₂) :
    AgreesWithP1 w σ₁ ↔ ∀ n, (w n).1 = σ₁ (w.take n) :=
  Iff.rfl

/-- An infinite action sequence `w` agrees with `P₂`-strategy `σ₂`. -/
def AgreesWithP2 {Act₁ Act₂ : Type*} (w : ωSequence (Act₁ × Act₂))
    (σ₂ : P2Strategy Act₁ Act₂) : Prop :=
  ∀ n, (w n).2 = σ₂ (w.take n) (w n).1

/-- Characterization of `AgreesWithP2`. -/
theorem agreesWithP2_iff {Act₁ Act₂ : Type*} (w : ωSequence (Act₁ × Act₂))
    (σ₂ : P2Strategy Act₁ Act₂) :
    AgreesWithP2 w σ₂ ↔ ∀ n, (w n).2 = σ₂ (w.take n) (w n).1 :=
  Iff.rfl

theorem outcome_agreesWithP1 {Act₁ Act₂ : Type*} (σ₁ : P1Strategy Act₁ Act₂)
    (σ₂ : P2Strategy Act₁ Act₂) :
    AgreesWithP1 (outcome σ₁ σ₂) σ₁ := by
  intro n
  simp [outcome_apply, take_outcome]

theorem outcome_agreesWithP2 {Act₁ Act₂ : Type*} (σ₁ : P1Strategy Act₁ Act₂)
    (σ₂ : P2Strategy Act₁ Act₂) :
    AgreesWithP2 (outcome σ₁ σ₂) σ₂ := by
  intro n
  simp [outcome_apply, take_outcome]

theorem eq_outcome_of_agrees {Act₁ Act₂ : Type*} {w : ωSequence (Act₁ × Act₂)}
    {σ₁ : P1Strategy Act₁ Act₂} {σ₂ : P2Strategy Act₁ Act₂}
    (h₁ : AgreesWithP1 w σ₁) (h₂ : AgreesWithP2 w σ₂) :
    w = outcome σ₁ σ₂ := by
  have htake : ∀ n, w.take n = outcomePrefix σ₁ σ₂ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ωSequence.take_succ', ih]
      have ha : (w n).1 = σ₁ (outcomePrefix σ₁ σ₂ n) := by rw [h₁ n, ih]
      have hb : (w n).2 = σ₂ (outcomePrefix σ₁ σ₂ n) (σ₁ (outcomePrefix σ₁ σ₂ n)) := by
        rw [h₂ n, ih, ha]
      have hpair : w n = (σ₁ (outcomePrefix σ₁ σ₂ n),
          σ₂ (outcomePrefix σ₁ σ₂ n) (σ₁ (outcomePrefix σ₁ σ₂ n))) := Prod.ext ha hb
      rw [hpair, outcomePrefix_succ]
  ext n
  · rw [outcome_apply, h₁ n, htake n]
  · have ha : (w n).1 = σ₁ (outcomePrefix σ₁ σ₂ n) := by rw [h₁ n, htake n]
    rw [outcome_apply, h₂ n, htake n, ha]

/-! ### Definition 2: Finite Transducers (`def:trans`) -/

/-- A Moore-type finite transducer `T = ⟨Act₁, Act₂, M, s, L, η⟩` (`def:trans`,
`main.tex:262-274`) modeling a bounded-memory environment (`P₁`), built directly over
`Cslib.Automata.DA M Act₂` (initial state `start : M` and transition function `tr : M → Act₂ → M`)
with output labeling `label : M → Act₁`. -/
@[ext]
structure FiniteTransducer (Act₁ Act₂ M : Type*) extends Cslib.Automata.DA M Act₂ where
  /-- Output labeling function `L : M → Act₁`. -/
  label : M → Act₁

/-- A `k`-transducer on the canonical `k`-state carrier `Fin k`. -/
abbrev KTransducer (Act₁ Act₂ : Type*) (k : ℕ) := FiniteTransducer Act₁ Act₂ (Fin k)

namespace FiniteTransducer

variable {Act₁ Act₂ M : Type*}

/-- The extended labeling function `L̂ : Act₂* → Act₁`, defined as `L ∘ η*` (`main.tex:273`). -/
@[expose]
def extLabel (T : FiniteTransducer Act₁ Act₂ M) (bs : List Act₂) : Act₁ :=
  T.label (T.mtr T.start bs)

/-- Semantic evaluation of `extLabel` via `label` and `mtr`. -/
theorem extLabel_eq (T : FiniteTransducer Act₁ Act₂ M) (bs : List Act₂) :
    T.extLabel bs = T.label (T.mtr T.start bs) := rfl

@[simp]
theorem extLabel_nil (T : FiniteTransducer Act₁ Act₂ M) : T.extLabel [] = T.label T.start := rfl

theorem extLabel_append (T : FiniteTransducer Act₁ Act₂ M) (bs₁ bs₂ : List Act₂) :
    T.extLabel (bs₁ ++ bs₂) = T.label (T.mtr (T.mtr T.start bs₁) bs₂) := by
  simp [extLabel, Cslib.FLTS.mtr_append_eq]

/-- The `P₁`-strategy `f_T` induced by transducer `T` (`main.tex:276`). -/
@[expose]
def toStrategy (T : FiniteTransducer Act₁ Act₂ M) : P1Strategy Act₁ Act₂ :=
  fun w => T.extLabel (w.map Prod.snd)

/-- Semantic evaluation of `toStrategy` via `extLabel`. -/
theorem toStrategy_eq (T : FiniteTransducer Act₁ Act₂ M) (w : List (Act₁ × Act₂)) :
    T.toStrategy w = T.extLabel (w.map Prod.snd) := rfl

/-- Agreement of a finite word `w ∈ (Act₁ × Act₂)*` with transducer `T` (`def:agree`,
`main.tex:283-287`). -/
def AgreesFin (T : FiniteTransducer Act₁ Act₂ M) (w : List (Act₁ × Act₂)) : Prop :=
  ∀ i (hi : i < w.length), w[i].1 = T.extLabel ((w.take i).map Prod.snd)

/-- Characterization of `AgreesFin`. -/
theorem agreesFin_iff (T : FiniteTransducer Act₁ Act₂ M) (w : List (Act₁ × Act₂)) :
    T.AgreesFin w ↔ ∀ i (hi : i < w.length), w[i].1 = T.extLabel ((w.take i).map Prod.snd) :=
  Iff.rfl

/-- Agreement of an infinite word `w ∈ (Act₁ × Act₂)^ω` with transducer `T` (`def:agree`,
`main.tex:283-287`). -/
def AgreesInf (T : FiniteTransducer Act₁ Act₂ M) (w : ωSequence (Act₁ × Act₂)) : Prop :=
  ∀ n, (w n).1 = T.extLabel ((w.take n).map Prod.snd)

/-- Characterization of `AgreesInf`. -/
theorem agreesInf_iff (T : FiniteTransducer Act₁ Act₂ M) (w : ωSequence (Act₁ × Act₂)) :
    T.AgreesInf w ↔ ∀ n, (w n).1 = T.extLabel ((w.take n).map Prod.snd) :=
  Iff.rfl

@[simp]
theorem agreesFin_nil (T : FiniteTransducer Act₁ Act₂ M) : T.AgreesFin [] := by
  intro i hi; simp at hi

theorem agreesInf_iff_agreesWithP1 (T : FiniteTransducer Act₁ Act₂ M)
    (w : ωSequence (Act₁ × Act₂)) :
    T.AgreesInf w ↔ AgreesWithP1 w T.toStrategy := Iff.rfl

theorem agreesInf_outcome (T : FiniteTransducer Act₁ Act₂ M) (σ₂ : P2Strategy Act₁ Act₂) :
    T.AgreesInf (outcome T.toStrategy σ₂) :=
  outcome_agreesWithP1 T.toStrategy σ₂

theorem agreesFin_of_agreesInf_take (T : FiniteTransducer Act₁ Act₂ M)
    {w : ωSequence (Act₁ × Act₂)} (hw : T.AgreesInf w) (n : ℕ) : T.AgreesFin (w.take n) := by
  intro i hi
  have hi' : i < n := by simpa using hi
  have hget : (w.take n)[i] = w i := ωSequence.take_get i n w hi
  have htake : (w.take n).take i = w.take i := by
    rw [ωSequence.take_take, Nat.min_eq_right hi'.le]
  rw [hget, htake]
  exact hw i

theorem agreesFin_prefix (T : FiniteTransducer Act₁ Act₂ M) {α β : List (Act₁ × Act₂)}
    (h : T.AgreesFin (α ++ β)) : T.AgreesFin α := by
  intro i hi
  have hi' : i < (α ++ β).length := by simp; omega
  have := h i hi'
  rw [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at this
  exact this

theorem agreesFin_of_agreesInf_append (T : FiniteTransducer Act₁ Act₂ M)
    {α : List (Act₁ × Act₂)} {β : ωSequence (Act₁ × Act₂)}
    (h : T.AgreesInf (α ++ω β)) : T.AgreesFin α := by
  have ht := T.agreesFin_of_agreesInf_take h α.length
  have htake : (α ++ω β).take α.length = α := by
    simpa using (ωSequence.append_take (x := α) (a := β) (n := 0)).symm
  rwa [htake] at ht

/-- Shifting a transducer's start state to `m`. -/
@[expose]
def fromState (T : FiniteTransducer Act₁ Act₂ M) (m : M) : FiniteTransducer Act₁ Act₂ M where
  tr := T.tr
  start := m
  label := T.label

/-- Start state of `T.fromState m`. -/
theorem fromState_start (T : FiniteTransducer Act₁ Act₂ M) (m : M) :
    (T.fromState m).start = m := rfl

/-- Transition function of `T.fromState m`. -/
theorem fromState_tr (T : FiniteTransducer Act₁ Act₂ M) (m m' : M) (b : Act₂) :
    (T.fromState m).tr m' b = T.tr m' b := rfl

/-- Label function of `T.fromState m`. -/
theorem fromState_label (T : FiniteTransducer Act₁ Act₂ M) (m m' : M) :
    (T.fromState m).label m' = T.label m' := rfl

/-- Iterated transition of `T.fromState m`. -/
theorem fromState_mtr (T : FiniteTransducer Act₁ Act₂ M) (m m' : M) (bs : List Act₂) :
    (T.fromState m).mtr m' bs = T.mtr m' bs := rfl

/-- Extended labeling of `T.fromState m`. -/
theorem fromState_extLabel (T : FiniteTransducer Act₁ Act₂ M) (m : M) (bs : List Act₂) :
    (T.fromState m).extLabel bs = T.label (T.mtr m bs) := rfl

/-- Shifting the start state twice keeps only the outer start state. -/
theorem fromState_fromState (T : FiniteTransducer Act₁ Act₂ M) (m m' : M) :
    (T.fromState m).fromState m' = T.fromState m' := rfl

theorem agreesFin_append_iff (T : FiniteTransducer Act₁ Act₂ M) (α γ : List (Act₁ × Act₂)) :
    T.AgreesFin (α ++ γ) ↔
      T.AgreesFin α ∧ (T.fromState (T.mtr T.start (α.map Prod.snd))).AgreesFin γ := by
  constructor
  · intro h
    refine ⟨T.agreesFin_prefix h, fun i hi => ?_⟩
    have hidx : α.length + i < (α ++ γ).length := by simp; omega
    have hstep := h (α.length + i) hidx
    rw [List.getElem_append_right (Nat.le_add_right α.length i)] at hstep
    simp only [List.take_append, List.take_of_length_le (Nat.le_add_right α.length i),
      Nat.add_sub_cancel_left] at hstep
    simpa [extLabel, fromState, Cslib.FLTS.mtr_append_eq] using hstep
  · rintro ⟨hα, hγ⟩ i hi
    by_cases hlt : i < α.length
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
      exact hα i hlt
    · have hge : α.length ≤ i := by omega
      have hsub : i - α.length < γ.length := by simp at hi; omega
      rw [List.getElem_append_right hge, List.take_append, List.take_of_length_le hge]
      simpa [extLabel, fromState, Cslib.FLTS.mtr_append_eq] using hγ (i - α.length) hsub

theorem agreesInf_append_iff (T : FiniteTransducer Act₁ Act₂ M) (α : List (Act₁ × Act₂))
    (β : ωSequence (Act₁ × Act₂)) :
    T.AgreesInf (α ++ω β) ↔
      T.AgreesFin α ∧ (T.fromState (T.mtr T.start (α.map Prod.snd))).AgreesInf β := by
  constructor
  · intro h
    refine ⟨T.agreesFin_of_agreesInf_append h, fun n => ?_⟩
    have hstep := h (α.length + n)
    rw [ωSequence.get_append_right, ← ωSequence.append_take] at hstep
    simpa [extLabel, fromState, Cslib.FLTS.mtr_append_eq] using hstep
  · rintro ⟨hα, hβ⟩ n
    by_cases hlt : n < α.length
    · rw [ωSequence.get_append_left n α β hlt, ωSequence.take_append_of_le_length n α β hlt.le]
      exact hα n hlt
    · have hge : α.length ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [ωSequence.get_append_right, ← ωSequence.append_take]
      simpa [extLabel, fromState, Cslib.FLTS.mtr_append_eq] using hβ m

/-- Any finite transducer with at most `k` states is behaviorally equivalent to a canonical
`k`-transducer on `Fin k`. -/
theorem exists_kTransducer_extLabel_eq_of_card_le [Fintype M]
    (T : FiniteTransducer Act₁ Act₂ M) {k : ℕ} (hk : Fintype.card M ≤ k) :
    ∃ T' : KTransducer Act₁ Act₂ k, ∀ bs : List Act₂, T'.extLabel bs = T.extLabel bs := by
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let emb : M → Fin k := fun m => ⟨(e m).val, Nat.lt_of_lt_of_le (e m).isLt hk⟩
  let inv : Fin k → M := fun i =>
    if h : i.val < Fintype.card M then e.symm ⟨i.val, h⟩ else T.start
  have hinv_emb : ∀ m, inv (emb m) = m := fun m => by
    simp [inv, emb]
  let T' : KTransducer Act₁ Act₂ k :=
    { tr := fun i b => emb (T.tr (inv i) b)
      start := emb T.start
      label := fun i => T.label (inv i) }
  have hmtr : ∀ bs : List Act₂, T'.mtr T'.start bs = emb (T.mtr T.start bs) := by
    intro bs
    induction bs using List.reverseRecOn with
    | nil => rfl
    | append_singleton bs b ih =>
      simp only [Cslib.FLTS.mtr_concat_eq, ih]
      change emb (T.tr (inv (emb (T.mtr T.start bs))) b) = _
      rw [hinv_emb]
  refine ⟨T', fun bs => ?_⟩
  simp only [extLabel, hmtr]
  change T.label (inv (emb (T.mtr T.start bs))) = _
  rw [hinv_emb]

end FiniteTransducer

/-! ### Definitions 3–5 and Problem Statement 1 -/

/-- The set `A*_k` of finite action-pair words agreeing with some `k`-transducer
(`main.tex:288`). -/
def finiteWordsK (Act₁ Act₂ : Type*) (k : ℕ) : Set (List (Act₁ × Act₂)) :=
  { w | ∃ T : KTransducer Act₁ Act₂ k, T.AgreesFin w }

/-- Membership in `finiteWordsK`. -/
theorem mem_finiteWordsK_iff {Act₁ Act₂ : Type*} {k : ℕ} {w : List (Act₁ × Act₂)} :
    w ∈ finiteWordsK Act₁ Act₂ k ↔ ∃ T : KTransducer Act₁ Act₂ k, T.AgreesFin w :=
  Iff.rfl

/-- The `ω`-language `A^ω_k` of infinite action-pair words agreeing with some `k`-transducer
(`main.tex:288`). -/
def omegaWordsK (Act₁ Act₂ : Type*) (k : ℕ) : ωLanguage (Act₁ × Act₂) :=
  ⟨{ w | ∃ T : KTransducer Act₁ Act₂ k, T.AgreesInf w }⟩

namespace ParityGame

variable {V₁ V₂ Act₁ Act₂ : Type*}

/-- The `k`-transducer language `ℒ_k(G)` for a parity game (`def:klang`, `main.tex:290-294`). -/
def kTransducerLangParity (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) : ωLanguage (Act₁ × Act₂) :=
  ⟨{ w | (∃ T : KTransducer Act₁ Act₂ k, T.AgreesInf w) ∧ G.ParityWins (G.play w) }⟩

/-- Membership in `kTransducerLangParity`. -/
theorem mem_kTransducerLangParity_iff (G : ParityGame V₁ V₂ Act₁ Act₂) {k : ℕ}
    {w : ωSequence (Act₁ × Act₂)} :
    w ∈ G.kTransducerLangParity k ↔
      (∃ T : KTransducer Act₁ Act₂ k, T.AgreesInf w) ∧ G.ParityWins (G.play w) :=
  Iff.rfl

/-- The `k`-transducer language `ℒ_k(G)` for a Büchi game (`def:klang`, `main.tex:290-294`). -/
def kTransducerLangBuchi (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) : ωLanguage (Act₁ × Act₂) :=
  ⟨{ w | (∃ T : KTransducer Act₁ Act₂ k, T.AgreesInf w) ∧ G.BuchiWins (G.play w) }⟩

/-- Membership in `kTransducerLangBuchi`. -/
theorem mem_kTransducerLangBuchi_iff (G : ParityGame V₁ V₂ Act₁ Act₂) {k : ℕ}
    {w : ωSequence (Act₁ × Act₂)} :
    w ∈ G.kTransducerLangBuchi k ↔
      (∃ T : KTransducer Act₁ Act₂ k, T.AgreesInf w) ∧ G.BuchiWins (G.play w) :=
  Iff.rfl

/-- The `k`-transducer language `ℒ_k(G)` for a reachability game (`def:klang`,
`main.tex:290-294`). -/
def kTransducerLangReach (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) : ωLanguage (Act₁ × Act₂) :=
  ⟨{ w | (∃ T : KTransducer Act₁ Act₂ k, T.AgreesInf w) ∧ G.ReachWins (G.play w) }⟩

/-- Membership in `kTransducerLangReach`. -/
theorem mem_kTransducerLangReach_iff (G : ParityGame V₁ V₂ Act₁ Act₂) {k : ℕ}
    {w : ωSequence (Act₁ × Act₂)} :
    w ∈ G.kTransducerLangReach k ↔
      (∃ T : KTransducer Act₁ Act₂ k, T.AgreesInf w) ∧ G.ReachWins (G.play w) :=
  Iff.rfl

/-- Problem Statement 1 (`main.tex:313-315`) for parity games: `P₂` has a strategy winning against
every `k`-transducer environment `P₁`. -/
def P2WinsAgainstKParity (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) : Prop :=
  ∃ σ₂ : P2Strategy Act₁ Act₂,
    ∀ T : KTransducer Act₁ Act₂ k, G.ParityWins (G.play (outcome T.toStrategy σ₂))

/-- Characterization of `P2WinsAgainstKParity`. -/
theorem p2WinsAgainstKParity_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) :
    G.P2WinsAgainstKParity k ↔
      ∃ σ₂ : P2Strategy Act₁ Act₂,
        ∀ T : KTransducer Act₁ Act₂ k, G.ParityWins (G.play (outcome T.toStrategy σ₂)) :=
  Iff.rfl

/-- Problem Statement 1 (`main.tex:313-315`) for Büchi games. -/
def P2WinsAgainstKBuchi (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) : Prop :=
  ∃ σ₂ : P2Strategy Act₁ Act₂,
    ∀ T : KTransducer Act₁ Act₂ k, G.BuchiWins (G.play (outcome T.toStrategy σ₂))

/-- Characterization of `P2WinsAgainstKBuchi`. -/
theorem p2WinsAgainstKBuchi_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) :
    G.P2WinsAgainstKBuchi k ↔
      ∃ σ₂ : P2Strategy Act₁ Act₂,
        ∀ T : KTransducer Act₁ Act₂ k, G.BuchiWins (G.play (outcome T.toStrategy σ₂)) :=
  Iff.rfl

/-- Problem Statement 1 (`main.tex:313-315`) for reachability games. -/
def P2WinsAgainstKReach (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) : Prop :=
  ∃ σ₂ : P2Strategy Act₁ Act₂,
    ∀ T : KTransducer Act₁ Act₂ k, G.ReachWins (G.play (outcome T.toStrategy σ₂))

/-- Characterization of `P2WinsAgainstKReach`. -/
theorem p2WinsAgainstKReach_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) :
    G.P2WinsAgainstKReach k ↔
      ∃ σ₂ : P2Strategy Act₁ Act₂,
        ∀ T : KTransducer Act₁ Act₂ k, G.ReachWins (G.play (outcome T.toStrategy σ₂)) :=
  Iff.rfl

/-- Definition 5 (`def:klive`, `main.tex:543-546`) for parity games: every finite prefix
compatible with some `k`-transducer can be extended into `ℒ_k(G)`. -/
def IsKTransducerLiveParity (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) : Prop :=
  ∀ α ∈ finiteWordsK Act₁ Act₂ k,
    ∃ β : ωSequence (Act₁ × Act₂), (α ++ω β) ∈ G.kTransducerLangParity k

/-- Characterization of `IsKTransducerLiveParity`. -/
theorem isKTransducerLiveParity_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) :
    G.IsKTransducerLiveParity k ↔
      ∀ α ∈ finiteWordsK Act₁ Act₂ k,
        ∃ β : ωSequence (Act₁ × Act₂), (α ++ω β) ∈ G.kTransducerLangParity k :=
  Iff.rfl

/-- Definition 5 (`def:klive`, `main.tex:543-546`) for Büchi games. -/
def IsKTransducerLiveBuchi (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) : Prop :=
  ∀ α ∈ finiteWordsK Act₁ Act₂ k,
    ∃ β : ωSequence (Act₁ × Act₂), (α ++ω β) ∈ G.kTransducerLangBuchi k

/-- Characterization of `IsKTransducerLiveBuchi`. -/
theorem isKTransducerLiveBuchi_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) :
    G.IsKTransducerLiveBuchi k ↔
      ∀ α ∈ finiteWordsK Act₁ Act₂ k,
        ∃ β : ωSequence (Act₁ × Act₂), (α ++ω β) ∈ G.kTransducerLangBuchi k :=
  Iff.rfl

/-- Definition 5 (`def:klive`, `main.tex:543-546`) for reachability games. -/
def IsKTransducerLiveReach (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) : Prop :=
  ∀ α ∈ finiteWordsK Act₁ Act₂ k,
    ∃ β : ωSequence (Act₁ × Act₂), (α ++ω β) ∈ G.kTransducerLangReach k

/-- Characterization of `IsKTransducerLiveReach`. -/
theorem isKTransducerLiveReach_iff (G : ParityGame V₁ V₂ Act₁ Act₂) (k : ℕ) :
    G.IsKTransducerLiveReach k ↔
      ∀ α ∈ finiteWordsK Act₁ Act₂ k,
        ∃ β : ωSequence (Act₁ × Act₂), (α ++ω β) ∈ G.kTransducerLangReach k :=
  Iff.rfl

theorem p2WinsAgainstKParity_iff_buchi (G : ParityGame V₁ V₂ Act₁ Act₂) (hB : G.IsBuchiGame)
    (k : ℕ) :
    G.P2WinsAgainstKParity k ↔ G.P2WinsAgainstKBuchi k := by
  simp only [P2WinsAgainstKParity, P2WinsAgainstKBuchi,
    G.parityWins_iff_buchiWins_of_isBuchi hB]

theorem p2WinsAgainstKBuchi_iff_reach (G : ParityGame V₁ V₂ Act₁ Act₂)
    (hAbs : G.IsAbsorbingTarget) (k : ℕ) :
    G.P2WinsAgainstKBuchi k ↔ G.P2WinsAgainstKReach k := by
  simp only [P2WinsAgainstKBuchi, P2WinsAgainstKReach, play,
    G.buchiWins_playFrom_iff_reachWins_of_absorbing hAbs]

theorem isKTransducerLiveParity_iff_buchi (G : ParityGame V₁ V₂ Act₁ Act₂) (hB : G.IsBuchiGame)
    (k : ℕ) :
    G.IsKTransducerLiveParity k ↔ G.IsKTransducerLiveBuchi k := by
  simp only [IsKTransducerLiveParity, IsKTransducerLiveBuchi,
    kTransducerLangParity, kTransducerLangBuchi]
  constructor <;> intro h α hα <;> obtain ⟨β, hT, hW⟩ := h α hα
  · exact ⟨β, hT, (G.parityWins_iff_buchiWins_of_isBuchi hB _).mp hW⟩
  · exact ⟨β, hT, (G.parityWins_iff_buchiWins_of_isBuchi hB _).mpr hW⟩

theorem isKTransducerLiveBuchi_iff_reach (G : ParityGame V₁ V₂ Act₁ Act₂)
    (hAbs : G.IsAbsorbingTarget) (k : ℕ) :
    G.IsKTransducerLiveBuchi k ↔ G.IsKTransducerLiveReach k := by
  simp only [IsKTransducerLiveBuchi, IsKTransducerLiveReach,
    kTransducerLangBuchi, kTransducerLangReach]
  constructor <;> intro h α hα <;> obtain ⟨β, hT, hW⟩ := h α hα
  · exact ⟨β, hT, (G.buchiWins_playFrom_iff_reachWins_of_absorbing hAbs _ _).mp hW⟩
  · exact ⟨β, hT, (G.buchiWins_playFrom_iff_reachWins_of_absorbing hAbs _ _).mpr hW⟩

/-- Absolute liveness (`main.tex:184-189`): a game's winning condition is insensitive to prepending
any finite action prefix `α`. -/
def IsAbsolutelyLiveParity (G : ParityGame V₁ V₂ Act₁ Act₂) : Prop :=
  ∀ (α : List (Act₁ × Act₂)) (w : ωSequence (Act₁ × Act₂)),
    G.ParityWins (G.play w) → G.ParityWins (G.play (α ++ω w))

/-- Observation from the Introduction (`main.tex:187-189`): if a parity game is absolutely live and
winning for `P₂` against `k`-transducers, then it is `k`-transducer live. -/
theorem isKTransducerLiveParity_of_absLive_and_winning (G : ParityGame V₁ V₂ Act₁ Act₂) {k : ℕ}
    (hAbs : G.IsAbsolutelyLiveParity) (hWin : G.P2WinsAgainstKParity k) :
    G.IsKTransducerLiveParity k := by
  obtain ⟨σ₂, hσ₂⟩ := hWin
  intro α ⟨T, hα⟩
  let T' : KTransducer Act₁ Act₂ k := T.fromState (T.mtr T.start (α.map Prod.snd))
  let β : ωSequence (Act₁ × Act₂) := outcome T'.toStrategy σ₂
  refine ⟨β, ⟨T, (T.agreesInf_append_iff α β).mpr ⟨hα, T'.agreesInf_outcome σ₂⟩⟩, ?_⟩
  exact hAbs α β (hσ₂ T')

end ParityGame

end Papers.arxiv_2109_08316
