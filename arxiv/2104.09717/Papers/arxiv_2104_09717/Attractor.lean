module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karoliina Lehtinen, Paweł Parys, Sven
   Schewe, Dominik Wojtczak, "A Recursive Approach to Solving Parity Games in Quasipolynomial
   Time", arXiv:2104.09717, https://arxiv.org/abs/2104.09717, DOI:
   https://doi.org/10.46298/lmcs-18(1:8)2022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09717.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Parity Games: Play Construction, Attractors, Closedness, and Linear-Time Worklist Attractor

Play construction combinators, fixed-point and game-theoretic equivalence of `attractor`
(`main.tex:170-171`), closedness properties (`main.tex:172-177`), and an explicit linear-time
backward-BFS worklist attractor algorithm (`worklistAttractor`, `main.tex:408-409, 601-602`)
whose step count is proved `≤ 4 * game.edgeCount`.

## Main results

* `Papers.arxiv_2104_09717.ParityGame.exists_joint_play` and `disjoint_winningRegion`.
* `Papers.arxiv_2104_09717.ParityGame.attrStep_attractor`, `attractor_idemp`,
  `isClosed_iff`, `isClosed_sdiff_attractor`, `isSubgame_sdiff_attractor`, `IsClosed.trans`.
* `Papers.arxiv_2104_09717.ParityGame.mem_attractor_iff_exists_strategy`: equivalence between
  fixed-point attractor and the paper's game-theoretic definition (`main.tex:170-171`).
* `Papers.arxiv_2104_09717.ParityGame.worklistAttractor_eq_attractor` and
  `worklistAttractorSteps_le`: exact linear-time `O(m)` worklist attractor construction.
-/

public section

namespace Papers.arxiv_2104_09717

namespace ParityGame

variable {V : Type*} (game : ParityGame V)

/-! ### Play Construction & Strategy Restriction Helpers -/

section PlayConstruction

/-- Iteratively construct prefixes of a play from `v₀` using a step function `next`. -/
private def buildPrefix (v₀ : V) (next : List V → V) : ℕ → List V
  | 0 => [v₀]
  | n + 1 =>
    let h := buildPrefix v₀ next n
    h ++ [next h]

private theorem buildPrefix_length (v₀ : V) (next : List V → V) (n : ℕ) :
    (buildPrefix v₀ next n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildPrefix, ih]

private theorem buildPrefix_ne_nil (v₀ : V) (next : List V → V) (n : ℕ) :
    buildPrefix v₀ next n ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [buildPrefix_length] at this
  simp at this

private def buildPlay (v₀ : V) (next : List V → V) (n : ℕ) : V :=
  (buildPrefix v₀ next n).getLast (buildPrefix_ne_nil v₀ next n)

private theorem buildPlay_zero (v₀ : V) (next : List V → V) :
    buildPlay v₀ next 0 = v₀ := rfl

private theorem buildPlay_succ (v₀ : V) (next : List V → V) (n : ℕ) :
    buildPlay v₀ next (n + 1) = next (buildPrefix v₀ next n) := by
  simp [buildPlay, buildPrefix]

private theorem playPrefix_buildPlay (v₀ : V) (next : List V → V) (n : ℕ) :
    playPrefix (buildPlay v₀ next) n = buildPrefix v₀ next n := by
  induction n with
  | zero => simp [playPrefix_zero, buildPlay_zero, buildPrefix]
  | succ n ih =>
    rw [playPrefix_succ, ih, buildPlay_succ]
    rfl

private theorem buildPlay_isPlay {G : Finset V} {v₀ : V} {next : List V → V}
    (hv₀ : v₀ ∈ G)
    (hstep : ∀ hist, (hpath : game.IsFinitePath G v₀ hist) →
      next hist ∈ G ∧ game.graph.Adj (hist.getLast hpath.ne_nil) (next hist)) :
    game.IsPlay G (buildPlay v₀ next) := by
  have hpath : ∀ n, game.IsFinitePath G v₀ (buildPrefix v₀ next n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [buildPrefix], by simp [buildPrefix], ?_, by simp [buildPrefix]⟩
      intro v hv
      simp only [buildPrefix, List.mem_singleton] at hv
      rwa [hv]
    | succ n ih =>
      obtain ⟨hm, ha⟩ := hstep (buildPrefix v₀ next n) ih
      exact ih.append_singleton hm ha
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hp := hpath i
    exact hp.mem _ (List.getLast_mem hp.ne_nil)
  · rw [buildPlay_succ]
    exact (hstep (buildPrefix v₀ next i) (hpath i)).2

/-- Given strategies for both players in a subgame `G`, there exists a play agreeing with both. -/
theorem exists_joint_play {p : Player} {G : Finset V} {v₀ : V} {σ τ : List V → V}
    (hv₀ : v₀ ∈ G) (hσ : game.IsStrategy p G v₀ σ)
    (hτ : game.IsStrategy p.opponent G v₀ τ) :
    ∃ ρ, game.AgreesWithPlay p G v₀ σ ρ ∧ game.AgreesWithPlay p.opponent G v₀ τ ρ := by
  let next : List V → V := fun hist ↦
    if h : hist = [] then v₀
    else if game.owner (hist.getLast h) = p then σ hist else τ hist
  have hstep : ∀ hist, (hpath : game.IsFinitePath G v₀ hist) →
      next hist ∈ G ∧ game.graph.Adj (hist.getLast hpath.ne_nil) (next hist) := by
    intro hist hpath
    simp only [next, hpath.ne_nil, dite_false]
    split_ifs with ho
    · exact hσ.step hpath ho
    · have hopp : game.owner (hist.getLast hpath.ne_nil) = p.opponent := by
        rcases Player.eq_or_eq_opponent p (game.owner (hist.getLast hpath.ne_nil)) with h | h
        · exact (ho h).elim
        · exact h
      exact hτ.step hpath hopp
  refine ⟨buildPlay v₀ next, ?_, ?_⟩
  · refine ⟨game.buildPlay_isPlay hv₀ hstep, buildPlay_zero v₀ next, fun i ho ↦ ?_⟩
    rw [buildPlay_succ, playPrefix_buildPlay]
    have hne := buildPrefix_ne_nil v₀ next i
    have hlast : (buildPrefix v₀ next i).getLast hne = buildPlay v₀ next i := rfl
    simp only [next, hne, dite_false, hlast, ho, ite_true]
  · refine ⟨game.buildPlay_isPlay hv₀ hstep, buildPlay_zero v₀ next, fun i ho ↦ ?_⟩
    rw [buildPlay_succ, playPrefix_buildPlay]
    have hne := buildPrefix_ne_nil v₀ next i
    have hlast : (buildPrefix v₀ next i).getLast hne = buildPlay v₀ next i := rfl
    have hnep : game.owner (buildPlay v₀ next i) ≠ p := by
      rw [ho]
      exact Player.opponent_ne p
    simp only [next, hne, dite_false, hlast, hnep, ite_false]

/-- The winning regions of Even and Odd in any subgame are disjoint. -/
theorem disjoint_winningRegion (p : Player) (G : Finset V) :
    Disjoint (game.winningRegion p G) (game.winningRegion p.opponent G) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨hvG, σ, hσ⟩ := (game.mem_winningRegion_iff p G v).mp hv₁
  obtain ⟨_, τ, hτ⟩ := (game.mem_winningRegion_iff p.opponent G v).mp hv₂
  obtain ⟨ρ, hρ₁, hρ₂⟩ := game.exists_joint_play hvG hσ.isStrategy hτ.isStrategy
  have hw₁ := hσ.wins ρ hρ₁
  have hw₂ := hτ.wins ρ hρ₂
  exact (game.playWinsFor_opponent_iff hρ₁.isPlay.mem p).mp hw₂ hw₁

/-- Extend a finite path agreeing with a strategy `σ` into an infinite play agreeing with `σ`. -/
theorem extend_path_to_play {p : Player} {G : Finset V} {v₀ : V} {σ : List V → V}
    (hG : game.IsSubgame G) (hσ : game.IsStrategy p G v₀ σ)
    {hist : List V} (hpath : game.IsFinitePath G v₀ hist)
    (hagree : ∀ i, (hi : i + 1 < hist.length) →
      game.owner hist[i] = p → hist[i + 1] = σ (hist.take (i + 1))) :
    ∃ ρ, game.AgreesWithPlay p G v₀ σ ρ ∧ playPrefix ρ (hist.length - 1) = hist := by
  classical
  let next : List V → V := fun cur ↦
    if hlt : cur.length < hist.length then
      hist[cur.length]
    else if hne : cur = [] then v₀
    else if game.owner (cur.getLast hne) = p then σ cur
    else
      if hmem : cur.getLast hne ∈ G then (hG.exists_succ hmem).choose else v₀
  have hpref : ∀ k, (hk : k < hist.length) → buildPrefix v₀ next k = hist.take (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      cases hist with
      | nil => exact (hpath.ne_nil rfl).elim
      | cons a l =>
        have ha : a = v₀ := by simpa using hpath.head_eq
        subst ha
        simp [buildPrefix]
    | succ k ih =>
      intro hk
      have hk' : k < hist.length := by omega
      have ih' := ih hk'
      simp only [buildPrefix, ih']
      have hnext : next (hist.take (k + 1)) = hist[k + 1] := by
        have hlen' : (hist.take (k + 1)).length = k + 1 := by
          rw [List.length_take]; omega
        simp only [next, hlen', hk, dite_true]
      rw [hnext, List.take_succ_eq_append_getElem hk]
  have hbuild_path : ∀ n, game.IsFinitePath G v₀ (buildPrefix v₀ next n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [buildPrefix], by simp [buildPrefix], ?_, by simp [buildPrefix]⟩
      intro v hv
      simp only [buildPrefix, List.mem_singleton] at hv
      rw [hv]
      have h0 : 0 < hist.length := List.length_pos_of_ne_nil hpath.ne_nil
      have hhead : hist[0] = v₀ := by
        cases hist with
        | nil => exact (hpath.ne_nil rfl).elim
        | cons a l => simpa using hpath.head_eq
      rw [← hhead]
      exact hpath.mem _ (List.getElem_mem h0)
    | succ n ih =>
      by_cases hlt : n + 1 < hist.length
      · have hprev := hpref n (by omega)
        have hlast : (buildPrefix v₀ next n).getLast ih.ne_nil = hist[n] := by
          rw [List.getLast_eq_getElem]
          simp only [hprev, List.length_take, List.getElem_take]
          congr 1; omega
        have hnext : next (buildPrefix v₀ next n) = hist[n + 1] := by
          have hlen := buildPrefix_length v₀ next n
          simp only [next, hlen, hlt, dite_true]
        have hmem : hist[n + 1] ∈ G := hpath.mem _ (List.getElem_mem hlt)
        have hadj : game.graph.Adj hist[n] hist[n + 1] :=
          (List.isChain_iff_getElem.mp hpath.isChain) n hlt
        rw [buildPrefix, hnext]
        exact ih.append_singleton hmem (hlast ▸ hadj)
      · have hlen := buildPrefix_length v₀ next n
        have hnotlt : ¬ (buildPrefix v₀ next n).length < hist.length := by omega
        have hnext_spec : next (buildPrefix v₀ next n) ∈ G ∧
            game.graph.Adj ((buildPrefix v₀ next n).getLast ih.ne_nil)
              (next (buildPrefix v₀ next n)) := by
          simp only [next, hnotlt, dite_false, ih.ne_nil]
          split_ifs with ho hmemG
          · exact hσ.step ih ho
          · exact (hG.exists_succ hmemG).choose_spec
          · exact (hmemG (ih.mem _ (List.getLast_mem ih.ne_nil))).elim
        exact ih.append_singleton hnext_spec.1 hnext_spec.2
  refine ⟨buildPlay v₀ next, ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, buildPlay_zero v₀ next, fun i ho ↦ ?_⟩, ?_⟩
  · have hp := hbuild_path i
    exact hp.mem _ (List.getLast_mem hp.ne_nil)
  · have hp := hbuild_path (i + 1)
    have hlen := buildPrefix_length v₀ next (i + 1)
    have hchain := List.isChain_iff_getElem.mp hp.isChain i (by omega)
    have h1 : (buildPrefix v₀ next (i + 1))[i]'(by omega) = buildPlay v₀ next i := by
      simp only [buildPrefix, buildPlay, List.getLast_eq_getElem, buildPrefix_length]
      rw [List.getElem_append_left (by rw [buildPrefix_length]; omega)]
      simp
    have h2 : (buildPrefix v₀ next (i + 1))[i + 1]'(by omega) = buildPlay v₀ next (i + 1) := by
      simp only [buildPlay, List.getLast_eq_getElem, buildPrefix_length]
      rfl
    rwa [h1, h2] at hchain
  · rw [buildPlay_succ, playPrefix_buildPlay]
    have hlen := buildPrefix_length v₀ next i
    by_cases hlt : i + 1 < hist.length
    · have hprev := hpref i (by omega)
      have hlast : buildPlay v₀ next i = hist[i] := by
        simp only [buildPlay, List.getLast_eq_getElem, hprev, List.length_take, List.getElem_take]
        congr 1; omega
      rw [hlast] at ho
      have hnext : next (buildPrefix v₀ next i) = hist[i + 1] := by
        simp only [next, hlen, hlt, dite_true]
      rw [hnext, hprev]
      exact hagree i hlt ho
    · have hnotlt : ¬ (buildPrefix v₀ next i).length < hist.length := by omega
      have hne := buildPrefix_ne_nil v₀ next i
      have hlast : (buildPrefix v₀ next i).getLast hne = buildPlay v₀ next i := rfl
      simp only [next, hnotlt, dite_false, hne, hlast, ho, ite_true]
  · rw [playPrefix_buildPlay, hpref (hist.length - 1) (by
      have := List.length_pos_of_ne_nil hpath.ne_nil; omega)]
    have hlen : hist.length - 1 + 1 = hist.length := by
      have := List.length_pos_of_ne_nil hpath.ne_nil; omega
    rw [hlen, List.take_length]

/-- Characterization of `AgreesWithPath` on a valid subgame for a valid strategy. -/
theorem agreesWithPath_iff {p : Player} {G : Finset V} {v₀ : V} {σ : List V → V}
    (hG : game.IsSubgame G) (hσ : game.IsStrategy p G v₀ σ) {hist : List V} :
    game.AgreesWithPath p G v₀ σ hist ↔
      game.IsFinitePath G v₀ hist ∧
      ∀ i, (hi : i + 1 < hist.length) →
        game.owner hist[i] = p → hist[i + 1] = σ (hist.take (i + 1)) := by
  rw [game.agreesWithPath_iff_exists]
  constructor
  · rintro ⟨ρ, hρ, j, rfl⟩
    refine ⟨hρ.start ▸ game.isFinitePath_playPrefix hρ.isPlay j, fun i hi ho ↦ ?_⟩
    simp only [playPrefix_length] at hi
    rw [playPrefix_take (by omega : i ≤ j)]
    simp only [playPrefix_getElem] at ho ⊢
    exact hρ.step i ho
  · rintro ⟨hpath, hagree⟩
    obtain ⟨ρ, hρ, hpre⟩ := game.extend_path_to_play hG hσ hpath hagree
    exact ⟨ρ, hρ, hist.length - 1, hpre⟩

/-- Restrict a strategy `σ` to a valid subgame `X`, keeping `σ hist` whenever it stays in `X`
along a valid edge and falling back to an arbitrary successor in `X` otherwise. -/
noncomputable def restrictStrategy (X : Finset V) (hX : game.IsSubgame X)
    (v₀ : V) (σ : List V → V) : List V → V := by
  classical
  exact fun hist ↦
    if h : hist ≠ [] then
      if σ hist ∈ X ∧ game.graph.Adj (hist.getLast h) (σ hist) then σ hist
      else if hmem : hist.getLast h ∈ X then (hX.exists_succ hmem).choose else v₀
    else v₀

/-- `restrictStrategy` is always a valid strategy in `X`. -/
theorem restrictStrategy_isStrategy {p : Player} {X : Finset V} (hX : game.IsSubgame X)
    (v₀ : V) (σ : List V → V) :
    game.IsStrategy p X v₀ (game.restrictStrategy X hX v₀ σ) := by
  classical
  rw [game.isStrategy_iff]
  intro hist hpath _
  unfold restrictStrategy
  split_ifs with hne hgood hmem
  · exact hgood
  · exact (hX.exists_succ hmem).choose_spec
  · exact (hmem (hpath.mem _ (List.getLast_mem hpath.ne_nil))).elim
  · exact (hne hpath.ne_nil).elim

/-- If every agreeing finite path in `X ⊆ G` maps its next `σ`-step into `X`, then every play in
`X` agreeing with `restrictStrategy` agrees with `σ` in `G`. -/
theorem agreesWithPlay_of_restrictStrategy {p : Player} {G X : Finset V}
    (hG : game.IsSubgame G) (hX : game.IsSubgame X) (hXG : X ⊆ G)
    {v₀ : V} {σ : List V → V} (hσ : game.IsStrategy p G v₀ σ)
    (hstepX : ∀ hist, game.AgreesWithPath p G v₀ σ hist →
      (∀ u ∈ hist, u ∈ X) → (hne : hist ≠ []) → game.owner (hist.getLast hne) = p →
      σ hist ∈ X)
    {ρ : ℕ → V} (hρ : game.AgreesWithPlay p X v₀ (game.restrictStrategy X hX v₀ σ) ρ) :
    game.AgreesWithPlay p G v₀ σ ρ := by
  classical
  have hplayG : game.IsPlay G ρ := ⟨fun i ↦ hXG (hρ.isPlay.mem i), hρ.isPlay.adj⟩
  have hagree : ∀ n, ∀ i < n, game.owner (ρ i) = p → ρ (i + 1) = σ (playPrefix ρ i) := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi ho
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact ih i hlt ho
      · have hpathG : game.IsFinitePath G v₀ (playPrefix ρ i) :=
          hρ.start ▸ game.isFinitePath_playPrefix hplayG i
        have hpathAgree : game.AgreesWithPath p G v₀ σ (playPrefix ρ i) := by
          rw [game.agreesWithPath_iff hG hσ]
          refine ⟨hpathG, fun k hk hok ↦ ?_⟩
          simp only [playPrefix_length] at hk
          rw [playPrefix_take (by omega : k ≤ i)]
          simp only [playPrefix_getElem] at hok ⊢
          exact ih k (by omega) hok
        have hmemX : ∀ u ∈ playPrefix ρ i, u ∈ X := by
          intro u hu
          obtain ⟨j, _, rfl⟩ := mem_playPrefix_iff.mp hu
          exact hρ.isPlay.mem j
        have hlast_eq : (playPrefix ρ i).getLast (playPrefix_ne_nil ρ i) = ρ i :=
          playPrefix_getLast ρ i
        have hσX : σ (playPrefix ρ i) ∈ X :=
          hstepX (playPrefix ρ i) hpathAgree hmemX (playPrefix_ne_nil ρ i) (hlast_eq.symm ▸ ho)
        have hσadj : game.graph.Adj ((playPrefix ρ i).getLast (playPrefix_ne_nil ρ i))
            (σ (playPrefix ρ i)) := (hσ.step hpathG (hlast_eq.symm ▸ ho)).2
        have hrw := hρ.step i ho
        unfold restrictStrategy at hrw
        rw [dite_eq_left_of_eq_true (eq_true (playPrefix_ne_nil ρ i))] at hrw
        simp only [hσX, hσadj, and_self, ite_true] at hrw
        exact hrw
  exact ⟨hplayG, hρ.start, fun i ho ↦ hagree (i + 1) i (Nat.lt_succ_self i) ho⟩

/-- On a nonempty list, `getLastD` agrees with `getLast`. -/
theorem getLastD_eq_getLast {l : List V} (h : l ≠ []) (d : V) :
    l.getLastD d = l.getLast h := by
  cases l with
  | nil => exact (h rfl).elim
  | cons a l =>
    induction l generalizing a with
    | nil => rfl
    | cons b bs ih => simpa using ih b

end PlayConstruction

/-! ### Attractor and Closedness API (`main.tex:170-177`) -/

section AttractorAPI

variable [DecidableEq V] [DecidableRel game.graph.Adj]

/-- `A` is always a subset of `attrStep p G A`. -/
theorem subset_attrStep (p : Player) (G A : Finset V) : A ⊆ game.attrStep p G A := by
  intro v hv
  exact game.mem_attrStep_iff.mpr (Or.inl hv)

/-- `attrStep` preserves subsets of `G`. -/
theorem attrStep_subset {p : Player} {G A : Finset V} (hA : A ⊆ G) :
    game.attrStep p G A ⊆ G := by
  intro v hv
  rcases game.mem_attrStep_iff.mp hv with hvA | ⟨hvG, _⟩
  · exact hA hvA
  · exact hvG

/-- `attrStep` is monotone in its set argument. -/
theorem attrStep_mono {p : Player} {G A B : Finset V} (hAB : A ⊆ B) :
    game.attrStep p G A ⊆ game.attrStep p G B := by
  intro v hv
  rw [game.mem_attrStep_iff] at hv ⊢
  rcases hv with hv | ⟨hvG, hcond⟩
  · exact Or.inl (hAB hv)
  · refine Or.inr ⟨hvG, ?_⟩
    rcases hcond with ⟨ho, w, hwA, hadj⟩ | ⟨ho, hall⟩
    · exact Or.inl ⟨ho, w, hAB hwA, hadj⟩
    · exact Or.inr ⟨ho, fun w hwG hadj ↦ hAB (hall w hwG hadj)⟩

/-- Iterates of `attrStep` stay inside `G`. -/
theorem attrStep_iterate_subset (p : Player) (S G : Finset V) (k : ℕ) :
    (game.attrStep p G)^[k] (S ∩ G) ⊆ G := by
  induction k with
  | zero => exact Finset.inter_subset_right
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact game.attrStep_subset ih

/-- Iterates of `attrStep` are monotone in `k`. -/
theorem attrStep_iterate_mono (p : Player) (S G : Finset V) {j k : ℕ} (hjk : j ≤ k) :
    (game.attrStep p G)^[j] (S ∩ G) ⊆ (game.attrStep p G)^[k] (S ∩ G) := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    exact Finset.Subset.rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact Finset.Subset.rfl
    · rw [Function.iterate_succ_apply']
      exact (ih (by omega)).trans (game.subset_attrStep p G _)

private theorem attrStep_iterate_stable {p : Player} {S G : Finset V} {k : ℕ}
    (hstab : (game.attrStep p G)^[k + 1] (S ∩ G) = (game.attrStep p G)^[k] (S ∩ G)) :
    ∀ m ≥ k, (game.attrStep p G)^[m] (S ∩ G) = (game.attrStep p G)^[k] (S ∩ G) := by
  intro m hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : k + (r + 1) = (k + r) + 1 := by omega
    rw [h1, Function.iterate_succ_apply', ih (by omega)]
    simpa [Function.iterate_succ_apply'] using hstab

/-- `attractor p S G` is a fixed point of `attrStep p G`. -/
theorem attrStep_attractor (p : Player) (S G : Finset V) :
    game.attrStep p G (game.attractor p S G) = game.attractor p S G := by
  rw [game.attractor_eq_iterate]
  by_cases hex : ∃ k < G.card,
      (game.attrStep p G)^[k + 1] (S ∩ G) = (game.attrStep p G)^[k] (S ∩ G)
  · obtain ⟨k, hk, hstab⟩ := hex
    have h1 := game.attrStep_iterate_stable hstab G.card (by omega)
    have h2 := game.attrStep_iterate_stable hstab (G.card + 1) (by omega)
    rw [← Function.iterate_succ_apply' (game.attrStep p G) G.card (S ∩ G), h2, h1]
  · push Not at hex
    have hcard : ∀ k ≤ G.card, k ≤ ((game.attrStep p G)^[k] (S ∩ G)).card := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have hsub : (game.attrStep p G)^[k] (S ∩ G) ⊆ (game.attrStep p G)^[k + 1] (S ∩ G) :=
          game.attrStep_iterate_mono p S G (by omega)
        have hne : (game.attrStep p G)^[k] (S ∩ G) ≠ (game.attrStep p G)^[k + 1] (S ∩ G) :=
          Ne.symm (hex k (by omega))
        have hssub : (game.attrStep p G)^[k] (S ∩ G) ⊂ (game.attrStep p G)^[k + 1] (S ∩ G) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have hlt := Finset.card_lt_card hssub
        have ih' := ih (by omega)
        omega
    have hsubG := game.attrStep_iterate_subset p S G G.card
    have hge := hcard G.card le_rfl
    have heqG : (game.attrStep p G)^[G.card] (S ∩ G) = G :=
      Finset.eq_of_subset_of_card_le hsubG hge
    rw [heqG]
    exact Finset.Subset.antisymm (game.attrStep_subset Finset.Subset.rfl)
      (game.subset_attrStep p G G)

/-- `attractor p S G ⊆ G`. -/
theorem attractor_subset (p : Player) (S G : Finset V) : game.attractor p S G ⊆ G := by
  rw [game.attractor_eq_iterate]
  exact game.attrStep_iterate_subset p S G G.card

/-- `S ∩ G ⊆ attractor p S G`. -/
theorem inter_subset_attractor (p : Player) (S G : Finset V) :
    S ∩ G ⊆ game.attractor p S G := by
  rw [game.attractor_eq_iterate]
  exact game.attrStep_iterate_mono p S G (Nat.zero_le G.card)

/-- If `S ⊆ G`, then `S ⊆ attractor p S G`. -/
theorem subset_attractor {p : Player} {S G : Finset V} (hSG : S ⊆ G) :
    S ⊆ game.attractor p S G := by
  have h := game.inter_subset_attractor p S G
  rwa [Finset.inter_eq_left.mpr hSG] at h

/-- `attractor` is monotone in the target set `S`. -/
theorem attractor_mono {p : Player} {S T G : Finset V} (hST : S ⊆ T) :
    game.attractor p S G ⊆ game.attractor p T G := by
  rw [game.attractor_eq_iterate, game.attractor_eq_iterate]
  have h : ∀ k, (game.attrStep p G)^[k] (S ∩ G) ⊆ (game.attrStep p G)^[k] (T ∩ G) := by
    intro k
    induction k with
    | zero => exact Finset.inter_subset_inter_right hST
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact game.attrStep_mono ih
  exact h G.card

/-- Least fixed-point property: any `attrStep`-closed superset of `S ∩ G` contains
`attractor p S G`. -/
theorem attractor_subset_of_attrStep_subset {p : Player} {S G B : Finset V}
    (hSB : S ∩ G ⊆ B) (hB : game.attrStep p G B ⊆ B) :
    game.attractor p S G ⊆ B := by
  rw [game.attractor_eq_iterate]
  have h : ∀ k, (game.attrStep p G)^[k] (S ∩ G) ⊆ B := by
    intro k
    induction k with
    | zero => exact hSB
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (game.attrStep_mono ih).trans hB
  exact h G.card

/-- `attractor` is idempotent. -/
theorem attractor_idemp (p : Player) (S G : Finset V) :
    game.attractor p (game.attractor p S G) G = game.attractor p S G := by
  apply Finset.Subset.antisymm
  · apply game.attractor_subset_of_attrStep_subset
    · exact Finset.inter_subset_left
    · exact (game.attrStep_attractor p S G).le
  · exact game.subset_attractor (game.attractor_subset p S G)

/-- In a valid subgame `G`, the attractor of the empty set is empty. -/
theorem attractor_empty {p : Player} {G : Finset V} (hG : game.IsSubgame G) :
    game.attractor p ∅ G = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hsub : game.attractor p ∅ G ⊆ ∅ := by
    apply game.attractor_subset_of_attrStep_subset (by simp)
    intro u hu
    rw [game.mem_attrStep_iff] at hu
    rcases hu with hu | ⟨huG, hcond⟩
    · exact hu
    · rcases hcond with ⟨_, w, hw, _⟩ | ⟨_, hall⟩
      · exact (Finset.notMem_empty w hw).elim
      · obtain ⟨w, hwG, hadj⟩ := hG.exists_succ huG
        exact (Finset.notMem_empty w (hall w hwG hadj)).elim
  exact Finset.notMem_empty v (hsub hv)

/-- Concrete characterization of `p`-closed sets (`main.tex:173-174`). -/
theorem isClosed_iff {p : Player} {G S : Finset V} :
    game.IsClosed p G S ↔
      S ⊆ G ∧
      (∀ v ∈ S, game.owner v = p → ∃ w ∈ S, game.graph.Adj v w) ∧
      (∀ v ∈ S, game.owner v = p.opponent → ∀ w ∈ G, game.graph.Adj v w → w ∈ S) := by
  constructor
  · intro hcl
    refine ⟨hcl.subset, ?_, ?_⟩
    · intro v hvS ho
      by_contra hno
      push Not at hno
      have hv_step : v ∈ game.attrStep p.opponent G (G \ S) := by
        rw [game.mem_attrStep_iff, Player.opponent_opponent]
        refine Or.inr ⟨hcl.subset hvS, Or.inr ⟨ho, fun w hwG hadj ↦ ?_⟩⟩
        exact Finset.mem_sdiff.mpr ⟨hwG, fun hwS ↦ hno w hwS hadj⟩
      have hv_in : v ∈ game.attractor p.opponent (G \ S) G := by
        rw [← game.attrStep_attractor p.opponent (G \ S) G, hcl.attractor_sdiff]
        exact hv_step
      rw [hcl.attractor_sdiff] at hv_in
      exact (Finset.mem_sdiff.mp hv_in).2 hvS
    · intro v hvS ho w hwG hadj
      by_contra hwS
      have hv_step : v ∈ game.attrStep p.opponent G (G \ S) := by
        rw [game.mem_attrStep_iff]
        exact Or.inr ⟨hcl.subset hvS, Or.inl ⟨ho, w, Finset.mem_sdiff.mpr ⟨hwG, hwS⟩, hadj⟩⟩
      have hv_in : v ∈ game.attractor p.opponent (G \ S) G := by
        rw [← game.attrStep_attractor p.opponent (G \ S) G, hcl.attractor_sdiff]
        exact hv_step
      rw [hcl.attractor_sdiff] at hv_in
      exact (Finset.mem_sdiff.mp hv_in).2 hvS
  · rintro ⟨hSG, hself, hopp⟩
    refine ⟨hSG, Finset.Subset.antisymm ?_ (game.subset_attractor Finset.sdiff_subset)⟩
    apply game.attractor_subset_of_attrStep_subset Finset.inter_subset_left
    intro v hv
    rw [game.mem_attrStep_iff, Player.opponent_opponent] at hv
    rcases hv with hv | ⟨hvG, hcond⟩
    · exact hv
    · apply Finset.mem_sdiff.mpr
      refine ⟨hvG, fun hvS ↦ ?_⟩
      rcases hcond with ⟨ho, w, hw, hadj⟩ | ⟨ho, hall⟩
      · exact (Finset.mem_sdiff.mp hw).2 (hopp v hvS ho w (Finset.mem_sdiff.mp hw).1 hadj)
      · obtain ⟨w, hwS, hadj⟩ := hself v hvS ho
        exact (Finset.mem_sdiff.mp (hall w (hSG hwS) hadj)).2 hwS

/-- The complement of a `p`-attractor is `p̄`-closed in `G` (`main.tex:176, 323`). -/
theorem isClosed_sdiff_attractor (p : Player) (S G : Finset V) :
    game.IsClosed p.opponent G (G \ game.attractor p S G) := by
  refine ⟨Finset.sdiff_subset, ?_⟩
  rw [Player.opponent_opponent, Finset.sdiff_sdiff_eq_self (game.attractor_subset p S G)]
  exact game.attractor_idemp p S G

end AttractorAPI

/-- Every `p`-closed subset of a valid subgame induces a valid subgame. -/
theorem IsClosed.isSubgame {game : ParityGame V} [DecidableEq V] [DecidableRel game.graph.Adj]
    {p : Player} {G S : Finset V}
    (hG : game.IsSubgame G) (hS : game.IsClosed p G S) : game.IsSubgame S := by
  obtain ⟨hSG, hself, hopp⟩ := game.isClosed_iff.mp hS
  rw [game.isSubgame_iff]
  intro v hvS
  rcases Player.eq_or_eq_opponent p (game.owner v) with ho | ho
  · exact hself v hvS ho
  · obtain ⟨w, hwG, hadj⟩ := hG.exists_succ (hSG hvS)
    exact ⟨w, hopp v hvS ho w hwG hadj, hadj⟩

/-- Transitivity of `p`-closedness (`main.tex:324-328`). -/
theorem IsClosed.trans {game : ParityGame V} [DecidableEq V] [DecidableRel game.graph.Adj]
    {p : Player} {G₁ G₂ G₃ : Finset V}
    (h₁₂ : game.IsClosed p G₁ G₂) (h₂₃ : game.IsClosed p G₂ G₃) :
    game.IsClosed p G₁ G₃ := by
  obtain ⟨hsub₁₂, _, hopp₁₂⟩ := game.isClosed_iff.mp h₁₂
  obtain ⟨hsub₂₃, hself₂₃, hopp₂₃⟩ := game.isClosed_iff.mp h₂₃
  rw [game.isClosed_iff]
  refine ⟨hsub₂₃.trans hsub₁₂, hself₂₃, fun v hv₃ ho w hw₁ hadj ↦ ?_⟩
  have hw₂ : w ∈ G₂ := hopp₁₂ v (hsub₂₃ hv₃) ho w hw₁ hadj
  exact hopp₂₃ v hv₃ ho w hw₂ hadj

section AttractorAPI

variable [DecidableEq V] [DecidableRel game.graph.Adj]

/-- Observation (`main.tex:176-177`): removing a `p`-attractor from a valid subgame always yields
a valid subgame. -/
theorem isSubgame_sdiff_attractor {p : Player} {S G : Finset V} (hG : game.IsSubgame G) :
    game.IsSubgame (G \ game.attractor p S G) :=
  (game.isClosed_sdiff_attractor p S G).isSubgame hG

/-- `G` is `p`-closed in itself when `G` is a valid subgame. -/
theorem isClosed_self {p : Player} {G : Finset V} (hG : game.IsSubgame G) :
    game.IsClosed p G G := by
  refine ⟨Finset.Subset.rfl, ?_⟩
  rw [Finset.sdiff_self]
  exact game.attractor_empty hG

/-- `∅` is `p`-closed in `G`. -/
theorem isClosed_empty (p : Player) (G : Finset V) : game.IsClosed p G ∅ := by
  rw [game.isClosed_iff]
  exact ⟨Finset.empty_subset G, fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- If `D` is `p`-closed in `G`, then any `p`-attractor inside `D` is contained in the
`p`-attractor inside `G` (`main.tex:343`). -/
theorem attractor_subset_of_isClosed {p : Player} {G D S : Finset V}
    (hD : game.IsClosed p G D) (hSD : S ⊆ D) :
    game.attractor p S D ⊆ game.attractor p S G := by
  obtain ⟨hDG, _, hopp⟩ := game.isClosed_iff.mp hD
  apply game.attractor_subset_of_attrStep_subset
  · intro v hv
    have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
    exact game.subset_attractor (hSD.trans hDG) hvS
  · intro v hv
    rw [← game.attrStep_attractor p S G, game.mem_attrStep_iff]
    rw [game.mem_attrStep_iff] at hv
    rcases hv with hv | ⟨hvD, hcond⟩
    · exact Or.inl hv
    · refine Or.inr ⟨hDG hvD, ?_⟩
      rcases hcond with ⟨ho, w, hwA, hadj⟩ | ⟨ho, hall⟩
      · exact Or.inl ⟨ho, w, hwA, hadj⟩
      · exact Or.inr ⟨ho, fun w hwG hadj ↦ hall w (hopp v hvD ho w hwG hadj) hadj⟩

/-! ### Positional Attractor Strategy & Game-Theoretic Equivalence (`main.tex:170-171`) -/

/-- The least iterate `k ≤ G.card` at which vertex `v` enters the `p`-attractor of `S` in `G`. -/
noncomputable def attrRank (p : Player) (S G : Finset V) (v : V) : ℕ := by
  classical
  exact if h : ∃ k, v ∈ (game.attrStep p G)^[k] (S ∩ G) then Nat.find h else G.card + 1

private theorem attrRank_spec {p : Player} {S G : Finset V} {v : V}
    (hv : v ∈ game.attractor p S G) :
    v ∈ (game.attrStep p G)^[game.attrRank p S G v] (S ∩ G) ∧
    ∀ k < game.attrRank p S G v, v ∉ (game.attrStep p G)^[k] (S ∩ G) := by
  classical
  have hex : ∃ k, v ∈ (game.attrStep p G)^[k] (S ∩ G) := ⟨G.card, by
    rw [← game.attractor_eq_iterate]; exact hv⟩
  unfold attrRank
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact ⟨Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩

private theorem attrRank_eq_zero_iff {p : Player} {S G : Finset V} {v : V}
    (hv : v ∈ game.attractor p S G) :
    game.attrRank p S G v = 0 ↔ v ∈ S ∩ G := by
  constructor
  · intro h0
    have hspec := (game.attrRank_spec hv).1
    rw [h0] at hspec
    exact hspec
  · intro hvSG
    have hmin := (game.attrRank_spec hv).2
    by_contra hne
    exact hmin 0 (Nat.pos_of_ne_zero hne) hvSG

private theorem attrRank_le_of_mem {p : Player} {S G : Finset V} {v : V} {k : ℕ}
    (hv : v ∈ (game.attrStep p G)^[k] (S ∩ G)) :
    game.attrRank p S G v ≤ k := by
  classical
  have hex : ∃ m, v ∈ (game.attrStep p G)^[m] (S ∩ G) := ⟨k, hv⟩
  unfold attrRank
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact Nat.find_min' hex hv

/-- Positional strategy for `p` in `G` forcing plays from `attractor p S G` into `S` by strictly
decreasing `attrRank` at every step outside `S`. -/
noncomputable def attrPosStrategy (p : Player) (S G : Finset V) (hG : game.IsSubgame G)
    (v : V) : V := by
  classical
  exact
    if hv : v ∈ game.attractor p S G ∧ v ∉ S ∧ game.owner v = p then
      let r := game.attrRank p S G v
      if hr : ∃ w ∈ (game.attrStep p G)^[r - 1] (S ∩ G), game.graph.Adj v w then hr.choose
      else if hvG : v ∈ G then (hG.exists_succ hvG).choose else v
    else if hvG : v ∈ G then (hG.exists_succ hvG).choose else v

/-- `attrPosStrategy` always picks a valid successor inside `G`. -/
theorem attrPosStrategy_spec {p : Player} {S G : Finset V} (hG : game.IsSubgame G)
    {v : V} (hvG : v ∈ G) :
    game.attrPosStrategy p S G hG v ∈ G ∧
    game.graph.Adj v (game.attrPosStrategy p S G hG v) := by
  classical
  unfold attrPosStrategy
  by_cases hv : v ∈ game.attractor p S G ∧ v ∉ S ∧ game.owner v = p
  · rw [dite_eq_left_of_eq_true (eq_true hv)]
    dsimp only
    by_cases hr : ∃ w ∈ (game.attrStep p G)^[game.attrRank p S G v - 1] (S ∩ G),
        game.graph.Adj v w
    · rw [dite_eq_left_of_eq_true (eq_true hr)]
      have hsub := game.attrStep_iterate_subset p S G (game.attrRank p S G v - 1)
      exact ⟨hsub hr.choose_spec.1, hr.choose_spec.2⟩
    · rw [dite_eq_right_of_eq_false (eq_false hr), dite_eq_left_of_eq_true (eq_true hvG)]
      exact (hG.exists_succ hvG).choose_spec
  · rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_left_of_eq_true (eq_true hvG)]
    exact (hG.exists_succ hvG).choose_spec

/-- Every step from `v ∈ attractor p S G \ S` following `attrPosStrategy` stays in
`attractor p S G` and strictly decreases `attrRank`. -/
theorem attrPosStrategy_step_rank {p : Player} {S G : Finset V} (hG : game.IsSubgame G)
    {v w : V} (hvA : v ∈ game.attractor p S G) (hvS : v ∉ S)
    (hwG : w ∈ G) (hadj : game.graph.Adj v w)
    (hmove : game.owner v = p → w = game.attrPosStrategy p S G hG v) :
    w ∈ game.attractor p S G ∧ game.attrRank p S G w < game.attrRank p S G v := by
  classical
  have hr_pos : 0 < game.attrRank p S G v := by
    by_contra h0
    have h0' : game.attrRank p S G v = 0 := by omega
    have hvSG := (game.attrRank_eq_zero_iff hvA).mp h0'
    exact hvS (Finset.mem_inter.mp hvSG).1
  set r := game.attrRank p S G v
  have hmem_r : v ∈ (game.attrStep p G)^[r] (S ∩ G) := (game.attrRank_spec hvA).1
  have hnot_prev : v ∉ (game.attrStep p G)^[r - 1] (S ∩ G) :=
    (game.attrRank_spec hvA).2 (r - 1) (by omega)
  have hstep : v ∈ game.attrStep p G ((game.attrStep p G)^[r - 1] (S ∩ G)) := by
    have hr1 : r = (r - 1) + 1 := by omega
    rw [hr1, Function.iterate_succ_apply'] at hmem_r
    exact hmem_r
  rw [game.mem_attrStep_iff] at hstep
  have hcond := (hstep.resolve_left hnot_prev).2
  have hsubA : (game.attrStep p G)^[r - 1] (S ∩ G) ⊆ game.attractor p S G := by
    have hle : r - 1 ≤ G.card := by
      have : r ≤ G.card := game.attrRank_le_of_mem (by rw [← game.attractor_eq_iterate]; exact hvA)
      omega
    rw [game.attractor_eq_iterate]
    exact game.attrStep_iterate_mono p S G hle
  rcases hcond with ⟨ho, u, hu, hadju⟩ | ⟨ho, hall⟩
  · have hex : ∃ u ∈ (game.attrStep p G)^[r - 1] (S ∩ G), game.graph.Adj v u := ⟨u, hu, hadju⟩
    have hw_eq : w = hex.choose := by
      rw [hmove ho]
      unfold attrPosStrategy
      simp only [hvA, hvS, ho, not_false_eq_true, and_self, dite_true]
      simp only [r, hex, dite_true]
    have hw_prev : w ∈ (game.attrStep p G)^[r - 1] (S ∩ G) := hw_eq ▸ hex.choose_spec.1
    refine ⟨hsubA hw_prev, ?_⟩
    have := game.attrRank_le_of_mem hw_prev
    omega
  · have hw_prev : w ∈ (game.attrStep p G)^[r - 1] (S ∩ G) := hall w hwG hadj
    refine ⟨hsubA hw_prev, ?_⟩
    have := game.attrRank_le_of_mem hw_prev
    omega

/-- Any play in `G` starting in `attractor p S G` that follows `attrPosStrategy` stays in
`attractor p S G` until it reaches `S`. -/
theorem attrPosStrategy_reaches {p : Player} {S G : Finset V} (hG : game.IsSubgame G)
    {ρ : ℕ → V} (hρ : game.IsPlay G ρ)
    (hagree : ∀ i, ρ i ∈ game.attractor p S G → ρ i ∉ S →
      game.owner (ρ i) = p → ρ (i + 1) = game.attrPosStrategy p S G hG (ρ i))
    {k : ℕ} (hk : ρ k ∈ game.attractor p S G) :
    ∃ j ≥ k, ρ j ∈ S ∧ ∀ t, k ≤ t → t ≤ j → ρ t ∈ game.attractor p S G := by
  suffices h : ∀ r k, ρ k ∈ game.attractor p S G → game.attrRank p S G (ρ k) ≤ r →
      ∃ j ≥ k, ρ j ∈ S ∧ ∀ t, k ≤ t → t ≤ j → ρ t ∈ game.attractor p S G by
    exact h (game.attrRank p S G (ρ k)) k hk le_rfl
  intro r
  induction r with
  | zero =>
    intro k hk hr
    have h0 : game.attrRank p S G (ρ k) = 0 := by omega
    have hmemS : ρ k ∈ S := (Finset.mem_inter.mp ((game.attrRank_eq_zero_iff hk).mp h0)).1
    exact ⟨k, le_rfl, hmemS, fun t ht₁ ht₂ ↦ by rwa [show t = k by omega]⟩
  | succ r ih =>
    intro k hk hr
    by_cases hS : ρ k ∈ S
    · exact ⟨k, le_rfl, hS, fun t ht₁ ht₂ ↦ by rwa [show t = k by omega]⟩
    · have ⟨hnextA, hnextR⟩ := game.attrPosStrategy_step_rank hG hk hS (hρ.mem (k + 1)) (hρ.adj k)
        (hagree k hk hS)
      obtain ⟨j, hj, hjS, hstay⟩ := ih (k + 1) hnextA (by omega)
      refine ⟨j, by omega, hjS, fun t ht₁ ht₂ ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le ht₁ with rfl | hlt
      · exact hk
      · exact hstay t (by omega) ht₂

/-- Game-theoretic characterization of `attractor` (`main.tex:170-171`): `v ∈ Attr_p(S, G)` iff
player `p` has a strategy from `v` in `G` whose agreeing plays all reach `S`. -/
theorem mem_attractor_iff_exists_strategy {p : Player} {S G : Finset V}
    (hG : game.IsSubgame G) (hSG : S ⊆ G) {v : V} :
    v ∈ game.attractor p S G ↔
      v ∈ G ∧ ∃ σ, game.IsStrategy p G v σ ∧
        ∀ ρ, game.AgreesWithPlay p G v σ ρ → ∃ i, ρ i ∈ S := by
  constructor
  · intro hvA
    refine ⟨game.attractor_subset p S G hvA, fun hist ↦ game.attrPosStrategy p S G hG
      (hist.getLastD v), ?_, ?_⟩
    · rw [game.isStrategy_iff]
      intro hist hpath _
      have hlast : hist.getLastD v = hist.getLast hpath.ne_nil :=
        getLastD_eq_getLast hpath.ne_nil v
      rw [hlast]
      exact game.attrPosStrategy_spec hG (hpath.mem _ (List.getLast_mem hpath.ne_nil))
    · intro ρ hρ
      have hagree : ∀ i, ρ i ∈ game.attractor p S G → ρ i ∉ S →
          game.owner (ρ i) = p → ρ (i + 1) = game.attrPosStrategy p S G hG (ρ i) := by
        intro i _ _ ho
        have h := hρ.step i ho
        rw [getLastD_eq_getLast (playPrefix_ne_nil ρ i), playPrefix_getLast] at h
        exact h
      obtain ⟨j, _, hjS, _⟩ :=
        game.attrPosStrategy_reaches hG hρ.isPlay hagree (hρ.start.symm ▸ hvA)
      exact ⟨j, hjS⟩
  · rintro ⟨hvG, σ, hσ, hreach⟩
    by_contra hvA
    classical
    set C := G \ game.attractor p S G
    have hC_closed : game.IsClosed p.opponent G C := game.isClosed_sdiff_attractor p S G
    obtain ⟨hCG, hselfC, hoppC⟩ := game.isClosed_iff.mp hC_closed
    let τ : List V → V := fun hist ↦
      if hne : hist = [] then v
      else if hmem : hist.getLast hne ∈ C ∧ game.owner (hist.getLast hne) = p.opponent then
        (hselfC _ hmem.1 hmem.2).choose
      else if hmemG : hist.getLast hne ∈ G then (hG.exists_succ hmemG).choose else v
    have hτ : game.IsStrategy p.opponent G v τ := by
      rw [game.isStrategy_iff]
      intro hist hpath ho
      simp only [τ, hpath.ne_nil, dite_false]
      split_ifs with hmem hmemG
      · exact ⟨hCG (hselfC _ hmem.1 hmem.2).choose_spec.1,
          (hselfC _ hmem.1 hmem.2).choose_spec.2⟩
      · exact (hG.exists_succ hmemG).choose_spec
      · exact (hmemG (hpath.mem _ (List.getLast_mem hpath.ne_nil))).elim
    obtain ⟨ρ, hρσ, hρτ⟩ := game.exists_joint_play hvG hσ hτ
    have hstayC : ∀ i, ρ i ∈ C := by
      intro i
      induction i with
      | zero =>
        rw [hρσ.start]
        exact Finset.mem_sdiff.mpr ⟨hvG, hvA⟩
      | succ i ih =>
        rcases Player.eq_or_eq_opponent p (game.owner (ρ i)) with ho | ho
        · exact hoppC (ρ i) ih (by rw [Player.opponent_opponent]; exact ho)
            (ρ (i + 1)) (hρσ.isPlay.mem (i + 1)) (hρσ.isPlay.adj i)
        · have hstep := hρτ.step i ho
          simp only [τ, playPrefix_ne_nil, dite_false, playPrefix_getLast, ih, ho, and_self,
            dite_true] at hstep
          rw [hstep]
          exact (hselfC (ρ i) ih ho).choose_spec.1
    obtain ⟨i, hiS⟩ := hreach ρ hρσ
    have hiA : ρ i ∈ game.attractor p S G := game.subset_attractor hSG hiS
    exact (Finset.mem_sdiff.mp (hstayC i)).2 hiA

end AttractorAPI

/-! ### Linear-Time Worklist Attractor Algorithm (`main.tex:408-409, 601-602`) -/

section WorklistAttractor

variable [Fintype V] [DecidableEq V] [DecidableRel game.graph.Adj]

/-- Out-neighbors of `v` inside subgame `G`. -/
def outNeighborsIn (G : Finset V) (v : V) : Finset V :=
  G.filter (fun w ↦ game.graph.Adj v w)

/-- In-neighbors of `w` inside subgame `G`. -/
def inNeighborsIn (G : Finset V) (w : V) : Finset V :=
  G.filter (fun v ↦ game.graph.Adj v w)

omit [DecidableEq V] in
/-- Sum of in-degrees inside any subset `G` is at most `game.edgeCount`. -/
theorem sum_inNeighborsIn_le_edgeCount (G : Finset V) :
    ∑ w ∈ G, (game.inNeighborsIn G w).card ≤ game.edgeCount := by
  have h1 : ∑ w ∈ G, (game.inNeighborsIn G w).card =
      ∑ v ∈ G, (game.outNeighborsIn G v).card := by
    simp only [inNeighborsIn, outNeighborsIn, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [h1, game.edgeCount_eq_sum]
  calc
    ∑ v ∈ G, (game.outNeighborsIn G v).card
        ≤ ∑ v ∈ G, (Finset.univ.filter (fun w ↦ game.graph.Adj v w)).card := by
          apply Finset.sum_le_sum
          intro v _
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ G))
    _ ≤ ∑ v : V, (Finset.univ.filter (fun w ↦ game.graph.Adj v w)).card := by
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

/-- State of the backward-BFS worklist attractor computation:
`processed` vertices have had their incoming edges scanned, `attr` is the current attractor set
(containing `processed`), `remDeg v` counts remaining out-neighbors of `v` in `G \ processed`,
and `steps` counts primitive vertex/edge inspections. -/
structure WorklistState (V : Type*) where
  /-- Vertices already popped and scanned. -/
  processed : Finset V
  /-- Current attractor set (queue = `attr \ processed`). -/
  attr : Finset V
  /-- Remaining out-degree of each vertex outside `processed`. -/
  remDeg : V → ℕ
  /-- Cumulative primitive vertex and edge operations. -/
  steps : ℕ

/-- Process one vertex `w` popped from the attractor queue `st.attr \ st.processed`, scanning each
incoming edge `(v, w)` in `G` exactly once. -/
private def worklistPop (p : Player) (G : Finset V) (w : V) (st : WorklistState V) :
    WorklistState V :=
  let preds := game.inNeighborsIn G w
  let newRemDeg : V → ℕ := fun v ↦
    if v ∈ preds then st.remDeg v - 1 else st.remDeg v
  let newlyAdded := preds.filter (fun v ↦
    v ∉ st.attr ∧ (game.owner v = p ∨ (game.owner v = p.opponent ∧ newRemDeg v = 0)))
  { processed := insert w st.processed
    attr := st.attr ∪ newlyAdded
    remDeg := newRemDeg
    steps := st.steps + 1 + preds.card }

/-- Worklist invariant preserved by `worklistPop`. -/
private structure WorklistInv (p : Player) (S G : Finset V) (st : WorklistState V) : Prop where
  processed_sub : st.processed ⊆ st.attr
  attr_sub : st.attr ⊆ game.attractor p S G
  seed_sub : S ∩ G ⊆ st.attr
  remDeg_eq : ∀ v ∈ G, st.remDeg v = (game.outNeighborsIn G v \ st.processed).card
  processed_closed : ∀ v ∈ G \ st.attr,
    (game.owner v = p → ∀ w ∈ st.processed, ¬ game.graph.Adj v w) ∧
    (game.owner v = p.opponent → ∃ w ∈ G \ st.processed, game.graph.Adj v w)
  steps_eq : st.steps =
    (G.card + game.edgeCount) + st.processed.card +
    ∑ w ∈ st.processed, (game.inNeighborsIn G w).card

private theorem worklistPop_inv {p : Player} {S G : Finset V} {st : WorklistState V}
    {w : V} (hinv : game.WorklistInv p S G st) (hwA : w ∈ st.attr) (hwP : w ∉ st.processed) :
    game.WorklistInv p S G (game.worklistPop p G w st) := by
  have hwG : w ∈ G := game.attractor_subset p S G (hinv.attr_sub hwA)
  set preds := game.inNeighborsIn G w
  set newRemDeg : V → ℕ := fun v ↦ if v ∈ preds then st.remDeg v - 1 else st.remDeg v
  set newlyAdded := preds.filter (fun v ↦
    v ∉ st.attr ∧ (game.owner v = p ∨ (game.owner v = p.opponent ∧ newRemDeg v = 0)))
  have hrem_new :
      ∀ v ∈ G, newRemDeg v = (game.outNeighborsIn G v \ insert w st.processed).card := by
    intro v hvG
    have hprev := hinv.remDeg_eq v hvG
    by_cases hv : v ∈ preds
    · simp only [newRemDeg, hv, ite_true, hprev]
      have hadj : game.graph.Adj v w := (Finset.mem_filter.mp hv).2
      have hw_in : w ∈ game.outNeighborsIn G v \ st.processed :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwG, hadj⟩, hwP⟩
      have hsdiff : game.outNeighborsIn G v \ insert w st.processed =
          (game.outNeighborsIn G v \ st.processed).erase w := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      rw [hsdiff, Finset.card_erase_of_mem hw_in]
    · simp only [newRemDeg, hv, ite_false, hprev]
      have hnot : w ∉ game.outNeighborsIn G v := by
        intro hwout
        exact hv (Finset.mem_filter.mpr ⟨hvG, (Finset.mem_filter.mp hwout).2⟩)
      congr 1
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hu1, hu2⟩
        refine ⟨hu1, fun h ↦ hnot (h ▸ hu1), hu2⟩
      · rintro ⟨hu1, _, hu2⟩
        exact ⟨hu1, hu2⟩
  refine ⟨?_, ?_, ?_, hrem_new, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huP
    · exact Finset.mem_union_left _ hwA
    · exact Finset.mem_union_left _ (hinv.processed_sub huP)
  · apply Finset.union_subset hinv.attr_sub
    intro v hv
    obtain ⟨hvP, _, hcond⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvG, hadj⟩ := Finset.mem_filter.mp hvP
    rw [← game.attrStep_attractor p S G, game.mem_attrStep_iff]
    refine Or.inr ⟨hvG, ?_⟩
    rcases hcond with ho | ⟨ho, hdeg0⟩
    · exact Or.inl ⟨ho, w, hinv.attr_sub hwA, hadj⟩
    · refine Or.inr ⟨ho, fun u huG hadju ↦ ?_⟩
      change newRemDeg v = 0 at hdeg0
      rw [hrem_new v hvG, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hdeg0
      have hu_in : u ∈ insert w st.processed :=
        hdeg0 (Finset.mem_filter.mpr ⟨huG, hadju⟩)
      rcases Finset.mem_insert.mp hu_in with rfl | huP
      · exact hinv.attr_sub hwA
      · exact hinv.attr_sub (hinv.processed_sub huP)
  · exact hinv.seed_sub.trans Finset.subset_union_left
  · intro v hv
    obtain ⟨hvG, hvNot⟩ := Finset.mem_sdiff.mp hv
    have hvNotAttr : v ∉ st.attr := fun h ↦ hvNot (Finset.mem_union_left _ h)
    have hvNotNew : v ∉ newlyAdded := fun h ↦ hvNot (Finset.mem_union_right _ h)
    have hprev := hinv.processed_closed v (Finset.mem_sdiff.mpr ⟨hvG, hvNotAttr⟩)
    refine ⟨fun ho u hu hadj ↦ ?_, fun ho ↦ ?_⟩
    · rcases Finset.mem_insert.mp hu with rfl | huP
      · exact hvNotNew (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hvG, hadj⟩, hvNotAttr, Or.inl ho⟩)
      · exact hprev.1 ho u huP hadj
    · have hne0 : newRemDeg v ≠ 0 := by
        intro h0
        by_cases hvp : v ∈ preds
        · exact hvNotNew (Finset.mem_filter.mpr ⟨hvp, hvNotAttr, Or.inr ⟨ho, h0⟩⟩)
        · have heq : newRemDeg v = st.remDeg v := by simp [newRemDeg, hvp]
          rw [heq, hinv.remDeg_eq v hvG, Finset.card_eq_zero,
            Finset.sdiff_eq_empty_iff_subset] at h0
          obtain ⟨u, hu, hadju⟩ := hprev.2 ho
          obtain ⟨huG, huP⟩ := Finset.mem_sdiff.mp hu
          exact huP (h0 (Finset.mem_filter.mpr ⟨huG, hadju⟩))
      rw [hrem_new v hvG] at hne0
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      obtain ⟨huOut, huNotP⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨huG, hadju⟩ := Finset.mem_filter.mp huOut
      exact ⟨u, Finset.mem_sdiff.mpr ⟨huG, huNotP⟩, hadju⟩
  · dsimp only [worklistPop]
    rw [hinv.steps_eq, Finset.card_insert_of_notMem hwP, Finset.sum_insert hwP]
    omega

/-- Run the worklist loop until `(st.attr ∩ G) \ st.processed = ∅`. -/
private noncomputable def worklistLoop (p : Player) (G : Finset V) (st : WorklistState V) :
    WorklistState V :=
  if h : ((st.attr ∩ G) \ st.processed).Nonempty then
    let w := h.choose
    worklistLoop p G (game.worklistPop p G w st)
  else st
termination_by (G \ st.processed).card
decreasing_by
  have hw := h.choose_spec
  obtain ⟨hwAG, hwP⟩ := Finset.mem_sdiff.mp hw
  have hwG : h.choose ∈ G := (Finset.mem_inter.mp hwAG).2
  have hsub : G \ insert h.choose st.processed ⊂ G \ st.processed := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _), fun heq ↦ ?_⟩
    have hmem : h.choose ∈ G \ st.processed := Finset.mem_sdiff.mpr ⟨hwG, hwP⟩
    rw [← heq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self _ _)
  exact Finset.card_lt_card hsub

private theorem worklistLoop_inv {p : Player} {S G : Finset V} {st : WorklistState V}
    (hinv : game.WorklistInv p S G st) :
    let fin := game.worklistLoop p G st
    game.WorklistInv p S G fin ∧ fin.attr = fin.processed := by
  unfold worklistLoop
  split_ifs with h
  · set w := h.choose
    have hw := h.choose_spec
    obtain ⟨hwAG, hwP⟩ := Finset.mem_sdiff.mp hw
    have hwA : w ∈ st.attr := (Finset.mem_inter.mp hwAG).1
    exact worklistLoop_inv (game.worklistPop_inv hinv hwA hwP)
  · refine ⟨hinv, Finset.Subset.antisymm ?_ hinv.processed_sub⟩
    intro v hvA
    by_contra hvP
    have hvG : v ∈ G := game.attractor_subset p S G (hinv.attr_sub hvA)
    exact h ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvA, hvG⟩, hvP⟩⟩
termination_by (G \ st.processed).card
decreasing_by
  have hw := h.choose_spec
  obtain ⟨hwAG, hwP⟩ := Finset.mem_sdiff.mp hw
  have hwG : h.choose ∈ G := (Finset.mem_inter.mp hwAG).2
  have hsub : G \ insert h.choose st.processed ⊂ G \ st.processed := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _), fun heq ↦ ?_⟩
    have hmem : h.choose ∈ G \ st.processed := Finset.mem_sdiff.mpr ⟨hwG, hwP⟩
    rw [← heq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self _ _)
  exact Finset.card_lt_card hsub

/-- Initial worklist state for computing `Attr_p(S, G)` (scanning `G` and all edges once to
initialize out-degrees `remDeg`). -/
private def worklistInit (S G : Finset V) : WorklistState V :=
  { processed := ∅
    attr := S ∩ G
    remDeg := fun v ↦ (game.outNeighborsIn G v).card
    steps := G.card + game.edgeCount }

private theorem worklistInit_inv {p : Player} {S G : Finset V} (hG : game.IsSubgame G) :
    game.WorklistInv p S G (game.worklistInit S G) := by
  refine ⟨Finset.empty_subset _, game.inter_subset_attractor p S G, Finset.Subset.rfl, ?_, ?_, ?_⟩
  · intro v _; simp [worklistInit]
  · intro v hv
    have hvG : v ∈ G := (Finset.mem_sdiff.mp hv).1
    refine ⟨fun _ w hw _ ↦ (Finset.notMem_empty w hw).elim, fun _ ↦ ?_⟩
    obtain ⟨w, hwG, hadj⟩ := hG.exists_succ hvG
    exact ⟨w, Finset.mem_sdiff.mpr ⟨hwG, Finset.notMem_empty w⟩, hadj⟩
  · simp [worklistInit]

/-- Final state of the linear-time backward-BFS worklist attractor algorithm
(`main.tex:408-409`). -/
noncomputable def runWorklistAttractor (p : Player) (S G : Finset V) : WorklistState V :=
  game.worklistLoop p G (game.worklistInit S G)

/-- Output vertex set of the linear-time worklist attractor algorithm. -/
noncomputable def worklistAttractor (p : Player) (S G : Finset V) : Finset V :=
  (game.runWorklistAttractor p S G).attr

/-- Total primitive vertex/edge operations executed by `worklistAttractor p S G`. -/
noncomputable def worklistAttractorSteps (p : Player) (S G : Finset V) : ℕ :=
  (game.runWorklistAttractor p S G).steps

/-- Exactness: on any valid subgame `G`, the linear-time worklist attractor computes the exact
attractor `attractor p S G`. -/
theorem worklistAttractor_eq_attractor {p : Player} {S G : Finset V} (hG : game.IsSubgame G) :
    game.worklistAttractor p S G = game.attractor p S G := by
  obtain ⟨hinv, heq⟩ := game.worklistLoop_inv (game.worklistInit_inv (p := p) (S := S) hG)
  unfold worklistAttractor runWorklistAttractor
  apply Finset.Subset.antisymm hinv.attr_sub
  apply game.attractor_subset_of_attrStep_subset hinv.seed_sub
  intro v hv
  rw [game.mem_attrStep_iff] at hv
  rcases hv with hvA | ⟨hvG, hcond⟩
  · exact hvA
  · by_contra hvNot
    have hcl := hinv.processed_closed v (Finset.mem_sdiff.mpr ⟨hvG, hvNot⟩)
    rcases hcond with ⟨ho, w, hwA, hadj⟩ | ⟨ho, hall⟩
    · rw [heq] at hwA
      exact hcl.1 ho w hwA hadj
    · obtain ⟨w, hw, hadj⟩ := hcl.2 ho
      obtain ⟨hwG, hwP⟩ := Finset.mem_sdiff.mp hw
      have hwA := hall w hwG hadj
      rw [heq] at hwA
      exact hwP hwA

/-- Linear-time complexity (`main.tex:408-409, 601-602`): each worklist attractor execution on a
subgame `G` performs at most `4 * game.edgeCount` primitive vertex and edge operations. -/
theorem worklistAttractorSteps_le {p : Player} {S G : Finset V} (hG : game.IsSubgame G) :
    game.worklistAttractorSteps p S G ≤ 4 * game.edgeCount := by
  obtain ⟨hinv, _⟩ := game.worklistLoop_inv (game.worklistInit_inv (p := p) (S := S) hG)
  unfold worklistAttractorSteps runWorklistAttractor
  rw [hinv.steps_eq]
  have hproc_sub_G : (game.worklistLoop p G (game.worklistInit S G)).processed ⊆ G :=
    (hinv.processed_sub.trans hinv.attr_sub).trans (game.attractor_subset p S G)
  have hG_le_V : G.card ≤ Fintype.card V := Finset.card_le_univ G
  have hproc_le_V :
      (game.worklistLoop p G (game.worklistInit S G)).processed.card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have hV_le_m : Fintype.card V ≤ game.edgeCount := game.card_le_edgeCount
  have hsum_le :
      ∑ w ∈ (game.worklistLoop p G (game.worklistInit S G)).processed,
        (game.inNeighborsIn G w).card ≤ game.edgeCount := by
    calc
      ∑ w ∈ (game.worklistLoop p G (game.worklistInit S G)).processed,
          (game.inNeighborsIn G w).card
          ≤ ∑ w ∈ G, (game.inNeighborsIn G w).card :=
            Finset.sum_le_sum_of_subset hproc_sub_G
      _ ≤ game.edgeCount := game.sum_inNeighborsIn_le_edgeCount G
  omega

end WorklistAttractor

end ParityGame

end Papers.arxiv_2104_09717
