module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bisping, Luisa Montanari, "A Game
   Characterization for Contrasimilarity", arXiv:2108.10492, https://arxiv.org/abs/2108.10492,
   DOI: https://doi.org/10.4204/EPTCS.339.5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10492.Contrasimulation
public import Papers.arxiv_2108_10492.SimpleGame

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sum

/-!
# The Contrasimulation Games and Correctness Characterization

This module formalizes Section 3.2 (`\label{subsec:the-contrasim-game}`, Definition 8
`\label{def:contrasim-set-game}`), the basic word game of Section 3.1 (`\label{fig:basic_game}`,
`Basic_Contrasim_Game.winning_strategy_in_basic_game_iff_contrasim`), and all of Section 4
(`\label{sec:contrasim-game-correctness}`: Lemmas `\label{succs in play}`, `R_is_in_F_of_R`,
Definition 10 `f_C`, Lemmas `\label{f retains zwischenrel}`,
and the main Theorem `winning_strategy_in_set_game_iff_contrasim`) of Bisping & Montanari,
*A Game Characterization for Contrasimilarity* (`arXiv:2108.10492`).

## Main definitions

- `BasicGamePos`, `BasicGameMove`, `basicContrasimGame`: schematic basic word-based
  contrasimulation game (Section 3.1, Figure 3).
- `SetGamePos`, `SetGameMove`, `contrasimSetGame`: the contrasimulation set game `G_C`
  (Definition 8).
- `contrasimF` and `contrasimLift`: the closure operator `F` and lifted contrasimulation
  preorder `C` (Section 4.2).
- `IsContrasimStrategy` and `contrasimStrategy`: defender strategies `f_C` derived from `F(C)`
  (Definition 10, `strategy_from_F_of_C`).

## Main results

- `defenderWins_basicContrasimGame_iff_contrasimPreorder`: correctness of the basic word game.
- `finite_setGamePos`: `SetGamePos` is finite for finite-state, finite-action LTSs (Section 3.2).
- `word_challenge_building`: Lemma `\label{succs in play}` (`def_sim_pos_with_prefix_in_play`).
- `contrasimSetGame_sound`: Lemma `\label{soundness_menge}` (`set_contrasim_game_sound`).
- `subset_contrasimF`: `R ⊆ F(R)` (`R_is_in_F_of_R`).
- `contrasimF_action_succ` and `contrasimF_tau_succ`: Lemma `\label{F of C action or tau succ}`.
- `contrasimStrategy_retains_F`: Lemma `\label{f retains zwischenrel}`.
- `contrasimSetGame_complete`: Lemma `\label{set game complete}`.
- `defenderWins_contrasimSetGame_iff_contrasimPreorder`: Main Theorem
  (`winning_strategy_in_set_game_iff_contrasim`).
-/

public section

namespace Papers.arxiv_2108_10492

open Cslib Cslib.LTS

universe u v

/-! ## Basic Word-Based Contrasimulation Game (Section 3.1, Figure 3) -/

/-- Positions of the basic word-based contrasimulation game (Section 3.1, Figure 3). -/
inductive BasicGamePos (State : Type u) (Label : Type v) [HasTau Label] where
  /-- Attacker position `(p, q)_a`. -/
  | attacker (p q : State)
  /-- Defender position `(w, p', q)_d` after an attacker word challenge `p =w=> p'`. -/
  | defender (w : List (VisibleAction Label)) (p' q : State)

section BasicGame

variable {State : Type u} {Label : Type v} [HasTau Label]

/-- Legal moves of the basic word-based contrasimulation game (Section 3.1, Figure 3). -/
inductive BasicGameMove (lts : LTS State Label) :
    BasicGamePos State Label → BasicGamePos State Label → Prop where
  /-- Attacker challenges `(p, q)_a ↣ (w, p', q)_d` whenever `p =w=> p'`. -/
  | challenge {p q p' : State} {w : List (VisibleAction Label)}
      (hw : WeakWordStep lts p w p') :
      BasicGameMove lts (.attacker p q) (.defender w p' q)
  /-- Defender answers `(w, p', q)_d ↣ (q', p')_a` whenever `q =w=> q'`. -/
  | answer {w : List (VisibleAction Label)} {p' q q' : State}
      (hw : WeakWordStep lts q w q') :
      BasicGameMove lts (.defender w p' q) (.attacker q' p')

/-- The basic word-based contrasimulation game (Section 3.1, Figure 3). -/
def basicContrasimGame (lts : LTS State Label) : SimpleGame (BasicGamePos State Label) where
  isDefender
    | .attacker _ _ => False
    | .defender _ _ _ => True
  move := BasicGameMove lts

/-- Correctness of the basic word-based contrasimulation game
(Section 3.1, `Basic_Contrasim_Game.winning_strategy_in_basic_game_iff_contrasim`):
the defender wins the basic game from `(p₀, q₀)_a` if and only if `p₀ ⪯_C q₀`. -/
theorem defenderWins_basicContrasimGame_iff_contrasimPreorder {lts : LTS State Label}
    {p₀ q₀ : State} :
    (basicContrasimGame lts).DefenderWins (.attacker p₀ q₀) ↔ ContrasimPreorder lts p₀ q₀ := by
  classical
  constructor
  · intro hdw
    obtain ⟨f, hwin⟩ := SimpleGame.defenderWins_iff.mp hdw
    let R : State → State → Prop := fun p q ↦
      (basicContrasimGame lts).ReachableConsistent f (.attacker p₀ q₀) (.attacker p q)
    refine ContrasimPreorder.mk R
      ((basicContrasimGame lts).reachableConsistent_refl f (.attacker p₀ q₀))
      (isContrasimulation_iff.mpr ?_)
    intro p q hreach w p' hp'
    obtain ⟨path, hp, hc, hne, hlast⟩ := SimpleGame.reachableConsistent_iff.mp hreach
    have hatt : ¬(basicContrasimGame lts).isDefender (path.getLast hne) := by
      rw [hlast]; exact id
    have hmv₁ : (basicContrasimGame lts).move (path.getLast hne) (.defender w p' q) := by
      rw [hlast]; exact .challenge hp'
    let path₁ := path ++ [.defender w p' q]
    have hp₁ : (basicContrasimGame lts).IsFinitePlay (.attacker p₀ q₀) path₁ :=
      hp.concat hne hmv₁
    have hc₁ : (basicContrasimGame lts).IsFiniteConsistent f path₁ :=
      hc.concat_attacker hne hatt
    have hne₁ : path₁ ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hlast₁ : path₁.getLast hne₁ = .defender w p' q := List.getLast_append_singleton _
    have hnot_stuck : ¬(basicContrasimGame lts).IsStuck (.defender w p' q) :=
      hwin.not_stuck_of_reachable (SimpleGame.ReachableConsistent.mk path₁ hp₁ hc₁ hne₁ hlast₁)
        trivial
    cases hf₁ : f path₁ with
    | some nxt =>
      obtain ⟨_, _, hmv₂⟩ := hwin.isStrategy.valid hf₁
      rw [hlast₁] at hmv₂
      cases hmv₂ with
      | answer hq' =>
        have hp₂ := hp₁.concat hne₁ (by rw [hlast₁]; exact .answer hq')
        have hc₂ := hc₁.concat_defender (fun x hx ↦ Option.some.inj (hx.symm.trans hf₁).symm)
        exact ⟨_, hq', SimpleGame.ReachableConsistent.mk (path₁ ++ [.attacker _ p']) hp₂ hc₂
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          (List.getLast_append_singleton _)⟩
    | none =>
      have hex : ∃ nxt, (basicContrasimGame lts).move (.defender w p' q) nxt := by
        by_contra hnone
        push Not at hnone
        exact hnot_stuck (SimpleGame.isStuck_iff.mpr hnone)
      obtain ⟨nxt, hmv₂⟩ := hex
      cases hmv₂ with
      | answer hq' =>
        rename_i q'
        have hp₂ := hp₁.concat hne₁ (by rw [hlast₁]; exact .answer hq')
        have hc₂ := hc₁.concat_defender (next := .attacker q' p')
          (fun _ hx ↦ by rw [hf₁] at hx; cases hx)
        exact ⟨q', hq', SimpleGame.ReachableConsistent.mk (path₁ ++ [.attacker q' p']) hp₂ hc₂
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          (List.getLast_append_singleton _)⟩
  · intro hpre
    let f : List (BasicGamePos State Label) → Option (BasicGamePos State Label) := fun pref ↦
      match pref.getLast? with
      | some (.defender w p' q) =>
        if h : ∃ q', WeakWordStep lts q w q' ∧ ContrasimPreorder lts q' p' then
          some (.attacker (Classical.choose h) p')
        else none
      | _ => none
    refine SimpleGame.DefenderWins.mk (f := f) (SimpleGame.IsDefenderWinningStrategy.mk
      (SimpleGame.isDefenderStrategy_iff.mpr ?_) ?_)
    · intro pref nxt hfn
      cases hlast : pref.getLast? with
      | none => simp [f, hlast] at hfn
      | some pos =>
        have hne : pref ≠ [] := by intro h; simp [h] at hlast
        have hgl : pref.getLast hne = pos := by
          rw [List.getLast?_eq_some_getLast hne] at hlast
          exact Option.some.inj hlast
        cases pos with
        | attacker p q => simp [f, hlast] at hfn
        | defender w p' q =>
          simp only [f, hlast] at hfn
          split_ifs at hfn with hex
          simp only [Option.some.injEq] at hfn
          subst hfn
          exact ⟨hne, hgl ▸ trivial, hgl ▸ .answer (Classical.choose_spec hex).1⟩
    · intro path hp hc hne ⟨hdef, hstuck⟩
      have hinv : ∀ i (hi : i < path.length),
          match path[i] with
          | .attacker p q => ContrasimPreorder lts p q
          | .defender w p' q => ∃ p, ContrasimPreorder lts p q ∧ WeakWordStep lts p w p' := by
        intro i
        induction i with
        | zero =>
          intro hi
          rw [hp.getElem_zero]
          exact hpre
        | succ i ih =>
          intro hi
          have hprev := ih (by omega)
          have hmv := hp.step i hi
          cases hpi : path[i] with
          | attacker p q =>
            rw [hpi] at hprev hmv
            generalize hnxt : path[i + 1]'hi = nxtPos at hmv ⊢
            cases hmv with
            | challenge hw => exact ⟨p, hprev, hw⟩
          | defender w p' q =>
            rw [hpi] at hprev hmv
            obtain ⟨p, hpq, hpw⟩ := hprev
            have hex : ∃ q', WeakWordStep lts q w q' ∧ ContrasimPreorder lts q' p' :=
              (ContrasimPreorder.isContrasimulation lts).step hpq w p' hpw
            have hne_t : path.take (i + 1) ≠ [] := by
              intro h
              have := congrArg List.length h
              simp only [List.length_take, List.length_nil] at this
              omega
            have hlast_t : (path.take (i + 1)).getLast? = some (.defender w p' q) := by
              rw [List.getLast?_eq_some_getLast hne_t, List.getLast_eq_getElem, List.getElem_take]
              have hlen : (path.take (i + 1)).length - 1 = i := by
                rw [List.length_take, Nat.min_eq_left (by omega)]
                omega
              simp only [hlen, hpi]
            have hf_eq : f (path.take (i + 1)) = some (.attacker (Classical.choose hex) p') := by
              dsimp only [f]
              rw [hlast_t]
              dsimp only
              split_ifs
              rfl
            have hstep := hc.step i hi (by rw [hpi]; trivial)
              (.attacker (Classical.choose hex) p') hf_eq
            rw [hstep]
            exact (Classical.choose_spec hex).2
      have hlast_inv := hinv (path.length - 1)
        (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)
      rw [← List.getLast_eq_getElem hne] at hlast_inv
      cases hgl : path.getLast hne with
      | attacker _ _ =>
        rw [hgl] at hdef
        exact hdef
      | defender w p' q =>
        rw [hgl] at hlast_inv hstuck
        obtain ⟨p, hpq, hpw⟩ := hlast_inv
        obtain ⟨q', hqw, _⟩ := (ContrasimPreorder.isContrasimulation lts).step hpq w p' hpw
        exact hstuck.not_move (.answer hqw)

end BasicGame

/-! ## The Contrasimulation Set Game `G_C` (Section 3.2, Definition 8) -/

/-- Positions of the contrasimulation set game `G_C`
(Definition 8). -/
inductive SetGamePos (State : Type u) (Label : Type v) [HasTau Label] where
  /-- Attacker position `(p, Q)_a ∈ G_a`. -/
  | attacker (p : State) (Q : Set State)
  /-- Defender simulation position `Sim(a, p, Q)_d ∈ G_d` for a visible action `a ∈ Act`. -/
  | sim (a : VisibleAction Label) (p : State) (Q : Set State)
  /-- Defender swapping position `Swap(p, Q)_d ∈ G_d`. -/
  | swap (p : State) (Q : Set State)

section SetGame

variable {State : Type u} {Label : Type v} [HasTau Label]

/-- Legal moves of the contrasimulation set game `G_C`
(Definition 8). -/
inductive SetGameMove (lts : LTS State Label) :
    SetGamePos State Label → SetGamePos State Label → Prop where
  /-- Simulation challenge: `(p, Q)_a ↣ Sim(a, p', Q)_d` if `p =a=>▷ p'`. -/
  | simChallenge {p p' : State} {Q : Set State} {a : VisibleAction Label}
      (hd : DelayStep lts p a.1 p') :
      SetGameMove lts (.attacker p Q) (.sim a p' Q)
  /-- Swap challenge: `(p, Q)_a ↣ Swap(p', Q)_d` if `p ⇒ p'`. -/
  | swapChallenge {p p' : State} {Q : Set State} (hτ : lts.τSTr p p') :
      SetGameMove lts (.attacker p Q) (.swap p' Q)
  /-- Simulation answer: `Sim(a, p', Q)_d ↣ (p', Q')_a` if `Q =a=>▷ Q'`. -/
  | simAnswer {a : VisibleAction Label} {p' : State} {Q Q' : Set State}
      (hset : SetDelayStep lts Q a.1 Q') :
      SetGameMove lts (.sim a p' Q) (.attacker p' Q')
  /-- Swap answer: `Swap(p', Q)_d ↣ (q', {p'})_a` if `Q ⇒ q'`. -/
  | swapAnswer {p' q' : State} {Q : Set State} (hτ : q' ∈ lts.τClosure Q) :
      SetGameMove lts (.swap p' Q) (.attacker q' {p'})

/-- The contrasimulation set game `G_C` for an LTS `lts`
(Definition 8, `Contrasim_Set_Game.c_set_game`). -/
def contrasimSetGame (lts : LTS State Label) : SimpleGame (SetGamePos State Label) where
  isDefender
    | .attacker _ _ => False
    | .sim _ _ _ => True
    | .swap _ _ => True
  move := SetGameMove lts

/-- For any finite-state, finite-action LTS, the contrasimulation set game has finitely many
positions (Section 3.2). -/
theorem finite_setGamePos [Finite State] [Finite Label] :
    Finite (SetGamePos State Label) := by
  classical
  have : Fintype State := Fintype.ofFinite State
  have : Fintype Label := Fintype.ofFinite Label
  let e : SetGamePos State Label ≃
      (State × Set State) ⊕ ((VisibleAction Label × State × Set State) ⊕ (State × Set State)) :=
    { toFun
        | .attacker p Q => Sum.inl (p, Q)
        | .sim a p Q => Sum.inr (Sum.inl (a, p, Q))
        | .swap p Q => Sum.inr (Sum.inr (p, Q))
      invFun
        | Sum.inl (p, Q) => .attacker p Q
        | Sum.inr (Sum.inl (a, p, Q)) => .sim a p Q
        | Sum.inr (Sum.inr (p, Q)) => .swap p Q
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | (⟨_, _, _⟩ | ⟨_, _⟩) <;> rfl }
  exact Finite.of_equiv _ e.symm

/-! ### Section 4.1: Soundness of the Contrasimulation Game -/

/-- Helper: stepping a consistent finite play past a `Sim(a, p', Q)_d` node uniquely reaches
`(p', delayImage lts Q a.1)_a`. -/
private theorem step_sim_consistent {lts : LTS State Label}
    {f : List (SetGamePos State Label) → Option (SetGamePos State Label)}
    {g₀ : SetGamePos State Label} {a : VisibleAction Label} {p' : State} {Q : Set State}
    (hf : (contrasimSetGame lts).IsDefenderStrategy f)
    (hreach : (contrasimSetGame lts).ReachableConsistent f g₀ (.sim a p' Q)) :
    (contrasimSetGame lts).ReachableConsistent f g₀ (.attacker p' (delayImage lts Q a.1)) := by
  obtain ⟨path, hp, hc, hne, hlast⟩ := SimpleGame.reachableConsistent_iff.mp hreach
  have hmv : (contrasimSetGame lts).move (path.getLast hne)
      (.attacker p' (delayImage lts Q a.1)) := by
    rw [hlast]
    exact .simAnswer (SetDelayStep.refl lts Q a.1)
  have hp' := hp.concat hne hmv
  have hc' : (contrasimSetGame lts).IsFiniteConsistent f
      (path ++ [.attacker p' (delayImage lts Q a.1)]) := by
    refine hc.concat_defender (fun nxt hfnxt ↦ ?_)
    obtain ⟨_, _, hmove⟩ := hf.valid hfnxt
    rw [hlast] at hmove
    cases hmove with
    | simAnswer hset =>
      rw [hset.eq]
  exact SimpleGame.ReachableConsistent.mk
    (path ++ [.attacker p' (delayImage lts Q a.1)]) hp' hc'
    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    (List.getLast_append_singleton _)

/-- Lemma `\label{succs in play}` (Word challenge building,
`Contrasim_Set_Game.def_sim_pos_with_prefix_in_play`):
if `f` is a defender strategy on `G_C[g₀]`, `(p, {q})_a` occurs in a play consistent with `f`,
and `p =(v · wn)=> p'`, then there exist `p₀, p₁` with `p =v=> p₀ =wn=>▷ p₁ ⇒ p'` such that
`Sim(wn, p₁, succs(v, {q}))_d` is reachable in a play consistent with `f`. -/
theorem word_challenge_building {lts : LTS State Label}
    {f : List (SetGamePos State Label) → Option (SetGamePos State Label)}
    {g₀ : SetGamePos State Label} {p q p' : State}
    {v : List (VisibleAction Label)} {wn : VisibleAction Label}
    (hf : (contrasimSetGame lts).IsDefenderStrategy f)
    (hreach : (contrasimSetGame lts).ReachableConsistent f g₀ (.attacker p {q}))
    (hp' : WeakWordStep lts p (v ++ [wn]) p') :
    ∃ p₀ p₁ : State,
      WeakWordStep lts p v p₀ ∧ DelayStep lts p₀ wn.1 p₁ ∧ lts.τSTr p₁ p' ∧
      (contrasimSetGame lts).ReachableConsistent f g₀ (.sim wn p₁ (wordSuccs lts v {q})) := by
  induction v using List.reverseRecOn generalizing wn p' with
  | nil =>
    rw [List.nil_append, weakWordStep_singleton_iff] at hp'
    obtain ⟨p₁, hd, hτ⟩ := sTr_iff_delayStep_τSTr.mp hp'
    obtain ⟨path, hp, hc, hne, hlast⟩ := SimpleGame.reachableConsistent_iff.mp hreach
    have hatt : ¬(contrasimSetGame lts).isDefender (path.getLast hne) := by
      rw [hlast]; exact id
    have hmv : (contrasimSetGame lts).move (path.getLast hne) (.sim wn p₁ {q}) := by
      rw [hlast]; exact .simChallenge hd
    refine ⟨p, p₁, WeakWordStep.refl lts p, hd, hτ, ?_⟩
    rw [wordSuccs_nil]
    exact SimpleGame.ReachableConsistent.mk (path ++ [.sim wn p₁ {q}])
      (hp.concat hne hmv) (hc.concat_attacker hne hatt)
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      (List.getLast_append_singleton _)
  | append_singleton u wprev ih =>
    obtain ⟨pmid, hv, hwn⟩ := weakWordStep_concat_iff.mp hp'
    obtain ⟨p₀, p₀₁, hu, hd_prev, hτ_mid, hreach_sim⟩ := ih hv
    have hreach_att := step_sim_consistent hf hreach_sim
    rw [← wordSuccs_concat] at hreach_att
    have hstr_wn : lts.STr p₀₁ wn.1 p' :=
      STr.comp ((lts.sTr_τSTr_iff).mpr hτ_mid) hwn .refl
    obtain ⟨p₁', hd_wn, hτ_end⟩ := sTr_iff_delayStep_τSTr.mp hstr_wn
    obtain ⟨path, hp, hc, hne, hlast⟩ := SimpleGame.reachableConsistent_iff.mp hreach_att
    have hatt : ¬(contrasimSetGame lts).isDefender (path.getLast hne) := by
      rw [hlast]; exact id
    have hmv : (contrasimSetGame lts).move (path.getLast hne)
        (.sim wn p₁' (wordSuccs lts (u ++ [wprev]) {q})) := by
      rw [hlast]; exact .simChallenge hd_wn
    have hp_v : WeakWordStep lts p (u ++ [wprev]) p₀₁ :=
      weakWordStep_concat_iff.mpr ⟨p₀, hu, hd_prev.to_sTr⟩
    exact ⟨p₀₁, p₁', hp_v, hd_wn, hτ_end,
      SimpleGame.ReachableConsistent.mk
        (path ++ [.sim wn p₁' (wordSuccs lts (u ++ [wprev]) {q})])
        (hp.concat hne hmv) (hc.concat_attacker hne hatt)
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (List.getLast_append_singleton _)⟩

/-- Lemma `\label{soundness_menge}` (Soundness, `Contrasim_Set_Game.set_contrasim_game_sound`):
if `f` is a winning strategy for the defender on `G_C[(p₀, {q₀})_a]`, then `p₀ ⪯_C q₀`. -/
theorem contrasimSetGame_sound {lts : LTS State Label} {p₀ q₀ : State}
    {f : List (SetGamePos State Label) → Option (SetGamePos State Label)}
    (hwin : (contrasimSetGame lts).IsDefenderWinningStrategy (.attacker p₀ {q₀}) f) :
    ContrasimPreorder lts p₀ q₀ := by
  classical
  -- Relation `R` from Section 4.1: `(p₀, q₀)` plus all pairs `(q, p)` appearing at an attacker
  -- position `(q, {p})_a` right after a `Swap(p, Q)_d` node in a play consistent with `f`.
  let R : State → State → Prop := fun p q ↦
    (p = p₀ ∧ q = q₀) ∨
      ∃ (path : List (SetGamePos State Label)) (Q : Set State),
        (contrasimSetGame lts).IsFinitePlay (.attacker p₀ {q₀}) path ∧
        (contrasimSetGame lts).IsFiniteConsistent f path ∧
        ∃ (k : ℕ) (hk : k + 1 < path.length),
          path[k] = .swap q Q ∧ path[k + 1] = .attacker p {q}
  have hreach_of_R : ∀ {p q}, R p q →
      (contrasimSetGame lts).ReachableConsistent f (.attacker p₀ {q₀}) (.attacker p {q}) := by
    rintro p q (⟨hp0, hq0⟩ | ⟨path, Q, hp, hc, k, hk, _, hkp1⟩)
    · rw [hp0, hq0]
      exact (contrasimSetGame lts).reachableConsistent_refl f (.attacker p₀ {q₀})
    · have hne' : path.take (k + 2) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        omega
      refine SimpleGame.ReachableConsistent.mk (path.take (k + 2)) (hp.take hk) (hc.take hk)
        hne' ?_
      rw [List.getLast_eq_getElem, List.getElem_take]
      have hlen : (path.take (k + 2)).length - 1 = k + 1 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
        omega
      simp only [hlen, hkp1]
  -- Helper: from a reachable `Swap(p', Q)_d` position under winning strategy `f`, the defender
  -- can step to `(q', {p'})_a` with `q' ∈ lts.τClosure Q` and `(q', p') ∈ R`.
  have hswap_step : ∀ {p' : State} {Q : Set State},
      (contrasimSetGame lts).ReachableConsistent f (.attacker p₀ {q₀}) (.swap p' Q) →
      ∃ q', q' ∈ lts.τClosure Q ∧ R q' p' := by
    intro p' Q hreach_swap
    have hnot_stuck : ¬(contrasimSetGame lts).IsStuck (.swap p' Q) :=
      hwin.not_stuck_of_reachable hreach_swap trivial
    obtain ⟨path, hp, hc, hne, hlast⟩ := SimpleGame.reachableConsistent_iff.mp hreach_swap
    cases hf_eq : f path with
    | some nxt =>
      obtain ⟨_, _, hmv⟩ := hwin.isStrategy.valid hf_eq
      rw [hlast] at hmv
      cases hmv with
      | swapAnswer hτ =>
        rename_i q'
        have hp' := hp.concat hne (by rw [hlast]; exact .swapAnswer hτ)
        have hc' := hc.concat_defender (fun x hx ↦ Option.some.inj (hx.symm.trans hf_eq).symm)
        refine ⟨q', hτ, Or.inr ⟨path ++ [.attacker q' {p'}], Q, hp', hc',
          path.length - 1, ?_, ?_, ?_⟩⟩
        · rw [List.length_append, List.length_singleton]
          have := List.length_pos_of_ne_nil hne
          omega
        · rw [List.getElem_append_left (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one),
            ← List.getLast_eq_getElem]
          exact hlast
        · have hpos := List.length_pos_of_ne_nil hne
          rw [List.getElem_append_right (by omega)]
          have hidx : path.length - 1 + 1 - path.length = 0 := by omega
          simp only [hidx, List.getElem_singleton]
    | none =>
      have hex : ∃ nxt, (contrasimSetGame lts).move (.swap p' Q) nxt := by
        by_contra hnone
        push Not at hnone
        exact hnot_stuck (SimpleGame.isStuck_iff.mpr hnone)
      obtain ⟨nxt, hmv⟩ := hex
      cases hmv with
      | swapAnswer hτ =>
        rename_i q'
        have hp' := hp.concat hne (by rw [hlast]; exact .swapAnswer hτ)
        have hc' := hc.concat_defender (next := .attacker q' {p'})
          (fun _ hx ↦ by rw [hf_eq] at hx; cases hx)
        refine ⟨q', hτ, Or.inr ⟨path ++ [.attacker q' {p'}], Q, hp', hc',
          path.length - 1, ?_, ?_, ?_⟩⟩
        · rw [List.length_append, List.length_singleton]
          have := List.length_pos_of_ne_nil hne
          omega
        · rw [List.getElem_append_left (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one),
            ← List.getLast_eq_getElem]
          exact hlast
        · have hpos := List.length_pos_of_ne_nil hne
          rw [List.getElem_append_right (by omega)]
          have hidx : path.length - 1 + 1 - path.length = 0 := by omega
          simp only [hidx, List.getElem_singleton]
  refine ContrasimPreorder.mk R (Or.inl ⟨rfl, rfl⟩) (isContrasimulation_iff.mpr ?_)
  intro p q hpq w p' hpw
  have hreach_pq := hreach_of_R hpq
  cases w using List.reverseRecOn with
  | nil =>
    have hτp : lts.τSTr p p' := weakWordStep_nil_iff.mp hpw
    obtain ⟨path, hp, hc, hne, hlast⟩ := SimpleGame.reachableConsistent_iff.mp hreach_pq
    have hatt : ¬(contrasimSetGame lts).isDefender (path.getLast hne) := by
      rw [hlast]; exact id
    have hmv : (contrasimSetGame lts).move (path.getLast hne) (.swap p' {q}) := by
      rw [hlast]; exact .swapChallenge hτp
    have hreach_swap : (contrasimSetGame lts).ReachableConsistent f (.attacker p₀ {q₀})
        (.swap p' {q}) :=
      SimpleGame.ReachableConsistent.mk (path ++ [.swap p' {q}])
        (hp.concat hne hmv) (hc.concat_attacker hne hatt)
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (List.getLast_append_singleton _)
    obtain ⟨q', hq'mem, hr'⟩ := hswap_step hreach_swap
    obtain ⟨q₁, hq₁, hτq⟩ := mem_τClosure_iff.mp hq'mem
    rw [Set.mem_singleton_iff] at hq₁
    subst hq₁
    exact ⟨q', weakWordStep_nil_iff.mpr hτq, hr'⟩
  | append_singleton v wn =>
    obtain ⟨_, p₁, _, _, hτp₁, hreach_sim⟩ :=
      word_challenge_building hwin.isStrategy hreach_pq hpw
    have hreach_att := step_sim_consistent hwin.isStrategy hreach_sim
    rw [← wordSuccs_concat] at hreach_att
    obtain ⟨path, hp, hc, hne, hlast⟩ := SimpleGame.reachableConsistent_iff.mp hreach_att
    have hatt : ¬(contrasimSetGame lts).isDefender (path.getLast hne) := by
      rw [hlast]; exact id
    have hmv : (contrasimSetGame lts).move (path.getLast hne)
        (.swap p' (wordSuccs lts (v ++ [wn]) {q})) := by
      rw [hlast]; exact .swapChallenge hτp₁
    have hreach_swap : (contrasimSetGame lts).ReachableConsistent f (.attacker p₀ {q₀})
        (.swap p' (wordSuccs lts (v ++ [wn]) {q})) :=
      SimpleGame.ReachableConsistent.mk (path ++ [.swap p' (wordSuccs lts (v ++ [wn]) {q})])
        (hp.concat hne hmv) (hc.concat_attacker hne hatt)
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (List.getLast_append_singleton _)
    obtain ⟨q', hq'mem, hr'⟩ := hswap_step hreach_swap
    exact ⟨q', weakWordStep_iff_mem_τClosure_wordSuccs.mpr hq'mem, hr'⟩

/-! ### Section 4.2: Completeness of the Contrasimulation Game -/

/-- Auxiliary closure operator `F : 2^(S × 2^S) → 2^(S × 2^S)`
(Section 4.2, `Contrasimulation.F`):
`F(R) = { (p', succs(w, Q)) | ∃ p, (p, Q) ∈ R ∧ p =w=> p' }`. -/
def contrasimF (lts : LTS State Label) (R : Set (State × Set State)) :
    Set (State × Set State) :=
  { x | ∃ p Q w, (p, Q) ∈ R ∧ WeakWordStep lts p w x.1 ∧ x.2 = wordSuccs lts w Q }

/-- Type-congruent lift `C = { (p, {q}) | p ⪯_C q } ⊆ S × 2^S` of the contrasimulation preorder
(Section 4.2). -/
def contrasimLift (lts : LTS State Label) : Set (State × Set State) :=
  { x | ∃ q, x.2 = {q} ∧ ContrasimPreorder lts x.1 q }

/-- Membership characterization for `contrasimLift` on singleton sets. -/
@[simp]
theorem mem_contrasimLift_singleton_iff {lts : LTS State Label} {p q : State} :
    (p, {q}) ∈ contrasimLift lts ↔ ContrasimPreorder lts p q := by
  constructor
  · rintro ⟨q', hq', hpre⟩
    have heq : q = q' := Set.singleton_eq_singleton_iff.mp hq'
    rwa [heq]
  · intro hpre
    exact ⟨q, rfl, hpre⟩

/-- Lemma `Contrasimulation.R_is_in_F_of_R` (Section 4.2): `R ⊆ F(R)` for every `R ⊆ S × 2^S`. -/
theorem subset_contrasimF (lts : LTS State Label) (R : Set (State × Set State)) :
    R ⊆ contrasimF lts R := by
  rintro ⟨p, Q⟩ hmem
  exact ⟨p, Q, [], hmem, WeakWordStep.refl lts p, (wordSuccs_nil lts Q).symm⟩

/-- First part of Lemma `\label{F of C action or tau succ}`
(`Contrasimulation.F_of_C_guarantees_action_succ`):
if `(p, Q) ∈ F(C)` and `p =a=>▷ p'` for `a ∈ Act`, then there exists `Q' ⊆ S` with
`Q =a=>▷ Q'` and `(p', Q') ∈ F(C)`. -/
theorem contrasimF_action_succ {lts : LTS State Label} {a : VisibleAction Label}
    {p p' : State} {Q : Set State}
    (hFC : (p, Q) ∈ contrasimF lts (contrasimLift lts))
    (hd : DelayStep lts p a.1 p') :
    ∃ Q' : Set State, SetDelayStep lts Q a.1 Q' ∧
      (p', Q') ∈ contrasimF lts (contrasimLift lts) := by
  obtain ⟨p₀, Q₀, w, hC, hpw, hQ⟩ := hFC
  refine ⟨wordSuccs lts (w ++ [a]) Q₀, ?_, ?_⟩
  · rw [setDelayStep_iff, wordSuccs_concat, ← hQ]
  · exact ⟨p₀, Q₀, w ++ [a], hC, weakWordStep_concat_iff.mpr ⟨p, hpw, hd.to_sTr⟩, rfl⟩

/-- Second part of Lemma `\label{F of C action or tau succ}`
(`Contrasimulation.F_of_C_guarantees_tau_succ`):
if `(p, Q) ∈ F(C)` and `p ⇒ p'`, then there exists `q' ∈ S` with `Q ⇒ q'` and
`(q', {p'}) ∈ F(C)`. -/
theorem contrasimF_tau_succ {lts : LTS State Label} {p p' : State} {Q : Set State}
    (hFC : (p, Q) ∈ contrasimF lts (contrasimLift lts))
    (hτ : lts.τSTr p p') :
    ∃ q' : State, q' ∈ lts.τClosure Q ∧
      (q', {p'}) ∈ contrasimF lts (contrasimLift lts) := by
  obtain ⟨p₀, Q₀, w, ⟨q₀, hQ₀, hpre⟩, hpw, hQ⟩ := hFC
  dsimp only at hQ₀ hpre hpw hQ
  have hpw' : WeakWordStep lts p₀ w p' := hpw.of_τSTr_right hτ
  obtain ⟨q', hqw, hq'pre⟩ := (ContrasimPreorder.isContrasimulation lts).step hpre w p' hpw'
  refine ⟨q', ?_, ?_⟩
  · rw [hQ, hQ₀]
    exact weakWordStep_imp_mem_τClosure_wordSuccs hqw
  · exact subset_contrasimF lts (contrasimLift lts)
      (mem_contrasimLift_singleton_iff.mpr hq'pre)

/-- Specification of a positional defender strategy `f_C` derived from `F(C)`
(Definition 10, `Contrasim_Set_Game.strategy_from_F_of_C`). -/
def IsContrasimStrategy (lts : LTS State Label)
    (f : List (SetGamePos State Label) → Option (SetGamePos State Label)) : Prop :=
  (contrasimSetGame lts).IsDefenderStrategy f ∧
  (∀ pref p' Q, pref.getLast? = some (.swap p' Q) →
    (∀ q', (q', {p'}) ∈ contrasimF lts (contrasimLift lts) → q' ∈ lts.τClosure Q →
      ∃ q'', f pref = some (.attacker q'' {p'}) ∧
        (q'', {p'}) ∈ contrasimF lts (contrasimLift lts) ∧ q'' ∈ lts.τClosure Q) ∧
    ((¬∃ q', (q', {p'}) ∈ contrasimF lts (contrasimLift lts) ∧ q' ∈ lts.τClosure Q) →
      f pref = none)) ∧
  (∀ pref a p' Q, pref.getLast? = some (.sim a p' Q) →
    f pref = some (.attacker p' (delayImage lts Q a.1)))

/-- Canonical choice-based positional defender strategy `f_C` derived from `F(C)`
(Definition 10, `Contrasim_Set_Game.strategy_from_F_of_C`). -/
noncomputable def contrasimStrategy (lts : LTS State Label) :
    List (SetGamePos State Label) → Option (SetGamePos State Label) := fun pref ↦ by
  classical
  exact match pref.getLast? with
  | some (.swap p' Q) =>
    if h : ∃ q', (q', {p'}) ∈ contrasimF lts (contrasimLift lts) ∧ q' ∈ lts.τClosure Q then
      some (.attacker (Classical.choose h) {p'})
    else none
  | some (.sim a p' Q) =>
    some (.attacker p' (delayImage lts Q a.1))
  | _ => none

/-- `contrasimStrategy lts` satisfies the Definition 10 specification `IsContrasimStrategy lts`. -/
theorem contrasimStrategy_isContrasimStrategy (lts : LTS State Label) :
    IsContrasimStrategy lts (contrasimStrategy lts) := by
  classical
  refine ⟨SimpleGame.isDefenderStrategy_iff.mpr ?_, ?_, ?_⟩
  · intro pref nxt hfn
    cases hlast : pref.getLast? with
    | none => simp [contrasimStrategy, hlast] at hfn
    | some pos =>
      have hne : pref ≠ [] := by intro h; simp [h] at hlast
      have hgl : pref.getLast hne = pos := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        exact Option.some.inj hlast
      cases pos with
      | attacker p Q => simp [contrasimStrategy, hlast] at hfn
      | sim a p' Q =>
        simp only [contrasimStrategy, hlast, Option.some.injEq] at hfn
        subst hfn
        exact ⟨hne, hgl ▸ trivial, hgl ▸ .simAnswer (SetDelayStep.refl lts Q a.1)⟩
      | swap p' Q =>
        simp only [contrasimStrategy, hlast] at hfn
        split_ifs at hfn with hex
        simp only [Option.some.injEq] at hfn
        subst hfn
        exact ⟨hne, hgl ▸ trivial, hgl ▸ .swapAnswer (Classical.choose_spec hex).2⟩
  · intro pref p' Q hlast
    constructor
    · intro q' hFC hτ
      have hex : ∃ q', (q', {p'}) ∈ contrasimF lts (contrasimLift lts) ∧ q' ∈ lts.τClosure Q :=
        ⟨q', hFC, hτ⟩
      refine ⟨Classical.choose hex, ?_, (Classical.choose_spec hex).1,
        (Classical.choose_spec hex).2⟩
      simp only [contrasimStrategy, hlast, hex, ↓reduceDIte]
    · intro hnone
      simp only [contrasimStrategy, hlast, hnone, ↓reduceDIte]
  · intro pref a p' Q hlast
    simp only [contrasimStrategy, hlast]

/-- Helper: invariant on finite plays consistent with any `IsContrasimStrategy lts f`:
every attacker position `(p, Q)_a` in the play satisfies `(p, Q) ∈ F(C)`. -/
private theorem isContrasimStrategy_retains_F_finite {lts : LTS State Label}
    {p₀ q₀ : State} {f : List (SetGamePos State Label) → Option (SetGamePos State Label)}
    (hf : IsContrasimStrategy lts f) (hpre : ContrasimPreorder lts p₀ q₀)
    {path : List (SetGamePos State Label)}
    (hp : (contrasimSetGame lts).IsFinitePlay (.attacker p₀ {q₀}) path)
    (hc : (contrasimSetGame lts).IsFiniteConsistent f path) :
    ∀ k (hk : k < path.length), ∀ p Q, path[k] = .attacker p Q →
      (p, Q) ∈ contrasimF lts (contrasimLift lts) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk p Q hpk
    cases k with
    | zero =>
      rw [hp.getElem_zero] at hpk
      cases hpk
      exact subset_contrasimF lts (contrasimLift lts)
        (mem_contrasimLift_singleton_iff.mpr hpre)
    | succ k' =>
      have hmv := hp.step k' hk
      rw [hpk] at hmv
      cases hprev : path[k'] with
      | attacker _ _ =>
        rw [hprev] at hmv
        cases hmv
      | sim a p₁ Q₁ =>
        -- Step backwards one more to the attacker position preceding `Sim(a, p₁, Q₁)`
        cases k' with
        | zero =>
          rw [hp.getElem_zero] at hprev
          cases hprev
        | succ k'' =>
          have hmv_prev := hp.step k'' (by omega)
          rw [hprev] at hmv_prev hmv
          generalize hpprev : path[k'']'(by omega) = prevPos at hmv_prev
          cases hmv_prev with
          | simChallenge hd =>
            rename_i p_prev
            have hFC_prev := ih k'' (by omega) (by omega) p_prev Q₁ hpprev
            cases hmv with
            | simAnswer hset =>
              obtain ⟨Q', hset', hFC'⟩ := contrasimF_action_succ hFC_prev hd
              rwa [hset.unique hset']
      | swap p₁ Q₁ =>
        cases k' with
        | zero =>
          rw [hp.getElem_zero] at hprev
          cases hprev
        | succ k'' =>
          have hmv_prev := hp.step k'' (by omega)
          rw [hprev] at hmv_prev hmv
          generalize hpprev : path[k'']'(by omega) = prevPos at hmv_prev
          cases hmv_prev with
          | swapChallenge hτp =>
            rename_i p_prev
            have hFC_prev := ih k'' (by omega) (by omega) p_prev Q₁ hpprev
            obtain ⟨q_wit, hτ_wit, hFC_wit⟩ := contrasimF_tau_succ hFC_prev hτp
            have hne_t : path.take (k'' + 2) ≠ [] := by
              intro h
              have := congrArg List.length h
              simp only [List.length_take, List.length_nil] at this
              omega
            have hlast_t : (path.take (k'' + 2)).getLast? = some (.swap p₁ Q₁) := by
              rw [List.getLast?_eq_some_getLast hne_t, List.getLast_eq_getElem, List.getElem_take]
              have hlen : (path.take (k'' + 2)).length - 1 = k'' + 1 := by
                rw [List.length_take, Nat.min_eq_left (by omega)]
                omega
              simp only [hlen, hprev]
            obtain ⟨q'', hf_eq, hFC'', _⟩ :=
              (hf.2.1 (path.take (k'' + 2)) p₁ Q₁ hlast_t).1 q_wit hFC_wit hτ_wit
            have hstep := hc.step (k'' + 1) hk (by rw [hprev]; trivial) (.attacker q'' {p₁}) hf_eq
            rw [hpk] at hstep
            cases hstep
            exact hFC''

/-- Lemma `\label{f retains zwischenrel}` (`F` invariant,
`Contrasim_Set_Game.set_game_strategy_retains_F`):
for any play `g` of `G_C[(p₀, {q₀})_a]` consistent with a strategy `f` derived from `F(C)`,
if `p₀ ⪯_C q₀`, then `(p, Q) ∈ F(C)` for every attacker position `(p, Q)_a` occurring in `g`. -/
theorem contrasimStrategy_retains_F {lts : LTS State Label} {p₀ q₀ : State}
    {f : List (SetGamePos State Label) → Option (SetGamePos State Label)}
    (hf : IsContrasimStrategy lts f) (hpre : ContrasimPreorder lts p₀ q₀)
    {g : PlaySeq (SetGamePos State Label)}
    (hplay : (contrasimSetGame lts).IsPlay (.attacker p₀ {q₀}) g)
    (hcons : (contrasimSetGame lts).IsConsistentWith f g)
    {p : State} {Q : Set State}
    (hocc : SimpleGame.OccursInPlay (.attacker p Q) g) :
    (p, Q) ∈ contrasimF lts (contrasimLift lts) := by
  have hreach :=
    (contrasimSetGame lts).reachableConsistent_iff_exists_play.mpr ⟨g, hplay, hcons, hocc⟩
  obtain ⟨path, hp, hc, hne, hlast⟩ := SimpleGame.reachableConsistent_iff.mp hreach
  have hlt : path.length - 1 < path.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  exact isContrasimStrategy_retains_F_finite hf hpre hp hc (path.length - 1) hlt p Q
    (by rw [← List.getLast_eq_getElem]; exact hlast)

/-- Lemma `\label{set game complete}` (Completeness,
`Contrasim_Set_Game.set_contrasim_game_complete`):
if `p₀ ⪯_C q₀`, then any strategy `f` derived from `F(C)` (and in particular `contrasimStrategy`)
is a winning strategy for the defender on `G_C[(p₀, {q₀})_a]`. -/
theorem isContrasimStrategy_complete {lts : LTS State Label} {p₀ q₀ : State}
    {f : List (SetGamePos State Label) → Option (SetGamePos State Label)}
    (hf : IsContrasimStrategy lts f) (hpre : ContrasimPreorder lts p₀ q₀) :
    (contrasimSetGame lts).IsDefenderWinningStrategy (.attacker p₀ {q₀}) f := by
  refine SimpleGame.IsDefenderWinningStrategy.mk hf.1 ?_
  intro path hplay hcons hne ⟨hdef, hstuck⟩
  have hpos : 0 < path.length := List.length_pos_of_ne_nil hne
  cases hlen : path.length with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      have hgl : path.getLast hne = .attacker p₀ {q₀} := by
        rw [List.getLast_eq_getElem]
        simp only [hlen, Nat.sub_self]
        exact hplay.getElem_zero
      rw [hgl] at hdef
      exact hdef
    | succ k =>
      have hk_lt : k + 1 < path.length := by omega
      have hmv := hplay.step k hk_lt
      have hgl : path.getLast hne = path[k + 1]'hk_lt := by
        rw [List.getLast_eq_getElem]
        simp only [hlen, Nat.add_sub_cancel]
      rw [hgl] at hdef hstuck
      generalize hcur : path[k + 1]'hk_lt = curPos at hmv hdef hstuck
      cases hprev : path[k]'(by omega) with
      | sim _ _ _ =>
        rw [hprev] at hmv
        cases hmv with
        | simAnswer _ => exact hdef
      | swap _ _ =>
        rw [hprev] at hmv
        cases hmv with
        | swapAnswer _ => exact hdef
      | attacker p Q =>
        have hFC := isContrasimStrategy_retains_F_finite hf hpre hplay hcons k (by omega) p Q
          hprev
        rw [hprev] at hmv
        cases hmv with
        | simChallenge hd =>
          obtain ⟨Q', hset, _⟩ := contrasimF_action_succ hFC hd
          exact hstuck.not_move (.simAnswer hset)
        | swapChallenge hτ =>
          obtain ⟨q', hτq, _⟩ := contrasimF_tau_succ hFC hτ
          exact hstuck.not_move (.swapAnswer hτq)

/-- Completeness specialized to the canonical strategy `contrasimStrategy lts`
(Lemma `\label{set game complete}`). -/
theorem contrasimSetGame_complete {lts : LTS State Label} {p₀ q₀ : State}
    (hpre : ContrasimPreorder lts p₀ q₀) :
    (contrasimSetGame lts).IsDefenderWinningStrategy (.attacker p₀ {q₀})
      (contrasimStrategy lts) :=
  isContrasimStrategy_complete (contrasimStrategy_isContrasimStrategy lts) hpre

/-- Main Theorem (`Contrasim_Set_Game.winning_strategy_in_set_game_iff_contrasim`):
the defender wins the contrasimulation set game `G_C[(p, {q})_a]` if and only if `p ⪯_C q`. -/
theorem defenderWins_contrasimSetGame_iff_contrasimPreorder {lts : LTS State Label}
    {p q : State} :
    (contrasimSetGame lts).DefenderWins (.attacker p {q}) ↔ ContrasimPreorder lts p q :=
  ⟨fun hdw ↦ by
     obtain ⟨_, hwin⟩ := SimpleGame.defenderWins_iff.mp hdw
     exact contrasimSetGame_sound hwin,
   fun hpre ↦ SimpleGame.DefenderWins.mk (contrasimSetGame_complete hpre)⟩

/-- Corollary for contrasimilarity: `p ~_C q` if and only if the defender wins both
`G_C[(p, {q})_a]` and `G_C[(q, {p})_a]`. -/
theorem contrasimilar_iff_defenderWins_both {lts : LTS State Label} {p q : State} :
    Contrasimilar lts p q ↔
      (contrasimSetGame lts).DefenderWins (.attacker p {q}) ∧
      (contrasimSetGame lts).DefenderWins (.attacker q {p}) := by
  rw [contrasimilar_iff, defenderWins_contrasimSetGame_iff_contrasimPreorder,
    defenderWins_contrasimSetGame_iff_contrasimPreorder]

end SetGame

end Papers.arxiv_2108_10492
