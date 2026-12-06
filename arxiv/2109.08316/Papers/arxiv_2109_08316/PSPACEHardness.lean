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

public import Papers.arxiv_2109_08316.PSPACEGame
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Theorem 1: QBF Validity iff Winning Against `(k + 1)`-Transducers (Section 3)

This module proves Theorem 1 (`lemma:winf_pspace`, `main.tex:506-525`) of Dhananjay Raju, Rüdiger
Ehlers, and Ufuk Topcu, *Adapting to the Behavior of Environments with Bounded Memory*
(`arXiv:2109.08316`): an alternating QBF `ψ` with `k ≥ 1` quantifier rounds is valid if and only if
`P₂` has a winning strategy against every `(k + 1)`-transducer in the reachability game `qbfGame ψ`
(equivalently for Büchi and parity winning conditions).

## Main results

* `Papers.arxiv_2109_08316.theorem1_qbf_valid_iff_p2Wins`: Theorem 1 (`lemma:winf_pspace`) for
  reachability games.
* `Papers.arxiv_2109_08316.theorem1_qbf_valid_iff_p2Wins_buchi_parity`: Theorem 1 for Büchi and
  parity winning conditions.
-/

public section

namespace Papers.arxiv_2109_08316

open Cslib

/-! ### Forward Direction: `ψ.Valid → P₂` Wins Against All `(k + 1)`-Transducers -/

private theorem theorem1_mp (ψ : AlternatingQBF) (hk : 0 < ψ.numRounds) (hb : ψ.InBounds)
    (hvalid : ψ.Valid) :
    ((qbfGame ψ).toParityGame (qbfGameBuilder_wellFormed true ψ hk)).P2WinsAgainstKReach
      (ψ.numRounds + 1) := by
  set inst := qbfGame ψ
  have hwf := qbfGameBuilder_wellFormed true ψ hk
  set G := inst.toParityGame hwf
  have hinit : G.init.val = 0 := by
    rw [FinGameInstance.toParityGame_init_val, qbfGameBuilder_init]
  have hnumS : inst.numSigma = 2 * ψ.numRounds + 1 := qbfGameBuilder_numSigma true ψ
  have hnumG : inst.numGamma = 2 * ψ.numRounds := qbfGameBuilder_numGamma true ψ
  obtain ⟨f, hf⟩ := (ψ.valid_iff_exists_skolem hb).mp hvalid
  let decodeX : List (Fin inst.numSigma × Fin inst.numGamma) → Fin inst.numSigma → List Bool :=
    fun hist a =>
      (hist.tail.map fun p => decide (p.1.val % 2 = 1)) ++ [decide (a.val % 2 = 1)]
  let σ₂ : P2Strategy (Fin inst.numSigma) (Fin inst.numGamma) := fun hist a =>
    if h0 : hist.length = 0 then
      ⟨0, by rw [hnumG]; omega⟩
    else if h2 : hist.length ≤ ψ.numRounds then
      let i := hist.length - 1
      let ybit := f (decodeX hist a)
      ⟨2 * i + ybit.toNat, by rw [hnumG]; cases ybit <;> simp <;> omega⟩
    else
      let idx := 1 + (hist.length - 1) % ψ.numRounds
      (hist.getD idx (⟨0, by rw [hnumS]; omega⟩, ⟨0, by rw [hnumG]; omega⟩)).2
  rw [ParityGame.p2WinsAgainstKReach_iff]
  refine ⟨σ₂, fun T => ?_⟩
  set w := outcome T.toStrategy σ₂
  have hP1 : ∀ n, (w n).1 = T.toStrategy (w.take n) :=
    (agreesWithP1_iff _ _).mp (outcome_agreesWithP1 T.toStrategy σ₂)
  have hP2_ag : ∀ n, (w n).2 = σ₂ (w.take n) (w n).1 :=
    (agreesWithP2_iff _ _).mp (outcome_agreesWithP2 T.toStrategy σ₂)
  let mSeq : ℕ → Fin (ψ.numRounds + 1) := fun t => T.mtr T.start ((w.take t).map Prod.snd)
  have ha_eq : ∀ t, (w t).1 = T.label (mSeq t) := fun t => hP1 t
  have hm_succ : ∀ t, mSeq (t + 1) = T.tr (mSeq t) (w t).2 := fun t => by
    dsimp only [mSeq]
    rw [ωSequence.take_succ', List.map_append, List.map_singleton, Cslib.FLTS.mtr_concat_eq]
  have hwin_at_e1 : ∀ t,
      (G.e₁ (G.runFrom₁ G.init (w.take t)) (w t).1).val =
        1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 →
      G.ReachWins (G.play w) := by
    intro t ht
    rw [ParityGame.reachWins_iff]
    refine ⟨2 * t + 1, ?_⟩
    rw [ParityGame.play_eq_playFrom, ParityGame.playFrom_odd, ParityGame.color_inr,
      qbfGameBuilder_color₂, ht]
    simp
  by_cases h0 : (w 0).1.val = 2 * ψ.numRounds
  swap
  · refine hwin_at_e1 0 ?_
    rw [ωSequence.take_zero, ParityGame.runFrom₁_nil, qbfGameBuilder_e₁_val, hinit,
      qbfE1Fn_phase1]
    simp [h0]
  have hrun1 : (G.runFrom₁ G.init (w.take 1)).val = 1 := by
    rw [ωSequence.take_one, ParityGame.runFrom₁_cons, ParityGame.runFrom₁_nil,
      ParityGame.step₁_eq_e₂,
      qbfGameBuilder_e₂_val]
    have he1_0 : (G.e₁ G.init (w 0).1).val = 0 := by
      rw [qbfGameBuilder_e₁_val, hinit, qbfE1Fn_phase1]; simp [h0]
    rw [he1_0, qbfE2Fn_phase1]
  by_cases hP2 : ∀ i < ψ.numRounds, (w (1 + i)).1.val = 2 * i ∨ (w (1 + i)).1.val = 2 * i + 1
  swap
  · classical
    have hex : ∃ i, i < ψ.numRounds ∧
        ¬((w (1 + i)).1.val = 2 * i ∨ (w (1 + i)).1.val = 2 * i + 1) := by
      by_contra h; apply hP2; intro i hi
      by_contra hni; exact h ⟨i, hi, hni⟩
    set i₀ := Nat.find hex
    have hi₀ : i₀ < ψ.numRounds ∧
        ¬((w (1 + i₀)).1.val = 2 * i₀ ∨ (w (1 + i₀)).1.val = 2 * i₀ + 1) := Nat.find_spec hex
    have hpre : ∀ i < i₀, (w (1 + i)).1.val = 2 * i ∨ (w (1 + i)).1.val = 2 * i + 1 := by
      intro i hi
      by_contra hni
      exact Nat.find_min hex hi ⟨by omega, hni⟩
    have hpos : ∀ i ≤ i₀, (G.runFrom₁ G.init (w.take (1 + i))).val = 1 + i := by
      intro i hi
      induction i with
      | zero => simpa using hrun1
      | succ i ih =>
        have hi_lt : i < i₀ := by omega
        have hi_k : i < ψ.numRounds := by omega
        have hprev := ih (by omega)
        have hleg := hpre i hi_lt
        have hsucc : 1 + (i + 1) = (1 + i) + 1 := by omega
        rw [hsucc, ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
          ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, qbfGameBuilder_e₂_val]
        have he1_i : (G.e₁ (G.runFrom₁ G.init (w.take (1 + i))) (w (1 + i)).1).val = 1 + i := by
          rw [qbfGameBuilder_e₁_val, hprev, qbfE1Fn_phase2 ψ hi_k]
          rcases hleg with hleg | hleg <;> simp [hleg]
        have hb_i : (w (1 + i)).2.val = 2 * i ∨ (w (1 + i)).2.val = 2 * i + 1 := by
          have h2 := hP2_ag (1 + i)
          have hlen : (w.take (1 + i)).length = 1 + i := ωSequence.length_take _ _
          have hne0 : ¬(1 + i = 0) := by omega
          have hlek : 1 + i ≤ ψ.numRounds := by omega
          simp only [σ₂, hlen, hne0, hlek, ↓reduceDIte, Nat.add_sub_cancel_left] at h2
          rw [h2]
          cases f (decodeX (w.take (1 + i)) (w (1 + i)).1) <;> simp
        rw [he1_i, qbfE2Fn_phase2 true ψ hi_k]
        have h4 : i + 1 < ψ.numRounds := by omega
        rcases hb_i with hb_i | hb_i <;> simp [hb_i, h4] <;> omega
    refine hwin_at_e1 (1 + i₀) ?_
    rw [qbfGameBuilder_e₁_val, hpos i₀ le_rfl, qbfE1Fn_phase2 ψ hi₀.1]
    have hnot := hi₀.2
    push Not at hnot
    have h1 : (w (1 + i₀)).1.val ≠ 2 * i₀ := hnot.1
    have h2 : (w (1 + i₀)).1.val ≠ 2 * i₀ + 1 := hnot.2
    simp [h1, h2]
  let xbs : List Bool := (List.range ψ.numRounds).map fun i => decide ((w (1 + i)).1.val % 2 = 1)
  have hxbs_len : xbs.length = ψ.numRounds := by simp [xbs]
  have hy_phase2 : ∀ i < ψ.numRounds,
      (w (1 + i)).2.val = 2 * i + (f (xbs.take (i + 1))).toNat := by
    intro i hi
    have h2 := hP2_ag (1 + i)
    have hlen : (w.take (1 + i)).length = 1 + i := ωSequence.length_take _ _
    have hne0 : ¬(1 + i = 0) := by omega
    have hlek : 1 + i ≤ ψ.numRounds := by omega
    simp only [σ₂, hlen, hne0, hlek, ↓reduceDIte, Nat.add_sub_cancel_left] at h2
    rw [h2]
    dsimp only
    congr 3
    apply List.ext_getElem
    · simp [decodeX, xbs]; omega
    · intro t ht1 ht2
      have hti : t < i + 1 := by simp [decodeX] at ht1; omega
      have hxt : (xbs.take (i + 1))[t] = decide ((w (1 + t)).1.val % 2 = 1) := by
        simp [xbs]
      rw [hxt]
      dsimp only [decodeX]
      by_cases hlt : t < i
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_tail]
        have hget : (w.take (1 + i))[t + 1] = w (t + 1) :=
          ωSequence.take_get (t + 1) (1 + i) w (by simp; omega)
        rw [hget, show t + 1 = 1 + t by omega]
      · obtain rfl : t = i := by omega
        rw [List.getElem_append_right (by simp)]
        simp
  have hpos_p2 : ∀ i < ψ.numRounds, (G.runFrom₁ G.init (w.take (1 + i))).val = 1 + i := by
    intro i hi
    induction i with
    | zero => simpa using hrun1
    | succ i ih =>
      have hprev := ih (by omega)
      have hi_k : i < ψ.numRounds := by omega
      have hleg := hP2 i hi_k
      have hsucc : 1 + (i + 1) = (1 + i) + 1 := by omega
      rw [hsucc, ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
        ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, qbfGameBuilder_e₂_val]
      have he1_i : (G.e₁ (G.runFrom₁ G.init (w.take (1 + i))) (w (1 + i)).1).val = 1 + i := by
        rw [qbfGameBuilder_e₁_val, hprev, qbfE1Fn_phase2 ψ hi_k]
        rcases hleg with hleg | hleg <;> simp [hleg]
      have hb_i := hy_phase2 i hi_k
      rw [he1_i, qbfE2Fn_phase2 true ψ hi_k]
      cases f (xbs.take (i + 1)) <;> simp [hb_i, hi] <;> omega
  have hpos_p3_start :
      (G.runFrom₁ G.init (w.take (1 + ψ.numRounds))).val =
        if ψ.clauses.length = 0 then
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2
        else 1 + ψ.numRounds := by
    have hlast : 1 + ψ.numRounds = (1 + (ψ.numRounds - 1)) + 1 := by omega
    conv_lhs =>
      rw [hlast, ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
        ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, qbfGameBuilder_e₂_val]
    have hkm1 : ψ.numRounds - 1 < ψ.numRounds := by omega
    have hprev := hpos_p2 (ψ.numRounds - 1) hkm1
    have hleg := hP2 (ψ.numRounds - 1) hkm1
    have he1_last :
        (G.e₁ (G.runFrom₁ G.init (w.take (1 + (ψ.numRounds - 1))))
          (w (1 + (ψ.numRounds - 1))).1).val = 1 + (ψ.numRounds - 1) := by
      rw [qbfGameBuilder_e₁_val, hprev, qbfE1Fn_phase2 ψ hkm1]
      rcases hleg with hleg | hleg <;> simp [hleg]
    have hb_last := hy_phase2 (ψ.numRounds - 1) hkm1
    rw [he1_last, qbfE2Fn_phase2 true ψ hkm1]
    have hnot_lt : ¬(ψ.numRounds - 1 + 1 < ψ.numRounds) := by omega
    have hbleg : (decide ((w (1 + (ψ.numRounds - 1))).2.val = 2 * (ψ.numRounds - 1)) ||
        decide ((w (1 + (ψ.numRounds - 1))).2.val = 2 * (ψ.numRounds - 1) + 1)) = true := by
      rw [hb_last]; cases f (xbs.take (ψ.numRounds - 1 + 1)) <;> simp
    simp only [hbleg, ↓reduceIte, hnot_lt]
  by_cases hr0 : ψ.clauses.length = 0
  · rw [ParityGame.reachWins_iff]
    refine ⟨2 * (1 + ψ.numRounds), ?_⟩
    rw [ParityGame.play_eq_playFrom, ParityGame.playFrom_even, ParityGame.color_inl,
      qbfGameBuilder_color₁]
    have hfin : (G.runFrom₁ G.init (w.take (1 + ψ.numRounds))).val =
        1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by
      simpa [hr0] using hpos_p3_start
    rw [hfin]; simp
  have hm_inj : Function.Injective (fun t : Fin (ψ.numRounds + 1) => mSeq t.val) := by
    intro t₁ t₂ heq
    dsimp only at heq
    have hlab : (w t₁.val).1.val = (w t₂.val).1.val :=
      congrArg Fin.val (by rw [ha_eq, ha_eq, heq])
    apply Fin.ext
    rcases Nat.eq_zero_or_pos t₁.val with h1 | h1 <;>
      rcases Nat.eq_zero_or_pos t₂.val with h2 | h2
    · omega
    · have := hP2 (t₂.val - 1) (by omega)
      rw [show 1 + (t₂.val - 1) = t₂.val by omega] at this
      rw [h1, h0] at hlab
      omega
    · have := hP2 (t₁.val - 1) (by omega)
      rw [show 1 + (t₁.val - 1) = t₁.val by omega] at this
      rw [h2, h0] at hlab
      omega
    · have hL1 := hP2 (t₁.val - 1) (by omega)
      have hL2 := hP2 (t₂.val - 1) (by omega)
      rw [show 1 + (t₁.val - 1) = t₁.val by omega] at hL1
      rw [show 1 + (t₂.val - 1) = t₂.val by omega] at hL2
      omega
  have hm_surj : Function.Surjective (fun t : Fin (ψ.numRounds + 1) => mSeq t.val) :=
    Finite.injective_iff_surjective.mp hm_inj
  by_cases hloop : mSeq (1 + ψ.numRounds) = mSeq 1
  swap
  · obtain ⟨t, ht⟩ := hm_surj (mSeq (1 + ψ.numRounds))
    dsimp only at ht
    have ht_ne1 : t.val ≠ 1 := by intro h1; apply hloop; rw [← ht, h1]
    have hlab_ne : (w (1 + ψ.numRounds)).1.val ≠ 0 ∧ (w (1 + ψ.numRounds)).1.val ≠ 1 := by
      have hl : (w (1 + ψ.numRounds)).1.val = (w t.val).1.val :=
        congrArg Fin.val (by rw [ha_eq, ha_eq, ← ht])
      rw [hl]
      rcases Nat.eq_zero_or_pos t.val with htz | htpos
      · rw [htz, h0]; omega
      · have hLt := hP2 (t.val - 1) (by omega)
        rw [show 1 + (t.val - 1) = t.val by omega] at hLt
        omega
    refine hwin_at_e1 (1 + ψ.numRounds) ?_
    rw [qbfGameBuilder_e₁_val, hpos_p3_start]
    simp only [hr0, ↓reduceIte]
    have h0pos : 0 < ψ.numRounds * ψ.clauses.length := Nat.mul_pos hk (by omega)
    have h3 := qbfE1Fn_phase3 ψ h0pos false (w (1 + ψ.numRounds)).1.val
    simp only [Nat.mul_zero, Nat.add_zero, Bool.toNat_false, Nat.zero_mod] at h3
    rw [h3]
    by_cases he : (w (1 + ψ.numRounds)).1.val = 2 * ψ.numRounds
    · simp [he]
    · simp [he, hlab_ne.1, hlab_ne.2]
  have hP3_b : ∀ n : ℕ, (w (1 + ψ.numRounds + n)).2 = (w (1 + n % ψ.numRounds)).2 := by
    intro n
    have h2 := hP2_ag (1 + ψ.numRounds + n)
    have hlen : (w.take (1 + ψ.numRounds + n)).length = 1 + ψ.numRounds + n :=
      ωSequence.length_take _ _
    have hne0 : ¬(1 + ψ.numRounds + n = 0) := by omega
    have hgtk : ¬(1 + ψ.numRounds + n ≤ ψ.numRounds) := by omega
    simp only [σ₂, hlen, hne0, hgtk, ↓reduceDIte] at h2
    have hmod : (1 + ψ.numRounds + n - 1) % ψ.numRounds = n % ψ.numRounds := by
      rw [show 1 + ψ.numRounds + n - 1 = ψ.numRounds + n by omega, Nat.add_mod_left]
    rw [hmod] at h2
    have hlt_len : 1 + n % ψ.numRounds < (w.take (1 + ψ.numRounds + n)).length := by
      have := Nat.mod_lt n hk; omega
    have hget : (w.take (1 + ψ.numRounds + n)).getD (1 + n % ψ.numRounds)
        (⟨0, by rw [hnumS]; omega⟩, ⟨0, by rw [hnumG]; omega⟩) =
        w (1 + n % ψ.numRounds) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len, Option.getD_some,
        ωSequence.take_get (1 + n % ψ.numRounds) (1 + ψ.numRounds + n) w hlt_len]
    rw [h2, hget]
  have hm_loop : ∀ n : ℕ, mSeq (1 + ψ.numRounds + n) = mSeq (1 + n % ψ.numRounds) := by
    intro n
    induction n with
    | zero => simpa [Nat.zero_mod] using hloop
    | succ n ih =>
      rw [show 1 + ψ.numRounds + (n + 1) = (1 + ψ.numRounds + n) + 1 by omega,
        hm_succ, ih, hP3_b n, ← hm_succ]
      by_cases hwrap : n % ψ.numRounds + 1 = ψ.numRounds
      · have hmod : (n + 1) % ψ.numRounds = 0 := by
          by_cases hk1 : ψ.numRounds = 1
          · rw [hk1, Nat.mod_one]
          · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < ψ.numRounds), hwrap, Nat.mod_self]
        have h1 : mSeq (1 + n % ψ.numRounds + 1) = mSeq (1 + ψ.numRounds) :=
          congrArg mSeq (by omega)
        have h2 : mSeq (1 + (n + 1) % ψ.numRounds) = mSeq 1 :=
          congrArg mSeq (by rw [hmod, Nat.add_zero])
        rw [h1, h2, hloop]
      · have hlt : n % ψ.numRounds + 1 < ψ.numRounds := by have := Nat.mod_lt n hk; omega
        have hmod : (n + 1) % ψ.numRounds = n % ψ.numRounds + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < ψ.numRounds), Nat.mod_eq_of_lt hlt]
        rw [hmod, Nat.add_assoc]
  have hP3_a : ∀ n : ℕ, (w (1 + ψ.numRounds + n)).1 = (w (1 + n % ψ.numRounds)).1 := fun n => by
    rw [ha_eq, ha_eq, hm_loop n]
  have hAllSat :
      ψ.evalMatrix (fun i => xbs.getD i false) (fun i => f (xbs.take (i + 1))) = true :=
    hf xbs hxbs_len
  let satPrefix (j : ℕ) : ℕ → Bool :=
    Nat.rec false fun i acc =>
      acc ||
        clauseHasLit (ψ.clauses.getD j []) false i (decide ((w (1 + i)).1.val % 2 = 1)) ||
        clauseHasLit (ψ.clauses.getD j []) true i (f (xbs.take (i + 1)))
  have hsatPrefix_k : ∀ j < ψ.clauses.length, satPrefix j ψ.numRounds = true := by
    intro j hj
    have hmem : ψ.clauses[j]'hj ∈ ψ.clauses := List.getElem_mem hj
    have hcj : AlternatingQBF.evalClause (fun i => xbs.getD i false)
        (fun i => f (xbs.take (i + 1))) (ψ.clauses[j]'hj) = true :=
      (List.all_eq_true.mp hAllSat) _ hmem
    rw [AlternatingQBF.evalClause_eq_true_iff] at hcj
    obtain ⟨⟨⟨isY, idx⟩, pol⟩, hlmem, hleval⟩ := hcj
    have hidx : idx < ψ.numRounds := (AlternatingQBF.inBounds_iff ψ).mp hb _ hmem _ hlmem
    have hgetj : ψ.clauses.getD j [] = ψ.clauses[j]'hj := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hmono : ∀ t, idx + 1 ≤ t → satPrefix j t = true := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
        · simp only [satPrefix, Bool.or_eq_true]
          cases isY
          · left; right
            rw [hgetj, clauseHasLit_eq_true_iff]
            have hxget : xbs.getD idx false = decide ((w (1 + idx)).1.val % 2 = 1) := by
              simp only [xbs, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range hidx, Option.map_some, Option.getD_some]
            simp only [Bool.false_eq_true, ↓reduceIte] at hleval
            rw [hxget] at hleval
            rw [hleval]
            exact hlmem
          · right
            rw [hgetj, clauseHasLit_eq_true_iff]
            simp only [↓reduceIte] at hleval
            rw [hleval]
            exact hlmem
        · simp only [satPrefix, Bool.or_eq_true]
          left; left; exact ih hlt
    exact hmono ψ.numRounds hidx
  have hclause_run : ∀ j ≤ ψ.clauses.length,
      (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + j * ψ.numRounds))).val =
        if j < ψ.clauses.length then 1 + ψ.numRounds + 2 * (j * ψ.numRounds)
        else 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, show (0 : ℕ) < ψ.clauses.length by omega, ↓reduceIte]
      simpa [hr0] using hpos_p3_start
    | succ j ih =>
      have hj_lt : j < ψ.clauses.length := by omega
      have hstart_j : (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + j * ψ.numRounds))).val =
          1 + ψ.numRounds + 2 * (j * ψ.numRounds) := by simpa [hj_lt] using ih (by omega)
      have hinner : ∀ i < ψ.numRounds,
          (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + (j * ψ.numRounds + i)))).val =
            1 + ψ.numRounds + 2 * (j * ψ.numRounds + i) + (satPrefix j i).toNat := by
        intro i hi
        induction i with
        | zero =>
          change (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + (j * ψ.numRounds + 0)))).val =
            1 + ψ.numRounds + 2 * (j * ψ.numRounds + 0) + 0
          simpa using hstart_j
        | succ i ihi =>
          have hprev := ihi (by omega)
          have hi_lt : i < ψ.numRounds := by omega
          have hstep_idx : 1 + ψ.numRounds + (j * ψ.numRounds + (i + 1)) =
              (1 + ψ.numRounds + (j * ψ.numRounds + i)) + 1 := by omega
          rw [hstep_idx, ωSequence.take_succ', ParityGame.runFrom₁_append,
            ParityGame.runFrom₁_cons, ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂,
            qbfGameBuilder_e₂_val]
          have hmod_i : (j * ψ.numRounds + i) % ψ.numRounds = i := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi_lt]
          have hdiv_i : (j * ψ.numRounds + i) / ψ.numRounds = j := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hi_lt, Nat.zero_add]
          have ha_i : (w (1 + ψ.numRounds + (j * ψ.numRounds + i))).1 = (w (1 + i)).1 := by
            rw [hP3_a, hmod_i]
          have hb_i : (w (1 + ψ.numRounds + (j * ψ.numRounds + i))).2 = (w (1 + i)).2 := by
            rw [hP3_b, hmod_i]
          have hleg_i := hP2 i hi_lt
          have hy_i := hy_phase2 i hi_lt
          let satMid := satPrefix j i ||
            clauseHasLit (ψ.clauses.getD j []) false i (decide ((w (1 + i)).1.val % 2 = 1))
          have hlt_kr : j * ψ.numRounds + i < ψ.numRounds * ψ.clauses.length := by
            have : (j + 1) * ψ.numRounds ≤ ψ.clauses.length * ψ.numRounds :=
              Nat.mul_le_mul_right ψ.numRounds hj_lt
            nlinarith
          have he1_mid :
              (G.e₁ (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + (j * ψ.numRounds + i))))
                (w (1 + ψ.numRounds + (j * ψ.numRounds + i))).1).val =
                1 + ψ.numRounds + 2 * (j * ψ.numRounds + i) + satMid.toNat := by
            rw [qbfGameBuilder_e₁_val, hprev, ha_i, qbfE1Fn_phase3 ψ hlt_kr]
            have hne2k : (w (1 + i)).1.val ≠ 2 * ψ.numRounds := by omega
            have hpol_eq : decide ((w (1 + i)).1.val = 2 * i + 1) =
                decide ((w (1 + i)).1.val % 2 = 1) := by
              rcases hleg_i with hleg_i | hleg_i <;> simp [hleg_i]
            simp only [hne2k, ↓reduceIte, hmod_i, hdiv_i, hpol_eq]
            rcases hleg_i with hleg_i | hleg_i <;> simp [hleg_i, satMid]
          rw [he1_mid, hb_i, qbfE2Fn_phase3_true ψ hlt_kr]
          have hpol_y : decide ((w (1 + i)).2.val = 2 * i + 1) = f (xbs.take (i + 1)) := by
            rw [hy_i]; cases f (xbs.take (i + 1)) <;> simp
          have hby_leg :
              (decide ((w (1 + i)).2.val = 2 * i) ||
                decide ((w (1 + i)).2.val = 2 * i + 1)) = true := by
            rw [hy_i]; cases f (xbs.take (i + 1)) <;> simp
          simp only [hmod_i, hdiv_i]
          rw [hby_leg]
          simp only [↓reduceIte, hpol_y, hi, satPrefix, satMid, Nat.add_assoc]
      have hprev := hinner (ψ.numRounds - 1) (by omega)
      have hstep_end : 1 + ψ.numRounds + (j + 1) * ψ.numRounds =
          (1 + ψ.numRounds + (j * ψ.numRounds + (ψ.numRounds - 1))) + 1 := by
        have : (j + 1) * ψ.numRounds = j * ψ.numRounds + ψ.numRounds := by ring
        omega
      rw [hstep_end, ωSequence.take_succ', ParityGame.runFrom₁_append,
        ParityGame.runFrom₁_cons, ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂,
        qbfGameBuilder_e₂_val]
      have hmod_last : (j * ψ.numRounds + (ψ.numRounds - 1)) % ψ.numRounds = ψ.numRounds - 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv_last : (j * ψ.numRounds + (ψ.numRounds - 1)) / ψ.numRounds = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have ha_last :
          (w (1 + ψ.numRounds + (j * ψ.numRounds + (ψ.numRounds - 1)))).1 =
            (w (1 + (ψ.numRounds - 1))).1 := by rw [hP3_a, hmod_last]
      have hb_last :
          (w (1 + ψ.numRounds + (j * ψ.numRounds + (ψ.numRounds - 1)))).2 =
            (w (1 + (ψ.numRounds - 1))).2 := by rw [hP3_b, hmod_last]
      have hleg_last := hP2 (ψ.numRounds - 1) (by omega)
      have hy_last := hy_phase2 (ψ.numRounds - 1) (by omega)
      let satMid := satPrefix j (ψ.numRounds - 1) ||
        clauseHasLit (ψ.clauses.getD j []) false (ψ.numRounds - 1)
          (decide ((w (1 + (ψ.numRounds - 1))).1.val % 2 = 1))
      have hlt_kr : j * ψ.numRounds + (ψ.numRounds - 1) < ψ.numRounds * ψ.clauses.length := by
        have : (j + 1) * ψ.numRounds ≤ ψ.clauses.length * ψ.numRounds :=
          Nat.mul_le_mul_right ψ.numRounds hj_lt
        nlinarith
      have he1_mid :
          (G.e₁ (G.runFrom₁ G.init
              (w.take (1 + ψ.numRounds + (j * ψ.numRounds + (ψ.numRounds - 1)))))
            (w (1 + ψ.numRounds + (j * ψ.numRounds + (ψ.numRounds - 1)))).1).val =
            1 + ψ.numRounds + 2 * (j * ψ.numRounds + (ψ.numRounds - 1)) + satMid.toNat := by
        rw [qbfGameBuilder_e₁_val, hprev, ha_last, qbfE1Fn_phase3 ψ hlt_kr]
        have hne2k : (w (1 + (ψ.numRounds - 1))).1.val ≠ 2 * ψ.numRounds := by omega
        have hpol_eq : decide ((w (1 + (ψ.numRounds - 1))).1.val = 2 * (ψ.numRounds - 1) + 1) =
            decide ((w (1 + (ψ.numRounds - 1))).1.val % 2 = 1) := by
          rcases hleg_last with hleg_last | hleg_last <;> simp [hleg_last]
        simp only [hne2k, ↓reduceIte, hmod_last, hdiv_last, hpol_eq]
        rcases hleg_last with hleg_last | hleg_last <;> simp [hleg_last, satMid]
      rw [he1_mid, hb_last, qbfE2Fn_phase3_true ψ hlt_kr]
      have hpol_y : decide ((w (1 + (ψ.numRounds - 1))).2.val = 2 * (ψ.numRounds - 1) + 1) =
          f (xbs.take (ψ.numRounds - 1 + 1)) := by
        rw [hy_last]; cases f (xbs.take (ψ.numRounds - 1 + 1)) <;> simp
      have hby_leg :
          (decide ((w (1 + (ψ.numRounds - 1))).2.val = 2 * (ψ.numRounds - 1)) ||
            decide ((w (1 + (ψ.numRounds - 1))).2.val = 2 * (ψ.numRounds - 1) + 1)) = true := by
        rw [hy_last]; cases f (xbs.take (ψ.numRounds - 1 + 1)) <;> simp
      have hnot_lt : ¬(ψ.numRounds - 1 + 1 < ψ.numRounds) := by omega
      have hsat_fin : (satMid || clauseHasLit (ψ.clauses.getD j []) true (ψ.numRounds - 1)
          (f (xbs.take (ψ.numRounds - 1 + 1)))) = true := by
        have hs := hsatPrefix_k j hj_lt
        rw [show ψ.numRounds = (ψ.numRounds - 1) + 1 by omega] at hs
        simpa [satPrefix, satMid] using hs
      simp only [hmod_last, hdiv_last]
      rw [hby_leg]
      simp only [↓reduceIte, hpol_y, hnot_lt, hsat_fin, Bool.not_true, Bool.false_eq_true]
  have hvEnd : (G.runFrom₁ G.init
      (w.take (1 + ψ.numRounds + ψ.clauses.length * ψ.numRounds))).val =
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length := by
    simpa using hclause_run ψ.clauses.length le_rfl
  have ha_end : (w (1 + ψ.numRounds + ψ.clauses.length * ψ.numRounds)).1 = (w 1).1 := by
    rw [hP3_a, Nat.mul_mod_left]
  have hne_end : (w (1 + ψ.numRounds + ψ.clauses.length * ψ.numRounds)).1.val ≠
      2 * ψ.numRounds := by
    rw [ha_end]
    have h := hP2 0 hk
    simp only [Nat.add_zero] at h
    omega
  refine hwin_at_e1 (1 + ψ.numRounds + ψ.clauses.length * ψ.numRounds) ?_
  rw [qbfGameBuilder_e₁_val, hvEnd, qbfE1Fn_vEnd]
  simp [hne_end]

/-! ### Backward Direction: `¬ψ.Valid →` Counter-`(k + 1)`-Transducer Against Any `σ₂` -/

private def counterTransducer (ψ : AlternatingQBF) (hk : 0 < ψ.numRounds)
    (expA : Fin ψ.numRounds → Fin (qbfGame ψ).numSigma)
    (expB : Fin ψ.numRounds → Fin (qbfGame ψ).numGamma) :
    KTransducer (Fin (qbfGame ψ).numSigma) (Fin (qbfGame ψ).numGamma) (ψ.numRounds + 1) where
  start := ⟨0, by omega⟩
  label m :=
    if h : m.val = 0 then ⟨2 * ψ.numRounds, by simp⟩
    else expA ⟨m.val - 1, by omega⟩
  tr m b :=
    if h : m.val = 0 then ⟨1, by omega⟩
    else
      let i : Fin ψ.numRounds := ⟨m.val - 1, by omega⟩
      if b = expB i then
        if hnext : i.val + 1 < ψ.numRounds then ⟨i.val + 2, by omega⟩
        else ⟨1, by omega⟩
      else ⟨0, by omega⟩

private lemma counterTransducer_label_zero (ψ : AlternatingQBF) (hk : 0 < ψ.numRounds)
    (expA : Fin ψ.numRounds → Fin (qbfGame ψ).numSigma)
    (expB : Fin ψ.numRounds → Fin (qbfGame ψ).numGamma)
    {m : Fin (ψ.numRounds + 1)} (hm : m.val = 0) :
    (counterTransducer ψ hk expA expB).label m = ⟨2 * ψ.numRounds, by simp⟩ := by
  simp only [counterTransducer, hm, ↓reduceDIte]

private lemma counterTransducer_label_succ (ψ : AlternatingQBF) (hk : 0 < ψ.numRounds)
    (expA : Fin ψ.numRounds → Fin (qbfGame ψ).numSigma)
    (expB : Fin ψ.numRounds → Fin (qbfGame ψ).numGamma)
    {m : Fin (ψ.numRounds + 1)} {i : ℕ} (hi : i < ψ.numRounds) (hm : m.val = 1 + i) :
    (counterTransducer ψ hk expA expB).label m = expA ⟨i, hi⟩ := by
  have hne : m.val ≠ 0 := by omega
  simp only [counterTransducer, hne, ↓reduceDIte]
  congr 1; exact Fin.ext (by dsimp only; omega)

private lemma counterTransducer_tr_match (ψ : AlternatingQBF) (hk : 0 < ψ.numRounds)
    (expA : Fin ψ.numRounds → Fin (qbfGame ψ).numSigma)
    (expB : Fin ψ.numRounds → Fin (qbfGame ψ).numGamma)
    {m : Fin (ψ.numRounds + 1)} {i : ℕ} (hi : i < ψ.numRounds) (hm : m.val = 1 + i)
    {b : Fin (qbfGame ψ).numGamma} (hb : b = expB ⟨i, hi⟩) :
    ((counterTransducer ψ hk expA expB).tr m b).val =
      if i + 1 < ψ.numRounds then i + 2 else 1 := by
  have hne : m.val ≠ 0 := by omega
  have hmi : (⟨m.val - 1, by omega⟩ : Fin ψ.numRounds) = ⟨i, hi⟩ :=
    Fin.ext (by dsimp only; omega)
  simp only [counterTransducer, hne, ↓reduceDIte]
  have heq : b = expB ⟨m.val - 1, by omega⟩ := by rw [hmi]; exact hb
  simp only [heq, ↓reduceIte]
  have hsub : m.val - 1 = i := by omega
  by_cases hlt : i + 1 < ψ.numRounds
  · have hlt' : m.val - 1 + 1 < ψ.numRounds := by omega
    simp only [hlt, hlt', ↓reduceDIte, ↓reduceIte]; omega
  · have hlt' : ¬(m.val - 1 + 1 < ψ.numRounds) := by omega
    simp only [hlt, hlt', ↓reduceDIte, ↓reduceIte]

private lemma counterTransducer_tr_ne (ψ : AlternatingQBF) (hk : 0 < ψ.numRounds)
    (expA : Fin ψ.numRounds → Fin (qbfGame ψ).numSigma)
    (expB : Fin ψ.numRounds → Fin (qbfGame ψ).numGamma)
    {m : Fin (ψ.numRounds + 1)} {i : ℕ} (hi : i < ψ.numRounds) (hm : m.val = 1 + i)
    {b : Fin (qbfGame ψ).numGamma} (hb : b ≠ expB ⟨i, hi⟩) :
    ((counterTransducer ψ hk expA expB).tr m b).val = 0 := by
  have hne : m.val ≠ 0 := by omega
  have hmi : (⟨m.val - 1, by omega⟩ : Fin ψ.numRounds) = ⟨i, hi⟩ :=
    Fin.ext (by dsimp only; omega)
  simp only [counterTransducer, hne, ↓reduceDIte]
  have hne' : b ≠ expB ⟨m.val - 1, by omega⟩ := by rw [hmi]; exact hb
  simp only [hne', ↓reduceIte]

private theorem counterTransducer_phase3_inv
    (ψ : AlternatingQBF) (hk : 0 < ψ.numRounds) (hr_pos : 0 < ψ.clauses.length)
    (g : List Bool → Bool) (ybsK : List Bool)
    (expA : Fin ψ.numRounds → Fin (qbfGame ψ).numSigma)
    (expB : Fin ψ.numRounds → Fin (qbfGame ψ).numGamma)
    (hexpA : ∀ i : Fin ψ.numRounds, (expA i).val = 2 * i.val + (g (ybsK.take i.val)).toNat)
    (hP2_leg : ∀ i : Fin ψ.numRounds,
      (expB i).val = 2 * i.val ∨ (expB i).val = 2 * i.val + 1)
    (hybsK_get : ∀ i (hi : i < ψ.numRounds),
      ybsK.getD i false = decide ((expB ⟨i, hi⟩).val = 2 * i + 1))
    (jStar : ℕ) (hjStar_lt : jStar < ψ.clauses.length)
    (hjStar_false : AlternatingQBF.evalClause (fun i => g (ybsK.take i))
      (fun i => ybsK.getD i false) (ψ.clauses.getD jStar []) = false)
    (σ₂ : P2Strategy (Fin (qbfGame ψ).numSigma) (Fin (qbfGame ψ).numGamma))
    (hpos_base :
      let G := (qbfGame ψ).toParityGame (qbfGameBuilder_wellFormed true ψ hk)
      let T := counterTransducer ψ hk expA expB
      (G.runFrom₁ G.init ((outcome T.toStrategy σ₂).take (1 + ψ.numRounds))).val =
        1 + ψ.numRounds)
    (hm_base :
      let T := counterTransducer ψ hk expA expB
      (T.mtr T.start (((outcome T.toStrategy σ₂).take (1 + ψ.numRounds)).map Prod.snd)).val = 1) :
    let G := (qbfGame ψ).toParityGame (qbfGameBuilder_wellFormed true ψ hk)
    let T := counterTransducer ψ hk expA expB
    let w := outcome T.toStrategy σ₂
    ∀ t : ℕ,
      let u := (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t))).val
      let m := T.mtr T.start ((w.take (1 + ψ.numRounds + t)).map Prod.snd)
      u = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 ∨
      (m.val = 0 ∧ 1 + ψ.numRounds < u ∧
        u ≤ 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length) ∨
      (t < ψ.clauses.length * ψ.numRounds ∧ t / ψ.numRounds ≤ jStar ∧
        m.val = 1 + t % ψ.numRounds ∧
        ∃ sat : Bool, u = 1 + ψ.numRounds + 2 * t + sat.toNat ∧
          (sat = true → ∃ i < t % ψ.numRounds,
            clauseHasLit (ψ.clauses.getD (t / ψ.numRounds) []) false i (g (ybsK.take i)) = true ∨
            clauseHasLit (ψ.clauses.getD (t / ψ.numRounds) []) true i (ybsK.getD i false) =
              true)) := by
  intro G T w t
  have hP1Abs := qbfGame_p1Win_absorbing true ψ hk
  have hP1 : ∀ n, (w n).1 = T.toStrategy (w.take n) :=
    (agreesWithP1_iff _ _).mp (outcome_agreesWithP1 T.toStrategy σ₂)
  have hmul2 : 2 * ψ.numRounds * ψ.clauses.length = 2 * (ψ.numRounds * ψ.clauses.length) :=
    Nat.mul_assoc 2 _ _
  induction t with
  | zero =>
    right; right
    refine ⟨Nat.mul_pos hr_pos hk, by simp, ?_, false, ?_, fun h => by cases h⟩
    · simp only [Nat.add_zero, Nat.zero_mod]; exact hm_base
    · simp only [Nat.add_zero, Nat.mul_zero, Bool.toNat_false]; exact hpos_base
  | succ t ih =>
    set u := (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t))).val
    set m := T.mtr T.start ((w.take (1 + ψ.numRounds + t)).map Prod.snd)
    have ha_t : (w (1 + ψ.numRounds + t)).1 = T.label m := hP1 (1 + ψ.numRounds + t)
    have hm_next : T.mtr T.start ((w.take (1 + ψ.numRounds + (t + 1))).map Prod.snd) =
        T.tr m (w (1 + ψ.numRounds + t)).2 := by
      rw [show 1 + ψ.numRounds + (t + 1) = (1 + ψ.numRounds + t) + 1 by omega,
        ωSequence.take_succ', List.map_append, List.map_singleton, Cslib.FLTS.mtr_concat_eq]
    have hu_next : (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + (t + 1)))).val =
        (G.e₂ (G.e₁ (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t)))
          (w (1 + ψ.numRounds + t)).1) (w (1 + ψ.numRounds + t)).2).val := by
      rw [show 1 + ψ.numRounds + (t + 1) = (1 + ψ.numRounds + t) + 1 by omega,
        ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
        ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂]
    rcases ih with hp1 | ⟨hm0, hgt, hle⟩ | ⟨ht_lt, hj_le, hm_eq, sat, hu_eq, hsat⟩
    · left
      have hfin : G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t)) =
          ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1, by simp⟩ :=
        Fin.ext hp1
      rw [hu_next, hfin, hP1Abs.1, hP1Abs.2]
    · left
      have hm0' : m.val = 0 := hm0
      have ha_e : (w (1 + ψ.numRounds + t)).1.val = 2 * ψ.numRounds := by
        rw [ha_t, counterTransducer_label_zero ψ hk expA expB hm0']
      have he1_p1 : (G.e₁ (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t)))
          (w (1 + ψ.numRounds + t)).1).val =
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length := by
        rw [qbfGameBuilder_e₁_val, ha_e]
        change qbfE1Fn ψ u (2 * ψ.numRounds) = _
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [qbfE1Fn_phase3_enforce ψ (by omega) hlt]
        · rw [heq, qbfE1Fn_vEnd]; simp
      have hfin2 : G.e₁ (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t)))
          (w (1 + ψ.numRounds + t)).1 =
          ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length, by simp⟩ :=
        Fin.ext he1_p1
      rw [hu_next, hfin2, hP1Abs.2]
    · set i := t % ψ.numRounds
      set j := t / ψ.numRounds
      have hi_lt : i < ψ.numRounds := Nat.mod_lt t hk
      have hj_lt : j < ψ.clauses.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have ht_kr : t < ψ.numRounds * ψ.clauses.length := by rwa [Nat.mul_comm]
      have hm_eq' : m.val = 1 + i := hm_eq
      have ha_eq : (w (1 + ψ.numRounds + t)).1 = expA ⟨i, hi_lt⟩ := by
        rw [ha_t, counterTransducer_label_succ ψ hk expA expB hi_lt hm_eq']
      let satMid := sat || clauseHasLit (ψ.clauses.getD j []) false i (g (ybsK.take i))
      have he1_mid : (G.e₁ (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t)))
          (w (1 + ψ.numRounds + t)).1).val = 1 + ψ.numRounds + 2 * t + satMid.toNat := by
        rw [qbfGameBuilder_e₁_val]
        change qbfE1Fn ψ u (w (1 + ψ.numRounds + t)).1.val = _
        rw [hu_eq, ha_eq, qbfE1Fn_phase3 ψ ht_kr]
        have hA := hexpA ⟨i, hi_lt⟩
        have hne2k : (expA ⟨i, hi_lt⟩).val ≠ 2 * ψ.numRounds := by
          rw [hA]; cases g (ybsK.take i) <;> simp <;> omega
        have hpol : decide ((expA ⟨i, hi_lt⟩).val = 2 * i + 1) = g (ybsK.take i) := by
          rw [hA]; cases g (ybsK.take i) <;> simp
        have hlegA : (decide ((expA ⟨i, hi_lt⟩).val = 2 * i) ||
            decide ((expA ⟨i, hi_lt⟩).val = 2 * i + 1)) = true := by
          rw [hA]; cases g (ybsK.take i) <;> simp
        simp only [hne2k, ↓reduceIte]
        rw [show t % ψ.numRounds = i from rfl, show t / ψ.numRounds = j from rfl, hlegA]
        simp only [↓reduceIte, hpol, satMid]
      set b := (w (1 + ψ.numRounds + t)).2
      have he2_step :
          (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + (t + 1)))).val =
            if (decide (b.val = 2 * i) || decide (b.val = 2 * i + 1)) = true then
              let pol := decide (b.val = 2 * i + 1)
              let sat' := satMid || clauseHasLit (ψ.clauses.getD j []) true i pol
              if i + 1 < ψ.numRounds then 1 + ψ.numRounds + 2 * (t + 1) + sat'.toNat
              else if !sat' then 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1
              else if j + 1 < ψ.clauses.length then 1 + ψ.numRounds + 2 * ((j + 1) * ψ.numRounds)
              else 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length
            else 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
        rw [hu_next, qbfGameBuilder_e₂_val, he1_mid, qbfE2Fn_phase3_true ψ ht_kr]
      by_cases hb_eq : b = expB ⟨i, hi_lt⟩
      · have hbleg : (decide (b.val = 2 * i) || decide (b.val = 2 * i + 1)) = true := by
          rw [hb_eq]
          rcases hP2_leg ⟨i, hi_lt⟩ with h | h <;> simp [h]
        have hpol : decide (b.val = 2 * i + 1) = ybsK.getD i false := by
          rw [hb_eq, hybsK_get i hi_lt]
        let sat' := satMid || clauseHasLit (ψ.clauses.getD j []) true i (ybsK.getD i false)
        rw [hbleg] at he2_step
        simp only [↓reduceIte, hpol] at he2_step
        have hm_tr := counterTransducer_tr_match ψ hk expA expB hi_lt hm_eq' hb_eq
        by_cases hwrap : i + 1 < ψ.numRounds
        · right; right
          have hdecomp : ψ.numRounds * j + i = t := Nat.div_add_mod t ψ.numRounds
          have ht1_lt : t + 1 < ψ.clauses.length * ψ.numRounds := by
            have hmul : (j + 1) * ψ.numRounds ≤ ψ.clauses.length * ψ.numRounds :=
              Nat.mul_le_mul_right ψ.numRounds hj_lt
            nlinarith
          have hmod1 : (t + 1) % ψ.numRounds = i + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < ψ.numRounds),
              Nat.mod_eq_of_lt hwrap]
          have hdiv1 : (t + 1) / ψ.numRounds = j := by
            have h1 : t + 1 = (i + 1) + j * ψ.numRounds := by linarith [Nat.mul_comm j ψ.numRounds]
            rw [h1, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hwrap, Nat.zero_add]
          refine ⟨ht1_lt, hdiv1 ▸ hj_le, ?_, sat', ?_, ?_⟩
          · rw [hm_next, hm_tr]; simp only [hwrap, ↓reduceIte, hmod1]; omega
          · rw [he2_step]; simp only [hwrap, ↓reduceIte]; rfl
          · intro hsat'
            rw [hmod1, hdiv1]
            simp only [sat', satMid, Bool.or_eq_true] at hsat'
            rcases hsat' with (hs | hx) | hy
            · obtain ⟨i', hi', hcl⟩ := hsat hs
              exact ⟨i', by omega, hcl⟩
            · exact ⟨i, by omega, Or.inl hx⟩
            · exact ⟨i, by omega, Or.inr hy⟩
        · simp only [hwrap, ↓reduceIte] at he2_step
          by_cases hsat'_t : sat' = true
          · have hj_ne : j ≠ jStar := by
              intro hjj
              have hwitness : ∃ i' < ψ.numRounds,
                  clauseHasLit (ψ.clauses.getD j []) false i' (g (ybsK.take i')) = true ∨
                  clauseHasLit (ψ.clauses.getD j []) true i' (ybsK.getD i' false) = true := by
                simp only [sat', satMid, Bool.or_eq_true] at hsat'_t
                rcases hsat'_t with (hs | hx) | hy
                · obtain ⟨i', hi', hcl⟩ := hsat hs
                  exact ⟨i', by omega, hcl⟩
                · exact ⟨i, hi_lt, Or.inl hx⟩
                · exact ⟨i, hi_lt, Or.inr hy⟩
              obtain ⟨i', _, hcl | hcl⟩ := hwitness
              · rw [clauseHasLit_eq_true_iff] at hcl
                have hev : AlternatingQBF.evalClause (fun p => g (ybsK.take p))
                    (fun p => ybsK.getD p false) (ψ.clauses.getD j []) = true := by
                  rw [AlternatingQBF.evalClause_eq_true_iff]
                  exact ⟨((false, i'), g (ybsK.take i')), hcl, rfl⟩
                rw [hjj, hjStar_false] at hev
                exact Bool.noConfusion hev
              · rw [clauseHasLit_eq_true_iff] at hcl
                have hev : AlternatingQBF.evalClause (fun p => g (ybsK.take p))
                    (fun p => ybsK.getD p false) (ψ.clauses.getD j []) = true := by
                  rw [AlternatingQBF.evalClause_eq_true_iff]
                  exact ⟨((true, i'), ybsK.getD i' false), hcl, rfl⟩
                rw [hjj, hjStar_false] at hev
                exact Bool.noConfusion hev
            have hj1_le : j + 1 ≤ jStar := by omega
            have hj1 : j + 1 < ψ.clauses.length := by omega
            right; right
            have hdecomp : ψ.numRounds * j + i = t := Nat.div_add_mod t ψ.numRounds
            have ht1_eq : t + 1 = (j + 1) * ψ.numRounds := by
              have hi_eq : i = ψ.numRounds - 1 := by omega
              have h1 : (j + 1) * ψ.numRounds = j * ψ.numRounds + ψ.numRounds := by ring
              have h2 : ψ.numRounds * j = j * ψ.numRounds := Nat.mul_comm _ _
              omega
            have hmod1 : (t + 1) % ψ.numRounds = 0 := by rw [ht1_eq, Nat.mul_mod_left]
            have hdiv1 : (t + 1) / ψ.numRounds = j + 1 := by rw [ht1_eq, Nat.mul_div_cancel _ hk]
            have ht1_lt : t + 1 < ψ.clauses.length * ψ.numRounds := by
              rw [ht1_eq]; exact Nat.mul_lt_mul_of_pos_right hj1 hk
            refine ⟨ht1_lt, hdiv1 ▸ hj1_le, ?_, false, ?_, fun h => by cases h⟩
            · rw [hm_next, hm_tr]; simp only [hwrap, ↓reduceIte, hmod1]
            · rw [he2_step]
              change (if !sat' then _ else if j + 1 < ψ.clauses.length then _ else _) = _
              simp only [hsat'_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hj1, ht1_eq,
                Bool.toNat_false, Nat.add_zero]
          · left
            rw [he2_step]
            have hsf : sat' = false := Bool.eq_false_iff.mpr hsat'_t
            change (if !sat' then _ else _) = _
            simp only [hsf, Bool.not_false, ↓reduceIte]
      · have hm_zero := counterTransducer_tr_ne ψ hk expA expB hi_lt hm_eq' hb_eq
        by_cases hbleg : (decide (b.val = 2 * i) || decide (b.val = 2 * i + 1)) = true
        · simp only [hbleg, ↓reduceIte] at he2_step
          by_cases hwrap : i + 1 < ψ.numRounds
          · right; left
            refine ⟨by rw [hm_next, hm_zero], ?_, ?_⟩
            · rw [he2_step]; simp only [hwrap, ↓reduceIte]; omega
            · rw [he2_step]; simp only [hwrap, ↓reduceIte]
              have hdecomp : ψ.numRounds * j + i = t := Nat.div_add_mod t ψ.numRounds
              have hlt1 : t + 1 < ψ.numRounds * ψ.clauses.length := by
                have hmul : (j + 1) * ψ.numRounds ≤ ψ.clauses.length * ψ.numRounds :=
                  Nat.mul_le_mul_right ψ.numRounds hj_lt
                nlinarith
              have hbool : (satMid || clauseHasLit (ψ.clauses.getD j []) true i
                  (decide (b.val = 2 * i + 1))).toNat ≤ 1 := by
                cases satMid || clauseHasLit (ψ.clauses.getD j []) true i
                  (decide (b.val = 2 * i + 1)) <;> decide
              omega
          · simp only [hwrap, ↓reduceIte] at he2_step
            by_cases hsat' : (satMid || clauseHasLit (ψ.clauses.getD j []) true i
                (decide (b.val = 2 * i + 1))) = true
            · simp only [hsat', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he2_step
              right; left
              refine ⟨by rw [hm_next, hm_zero], ?_, ?_⟩
              · rw [he2_step]; split_ifs with hj1
                · have : 0 < (j + 1) * ψ.numRounds := Nat.mul_pos (Nat.succ_pos j) hk
                  omega
                · have : 0 < ψ.numRounds * ψ.clauses.length := Nat.mul_pos hk hr_pos
                  omega
              · rw [he2_step]; split_ifs with hj1
                · have hmul : (j + 1) * ψ.numRounds ≤ (ψ.clauses.length - 1) * ψ.numRounds :=
                    Nat.mul_le_mul_right ψ.numRounds (by omega)
                  have hle : (j + 1) * ψ.numRounds ≤ ψ.numRounds * ψ.clauses.length := by
                    have : (ψ.clauses.length - 1) * ψ.numRounds ≤
                        ψ.clauses.length * ψ.numRounds :=
                      Nat.mul_le_mul_right ψ.numRounds (by omega)
                    nlinarith
                  omega
                · omega
            · left
              rw [he2_step]
              have hsf : (satMid || clauseHasLit (ψ.clauses.getD j []) true i
                  (decide (b.val = 2 * i + 1))) = false := Bool.eq_false_iff.mpr hsat'
              simp only [hsf, Bool.not_false, ↓reduceIte]
        · left
          rw [he2_step]
          have hbf : (decide (b.val = 2 * i) || decide (b.val = 2 * i + 1)) = false :=
            Bool.eq_false_iff.mpr hbleg
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]

private theorem theorem1_mpr (ψ : AlternatingQBF) (hk : 0 < ψ.numRounds) (hb : ψ.InBounds)
    (hWin : ((qbfGame ψ).toParityGame (qbfGameBuilder_wellFormed true ψ hk)).P2WinsAgainstKReach
      (ψ.numRounds + 1)) :
    ψ.Valid := by
  set inst := qbfGame ψ
  have hwf := qbfGameBuilder_wellFormed true ψ hk
  set G := inst.toParityGame hwf
  have hP1Abs := qbfGame_p1Win_absorbing true ψ hk
  have hinit : G.init.val = 0 := by
    rw [FinGameInstance.toParityGame_init_val, qbfGameBuilder_init]
  have hnumS : inst.numSigma = 2 * ψ.numRounds + 1 := qbfGameBuilder_numSigma true ψ
  by_contra hnotValid
  obtain ⟨g, hg⟩ := (ψ.not_valid_iff_exists_counterSkolem hb).mp hnotValid
  rw [ParityGame.p2WinsAgainstKReach_iff] at hWin
  obtain ⟨σ₂, hσ₂⟩ := hWin
  let actE : Fin inst.numSigma := ⟨2 * ψ.numRounds, by rw [hnumS]; omega⟩
  let b₀ : Fin inst.numGamma := σ₂ [] actE
  let stepA (i : ℕ) (ybs : List Bool) : Fin inst.numSigma :=
    if hi : i < ψ.numRounds then
      ⟨2 * i + (g ybs).toNat, by have := hnumS; cases g ybs <;> simp <;> omega⟩
    else actE
  let traceP2 : ℕ → List (Fin inst.numSigma × Fin inst.numGamma) × List Bool :=
    Nat.rec ([(actE, b₀)], []) fun i acc =>
      let a := stepA i acc.2
      let b := σ₂ acc.1 a
      (acc.1 ++ [(a, b)], acc.2 ++ [decide (b.val = 2 * i + 1)])
  have htrace_len : ∀ i, (traceP2 i).1.length = 1 + i ∧ (traceP2 i).2.length = i := by
    intro i
    induction i with
    | zero => simp [traceP2]
    | succ i ih => simp [traceP2, ih.1, ih.2]; omega
  let histK := (traceP2 ψ.numRounds).1
  let ybsK := (traceP2 ψ.numRounds).2
  have hhistK_len : histK.length = 1 + ψ.numRounds := (htrace_len ψ.numRounds).1
  have hybsK_len : ybsK.length = ψ.numRounds := (htrace_len ψ.numRounds).2
  have htrace_prefix_gen : ∀ m i, i ≤ m →
      (traceP2 i).1 = (traceP2 m).1.take (1 + i) ∧ (traceP2 i).2 = (traceP2 m).2.take i := by
    intro m
    induction m with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      simp [traceP2]
    | succ m ih =>
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · simp [(htrace_len (m + 1)).1, (htrace_len (m + 1)).2]
      · obtain ⟨ih1, ih2⟩ := ih i (by omega)
        have hm1 : (traceP2 (m + 1)).1 =
            (traceP2 m).1 ++ [(stepA m (traceP2 m).2, σ₂ (traceP2 m).1 (stepA m (traceP2 m).2))] :=
          rfl
        have hm2 : (traceP2 (m + 1)).2 =
            (traceP2 m).2 ++
              [decide ((σ₂ (traceP2 m).1 (stepA m (traceP2 m).2)).val = 2 * m + 1)] :=
          rfl
        constructor
        · rw [hm1, List.take_append_of_le_length (by rw [(htrace_len m).1]; omega)]
          exact ih1
        · rw [hm2, List.take_append_of_le_length (by rw [(htrace_len m).2]; omega)]
          exact ih2
  have htrace_prefix : ∀ i ≤ ψ.numRounds, (traceP2 i).1 = histK.take (1 + i) ∧
      (traceP2 i).2 = ybsK.take i := fun i hi => htrace_prefix_gen ψ.numRounds i hi
  let expB : Fin ψ.numRounds → Fin inst.numGamma := fun i => (histK[1 + i.val]'(by omega)).2
  let expA : Fin ψ.numRounds → Fin inst.numSigma := fun i => stepA i.val (ybsK.take i.val)
  have hexpA_val : ∀ i : Fin ψ.numRounds, (expA i).val = 2 * i.val + (g (ybsK.take i.val)).toNat :=
    fun i => by simp [expA, stepA]
  let T := counterTransducer ψ hk expA expB
  set w := outcome T.toStrategy σ₂
  have hP1 : ∀ n, (w n).1 = T.toStrategy (w.take n) :=
    (agreesWithP1_iff _ _).mp (outcome_agreesWithP1 T.toStrategy σ₂)
  have hP2_ag : ∀ n, (w n).2 = σ₂ (w.take n) (w n).1 :=
    (agreesWithP2_iff _ _).mp (outcome_agreesWithP2 T.toStrategy σ₂)
  have hWinT : G.ReachWins (G.play w) := hσ₂ T
  have hw_phase12 : ∀ i ≤ ψ.numRounds, w.take (1 + i) = (traceP2 i).1 ∧
      T.mtr T.start ((w.take (1 + i)).map Prod.snd) =
        if h : i < ψ.numRounds then ⟨1 + i, by omega⟩ else ⟨1, by omega⟩ := by
    intro i hi
    induction i with
    | zero =>
      have ha0 : (w 0).1 = actE := by
        have := hP1 0
        simpa [T, counterTransducer, FiniteTransducer.toStrategy_eq, FiniteTransducer.extLabel_eq,
          Cslib.FLTS.mtr, actE] using this
      have hb0 : (w 0).2 = b₀ := by
        have := hP2_ag 0
        simpa [ha0, b₀] using this
      have hw0_eq : w 0 = (actE, b₀) := Prod.ext ha0 hb0
      have hw0 : w.take 1 = [(actE, b₀)] := by rw [ωSequence.take_one, hw0_eq]
      refine ⟨hw0, ?_⟩
      simp [hw0, T, counterTransducer, Cslib.FLTS.mtr, hk]
    | succ i ih =>
      have hi_lt : i < ψ.numRounds := by omega
      obtain ⟨ihw, ihm⟩ := ih (by omega)
      simp only [hi_lt, ↓reduceDIte] at ihm
      have ha_i : (w (1 + i)).1 = expA ⟨i, hi_lt⟩ := by
        have h1 := hP1 (1 + i)
        rw [FiniteTransducer.toStrategy_eq, FiniteTransducer.extLabel_eq, ihm] at h1
        rw [h1]
        exact counterTransducer_label_succ ψ hk expA expB hi_lt rfl
      have htr_eq : (traceP2 i).2 = ybsK.take i := (htrace_prefix i (by omega)).2
      have hstep_a : expA ⟨i, hi_lt⟩ = stepA i (traceP2 i).2 := by simp [expA, htr_eq]
      have hb_i : (w (1 + i)).2 = σ₂ (traceP2 i).1 (expA ⟨i, hi_lt⟩) := by
        have h2 := hP2_ag (1 + i)
        rw [ihw, ha_i] at h2
        exact h2
      have hw_next : w.take (1 + (i + 1)) = (traceP2 (i + 1)).1 := by
        rw [show 1 + (i + 1) = (1 + i) + 1 by omega, ωSequence.take_succ', ihw]
        change (traceP2 i).1 ++ [w (1 + i)] = (traceP2 i).1 ++ [_]
        congr 2
        exact Prod.ext (ha_i.trans hstep_a) (hb_i.trans (congrArg (σ₂ (traceP2 i).1) hstep_a))
      refine ⟨hw_next, ?_⟩
      conv_lhs =>
        rw [show 1 + (i + 1) = (1 + i) + 1 by omega, ωSequence.take_succ', List.map_append,
          List.map_singleton, Cslib.FLTS.mtr_concat_eq, ihm]
      have hexpB : expB ⟨i, hi_lt⟩ = (w (1 + i)).2 := by
        have hpre := (htrace_prefix (i + 1) hi).1
        have hidx : 1 + i < (traceP2 (i + 1)).1.length := by rw [(htrace_len (i + 1)).1]; omega
        have h1 : histK[1 + i]'(by omega) = (traceP2 (i + 1)).1[1 + i]'hidx := by
          have := congrArg (fun l => l[1 + i]?) hpre
          simp only [List.getElem?_take_of_lt (show 1 + i < 1 + (i + 1) by omega),
            List.getElem?_eq_getElem hidx,
            List.getElem?_eq_getElem (by omega : 1 + i < histK.length)] at this
          exact Option.some.inj this.symm
        have h2 : (traceP2 (i + 1)).1[1 + i]'hidx = w (1 + i) := by
          have := congrArg (fun l => l[1 + i]?) hw_next
          have hltw : 1 + i < (w.take (1 + (i + 1))).length := by simp
          rw [List.getElem?_eq_getElem hltw, List.getElem?_eq_getElem hidx,
            ωSequence.take_get] at this
          exact Option.some.inj this.symm
        simp [expB, h1, h2]
      have htr := counterTransducer_tr_match ψ hk expA expB hi_lt
        (m := ⟨1 + i, by omega⟩) rfl hexpB.symm
      apply Fin.ext
      rw [htr]
      by_cases hlt : i + 1 < ψ.numRounds
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]; omega
      · simp [hlt]
  have hw_eq_histK : ∀ i (hi : i < ψ.numRounds), w (1 + i) = histK[1 + i]'(by omega) := by
    intro i hi
    have htk := (hw_phase12 ψ.numRounds le_rfl).1
    have hopt := congrArg (fun l => l[1 + i]?) htk
    have hlt1 : 1 + i < (w.take (1 + ψ.numRounds)).length := by simp; omega
    have hlt2 : 1 + i < histK.length := by omega
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, ωSequence.take_get] at hopt
    exact Option.some.inj hopt
  have hwa_phase2 : ∀ i (hi : i < ψ.numRounds), (w (1 + i)).1 = expA ⟨i, hi⟩ := by
    intro i hi
    have h1 := hP1 (1 + i)
    have hm := (hw_phase12 i (by omega)).2
    simp only [hi, ↓reduceDIte] at hm
    rw [FiniteTransducer.toStrategy_eq, FiniteTransducer.extLabel_eq, hm] at h1
    rw [h1]
    exact counterTransducer_label_succ ψ hk expA expB hi rfl
  by_cases hP2_leg : ∀ i : Fin ψ.numRounds, (expB i).val = 2 * i.val ∨ (expB i).val = 2 * i.val + 1
  swap
  · classical
    have hex : ∃ i, ∃ hi : i < ψ.numRounds, ¬((histK[1 + i]'(by omega)).2.val = 2 * i ∨
        (histK[1 + i]'(by omega)).2.val = 2 * i + 1) := by
      by_contra h; apply hP2_leg; intro ⟨i, hi⟩
      by_contra hni; exact h ⟨i, hi, hni⟩
    set i₀ := Nat.find hex
    have hi₀ : ∃ hi : i₀ < ψ.numRounds, ¬((histK[1 + i₀]'(by omega)).2.val = 2 * i₀ ∨
        (histK[1 + i₀]'(by omega)).2.val = 2 * i₀ + 1) := Nat.find_spec hex
    have hpre_leg : ∀ i (hi : i < i₀), (histK[1 + i]'(by have := hi₀.1; omega)).2.val = 2 * i ∨
        (histK[1 + i]'(by have := hi₀.1; omega)).2.val = 2 * i + 1 := by
      intro i hi
      by_contra hni
      exact Nat.find_min hex hi ⟨by have := hi₀.1; omega, hni⟩
    have hpos : ∀ i ≤ i₀, (G.runFrom₁ G.init (w.take (1 + i))).val = 1 + i := by
      intro i hi
      induction i with
      | zero =>
        have hw1 : w.take 1 = [(actE, b₀)] := (hw_phase12 0 (by omega)).1
        rw [hw1, ParityGame.runFrom₁_cons, ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂,
          qbfGameBuilder_e₂_val]
        have he1_0 : (G.e₁ G.init actE).val = 0 := by
          rw [qbfGameBuilder_e₁_val, hinit, qbfE1Fn_phase1]; simp [actE]
        rw [he1_0, qbfE2Fn_phase1]
      | succ i ih =>
        have hprev := ih (by omega)
        have hi_k : i < ψ.numRounds := by have := hi₀.1; omega
        have hleg := hpre_leg i (by omega)
        have hwi := hw_eq_histK i hi_k
        have hwa := hwa_phase2 i hi_k
        rw [show 1 + (i + 1) = (1 + i) + 1 by omega, ωSequence.take_succ',
          ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons, ParityGame.runFrom₁_nil,
          ParityGame.step₁_eq_e₂, qbfGameBuilder_e₂_val]
        have he1_i : (G.e₁ (G.runFrom₁ G.init (w.take (1 + i))) (w (1 + i)).1).val = 1 + i := by
          rw [qbfGameBuilder_e₁_val, hprev, hwa, qbfE1Fn_phase2 ψ hi_k, hexpA_val ⟨i, hi_k⟩]
          cases g (ybsK.take i) <;> simp
        rw [he1_i, hwi, qbfE2Fn_phase2 true ψ hi_k]
        have h4 : i + 1 < ψ.numRounds := by have := hi₀.1; omega
        rcases hleg with hleg | hleg <;> simp [hleg, h4] <;> omega
    have hhit_p1 : (G.runFrom₁ G.init (w.take (1 + i₀ + 1))).val =
        1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
      rw [ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
        ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, qbfGameBuilder_e₂_val]
      have hwi₀ := hw_eq_histK i₀ hi₀.1
      have hwa₀ := hwa_phase2 i₀ hi₀.1
      have he1_i₀ : (G.e₁ (G.runFrom₁ G.init (w.take (1 + i₀))) (w (1 + i₀)).1).val = 1 + i₀ := by
        rw [qbfGameBuilder_e₁_val, hpos i₀ le_rfl, hwa₀, qbfE1Fn_phase2 ψ hi₀.1,
          hexpA_val ⟨i₀, hi₀.1⟩]
        cases g (ybsK.take i₀) <;> simp
      rw [he1_i₀, hwi₀, qbfE2Fn_phase2 true ψ hi₀.1]
      have hnot := hi₀.2
      push Not at hnot
      have h1 : (histK[1 + i₀]'(by have := hi₀.1; omega)).2.val ≠ 2 * i₀ := hnot.1
      have h2 : (histK[1 + i₀]'(by have := hi₀.1; omega)).2.val ≠ 2 * i₀ + 1 := hnot.2
      simp [h1, h2]
    rw [ParityGame.reachWins_iff] at hWinT
    obtain ⟨n, hn⟩ := hWinT
    by_cases hlt : n < 2 * (1 + i₀ + 1)
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h2m : m + m = 2 * m := by omega
        rw [h2m, ParityGame.play_eq_playFrom, ParityGame.playFrom_even, ParityGame.color_inl,
          qbfGameBuilder_color₁] at hn
        have hu_lt : (G.runFrom₁ G.init (w.take m)).val <
            1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by
          cases m with
          | zero => rw [ωSequence.take_zero, ParityGame.runFrom₁_nil, hinit]; omega
          | succ m' =>
            have := hpos m' (by omega)
            rw [show m' + 1 = 1 + m' by omega]
            have := hi₀.1; omega
        have hne : (G.runFrom₁ G.init (w.take m)).val ≠
            1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by omega
        simp [hne] at hn
      · rw [ParityGame.play_eq_playFrom, ParityGame.playFrom_odd, ParityGame.color_inr,
          qbfGameBuilder_color₂] at hn
        have hv_lt : (G.e₁ (G.runFrom₁ G.init (w.take m)) (w m).1).val <
            1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
          cases m with
          | zero =>
            have hw1 : w.take 1 = [(actE, b₀)] := (hw_phase12 0 (by omega)).1
            have ha0 : (w 0).1 = actE := by
              rw [ωSequence.take_one] at hw1
              exact congrArg Prod.fst (List.singleton_injective hw1)
            rw [ωSequence.take_zero, ParityGame.runFrom₁_nil, qbfGameBuilder_e₁_val, hinit, ha0,
              qbfE1Fn_phase1]
            simp [actE]
          | succ m' =>
            have hpm' := hpos m' (by omega)
            have hm'k : m' < ψ.numRounds := by have := hi₀.1; omega
            have hwa := hwa_phase2 m' hm'k
            rw [show m' + 1 = 1 + m' by omega, qbfGameBuilder_e₁_val, hpm', hwa,
              qbfE1Fn_phase2 ψ hm'k, hexpA_val ⟨m', hm'k⟩]
            cases g (ybsK.take m') <;> simp <;> omega
        have hne : (G.e₁ (G.runFrom₁ G.init (w.take m)) (w m).1).val ≠
            1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by omega
        simp [hne] at hn
    · have hsplit : w = w.take (1 + i₀ + 1) ++ω w.drop (1 + i₀ + 1) :=
        (ωSequence.append_take_drop _ w).symm
      have hdrop := G.playFrom_append_drop G.init (w.take (1 + i₀ + 1)) (w.drop (1 + i₀ + 1))
      rw [← hsplit, ωSequence.length_take] at hdrop
      have hfin : G.runFrom₁ G.init (w.take (1 + i₀ + 1)) =
          ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1, by simp [inst]⟩ :=
        Fin.ext hhit_p1
      rw [hfin] at hdrop
      have hreach_p1 : G.ReachWins (G.playFrom
          ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1, by simp [inst]⟩
          (w.drop (1 + i₀ + 1))) := by
        rw [ParityGame.reachWins_iff]
        refine ⟨n - 2 * (1 + i₀ + 1), ?_⟩
        rw [← hdrop]
        change G.color (G.play w (n - 2 * (1 + i₀ + 1) + 2 * (1 + i₀ + 1))) = 2
        rwa [Nat.sub_add_cancel (by omega)]
      exact qbfGame_p1Win_not_reachWins true ψ hk _ hreach_p1
  have hFals : ψ.evalMatrix (fun i => g (ybsK.take i)) (fun i => ybsK.getD i false) = false :=
    hg ybsK hybsK_len
  have hr_pos : 0 < ψ.clauses.length := by
    by_contra hr0
    have hnil : ψ.clauses = [] := List.length_eq_zero_iff.mp (by omega)
    have hT : ψ.evalMatrix (fun i => g (ybsK.take i)) (fun i => ybsK.getD i false) = true := by
      rw [AlternatingQBF.evalMatrix_eq_true_iff, hnil]; intro c hc; cases hc
    rw [hT] at hFals; exact Bool.noConfusion hFals
  have hex_j : ∃ j < ψ.clauses.length,
      AlternatingQBF.evalClause (fun i => g (ybsK.take i)) (fun i => ybsK.getD i false)
        (ψ.clauses.getD j []) = false := by
    rw [AlternatingQBF.evalMatrix_eq_false_iff] at hFals
    obtain ⟨c, hc, hcf⟩ := hFals
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨j, hj, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hcf⟩
  have hpos_p2 : ∀ i < ψ.numRounds, (G.runFrom₁ G.init (w.take (1 + i))).val = 1 + i := by
    intro i hi
    induction i with
    | zero =>
      have hw1 : w.take 1 = [(actE, b₀)] := (hw_phase12 0 (by omega)).1
      rw [hw1, ParityGame.runFrom₁_cons, ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂,
        qbfGameBuilder_e₂_val]
      have he1_0 : (G.e₁ G.init actE).val = 0 := by
        rw [qbfGameBuilder_e₁_val, hinit, qbfE1Fn_phase1]; simp [actE]
      rw [he1_0, qbfE2Fn_phase1]
    | succ i ih =>
      have hi_k : i < ψ.numRounds := by omega
      have hprev := ih hi_k
      have hleg := hP2_leg ⟨i, hi_k⟩
      have hwi := hw_eq_histK i hi_k
      have hwa := hwa_phase2 i hi_k
      rw [show 1 + (i + 1) = (1 + i) + 1 by omega, ωSequence.take_succ',
        ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons, ParityGame.runFrom₁_nil,
        ParityGame.step₁_eq_e₂, qbfGameBuilder_e₂_val]
      have he1_i : (G.e₁ (G.runFrom₁ G.init (w.take (1 + i))) (w (1 + i)).1).val = 1 + i := by
        rw [qbfGameBuilder_e₁_val, hprev, hwa, qbfE1Fn_phase2 ψ hi_k, hexpA_val ⟨i, hi_k⟩]
        cases g (ybsK.take i) <;> simp
      rw [he1_i, hwi, qbfE2Fn_phase2 true ψ hi_k]
      rcases hleg with hleg | hleg <;> simp [expB] at hleg <;> simp [hleg, hi] <;> omega
  have hpos_base : (G.runFrom₁ G.init (w.take (1 + ψ.numRounds))).val = 1 + ψ.numRounds := by
    have hlast : 1 + ψ.numRounds = (1 + (ψ.numRounds - 1)) + 1 := by omega
    conv_lhs =>
      rw [hlast, ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
        ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, qbfGameBuilder_e₂_val]
    have hkm1 : ψ.numRounds - 1 < ψ.numRounds := by omega
    have hprev := hpos_p2 (ψ.numRounds - 1) hkm1
    have hleg := hP2_leg ⟨ψ.numRounds - 1, hkm1⟩
    have hwi := hw_eq_histK (ψ.numRounds - 1) hkm1
    have hwa := hwa_phase2 (ψ.numRounds - 1) hkm1
    have he1_last :
        (G.e₁ (G.runFrom₁ G.init (w.take (1 + (ψ.numRounds - 1))))
          (w (1 + (ψ.numRounds - 1))).1).val = 1 + (ψ.numRounds - 1) := by
      rw [qbfGameBuilder_e₁_val, hprev, hwa, qbfE1Fn_phase2 ψ hkm1,
        hexpA_val ⟨ψ.numRounds - 1, hkm1⟩]
      cases g (ybsK.take (ψ.numRounds - 1)) <;> simp
    rw [he1_last, hwi, qbfE2Fn_phase2 true ψ hkm1]
    have h4 : ¬(ψ.numRounds - 1 + 1 < ψ.numRounds) := by omega
    have h5 : ψ.clauses.length ≠ 0 := by omega
    rcases hleg with hleg | hleg <;> simp [expB] at hleg <;> simp [hleg, h4, h5]
  have hno_two_before_p3 : ∀ m < 1 + ψ.numRounds,
      G.color₁ (G.runFrom₁ G.init (w.take m)) = 1 ∧
      G.color₂ (G.e₁ (G.runFrom₁ G.init (w.take m)) (w m).1) = 1 := by
    intro m hm
    constructor
    · rw [qbfGameBuilder_color₁]
      have hu_lt : (G.runFrom₁ G.init (w.take m)).val <
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by
        cases m with
        | zero => rw [ωSequence.take_zero, ParityGame.runFrom₁_nil, hinit]; omega
        | succ m' =>
          have := hpos_p2 m' (by omega)
          rw [show m' + 1 = 1 + m' by omega]; omega
      have hne : (G.runFrom₁ G.init (w.take m)).val ≠
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by omega
      simp [hne]
    · rw [qbfGameBuilder_color₂]
      have hv_lt : (G.e₁ (G.runFrom₁ G.init (w.take m)) (w m).1).val <
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
        cases m with
        | zero =>
          have hw1 : w.take 1 = [(actE, b₀)] := (hw_phase12 0 (by omega)).1
          have ha0 : (w 0).1 = actE := by
            rw [ωSequence.take_one] at hw1
            exact congrArg Prod.fst (List.singleton_injective hw1)
          rw [ωSequence.take_zero, ParityGame.runFrom₁_nil, qbfGameBuilder_e₁_val, hinit, ha0,
            qbfE1Fn_phase1]
          simp [actE]
        | succ m' =>
          have hm'k : m' < ψ.numRounds := by omega
          have hpm' := hpos_p2 m' hm'k
          have hwa := hwa_phase2 m' hm'k
          rw [show m' + 1 = 1 + m' by omega, qbfGameBuilder_e₁_val, hpm', hwa,
            qbfE1Fn_phase2 ψ hm'k, hexpA_val ⟨m', hm'k⟩]
          cases g (ybsK.take m') <;> simp <;> omega
      have hne : (G.e₁ (G.runFrom₁ G.init (w.take m)) (w m).1).val ≠
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by omega
      simp [hne]
  have hybsK_get : ∀ i (hi : i < ψ.numRounds),
      ybsK.getD i false = decide ((expB ⟨i, hi⟩).val = 2 * i + 1) := by
    intro i hi
    have hpre := (htrace_prefix (i + 1) hi).2
    have hlen_y : (traceP2 (i + 1)).2.length = i + 1 := (htrace_len (i + 1)).2
    have hget_y : ybsK[i]'(by omega) = (traceP2 (i + 1)).2[i]'(by omega) := by
      have := congrArg (fun l => l[i]?) hpre
      simp only [List.getElem?_take_of_lt (show i < i + 1 by omega),
        List.getElem?_eq_getElem (show i < (traceP2 (i + 1)).2.length by omega),
        List.getElem?_eq_getElem (show i < ybsK.length by omega)] at this
      exact Option.some.inj this.symm
    have hget_h : histK[1 + i]'(by omega) =
        (traceP2 (i + 1)).1[1 + i]'(by rw [(htrace_len (i + 1)).1]; omega) := by
      have hpreH := (htrace_prefix (i + 1) hi).1
      have := congrArg (fun l => l[1 + i]?) hpreH
      simp only [List.getElem?_take_of_lt (show 1 + i < 1 + (i + 1) by omega),
        List.getElem?_eq_getElem
          (show 1 + i < (traceP2 (i + 1)).1.length by rw [(htrace_len (i + 1)).1]; omega),
        List.getElem?_eq_getElem (show 1 + i < histK.length by omega)] at this
      exact Option.some.inj this.symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ybsK.length),
      Option.getD_some, hget_y]
    simp only [expB, hget_h, traceP2]
    rw [List.getElem_append_right (by rw [(htrace_len i).2]),
      List.getElem_append_right (by rw [(htrace_len i).1])]
    simp
  obtain ⟨jStar, hjStar_lt, hjStar_false⟩ := hex_j
  have hm_base : (T.mtr T.start ((w.take (1 + ψ.numRounds)).map Prod.snd)).val = 1 := by
    have hm0 := (hw_phase12 ψ.numRounds le_rfl).2
    simp only [lt_self_iff_false, ↓reduceDIte] at hm0
    exact congrArg Fin.val hm0
  have hinv_only := counterTransducer_phase3_inv ψ hk hr_pos g ybsK expA expB hexpA_val hP2_leg
    hybsK_get jStar hjStar_lt hjStar_false σ₂ hpos_base hm_base
  have hmul2 : 2 * ψ.numRounds * ψ.clauses.length = 2 * (ψ.numRounds * ψ.clauses.length) :=
    Nat.mul_assoc 2 _ _
  have hno_two_p3 : ∀ t,
      G.color₁ (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t))) = 1 ∧
      G.color₂ (G.e₁ (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t)))
        (w (1 + ψ.numRounds + t)).1) = 1 := by
    intro t
    set u := (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t))).val
    set m := T.mtr T.start ((w.take (1 + ψ.numRounds + t)).map Prod.snd)
    have ha_t : (w (1 + ψ.numRounds + t)).1 = T.label m := hP1 (1 + ψ.numRounds + t)
    have hinv_t :
        u = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 ∨
        (m.val = 0 ∧ 1 + ψ.numRounds < u ∧
          u ≤ 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length) ∨
        (t < ψ.clauses.length * ψ.numRounds ∧ t / ψ.numRounds ≤ jStar ∧
          m.val = 1 + t % ψ.numRounds ∧
          ∃ sat : Bool, u = 1 + ψ.numRounds + 2 * t + sat.toNat ∧
            (sat = true → ∃ i < t % ψ.numRounds,
              clauseHasLit (ψ.clauses.getD (t / ψ.numRounds) []) false i (g (ybsK.take i)) = true ∨
              clauseHasLit (ψ.clauses.getD (t / ψ.numRounds) []) true i (ybsK.getD i false) =
                true)) :=
      hinv_only t
    have hu_lt : u < 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by
      rcases hinv_t with hp1 | ⟨_, _, hle⟩ | ⟨ht_lt, _, _, sat, hu_eq, _⟩
      · omega
      · omega
      · have : sat.toNat ≤ 1 := by cases sat <;> decide
        have : ψ.clauses.length * ψ.numRounds = ψ.numRounds * ψ.clauses.length := Nat.mul_comm _ _
        omega
    have hv_lt :
        (G.e₁ (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t)))
          (w (1 + ψ.numRounds + t)).1).val <
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
      rcases hinv_t with hp1 | ⟨hm0, hgt, hle⟩ | ⟨ht_lt, _, hm_eq, sat, hu_eq, _⟩
      · have hfin : G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t)) =
            ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1, by simp [inst]⟩ :=
          Fin.ext hp1
        rw [hfin, hP1Abs.1]; simp
      · have hm0' : m.val = 0 := hm0
        have ha_e : (w (1 + ψ.numRounds + t)).1.val = 2 * ψ.numRounds := by
          rw [ha_t, counterTransducer_label_zero ψ hk expA expB hm0']
        rw [qbfGameBuilder_e₁_val, ha_e]
        change qbfE1Fn ψ u (2 * ψ.numRounds) < _
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [qbfE1Fn_phase3_enforce ψ (by omega) hlt]; omega
        · rw [heq, qbfE1Fn_vEnd]; simp
      · set i := t % ψ.numRounds
        have hi_lt : i < ψ.numRounds := Nat.mod_lt t hk
        have ht_kr : t < ψ.numRounds * ψ.clauses.length := by rwa [Nat.mul_comm]
        have hm_eq' : m.val = 1 + i := hm_eq
        have ha_eq : (w (1 + ψ.numRounds + t)).1 = expA ⟨i, hi_lt⟩ := by
          rw [ha_t, counterTransducer_label_succ ψ hk expA expB hi_lt hm_eq']
        rw [qbfGameBuilder_e₁_val]
        change qbfE1Fn ψ u (w (1 + ψ.numRounds + t)).1.val < _
        rw [hu_eq, ha_eq, qbfE1Fn_phase3 ψ ht_kr]
        have hA := hexpA_val ⟨i, hi_lt⟩
        have hne2k : (expA ⟨i, hi_lt⟩).val ≠ 2 * ψ.numRounds := by
          rw [hA]; cases g (ybsK.take i) <;> simp <;> omega
        have hleg : (decide ((expA ⟨i, hi_lt⟩).val = 2 * i) ||
            decide ((expA ⟨i, hi_lt⟩).val = 2 * i + 1)) = true := by
          rw [hA]; cases g (ybsK.take i) <;> simp
        simp only [hne2k, ↓reduceIte, hleg, i]
        have hbool : (sat || clauseHasLit (ψ.clauses.getD (t / ψ.numRounds) []) false
            (t % ψ.numRounds)
            (decide ((expA ⟨t % ψ.numRounds, hi_lt⟩).val = 2 * (t % ψ.numRounds) + 1))).toNat ≤
            1 := by
          cases sat || clauseHasLit (ψ.clauses.getD (t / ψ.numRounds) []) false (t % ψ.numRounds)
            (decide ((expA ⟨t % ψ.numRounds, hi_lt⟩).val = 2 * (t % ψ.numRounds) + 1)) <;> decide
        omega
    constructor
    · rw [qbfGameBuilder_color₁]
      have hne : u ≠ 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by omega
      simp [u] at hne
      simp [hne]
    · rw [qbfGameBuilder_color₂]
      have hne : (G.e₁ (G.runFrom₁ G.init (w.take (1 + ψ.numRounds + t)))
          (w (1 + ψ.numRounds + t)).1).val ≠
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by omega
      simp [hne]
  rw [ParityGame.reachWins_iff] at hWinT
  obtain ⟨n, hn⟩ := hWinT
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m, ParityGame.play_eq_playFrom, ParityGame.playFrom_even, ParityGame.color_inl] at hn
    by_cases hlt : m < 1 + ψ.numRounds
    · have := (hno_two_before_p3 m hlt).1; omega
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 1 + ψ.numRounds ≤ m by omega)
      have := (hno_two_p3 t).1; omega
  · rw [ParityGame.play_eq_playFrom, ParityGame.playFrom_odd, ParityGame.color_inr] at hn
    by_cases hlt : m < 1 + ψ.numRounds
    · have := (hno_two_before_p3 m hlt).2; omega
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 1 + ψ.numRounds ≤ m by omega)
      have := (hno_two_p3 t).2; omega

/-- **Theorem 1 (`lemma:winf_pspace`, `main.tex:506-525`)**: an alternating QBF `ψ` with `k ≥ 1`
quantifier rounds is valid if and only if `P₂` has a winning strategy against every
`(k + 1)`-transducer in the reachability game `qbfGame ψ`. -/
theorem theorem1_qbf_valid_iff_p2Wins (ψ : AlternatingQBF) (hk : 0 < ψ.numRounds)
    (hb : ψ.InBounds) :
    ψ.Valid ↔
      ((qbfGame ψ).toParityGame (qbfGameBuilder_wellFormed true ψ hk)).P2WinsAgainstKReach
        (ψ.numRounds + 1) :=
  ⟨theorem1_mp ψ hk hb, theorem1_mpr ψ hk hb⟩

/-- Theorem 1 (`lemma:winf_pspace`) for Büchi and parity winning conditions. -/
theorem theorem1_qbf_valid_iff_p2Wins_buchi_parity (ψ : AlternatingQBF) (hk : 0 < ψ.numRounds)
    (hb : ψ.InBounds) :
    (ψ.Valid ↔
      ((qbfGame ψ).toParityGame (qbfGameBuilder_wellFormed true ψ hk)).P2WinsAgainstKBuchi
        (ψ.numRounds + 1)) ∧
    (ψ.Valid ↔
      ((qbfGame ψ).toParityGame (qbfGameBuilder_wellFormed true ψ hk)).P2WinsAgainstKParity
        (ψ.numRounds + 1)) := by
  have hB := qbfGameBuilder_isBuchi true ψ hk
  have hAbs := qbfGameBuilder_isAbsorbing true ψ hk
  have hR := theorem1_qbf_valid_iff_p2Wins ψ hk hb
  constructor
  · exact hR.trans (ParityGame.p2WinsAgainstKBuchi_iff_reach _ hAbs _).symm
  · exact hR.trans ((ParityGame.p2WinsAgainstKBuchi_iff_reach _ hAbs _).symm.trans
      (ParityGame.p2WinsAgainstKParity_iff_buchi _ hB _).symm)

end Papers.arxiv_2109_08316
