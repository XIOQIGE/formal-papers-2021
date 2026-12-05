module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05638.DirectSweep
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Direct `O(m log m)` Participating-Point Solver (`main.tex:387`)

Implements `directParticipatingM`, a divide-and-conquer comparison-model algorithm with linear-time
monotone-stack `y`-sweeps that reports the exact set of participating points of a subset `Q` in
at most `17 * |Q| * ⌈log₂ |Q|⌉` queries and RAM steps (used in Line 6 of Algorithm 1).

## Main definitions

- `directParticipatingM`

## Main results

- `directParticipatingM_spec`
- `directParticipatingM_countQueries_le`
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib Cslib.Query
open scoped List

private def checkHeadAboveM {n : ℕ} (rev : Bool) (b? : Option (Fin n)) :
    List (Fin n) → FreeM (CompOp n) Bool
  | [] => pure false
  | top :: _ =>
      match b? with
      | none => pure true
      | some b => (! ·) <$> cmpYLeDirM rev top b

private theorem checkHeadAboveM_cost {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint)
    (b? : Option (Fin n)) (oppL : List (Fin n)) :
    (checkHeadAboveM rev b? oppL).countQueries (compOracle σ) ≤ 1 := by
  cases oppL with
  | nil => simp [checkHeadAboveM]
  | cons top _ => cases b? <;> simp [checkHeadAboveM, countQueries_cmpYLeDirM]

private def stepRPartM {n : ℕ} (rev : Bool) (colors : Fin n → Color) (q : Fin n)
    (redL blueL unmRedL unmBlueL stackR : List (Fin n)) :
    FreeM (CompOp n) (Finset (Fin n) × List (Fin n) × List (Fin n) × List (Fin n)) := do
  let stackR' ← popWhileXGeM q stackR
  let b? := stackR'.head?
  let (oppL, unmOppL) :=
    match colors q with
    | .red => (blueL, unmBlueL)
    | .blue => (redL, unmRedL)
  let qSees ← checkHeadAboveM rev b? oppL
  let (markedL, unmOppL') ← popWhileYAboveM rev b? unmOppL
  let (unmRedL', unmBlueL') :=
    match colors q with
    | .red => (unmRedL, unmOppL')
    | .blue => (unmOppL', unmBlueL)
  let partStep := markedL.toFinset ∪ (if qSees then {q} else ∅)
  pure (partStep, unmRedL', unmBlueL', q :: stackR')

private def sweepPartM {n : ℕ} (rev : Bool) (colors : Fin n → Color)
    (yL yR redL blueL unmRedL unmBlueL stackR : List (Fin n)) :
    FreeM (CompOp n) (Finset (Fin n) × List (Fin n)) :=
  match yL, yR with
  | xs, [] => pure (∅, xs)
  | [], q :: yR' => do
      let (partStep, unmRedL', unmBlueL', stackR'') ←
        stepRPartM rev colors q redL blueL unmRedL unmBlueL stackR
      let (partRest, mergedRest) ←
        sweepPartM rev colors [] yR' redL blueL unmRedL' unmBlueL' stackR''
      pure (partStep ∪ partRest, q :: mergedRest)
  | p :: yL', q :: yR' => do
      let pFirst ← cmpYLeDirM rev p q
      if pFirst then do
        let redL' ← popWhileXLeM p redL
        let blueL' ← popWhileXLeM p blueL
        let unmRedL' ← popWhileXLeM p unmRedL
        let unmBlueL' ← popWhileXLeM p unmBlueL
        let (redL'', blueL'', unmRedL'', unmBlueL'') :=
          match colors p with
          | .red => (p :: redL', blueL', p :: unmRedL', unmBlueL')
          | .blue => (redL', p :: blueL', unmRedL', p :: unmBlueL')
        let (partRest, mergedRest) ←
          sweepPartM rev colors yL' (q :: yR') redL'' blueL'' unmRedL'' unmBlueL'' stackR
        pure (partRest, p :: mergedRest)
      else do
        let (partStep, unmRedL', unmBlueL', stackR'') ←
          stepRPartM rev colors q redL blueL unmRedL unmBlueL stackR
        let (partRest, mergedRest) ←
          sweepPartM rev colors (p :: yL') yR' redL blueL unmRedL' unmBlueL' stackR''
        pure (partStep ∪ partRest, q :: mergedRest)
termination_by yL.length + yR.length
decreasing_by all_goals (simp only [List.length_cons, List.length_nil]; omega)

private theorem stepRPartM_cost {n : ℕ} (rev : Bool) (colors : Fin n → Color)
    (σ : Fin n → ColoredPoint) (q : Fin n) (redL blueL unmRedL unmBlueL stackR : List (Fin n)) :
    let res := (stepRPartM rev colors q redL blueL unmRedL unmBlueL stackR).eval (compOracle σ)
    (stepRPartM rev colors q redL blueL unmRedL unmBlueL stackR).countQueries (compOracle σ) +
      res.2.1.length + res.2.2.1.length + res.2.2.2.length ≤
      unmRedL.length + unmBlueL.length + stackR.length + 4 := by
  dsimp only
  simp only [stepRPartM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
    FreeM.eval_bind, FreeM.eval_pure, List.length_cons]
  have hR := popWhileXGeM_cost σ q stackR
  set stackR' := (popWhileXGeM q stackR).eval (compOracle σ)
  cases hc : colors q
  · dsimp only
    have hY := popWhileYAboveM_cost rev σ stackR'.head? unmBlueL
    have hqS := checkHeadAboveM_cost rev σ stackR'.head? blueL
    omega
  · dsimp only
    have hY := popWhileYAboveM_cost rev σ stackR'.head? unmRedL
    have hqS := checkHeadAboveM_cost rev σ stackR'.head? redL
    omega

private theorem sweepPartM_countQueries_le {n : ℕ} (rev : Bool) (colors : Fin n → Color)
    (σ : Fin n → ColoredPoint) :
    ∀ (m : ℕ) (yL yR redL blueL unmRedL unmBlueL stackR : List (Fin n)),
      yL.length + yR.length = m →
      (sweepPartM rev colors yL yR redL blueL unmRedL unmBlueL stackR).countQueries (compOracle σ) ≤
        8 * (yL.length + yR.length) +
          redL.length + blueL.length + unmRedL.length + unmBlueL.length + stackR.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro yL yR redL blueL unmRedL unmBlueL stackR hlen
    cases yR with
    | nil =>
      rw [sweepPartM]; simp
    | cons q yR' =>
      cases yL with
      | nil =>
        rw [sweepPartM]
        simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero, List.length_nil,
          List.length_cons]
        have hstep := stepRPartM_cost rev colors σ q redL blueL unmRedL unmBlueL stackR
        set stp := (stepRPartM rev colors q redL blueL unmRedL unmBlueL stackR).eval (compOracle σ)
        have hrec := ih yR'.length (by simp only [List.length_nil, List.length_cons] at hlen; omega)
          [] yR' redL blueL stp.2.1 stp.2.2.1 stp.2.2.2 (by simp)
        simp only [List.length_nil] at hrec
        exact Nat.le_trans (Nat.add_le_add_left hrec _) (by omega)
      | cons p yL' =>
        rw [sweepPartM]
        simp only [FreeM.countQueries_bind, countQueries_cmpYLeDirM, List.length_cons]
        by_cases hpf : (cmpYLeDirM rev p q).eval (compOracle σ) = true
        · simp only [hpf, ↓reduceIte, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
          have h1 := popWhileXLeM_cost σ p redL
          have h2 := popWhileXLeM_cost σ p blueL
          have h3 := popWhileXLeM_cost σ p unmRedL
          have h4 := popWhileXLeM_cost σ p unmBlueL
          cases hc : colors p
          · dsimp only
            have hrec := ih (yL'.length + (q :: yR').length)
              (by simp only [List.length_cons] at hlen ⊢; omega)
              yL' (q :: yR')
              (p :: (popWhileXLeM p redL).eval (compOracle σ))
              ((popWhileXLeM p blueL).eval (compOracle σ))
              (p :: (popWhileXLeM p unmRedL).eval (compOracle σ))
              ((popWhileXLeM p unmBlueL).eval (compOracle σ)) stackR rfl
            simp only [List.length_cons] at hrec
            omega
          · dsimp only
            have hrec := ih (yL'.length + (q :: yR').length)
              (by simp only [List.length_cons] at hlen ⊢; omega)
              yL' (q :: yR')
              ((popWhileXLeM p redL).eval (compOracle σ))
              (p :: (popWhileXLeM p blueL).eval (compOracle σ))
              ((popWhileXLeM p unmRedL).eval (compOracle σ))
              (p :: (popWhileXLeM p unmBlueL).eval (compOracle σ)) stackR rfl
            simp only [List.length_cons] at hrec
            omega
        · simp only [hpf, Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_bind,
            FreeM.countQueries_pure, add_zero]
          have hstep := stepRPartM_cost rev colors σ q redL blueL unmRedL unmBlueL stackR
          set stp :=
            (stepRPartM rev colors q redL blueL unmRedL unmBlueL stackR).eval (compOracle σ)
          have hrec := ih ((p :: yL').length + yR'.length)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (p :: yL') yR' redL blueL stp.2.1 stp.2.2.1 stp.2.2.2 rfl
          simp only [List.length_cons] at hrec
          exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hrec _) _) (by omega)

private theorem stepRPartM_spec {n : ℕ} {rev : Bool} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {L R seenL seenR yL yR redL blueL unmRedL unmBlueL stackR : List (Fin n)} {q : Fin n}
    (hsep : ∀ a ∈ L, ∀ b ∈ R, (σ a).x < (σ b).x)
    (hL_perm : seenL ++ yL ~ L) (hR_perm : seenR ++ q :: yR ~ R)
    (hseenL_lt : ∀ a ∈ seenL, yLtDir rev σ a q)
    (hyL_gt : ∀ a ∈ yL, yLtDir rev σ q a)
    (hseenR_lt : ∀ b ∈ seenR, yLtDir rev σ b q)
    (hyR_gt : ∀ b ∈ yR, yLtDir rev σ q b)
    (hRed : ColorStackLInv rev σ .red seenL redL)
    (hBlue : ColorStackLInv rev σ .blue seenL blueL)
    (hUnmR_sub : unmRedL.Sublist redL) (hUnmB_sub : unmBlueL.Sublist blueL)
    (hUnmR_miss : ∀ p ∈ redL, p ∉ unmRedL → ∃ q' ∈ seenR, IsCrossVis rev σ L R p q')
    (hUnmB_miss : ∀ p ∈ blueL, p ∉ unmBlueL → ∃ q' ∈ seenR, IsCrossVis rev σ L R p q')
    (hStackR : StackRInv rev σ seenR stackR) :
    let res := (stepRPartM rev (fun i ↦ (σ i).color) q
      redL blueL unmRedL unmBlueL stackR).eval (compOracle σ)
    StackRInv rev σ (q :: seenR) res.2.2.2 ∧
    res.2.1.Sublist redL ∧
    res.2.2.1.Sublist blueL ∧
    (∀ p ∈ redL, p ∉ res.2.1 → ∃ q' ∈ q :: seenR, IsCrossVis rev σ L R p q') ∧
    (∀ p ∈ blueL, p ∉ res.2.2.1 → ∃ q' ∈ q :: seenR, IsCrossVis rev σ L R p q') ∧
    (∀ i ∈ res.1, (∃ q' ∈ R, IsCrossVis rev σ L R i q') ∨
      (∃ p ∈ L, IsCrossVis rev σ L R p i)) ∧
    (∀ p ∈ L, IsCrossVis rev σ L R p q →
      q ∈ res.1 ∧ (p ∈ res.1 ∨ ∃ q' ∈ seenR, IsCrossVis rev σ L R p q')) := by
  have hqR : q ∈ R := hR_perm.mem_iff.mp (List.mem_append_right seenR List.mem_cons_self)
  have hStackR' := (stackRInv_pop_head hgp hperm hStackR hseenR_lt).1
  set stackR' := (popWhileXGeM q stackR).eval (compOracle σ)
  have hqSees_iff : ∀ (oppL : List (Fin n)),
      oppL.Pairwise (fun a b ↦ yLtDir rev σ b a) →
      ((checkHeadAboveM rev stackR'.head? oppL).eval (compOracle σ) = true ↔
        ∃ p ∈ oppL, yAboveOpt rev σ stackR'.head? p) := by
    intro oppL hdec
    cases oppL with
    | nil => simp [checkHeadAboveM]
    | cons top tl =>
      cases hb : stackR'.head? with
      | none =>
        simp only [checkHeadAboveM, FreeM.eval_pure, true_iff]
        exact ⟨top, List.mem_cons_self, trivial⟩
      | some b =>
        simp only [checkHeadAboveM, FreeM.eval_map, eval_cmpYLeDirM, Bool.not_eq_true']
        have hnot_iff : (¬ (if rev then (σ b).y ≤ (σ top).y else (σ top).y ≤ (σ b).y)) ↔
            yLtDir rev σ b top := by
          cases rev <;> simp
        constructor
        · intro hf
          classical
          exact ⟨top, List.mem_cons_self, hnot_iff.mp (of_decide_eq_false hf)⟩
        · rintro ⟨p, hp, hya⟩
          have htop : yLtDir rev σ b top := by
            rcases List.mem_cons.mp hp with rfl | hptl
            · exact hya
            · exact yLtDir_trans hya ((List.pairwise_cons.mp hdec).1 p hptl)
          classical
          exact decide_eq_false (fun h ↦ hnot_iff.mpr htop h)
  dsimp only
  simp only [stepRPartM, FreeM.eval_bind, FreeM.eval_pure]
  cases hcq : (σ q).color
  · have hcv := isCrossVis_iff_stacks hgp hperm hsep hL_perm hR_perm
      hseenL_lt hyL_gt hseenR_lt hyR_gt (by simpa [hcq] using hBlue) hStackR
    have hqS := hqSees_iff blueL hBlue.1
    obtain ⟨hsubB, hmemM, hmemRem⟩ := popWhileYAboveM_spec rev σ stackR'.head?
      (hBlue.1.sublist hUnmB_sub)
    refine ⟨hStackR', hUnmR_sub, hsubB.trans hUnmB_sub,
      fun p hp hnot ↦
        let ⟨q', hq', hc⟩ := hUnmR_miss p hp hnot; ⟨q', List.mem_cons_of_mem q hq', hc⟩,
      fun p hp hnot ↦ ?_, fun i hi ↦ ?_, fun p _ hvis ↦ ?_⟩
    · by_cases hpu : p ∈ unmBlueL
      · have hya : yAboveOpt rev σ stackR'.head? p := by
          by_contra hna; exact hnot ((hmemRem p).mpr ⟨hpu, hna⟩)
        exact ⟨q, List.mem_cons_self, (hcv p).mpr ⟨hp, hya⟩⟩
      · obtain ⟨q', hq', hc⟩ := hUnmB_miss p hp hpu
        exact ⟨q', List.mem_cons_of_mem q hq', hc⟩
    · rcases Finset.mem_union.mp hi with hi1 | hi2
      · obtain ⟨hiu, hya⟩ := (hmemM i).mp (List.mem_toFinset.mp hi1)
        exact Or.inl ⟨q, hqR, (hcv i).mpr ⟨hUnmB_sub.subset hiu, hya⟩⟩
      · split_ifs at hi2 with hqs
        · obtain rfl := Finset.mem_singleton.mp hi2
          obtain ⟨p, hpB, hya⟩ := hqS.mp hqs
          have hcvp := (hcv p).mpr ⟨hpB, hya⟩
          exact Or.inr ⟨p, hcvp.1, hcvp⟩
        · cases hi2
    · obtain ⟨hpB, hya⟩ := (hcv p).mp hvis
      have hqs := hqS.mpr ⟨p, hpB, hya⟩
      refine ⟨Finset.mem_union_right _ (by
        rw [show (checkHeadAboveM rev ((popWhileXGeM q stackR).eval (compOracle σ)).head?
          blueL).eval (compOracle σ) = true from hqs]
        simp), ?_⟩
      by_cases hpu : p ∈ unmBlueL
      · exact Or.inl (Finset.mem_union_left _ (List.mem_toFinset.mpr ((hmemM p).mpr ⟨hpu, hya⟩)))
      · exact Or.inr (hUnmB_miss p hpB hpu)
  · have hcv := isCrossVis_iff_stacks hgp hperm hsep hL_perm hR_perm
      hseenL_lt hyL_gt hseenR_lt hyR_gt (by simpa [hcq] using hRed) hStackR
    have hqS := hqSees_iff redL hRed.1
    obtain ⟨hsubR, hmemM, hmemRem⟩ := popWhileYAboveM_spec rev σ stackR'.head?
      (hRed.1.sublist hUnmR_sub)
    refine ⟨hStackR', hsubR.trans hUnmR_sub, hUnmB_sub,
      fun p hp hnot ↦ ?_,
      fun p hp hnot ↦
        let ⟨q', hq', hc⟩ := hUnmB_miss p hp hnot; ⟨q', List.mem_cons_of_mem q hq', hc⟩,
      fun i hi ↦ ?_, fun p _ hvis ↦ ?_⟩
    · by_cases hpu : p ∈ unmRedL
      · have hya : yAboveOpt rev σ stackR'.head? p := by
          by_contra hna; exact hnot ((hmemRem p).mpr ⟨hpu, hna⟩)
        exact ⟨q, List.mem_cons_self, (hcv p).mpr ⟨hp, hya⟩⟩
      · obtain ⟨q', hq', hc⟩ := hUnmR_miss p hp hpu
        exact ⟨q', List.mem_cons_of_mem q hq', hc⟩
    · rcases Finset.mem_union.mp hi with hi1 | hi2
      · obtain ⟨hiu, hya⟩ := (hmemM i).mp (List.mem_toFinset.mp hi1)
        exact Or.inl ⟨q, hqR, (hcv i).mpr ⟨hUnmR_sub.subset hiu, hya⟩⟩
      · split_ifs at hi2 with hqs
        · obtain rfl := Finset.mem_singleton.mp hi2
          obtain ⟨p, hpR, hya⟩ := hqS.mp hqs
          have hcvp := (hcv p).mpr ⟨hpR, hya⟩
          exact Or.inr ⟨p, hcvp.1, hcvp⟩
        · cases hi2
    · obtain ⟨hpR, hya⟩ := (hcv p).mp hvis
      have hqs := hqS.mpr ⟨p, hpR, hya⟩
      refine ⟨Finset.mem_union_right _ (by
        rw [show (checkHeadAboveM rev ((popWhileXGeM q stackR).eval (compOracle σ)).head?
          redL).eval (compOracle σ) = true from hqs]
        simp), ?_⟩
      by_cases hpu : p ∈ unmRedL
      · exact Or.inl (Finset.mem_union_left _ (List.mem_toFinset.mpr ((hmemM p).mpr ⟨hpu, hya⟩)))
      · exact Or.inr (hUnmR_miss p hpR hpu)

private theorem popWhileXLeM_sublist_mono {n : ℕ} (σ : Fin n → ColoredPoint) (p : Fin n)
    {u s : List (Fin n)} (hus : u.Sublist s) (hs : s.Pairwise (fun a b ↦ (σ a).x < (σ b).x)) :
    ((popWhileXLeM p u).eval (compOracle σ)).Sublist ((popWhileXLeM p s).eval (compOracle σ)) := by
  induction hus with
  | slnil => simp
  | cons a hus' ihu =>
    have hs' := (List.pairwise_cons.mp hs).2
    simp only [popWhileXLeM_cons, FreeM.eval_bind]
    by_cases hle : (σ a).x ≤ (σ p).x
    · have hd' : (cmpAxisM .x a p).eval (compOracle σ) = true := by
        classical rw [eval_cmpAxisM]; exact decide_eq_true hle
      simp only [hd', ↓reduceIte]; exact ihu hs'
    · have hd' : (cmpAxisM .x a p).eval (compOracle σ) = false := by
        classical rw [eval_cmpAxisM]; exact decide_eq_false hle
      simp only [hd', Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      exact ((popWhileXLeM_spec σ p (hs'.sublist hus')).1.trans hus').cons a
  | cons_cons a hus' ihu =>
    have hs' := (List.pairwise_cons.mp hs).2
    simp only [popWhileXLeM_cons, FreeM.eval_bind]
    by_cases hle : (σ a).x ≤ (σ p).x
    · have hd' : (cmpAxisM .x a p).eval (compOracle σ) = true := by
        classical rw [eval_cmpAxisM]; exact decide_eq_true hle
      simp only [hd', ↓reduceIte]; exact ihu hs'
    · have hd' : (cmpAxisM .x a p).eval (compOracle σ) = false := by
        classical rw [eval_cmpAxisM]; exact decide_eq_false hle
      simp only [hd', Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      exact hus'.cons_cons a

private theorem sweepPartM_spec {n : ℕ} (rev : Bool) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {L R : List (Fin n)} (hsep : ∀ a ∈ L, ∀ b ∈ R, (σ a).x < (σ b).x) :
    ∀ (m : ℕ) (seenL seenR yL yR redL blueL unmRedL unmBlueL stackR : List (Fin n)),
      yL.length + yR.length = m →
      seenL ++ yL ~ L → seenR ++ yR ~ R →
      yL.Pairwise (yLtDir rev σ) → yR.Pairwise (yLtDir rev σ) →
      (∀ a ∈ seenL, ∀ b ∈ yL, yLtDir rev σ a b) →
      (∀ a ∈ seenL, ∀ b ∈ yR, yLtDir rev σ a b) →
      (∀ a ∈ seenR, ∀ b ∈ yL, yLtDir rev σ a b) →
      (∀ a ∈ seenR, ∀ b ∈ yR, yLtDir rev σ a b) →
      ColorStackLInv rev σ .red seenL redL →
      ColorStackLInv rev σ .blue seenL blueL →
      unmRedL.Sublist redL → unmBlueL.Sublist blueL →
      (∀ p ∈ redL, p ∉ unmRedL → ∃ q ∈ seenR, IsCrossVis rev σ L R p q) →
      (∀ p ∈ blueL, p ∉ unmBlueL → ∃ q ∈ seenR, IsCrossVis rev σ L R p q) →
      StackRInv rev σ seenR stackR →
      let res := (sweepPartM rev (fun i ↦ (σ i).color)
        yL yR redL blueL unmRedL unmBlueL stackR).eval (compOracle σ)
      res.2 ~ yL ++ yR ∧
      res.2.Pairwise (yLtDir rev σ) ∧
      (∀ i ∈ res.1, (∃ q ∈ R, IsCrossVis rev σ L R i q) ∨
        (∃ p ∈ L, IsCrossVis rev σ L R p i)) ∧
      (∀ q ∈ yR, ∀ p ∈ L, IsCrossVis rev σ L R p q →
        q ∈ res.1 ∧ (p ∈ res.1 ∨ ∃ q' ∈ seenR, IsCrossVis rev σ L R p q')) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro seenL seenR yL yR redL blueL unmRedL unmBlueL stackR hlen
      hL_perm hR_perm hyL_sort hyR_sort hseenL_lt hseenL_ltR hseenR_ltL hseenR_lt
      hRed hBlue hUnmR_sub hUnmB_sub hUnmR_miss hUnmB_miss hStackR
    cases yR with
    | nil =>
      rw [sweepPartM]
      simp only [FreeM.eval_pure, List.append_nil, Finset.notMem_empty, false_implies,
        implies_true, List.not_mem_nil, and_true]
      exact ⟨List.Perm.refl _, hyL_sort⟩
    | cons q yR' =>
      cases yL with
      | nil =>
        rw [sweepPartM]
        simp only [FreeM.eval_bind, FreeM.eval_pure]
        have hyR_hd := (List.pairwise_cons.mp hyR_sort).1
        have hyR_tl := (List.pairwise_cons.mp hyR_sort).2
        obtain ⟨hStR', hsubR, hsubB, hmissR, hmissB, hsound, hcomp⟩ :=
          stepRPartM_spec hgp hperm hsep hL_perm hR_perm
            (fun a ha ↦ hseenL_ltR a ha q List.mem_cons_self)
            (fun _ h ↦ nomatch h)
            (fun b hb ↦ hseenR_lt b hb q List.mem_cons_self)
            hyR_hd hRed hBlue hUnmR_sub hUnmB_sub hUnmR_miss hUnmB_miss hStackR
        set stp := (stepRPartM rev (fun i ↦ (σ i).color) q
          redL blueL unmRedL unmBlueL stackR).eval (compOracle σ)
        have hR_perm' : (q :: seenR) ++ yR' ~ R := List.perm_middle.symm.trans hR_perm
        have hseenR_lt' : ∀ a ∈ q :: seenR, ∀ b ∈ yR', yLtDir rev σ a b := fun a ha b hb ↦
          (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hyR_hd b hb)
            (fun ha' ↦ hseenR_lt a ha' b (List.mem_cons_of_mem q hb))
        obtain ⟨hperm_r, hsort_r, hsound_r, hcomp_r⟩ :=
          ih yR'.length (by simp only [List.length_nil, List.length_cons] at hlen; omega)
            seenL (q :: seenR) [] yR' redL blueL stp.2.1 stp.2.2.1 stp.2.2.2 (by simp)
            hL_perm hR_perm' List.Pairwise.nil hyR_tl (fun _ _ _ h ↦ nomatch h)
            (fun a ha b hb ↦ hseenL_ltR a ha b (List.mem_cons_of_mem q hb))
            (fun _ _ _ h ↦ nomatch h) hseenR_lt'
            hRed hBlue hsubR hsubB hmissR hmissB hStR'
        refine ⟨List.Perm.cons q hperm_r,
          List.pairwise_cons.mpr ⟨fun b hb ↦ hyR_hd b (hperm_r.mem_iff.mp hb), hsort_r⟩,
          fun i hi ↦ (Finset.mem_union.mp hi).elim (hsound i) (hsound_r i),
          fun q' hq' p hpL hvis ↦ ?_⟩
        rcases List.mem_cons.mp hq' with rfl | hq''
        · obtain ⟨h1, h2⟩ := hcomp p hpL hvis
          exact ⟨Finset.mem_union_left _ h1, h2.imp (Finset.mem_union_left _) id⟩
        · obtain ⟨h1, h2⟩ := hcomp_r q' hq'' p hpL hvis
          refine ⟨Finset.mem_union_right _ h1, ?_⟩
          rcases h2 with h2a | ⟨q₀, hq₀, hvis₀⟩
          · exact Or.inl (Finset.mem_union_right _ h2a)
          · rcases List.mem_cons.mp hq₀ with rfl | hq₀'
            · exact (hcomp p hpL hvis₀).2.imp (Finset.mem_union_left _) id
            · exact Or.inr ⟨q₀, hq₀', hvis₀⟩
      | cons p yL' =>
        rw [sweepPartM]
        simp only [FreeM.eval_bind]
        have hyL_hd := (List.pairwise_cons.mp hyL_sort).1
        have hyL_tl := (List.pairwise_cons.mp hyL_sort).2
        have hyR_hd := (List.pairwise_cons.mp hyR_sort).1
        have hyR_tl := (List.pairwise_cons.mp hyR_sort).2
        have hpL : p ∈ L := hL_perm.mem_iff.mp (List.mem_append_right seenL List.mem_cons_self)
        have hqR : q ∈ R := hR_perm.mem_iff.mp (List.mem_append_right seenR List.mem_cons_self)
        have hpq_ne : p ≠ q := fun h ↦ by subst h; exact lt_irrefl _ (hsep p hpL p hqR)
        have hpq_ney : (σ p).y ≠ (σ q).y :=
          (hgp (σ p) (hperm.mem p) (σ q) (hperm.mem q) (fun h ↦ hpq_ne (hperm.1 h))).2
        by_cases hpLe : if rev then (σ q).y ≤ (σ p).y else (σ p).y ≤ (σ q).y
        · have hd : (cmpYLeDirM rev p q).eval (compOracle σ) = true := by
            classical rw [eval_cmpYLeDirM]; exact decide_eq_true hpLe
          have hypq : yLtDir rev σ p q := by
            cases rev <;> simp only [yLtDir_false_iff, yLtDir_true_iff, Bool.false_eq_true,
              ↓reduceIte] at hpLe ⊢
            · exact lt_of_le_of_ne hpLe hpq_ney
            · exact lt_of_le_of_ne hpLe hpq_ney.symm
          simp only [hd, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
          have hRed' := colorStackLInv_push hRed
            (fun a ha ↦ hseenL_lt a ha p List.mem_cons_self)
          have hBlue' := colorStackLInv_push hBlue
            (fun a ha ↦ hseenL_lt a ha p List.mem_cons_self)
          obtain ⟨_, _, hmemUR⟩ := popWhileXLeM_spec σ p (hRed.2.1.sublist hUnmR_sub)
          obtain ⟨_, _, hmemUB⟩ := popWhileXLeM_spec σ p (hBlue.2.1.sublist hUnmB_sub)
          obtain ⟨_, _, hmemR'⟩ := popWhileXLeM_spec σ p hRed.2.1
          obtain ⟨_, _, hmemB'⟩ := popWhileXLeM_spec σ p hBlue.2.1
          have hL_perm' : (p :: seenL) ++ yL' ~ L := List.perm_middle.symm.trans hL_perm
          have hseenL_lt' : ∀ a ∈ p :: seenL, ∀ b ∈ yL', yLtDir rev σ a b := fun a ha b hb ↦
            (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hyL_hd b hb)
              (fun ha' ↦ hseenL_lt a ha' b (List.mem_cons_of_mem p hb))
          have hseenL_ltR' : ∀ a ∈ p :: seenL, ∀ b ∈ q :: yR', yLtDir rev σ a b := fun a ha b hb ↦
            (List.mem_cons.mp ha).elim
              (fun h ↦ h ▸ (List.mem_cons.mp hb).elim (fun h1 ↦ h1 ▸ hypq)
                (fun hb' ↦ yLtDir_trans hypq (hyR_hd b hb')))
              (fun ha' ↦ hseenL_ltR a ha' b hb)
          have hseenR_ltL' : ∀ a ∈ seenR, ∀ b ∈ yL', yLtDir rev σ a b :=
            fun a ha b hb ↦ hseenR_ltL a ha b (List.mem_cons_of_mem p hb)
          have hsub_uR := popWhileXLeM_sublist_mono σ p hUnmR_sub hRed.2.1
          have hsub_uB := popWhileXLeM_sublist_mono σ p hUnmB_sub hBlue.2.1
          cases hcp : (σ p).color
          · simp only [hcp, ↓reduceIte] at hRed'
            simp only [hcp, reduceCtorEq, ↓reduceIte] at hBlue'
            obtain ⟨hperm_r, hsort_r, hsound_r, hcomp_r⟩ :=
              ih (yL'.length + (q :: yR').length) (by simp only [List.length_cons] at hlen ⊢; omega)
                (p :: seenL) seenR yL' (q :: yR')
                (p :: (popWhileXLeM p redL).eval (compOracle σ))
                ((popWhileXLeM p blueL).eval (compOracle σ))
                (p :: (popWhileXLeM p unmRedL).eval (compOracle σ))
                ((popWhileXLeM p unmBlueL).eval (compOracle σ)) stackR rfl
                hL_perm' hR_perm hyL_tl hyR_sort hseenL_lt' hseenL_ltR' hseenR_ltL' hseenR_lt
                hRed' hBlue' (hsub_uR.cons_cons p) hsub_uB
                (fun x hx hnot ↦ by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact absurd List.mem_cons_self hnot
                  · obtain ⟨hxR, hpx⟩ := (hmemR' x).mp hx'
                    exact hUnmR_miss x hxR fun hxu ↦
                      hnot (List.mem_cons_of_mem p ((hmemUR x).mpr ⟨hxu, hpx⟩)))
                (fun x hx hnot ↦ by
                  obtain ⟨hxB, hpx⟩ := (hmemB' x).mp hx
                  exact hUnmB_miss x hxB fun hxu ↦ hnot ((hmemUB x).mpr ⟨hxu, hpx⟩))
                hStackR
            refine ⟨List.Perm.cons p hperm_r, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hsort_r⟩,
              hsound_r, hcomp_r⟩
            rcases List.mem_append.mp (hperm_r.mem_iff.mp hb) with hbL | hbR
            · exact hyL_hd b hbL
            · exact hseenL_ltR' p List.mem_cons_self b hbR
          · simp only [hcp, reduceCtorEq, ↓reduceIte] at hRed'
            simp only [hcp, ↓reduceIte] at hBlue'
            obtain ⟨hperm_r, hsort_r, hsound_r, hcomp_r⟩ :=
              ih (yL'.length + (q :: yR').length) (by simp only [List.length_cons] at hlen ⊢; omega)
                (p :: seenL) seenR yL' (q :: yR')
                ((popWhileXLeM p redL).eval (compOracle σ))
                (p :: (popWhileXLeM p blueL).eval (compOracle σ))
                ((popWhileXLeM p unmRedL).eval (compOracle σ))
                (p :: (popWhileXLeM p unmBlueL).eval (compOracle σ)) stackR rfl
                hL_perm' hR_perm hyL_tl hyR_sort hseenL_lt' hseenL_ltR' hseenR_ltL' hseenR_lt
                hRed' hBlue' hsub_uR (hsub_uB.cons_cons p)
                (fun x hx hnot ↦ by
                  obtain ⟨hxR, hpx⟩ := (hmemR' x).mp hx
                  exact hUnmR_miss x hxR fun hxu ↦ hnot ((hmemUR x).mpr ⟨hxu, hpx⟩))
                (fun x hx hnot ↦ by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact absurd List.mem_cons_self hnot
                  · obtain ⟨hxB, hpx⟩ := (hmemB' x).mp hx'
                    exact hUnmB_miss x hxB fun hxu ↦
                      hnot (List.mem_cons_of_mem p ((hmemUB x).mpr ⟨hxu, hpx⟩)))
                hStackR
            refine ⟨List.Perm.cons p hperm_r, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hsort_r⟩,
              hsound_r, hcomp_r⟩
            rcases List.mem_append.mp (hperm_r.mem_iff.mp hb) with hbL | hbR
            · exact hyL_hd b hbL
            · exact hseenL_ltR' p List.mem_cons_self b hbR
        · have hd : (cmpYLeDirM rev p q).eval (compOracle σ) = false := by
            classical rw [eval_cmpYLeDirM]; exact decide_eq_false hpLe
          have hyqp : yLtDir rev σ q p := by
            cases rev <;> simp only [yLtDir_false_iff, yLtDir_true_iff, Bool.false_eq_true,
              ↓reduceIte] at hpLe ⊢ <;> linarith
          simp only [hd, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
          have hyL_gt : ∀ a ∈ p :: yL', yLtDir rev σ q a := fun a ha ↦
            (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hyqp)
              (fun ha' ↦ yLtDir_trans hyqp (hyL_hd a ha'))
          obtain ⟨hStR', hsubR, hsubB, hmissR, hmissB, hsound, hcomp⟩ :=
            stepRPartM_spec hgp hperm hsep hL_perm hR_perm
              (fun a ha ↦ hseenL_ltR a ha q List.mem_cons_self) hyL_gt
              (fun b hb ↦ hseenR_lt b hb q List.mem_cons_self) hyR_hd
              hRed hBlue hUnmR_sub hUnmB_sub hUnmR_miss hUnmB_miss hStackR
          set stp := (stepRPartM rev (fun i ↦ (σ i).color) q
            redL blueL unmRedL unmBlueL stackR).eval (compOracle σ)
          have hR_perm' : (q :: seenR) ++ yR' ~ R := List.perm_middle.symm.trans hR_perm
          have hseenR_ltL' : ∀ a ∈ q :: seenR, ∀ b ∈ p :: yL', yLtDir rev σ a b := fun a ha b hb ↦
            (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hyL_gt b hb) (fun ha' ↦ hseenR_ltL a ha' b hb)
          have hseenR_lt' : ∀ a ∈ q :: seenR, ∀ b ∈ yR', yLtDir rev σ a b := fun a ha b hb ↦
            (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hyR_hd b hb)
              (fun ha' ↦ hseenR_lt a ha' b (List.mem_cons_of_mem q hb))
          obtain ⟨hperm_r, hsort_r, hsound_r, hcomp_r⟩ :=
            ih ((p :: yL').length + yR'.length) (by simp only [List.length_cons] at hlen ⊢; omega)
              seenL (q :: seenR) (p :: yL') yR' redL blueL stp.2.1 stp.2.2.1 stp.2.2.2 rfl
              hL_perm hR_perm' hyL_sort hyR_tl hseenL_lt
              (fun a ha b hb ↦ hseenL_ltR a ha b (List.mem_cons_of_mem q hb))
              hseenR_ltL' hseenR_lt' hRed hBlue hsubR hsubB hmissR hmissB hStR'
          refine ⟨(List.Perm.cons q hperm_r).trans List.perm_middle.symm,
            List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hsort_r⟩,
            fun i hi ↦ (Finset.mem_union.mp hi).elim (hsound i) (hsound_r i),
            fun q' hq' p' hp'L hvis ↦ ?_⟩
          · rcases List.mem_append.mp (hperm_r.mem_iff.mp hb) with hbL | hbR
            · exact hyL_gt b hbL
            · exact hyR_hd b hbR
          · rcases List.mem_cons.mp hq' with rfl | hq''
            · obtain ⟨h1, h2⟩ := hcomp p' hp'L hvis
              exact ⟨Finset.mem_union_left _ h1, h2.imp (Finset.mem_union_left _) id⟩
            · obtain ⟨h1, h2⟩ := hcomp_r q' hq'' p' hp'L hvis
              refine ⟨Finset.mem_union_right _ h1, ?_⟩
              rcases h2 with h2a | ⟨q₀, hq₀, hvis₀⟩
              · exact Or.inl (Finset.mem_union_right _ h2a)
              · rcases List.mem_cons.mp hq₀ with rfl | hq₀'
                · exact (hcomp p' hp'L hvis₀).2.imp (Finset.mem_union_left _) id
                · exact Or.inr ⟨q₀, hq₀', hvis₀⟩

private def dcPartM {n : ℕ} (colors : Fin n → Color) (xs : List (Fin n)) :
    FreeM (CompOp n) (Finset (Fin n) × List (Fin n)) :=
  if xs.length ≤ 1 then pure (∅, xs)
  else do
    let mid := xs.length / 2
    let L := xs.take mid
    let R := xs.drop mid
    let (partL, yL) ← dcPartM colors L
    let (partR, yR) ← dcPartM colors R
    let (crossUp, yMerged) ← sweepPartM false colors yL yR [] [] [] [] []
    let (crossDn, _) ← sweepPartM true colors yL.reverse yR.reverse [] [] [] [] []
    pure (partL ∪ partR ∪ crossUp ∪ crossDn, yMerged)
termination_by xs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- Direct `O(|Q| log(|Q| + 2))` comparison-model algorithm reporting all points participating
in `Q` (`main.tex:387`). -/
def directParticipatingM {n : ℕ} (colors : Fin n → Color) (Q : List (Fin n)) :
    FreeM (CompOp n) (Finset (Fin n)) := do
  let xs ← sortAxisM .x Q
  let (part, _) ← dcPartM colors xs
  pure part

private theorem dcPartM_spec {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) :
    ∀ (m : ℕ) (xs : List (Fin n)), xs.length = m →
      xs.Pairwise (fun a b ↦ (σ a).x < (σ b).x) →
      let res := (dcPartM (fun i ↦ (σ i).color) xs).eval (compOracle σ)
      res.2 ~ xs ∧
      res.2.Pairwise (yLtDir false σ) ∧
      (∀ i, i ∈ res.1 ↔ i ∈ xs ∧ ParticipatesIn (listPts σ xs) (σ i)) ∧
      (dcPartM (fun i ↦ (σ i).color) xs).countQueries (compOracle σ) ≤
        16 * xs.length * Nat.clog 2 xs.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro xs hlen hsortX
    subst hlen
    rw [dcPartM]
    by_cases hle1 : xs.length ≤ 1
    · simp only [hle1, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, Nat.zero_le, and_true]
      refine ⟨List.Perm.refl _, ?_, fun i ↦ ?_⟩
      · match xs, hle1 with
        | [], _ => exact List.Pairwise.nil
        | [_], _ => exact List.pairwise_singleton _ _
      · simp only [Finset.notMem_empty, false_iff, not_and]
        intro hi hpart
        obtain ⟨_, q, hq, hcol, _⟩ := hpart
        obtain ⟨j, hj, rfl⟩ := (mem_listPts σ xs q).mp hq
        have hij : i = j := by
          match xs, hle1, hi, hj with
          | [_], _, hi', hj' => rw [List.mem_singleton.mp hi', List.mem_singleton.mp hj']
        exact hcol (by rw [hij])
    · simp only [hle1, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
        FreeM.countQueries_pure, add_zero]
      set mid := xs.length / 2
      set L := xs.take mid
      set R := xs.drop mid
      have hLR : L ++ R = xs := List.take_append_drop mid xs
      have hL_len : L.length = mid := by simp [L, mid]; omega
      have hR_len : R.length = xs.length - mid := by simp [R, mid]
      have hL_lt : L.length < xs.length := by omega
      have hR_lt : R.length < xs.length := by omega
      have hLR_pw : (L ++ R).Pairwise (fun a b ↦ (σ a).x < (σ b).x) := by rwa [hLR]
      obtain ⟨hL_sx, hR_sx, hsep⟩ := List.pairwise_append.mp hLR_pw
      obtain ⟨hyL_perm, hyL_sort, hpartL, hcostL⟩ := ih L.length hL_lt L rfl hL_sx
      obtain ⟨hyR_perm, hyR_sort, hpartR, hcostR⟩ := ih R.length hR_lt R rfl hR_sx
      set yL := ((dcPartM (fun i ↦ (σ i).color) L).eval (compOracle σ)).2
      set yR := ((dcPartM (fun i ↦ (σ i).color) R).eval (compOracle σ)).2
      have hEmpRed : ∀ r, ColorStackLInv r σ .red [] [] := fun _ ↦
        ⟨List.Pairwise.nil, List.Pairwise.nil, List.nodup_nil, by simp⟩
      have hEmpBlue : ∀ r, ColorStackLInv r σ .blue [] [] := fun _ ↦
        ⟨List.Pairwise.nil, List.Pairwise.nil, List.nodup_nil, by simp⟩
      have hEmpR : ∀ r, StackRInv r σ [] [] := fun _ ↦
        ⟨List.Pairwise.nil, List.Pairwise.nil, by simp⟩
      obtain ⟨hUp_perm, hUp_sort, hUp_sound, hUp_comp⟩ :=
        sweepPartM_spec false hgp hperm hsep (yL.length + yR.length) [] [] yL yR [] [] [] [] [] rfl
          hyL_perm hyR_perm hyL_sort hyR_sort (by simp) (by simp) (by simp) (by simp)
          (hEmpRed false) (hEmpBlue false) List.Sublist.slnil List.Sublist.slnil
          (by simp) (by simp) (hEmpR false)
      obtain ⟨_, _, hDn_sound, hDn_comp⟩ :=
        sweepPartM_spec true hgp hperm hsep (yL.reverse.length + yR.reverse.length) [] []
          yL.reverse yR.reverse [] [] [] [] [] rfl
          ((List.reverse_perm yL).trans hyL_perm) ((List.reverse_perm yR).trans hyR_perm)
          (pairwise_reverse_yLtDir hyL_sort) (pairwise_reverse_yLtDir hyR_sort)
          (by simp) (by simp) (by simp) (by simp)
          (hEmpRed true) (hEmpBlue true) List.Sublist.slnil List.Sublist.slnil
          (by simp) (by simp) (hEmpR true)
      have hcostUp := sweepPartM_countQueries_le false (fun i ↦ (σ i).color) σ
        (yL.length + yR.length) yL yR [] [] [] [] [] rfl
      have hcostDn := sweepPartM_countQueries_le true (fun i ↦ (σ i).color) σ
        (yL.reverse.length + yR.reverse.length) yL.reverse yR.reverse [] [] [] [] [] rfl
      have hyL_len : yL.length = L.length := hyL_perm.length_eq
      have hyR_len : yR.length = R.length := hyR_perm.length_eq
      have hclog := dc_clog_bound xs.length (by omega)
      refine ⟨hUp_perm.trans ((hyL_perm.append hyR_perm).trans (List.Perm.of_eq hLR)),
        hUp_sort, fun i ↦ ?_, ?_⟩
      · simp only [Finset.mem_union, hpartL, hpartR]
        constructor
        · intro h
          rcases h with ((⟨hiL, hpiL⟩ | ⟨hiR, hpiR⟩) | hUp) | hDn
          · refine ⟨hLR ▸ List.mem_append_left R hiL,
              (mem_listPts σ xs _).mpr ⟨i, hLR ▸ List.mem_append_left R hiL, rfl⟩, ?_⟩
            obtain ⟨_, q, hq, hcol, hvis⟩ := hpiL
            obtain ⟨j, hjL, rfl⟩ := (mem_listPts σ L q).mp hq
            exact ⟨σ j, (mem_listPts σ xs _).mpr ⟨j, hLR ▸ List.mem_append_left R hjL, rfl⟩, hcol,
              by rw [← hLR]; exact (visible_split_left hsep hiL hjL).mpr hvis⟩
          · refine ⟨hLR ▸ List.mem_append_right L hiR,
              (mem_listPts σ xs _).mpr ⟨i, hLR ▸ List.mem_append_right L hiR, rfl⟩, ?_⟩
            obtain ⟨_, q, hq, hcol, hvis⟩ := hpiR
            obtain ⟨j, hjR, rfl⟩ := (mem_listPts σ R q).mp hq
            exact ⟨σ j, (mem_listPts σ xs _).mpr ⟨j, hLR ▸ List.mem_append_right L hjR, rfl⟩, hcol,
              by rw [← hLR]; exact (visible_split_right hsep hiR hjR).mpr hvis⟩
          · rcases hUp_sound i hUp with ⟨q, hqR, hcv⟩ | ⟨p, hpL, hcv⟩
            · exact ⟨hLR ▸ List.mem_append_left R hcv.1,
                (mem_listPts σ xs _).mpr ⟨i, hLR ▸ List.mem_append_left R hcv.1, rfl⟩,
                σ q, (mem_listPts σ xs _).mpr ⟨q, hLR ▸ List.mem_append_right L hqR, rfl⟩,
                hcv.2.2.1.symm, hLR ▸ hcv.2.2.2.2⟩
            · exact ⟨hLR ▸ List.mem_append_right L hcv.2.1,
                (mem_listPts σ xs _).mpr ⟨i, hLR ▸ List.mem_append_right L hcv.2.1, rfl⟩,
                σ p, (mem_listPts σ xs _).mpr ⟨p, hLR ▸ List.mem_append_left R hpL, rfl⟩,
                hcv.2.2.1, VisibleIn.symm (hLR ▸ hcv.2.2.2.2)⟩
          · rcases hDn_sound i hDn with ⟨q, hqR, hcv⟩ | ⟨p, hpL, hcv⟩
            · exact ⟨hLR ▸ List.mem_append_left R hcv.1,
                (mem_listPts σ xs _).mpr ⟨i, hLR ▸ List.mem_append_left R hcv.1, rfl⟩,
                σ q, (mem_listPts σ xs _).mpr ⟨q, hLR ▸ List.mem_append_right L hqR, rfl⟩,
                hcv.2.2.1.symm, hLR ▸ hcv.2.2.2.2⟩
            · exact ⟨hLR ▸ List.mem_append_right L hcv.2.1,
                (mem_listPts σ xs _).mpr ⟨i, hLR ▸ List.mem_append_right L hcv.2.1, rfl⟩,
                σ p, (mem_listPts σ xs _).mpr ⟨p, hLR ▸ List.mem_append_left R hpL, rfl⟩,
                hcv.2.2.1, VisibleIn.symm (hLR ▸ hcv.2.2.2.2)⟩
        · rintro ⟨hi, _, q, hq, hcol, hvis⟩
          obtain ⟨j, hjxs, rfl⟩ := (mem_listPts σ xs q).mp hq
          rw [← hLR] at hi hjxs hvis
          rcases List.mem_append.mp hi with hiL | hiR <;>
            rcases List.mem_append.mp hjxs with hjL | hjR
          · left; left; left
            exact ⟨hiL, (mem_listPts σ L _).mpr ⟨i, hiL, rfl⟩,
              σ j, (mem_listPts σ L _).mpr ⟨j, hjL, rfl⟩, hcol,
              (visible_split_left hsep hiL hjL).mp hvis⟩
          · have hij_ne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ (hsep i hiL i hjR)
            rcases yLtDir_trich (rev := false) hgp hperm hij_ne with hlt | hgt
            · left; right
              have hcv : IsCrossVis false σ L R i j := ⟨hiL, hjR, hcol.symm, hlt, hvis⟩
              simpa using (hUp_comp j (hyR_perm.mem_iff.mpr hjR) i hiL hcv).2
            · right
              have hcv : IsCrossVis true σ L R i j :=
                ⟨hiL, hjR, hcol.symm, by simpa using hgt, hvis⟩
              simpa using (hDn_comp j
                (List.mem_reverse.mpr (hyR_perm.mem_iff.mpr hjR)) i hiL hcv).2
          · have hij_ne : j ≠ i := fun h ↦ by subst h; exact lt_irrefl _ (hsep j hjL j hiR)
            rcases yLtDir_trich (rev := false) hgp hperm hij_ne with hlt | hgt
            · left; right
              have hcv : IsCrossVis false σ L R j i :=
                ⟨hjL, hiR, hcol, hlt, VisibleIn.symm hvis⟩
              exact (hUp_comp i (hyR_perm.mem_iff.mpr hiR) j hjL hcv).1
            · right
              have hcv : IsCrossVis true σ L R j i :=
                ⟨hjL, hiR, hcol, by simpa using hgt, VisibleIn.symm hvis⟩
              exact (hDn_comp i (List.mem_reverse.mpr (hyR_perm.mem_iff.mpr hiR)) j hjL hcv).1
          · left; left; right
            exact ⟨hiR, (mem_listPts σ R _).mpr ⟨i, hiR, rfl⟩,
              σ j, (mem_listPts σ R _).mpr ⟨j, hjR, rfl⟩, hcol,
              (visible_split_right hsep hiR hjR).mp hvis⟩
      · simp only [List.length_nil, List.length_reverse] at hcostUp hcostDn
        have hsum_clog : 16 * L.length * Nat.clog 2 L.length +
            16 * R.length * Nat.clog 2 R.length + 16 * xs.length ≤
            16 * xs.length * Nat.clog 2 xs.length := by
          rw [hL_len, hR_len]
          calc 16 * mid * Nat.clog 2 mid + 16 * (xs.length - mid) * Nat.clog 2 (xs.length - mid) +
                16 * xs.length
              = 16 * (mid * Nat.clog 2 mid + (xs.length - mid) * Nat.clog 2 (xs.length - mid) +
                xs.length) := by ring
            _ ≤ 16 * (xs.length * Nat.clog 2 xs.length) := Nat.mul_le_mul_left 16 hclog
            _ = 16 * xs.length * Nat.clog 2 xs.length := by ring
        omega

/-- Correctness of `directParticipatingM`: returns the exact set of indices `i ∈ Q` participating
in `listPts σ Q`. -/
theorem directParticipatingM_spec {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) {Q : List (Fin n)} (hnd : Q.Nodup) :
    ∀ i : Fin n,
      i ∈ (directParticipatingM (fun j ↦ (σ j).color) Q).eval (compOracle σ) ↔
        i ∈ Q ∧ ParticipatesIn (listPts σ Q) (σ i) := by
  simp only [directParticipatingM, FreeM.eval_bind, FreeM.eval_pure]
  set xs := (sortAxisM .x Q).eval (compOracle σ)
  have hxs_perm : xs ~ Q := sortAxisM_perm .x σ Q
  have hxs_sort : xs.Pairwise (fun a b ↦ (σ a).x < (σ b).x) :=
    sortAxisM_sorted_lt .x hgp hperm hnd
  have hpts_eq : listPts σ xs = listPts σ Q := listPts_perm σ hxs_perm
  have hspec := (dcPartM_spec hgp hperm xs.length xs rfl hxs_sort).2.2.1
  intro i
  rw [hspec i, hxs_perm.mem_iff, hpts_eq]

/-- Query and RAM-step complexity of `directParticipatingM`: at most `17 * |Q| * ⌈log₂ |Q|⌉`. -/
theorem directParticipatingM_countQueries_le {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {Q : List (Fin n)} (hnd : Q.Nodup) :
    (directParticipatingM (fun j ↦ (σ j).color) Q).countQueries (compOracle σ) ≤
      17 * Q.length * Nat.clog 2 Q.length := by
  simp only [directParticipatingM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  set xs := (sortAxisM .x Q).eval (compOracle σ)
  have hxs_len : xs.length = Q.length := sortAxisM_length .x σ Q
  have hxs_sort : xs.Pairwise (fun a b ↦ (σ a).x < (σ b).x) :=
    sortAxisM_sorted_lt .x hgp hperm hnd
  have h1 := sortAxisM_countQueries_le .x σ Q
  have h2 := (dcPartM_spec hgp hperm xs.length xs rfl hxs_sort).2.2.2
  rw [hxs_len] at h2
  have : 17 * Q.length * Nat.clog 2 Q.length =
      Q.length * Nat.clog 2 Q.length + 16 * Q.length * Nat.clog 2 Q.length := by ring
  omega

end Papers.arxiv_2106_05638
