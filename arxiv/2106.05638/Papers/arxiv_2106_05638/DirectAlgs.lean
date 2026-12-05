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

public import Papers.arxiv_2106_05638.DirectPart
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Direct `O(m log m + h)` Visible-Pair Solver (`main.tex:351`)

Implements `directVisiblePairsM`, a divide-and-conquer comparison-model algorithm with
output-sensitive monotone-stack `y`-sweeps that reports all visible red-blue pairs of a subset
`Q` in at most `13 * |Q| * ⌈log₂ |Q|⌉ + |visibleRedBluePairs (listPts σ Q)|` queries and steps.

## Main definitions

- `directVisiblePairsM`

## Main results

- `directVisiblePairsM_spec`
- `directVisiblePairsM_countQueries_le`
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib Cslib.Query
open scoped List

private def stepRPairsM {n : ℕ} (rev : Bool) (colors : Fin n → Color) (q : Fin n)
    (redL blueL stackR : List (Fin n)) :
    FreeM (CompOp n) (List (Fin n × Fin n) × List (Fin n)) := do
  let stackR' ← popWhileXGeM q stackR
  let b? := stackR'.head?
  let oppL := match colors q with | .red => blueL | .blue => redL
  let stepPairs ← collectPairsYAboveM rev q (colors q) b? oppL
  pure (stepPairs, q :: stackR')

private def sweepPairsM {n : ℕ} (rev : Bool) (colors : Fin n → Color)
    (yL yR redL blueL stackR : List (Fin n)) :
    FreeM (CompOp n) (List (Fin n × Fin n) × List (Fin n)) :=
  match yL, yR with
  | xs, [] => pure ([], xs)
  | [], q :: yR' => do
      let (stepPairs, stackR'') ← stepRPairsM rev colors q redL blueL stackR
      let (pairsRest, mergedRest) ← sweepPairsM rev colors [] yR' redL blueL stackR''
      pure (stepPairs ++ pairsRest, q :: mergedRest)
  | p :: yL', q :: yR' => do
      let pFirst ← cmpYLeDirM rev p q
      if pFirst then do
        let redL' ← popWhileXLeM p redL
        let blueL' ← popWhileXLeM p blueL
        let (redL'', blueL'') :=
          match colors p with
          | .red => (p :: redL', blueL')
          | .blue => (redL', p :: blueL')
        let (pairsRest, mergedRest) ←
          sweepPairsM rev colors yL' (q :: yR') redL'' blueL'' stackR
        pure (pairsRest, p :: mergedRest)
      else do
        let (stepPairs, stackR'') ← stepRPairsM rev colors q redL blueL stackR
        let (pairsRest, mergedRest) ← sweepPairsM rev colors (p :: yL') yR' redL blueL stackR''
        pure (stepPairs ++ pairsRest, q :: mergedRest)
termination_by yL.length + yR.length
decreasing_by all_goals (simp only [List.length_cons, List.length_nil]; omega)

private theorem stepRPairsM_cost {n : ℕ} (rev : Bool) (colors : Fin n → Color)
    (σ : Fin n → ColoredPoint) (q : Fin n) (redL blueL stackR : List (Fin n)) :
    let res := (stepRPairsM rev colors q redL blueL stackR).eval (compOracle σ)
    (stepRPairsM rev colors q redL blueL stackR).countQueries (compOracle σ) + res.2.length ≤
      stackR.length + res.1.length + 3 := by
  dsimp only
  simp only [stepRPairsM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
    FreeM.eval_bind, FreeM.eval_pure, List.length_cons]
  have hR := popWhileXGeM_cost σ q stackR
  set stackR' := (popWhileXGeM q stackR).eval (compOracle σ)
  cases hc : colors q
  · dsimp only
    have hC := collectPairsYAboveM_cost rev σ q .red stackR'.head? blueL
    omega
  · dsimp only
    have hC := collectPairsYAboveM_cost rev σ q .blue stackR'.head? redL
    omega

private theorem sweepPairsM_countQueries_le {n : ℕ} (rev : Bool) (colors : Fin n → Color)
    (σ : Fin n → ColoredPoint) :
    ∀ (m : ℕ) (yL yR redL blueL stackR : List (Fin n)),
      yL.length + yR.length = m →
      (sweepPairsM rev colors yL yR redL blueL stackR).countQueries (compOracle σ) ≤
        6 * (yL.length + yR.length) + redL.length + blueL.length + stackR.length +
          ((sweepPairsM rev colors yL yR redL blueL stackR).eval (compOracle σ)).1.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro yL yR redL blueL stackR hlen
    cases yR with
    | nil =>
      rw [sweepPairsM]; simp
    | cons q yR' =>
      cases yL with
      | nil =>
        rw [sweepPairsM]
        simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero, FreeM.eval_bind,
          FreeM.eval_pure, List.length_append, List.length_nil, List.length_cons]
        have hstep := stepRPairsM_cost rev colors σ q redL blueL stackR
        set stp := (stepRPairsM rev colors q redL blueL stackR).eval (compOracle σ)
        have hrec := ih yR'.length (by simp only [List.length_nil, List.length_cons] at hlen; omega)
          [] yR' redL blueL stp.2 (by simp)
        simp only [List.length_nil] at hrec
        exact Nat.le_trans (Nat.add_le_add_left hrec _) (by omega)
      | cons p yL' =>
        rw [sweepPairsM]
        simp only [FreeM.countQueries_bind, countQueries_cmpYLeDirM, FreeM.eval_bind,
          List.length_cons]
        by_cases hpf : (cmpYLeDirM rev p q).eval (compOracle σ) = true
        · simp only [hpf, ↓reduceIte, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
            FreeM.eval_bind, FreeM.eval_pure]
          have h1 := popWhileXLeM_cost σ p redL
          have h2 := popWhileXLeM_cost σ p blueL
          cases hc : colors p
          · dsimp only
            have hrec := ih (yL'.length + (q :: yR').length)
              (by simp only [List.length_cons] at hlen ⊢; omega)
              yL' (q :: yR')
              (p :: (popWhileXLeM p redL).eval (compOracle σ))
              ((popWhileXLeM p blueL).eval (compOracle σ)) stackR rfl
            simp only [List.length_cons] at hrec
            omega
          · dsimp only
            have hrec := ih (yL'.length + (q :: yR').length)
              (by simp only [List.length_cons] at hlen ⊢; omega)
              yL' (q :: yR')
              ((popWhileXLeM p redL).eval (compOracle σ))
              (p :: (popWhileXLeM p blueL).eval (compOracle σ)) stackR rfl
            simp only [List.length_cons] at hrec
            omega
        · simp only [hpf, Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_bind,
            FreeM.countQueries_pure, add_zero, FreeM.eval_bind, FreeM.eval_pure, List.length_append]
          have hstep := stepRPairsM_cost rev colors σ q redL blueL stackR
          set stp := (stepRPairsM rev colors q redL blueL stackR).eval (compOracle σ)
          have hrec := ih ((p :: yL').length + yR'.length)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (p :: yL') yR' redL blueL stp.2 rfl
          simp only [List.length_cons] at hrec
          exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hrec _) _) (by omega)

private theorem sweepPairsM_spec {n : ℕ} (rev : Bool) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {L R : List (Fin n)} (hsep : ∀ a ∈ L, ∀ b ∈ R, (σ a).x < (σ b).x) :
    ∀ (m : ℕ) (seenL seenR yL yR redL blueL stackR : List (Fin n)),
      yL.length + yR.length = m →
      seenL ++ yL ~ L → seenR ++ yR ~ R →
      yL.Pairwise (yLtDir rev σ) → yR.Pairwise (yLtDir rev σ) →
      (∀ a ∈ seenL, ∀ b ∈ yL, yLtDir rev σ a b) →
      (∀ a ∈ seenL, ∀ b ∈ yR, yLtDir rev σ a b) →
      (∀ a ∈ seenR, ∀ b ∈ yL, yLtDir rev σ a b) →
      (∀ a ∈ seenR, ∀ b ∈ yR, yLtDir rev σ a b) →
      ColorStackLInv rev σ .red seenL redL →
      ColorStackLInv rev σ .blue seenL blueL →
      StackRInv rev σ seenR stackR →
      let res := (sweepPairsM rev (fun i ↦ (σ i).color)
        yL yR redL blueL stackR).eval (compOracle σ)
      res.2 ~ yL ++ yR ∧
      res.2.Pairwise (yLtDir rev σ) ∧
      res.1.Nodup ∧
      ∀ pair, pair ∈ res.1 ↔
        ∃ p ∈ L, ∃ q ∈ yR, IsCrossVis rev σ L R p q ∧
          pair = if (σ q).color = .blue then (p, q) else (q, p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro seenL seenR yL yR redL blueL stackR hlen
      hL_perm hR_perm hyL_sort hyR_sort hseenL_lt hseenL_ltR hseenR_ltL hseenR_lt
      hRed hBlue hStackR
    have hstepR : ∀ (q : Fin n) (yR' : List (Fin n)) (hR' : seenR ++ q :: yR' ~ R)
        (hseenL_q : ∀ a ∈ seenL, yLtDir rev σ a q) (hyL_q : ∀ a ∈ yL, yLtDir rev σ q a)
        (hseenR_q : ∀ b ∈ seenR, yLtDir rev σ b q) (hyR_q : ∀ b ∈ yR', yLtDir rev σ q b),
        let stp := (stepRPairsM rev (fun i ↦ (σ i).color) q redL blueL stackR).eval (compOracle σ)
        StackRInv rev σ (q :: seenR) stp.2 ∧ stp.1.Nodup ∧
        ∀ pair, pair ∈ stp.1 ↔
          ∃ p ∈ L, IsCrossVis rev σ L R p q ∧
            pair = if (σ q).color = .blue then (p, q) else (q, p) := by
      intro q yR' hR' hseenL_q hyL_q hseenR_q hyR_q
      have hStR' := (stackRInv_pop_head hgp hperm hStackR hseenR_q).1
      set stackR' := (popWhileXGeM q stackR).eval (compOracle σ)
      dsimp only
      simp only [stepRPairsM, FreeM.eval_bind, FreeM.eval_pure]
      cases hcq : (σ q).color
      · have hcv := isCrossVis_iff_stacks hgp hperm hsep hL_perm hR'
          hseenL_q hyL_q hseenR_q hyR_q (by simpa [hcq] using hBlue) hStackR
        obtain ⟨hnd, hmem⟩ :=
          collectPairsYAboveM_spec rev σ q .red stackR'.head? hBlue.1 hBlue.2.2.1
        refine ⟨hStR', hnd, fun pair ↦ ?_⟩
        rw [hmem]
        constructor
        · rintro ⟨p, hpB, hya, rfl⟩
          have hcvp := (hcv p).mpr ⟨hpB, hya⟩
          exact ⟨p, hcvp.1, hcvp, rfl⟩
        · rintro ⟨p, _, hvis, rfl⟩
          obtain ⟨hpB, hya⟩ := (hcv p).mp hvis
          exact ⟨p, hpB, hya, rfl⟩
      · have hcv := isCrossVis_iff_stacks hgp hperm hsep hL_perm hR'
          hseenL_q hyL_q hseenR_q hyR_q (by simpa [hcq] using hRed) hStackR
        obtain ⟨hnd, hmem⟩ :=
          collectPairsYAboveM_spec rev σ q .blue stackR'.head? hRed.1 hRed.2.2.1
        refine ⟨hStR', hnd, fun pair ↦ ?_⟩
        rw [hmem]
        constructor
        · rintro ⟨p, hpR, hya, rfl⟩
          have hcvp := (hcv p).mpr ⟨hpR, hya⟩
          exact ⟨p, hcvp.1, hcvp, rfl⟩
        · rintro ⟨p, _, hvis, rfl⟩
          obtain ⟨hpR, hya⟩ := (hcv p).mp hvis
          exact ⟨p, hpR, hya, rfl⟩
    cases yR with
    | nil =>
      rw [sweepPairsM]
      simp only [FreeM.eval_pure, List.append_nil, List.not_mem_nil, false_and, exists_false,
        List.nodup_nil, true_and]
      exact ⟨List.Perm.refl _, hyL_sort, fun _ ↦ ⟨False.elim, fun ⟨_, _, h⟩ ↦ h⟩⟩
    | cons q yR' =>
      have hyR_hd := (List.pairwise_cons.mp hyR_sort).1
      have hyR_tl := (List.pairwise_cons.mp hyR_sort).2
      have hdisj_step : ∀ (stp1 rest1 : List (Fin n × Fin n)),
          (∀ pair ∈ stp1, ∃ p ∈ L, IsCrossVis rev σ L R p q ∧
            pair = if (σ q).color = .blue then (p, q) else (q, p)) →
          (∀ pair ∈ rest1, ∃ p ∈ L, ∃ q' ∈ yR', IsCrossVis rev σ L R p q' ∧
            pair = if (σ q').color = .blue then (p, q') else (q', p)) →
          ∀ a ∈ stp1, ∀ b ∈ rest1, a ≠ b := by
        intro stp1 rest1 h1 h2 a ha1 b hb2 hab
        subst hab
        obtain ⟨p1, hp1L, hcv1, haeq⟩ := h1 a ha1
        obtain ⟨p2, hp2L, q', hq'yR, hcv2, hbeq⟩ := h2 a hb2
        have heq := haeq.symm.trans hbeq
        have hq_ne : q ≠ q' := fun h ↦ by
          subst h; exact yLtDir_asymm (hyR_hd q hq'yR) (hyR_hd q hq'yR)
        have hp1_ne_q' : p1 ≠ q' := fun h ↦ by
          subst h; exact lt_irrefl _ (hsep p1 hp1L p1 hcv2.2.1)
        have hp2_ne_q : p2 ≠ q := fun h ↦ by
          subst h; exact lt_irrefl _ (hsep p2 hp2L p2 hcv1.2.1)
        cases hcq : (σ q).color <;> cases hcq' : (σ q').color <;>
          simp only [hcq, hcq', ↓reduceIte, reduceCtorEq] at heq
        · exact hq_ne (Prod.mk.inj heq).1
        · exact hp2_ne_q (Prod.mk.inj heq).1.symm
        · exact hp1_ne_q' (Prod.mk.inj heq).1
        · exact hq_ne (Prod.mk.inj heq).2
      cases yL with
      | nil =>
        rw [sweepPairsM]
        simp only [FreeM.eval_bind, FreeM.eval_pure]
        obtain ⟨hStR', hnd_s, hmem_s⟩ := hstepR q yR' hR_perm
          (fun a ha ↦ hseenL_ltR a ha q List.mem_cons_self) (fun _ h ↦ nomatch h)
          (fun b hb ↦ hseenR_lt b hb q List.mem_cons_self) hyR_hd
        set stp := (stepRPairsM rev (fun i ↦ (σ i).color) q redL blueL stackR).eval (compOracle σ)
        have hR_perm' : (q :: seenR) ++ yR' ~ R := List.perm_middle.symm.trans hR_perm
        have hseenR_lt' : ∀ a ∈ q :: seenR, ∀ b ∈ yR', yLtDir rev σ a b := fun a ha b hb ↦
          (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hyR_hd b hb)
            (fun ha' ↦ hseenR_lt a ha' b (List.mem_cons_of_mem q hb))
        obtain ⟨hperm_r, hsort_r, hnd_r, hmem_r⟩ :=
          ih yR'.length (by simp only [List.length_nil, List.length_cons] at hlen; omega)
            seenL (q :: seenR) [] yR' redL blueL stp.2 (by simp)
            hL_perm hR_perm' List.Pairwise.nil hyR_tl (fun _ _ _ h ↦ nomatch h)
            (fun a ha b hb ↦ hseenL_ltR a ha b (List.mem_cons_of_mem q hb))
            (fun _ _ _ h ↦ nomatch h) hseenR_lt' hRed hBlue hStR'
        refine ⟨List.Perm.cons q hperm_r,
          List.pairwise_cons.mpr ⟨fun b hb ↦ hyR_hd b (hperm_r.mem_iff.mp hb), hsort_r⟩,
          List.nodup_append.mpr ⟨hnd_s, hnd_r, hdisj_step _ _ (fun x hx ↦ (hmem_s x).mp hx)
            (fun x hx ↦ (hmem_r x).mp hx)⟩, fun pair ↦ ?_⟩
        rw [List.mem_append, hmem_s, hmem_r]
        constructor
        · rintro (⟨p, hpL, hcv, rfl⟩ | ⟨p, hpL, q', hq', hcv, rfl⟩)
          · exact ⟨p, hpL, q, List.mem_cons_self, hcv, rfl⟩
          · exact ⟨p, hpL, q', List.mem_cons_of_mem q hq', hcv, rfl⟩
        · rintro ⟨p, hpL, q', hq', hcv, rfl⟩
          rcases List.mem_cons.mp hq' with rfl | hq''
          · exact Or.inl ⟨p, hpL, hcv, rfl⟩
          · exact Or.inr ⟨p, hpL, q', hq'', hcv, rfl⟩
      | cons p yL' =>
        rw [sweepPairsM]
        simp only [FreeM.eval_bind]
        have hyL_hd := (List.pairwise_cons.mp hyL_sort).1
        have hyL_tl := (List.pairwise_cons.mp hyL_sort).2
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
          cases hcp : (σ p).color
          · simp only [hcp, ↓reduceIte] at hRed'
            simp only [hcp, reduceCtorEq, ↓reduceIte] at hBlue'
            obtain ⟨hperm_r, hsort_r, hnd_r, hmem_r⟩ :=
              ih (yL'.length + (q :: yR').length) (by simp only [List.length_cons] at hlen ⊢; omega)
                (p :: seenL) seenR yL' (q :: yR')
                (p :: (popWhileXLeM p redL).eval (compOracle σ))
                ((popWhileXLeM p blueL).eval (compOracle σ)) stackR rfl
                hL_perm' hR_perm hyL_tl hyR_sort hseenL_lt' hseenL_ltR' hseenR_ltL' hseenR_lt
                hRed' hBlue' hStackR
            refine ⟨List.Perm.cons p hperm_r, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hsort_r⟩,
              hnd_r, hmem_r⟩
            rcases List.mem_append.mp (hperm_r.mem_iff.mp hb) with hbL | hbR
            · exact hyL_hd b hbL
            · exact hseenL_ltR' p List.mem_cons_self b hbR
          · simp only [hcp, reduceCtorEq, ↓reduceIte] at hRed'
            simp only [hcp, ↓reduceIte] at hBlue'
            obtain ⟨hperm_r, hsort_r, hnd_r, hmem_r⟩ :=
              ih (yL'.length + (q :: yR').length) (by simp only [List.length_cons] at hlen ⊢; omega)
                (p :: seenL) seenR yL' (q :: yR')
                ((popWhileXLeM p redL).eval (compOracle σ))
                (p :: (popWhileXLeM p blueL).eval (compOracle σ)) stackR rfl
                hL_perm' hR_perm hyL_tl hyR_sort hseenL_lt' hseenL_ltR' hseenR_ltL' hseenR_lt
                hRed' hBlue' hStackR
            refine ⟨List.Perm.cons p hperm_r, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hsort_r⟩,
              hnd_r, hmem_r⟩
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
          obtain ⟨hStR', hnd_s, hmem_s⟩ := hstepR q yR' hR_perm
            (fun a ha ↦ hseenL_ltR a ha q List.mem_cons_self) hyL_gt
            (fun b hb ↦ hseenR_lt b hb q List.mem_cons_self) hyR_hd
          set stp :=
            (stepRPairsM rev (fun i ↦ (σ i).color) q redL blueL stackR).eval (compOracle σ)
          have hR_perm' : (q :: seenR) ++ yR' ~ R := List.perm_middle.symm.trans hR_perm
          have hseenR_ltL' : ∀ a ∈ q :: seenR, ∀ b ∈ p :: yL', yLtDir rev σ a b := fun a ha b hb ↦
            (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hyL_gt b hb) (fun ha' ↦ hseenR_ltL a ha' b hb)
          have hseenR_lt' : ∀ a ∈ q :: seenR, ∀ b ∈ yR', yLtDir rev σ a b := fun a ha b hb ↦
            (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hyR_hd b hb)
              (fun ha' ↦ hseenR_lt a ha' b (List.mem_cons_of_mem q hb))
          obtain ⟨hperm_r, hsort_r, hnd_r, hmem_r⟩ :=
            ih ((p :: yL').length + yR'.length) (by simp only [List.length_cons] at hlen ⊢; omega)
              seenL (q :: seenR) (p :: yL') yR' redL blueL stp.2 rfl
              hL_perm hR_perm' hyL_sort hyR_tl hseenL_lt
              (fun a ha b hb ↦ hseenL_ltR a ha b (List.mem_cons_of_mem q hb))
              hseenR_ltL' hseenR_lt' hRed hBlue hStR'
          refine ⟨(List.Perm.cons q hperm_r).trans List.perm_middle.symm,
            List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hsort_r⟩,
            List.nodup_append.mpr ⟨hnd_s, hnd_r, hdisj_step _ _ (fun x hx ↦ (hmem_s x).mp hx)
              (fun x hx ↦ (hmem_r x).mp hx)⟩, fun pair ↦ ?_⟩
          · rcases List.mem_append.mp (hperm_r.mem_iff.mp hb) with hbL | hbR
            · exact hyL_gt b hbL
            · exact hyR_hd b hbR
          · rw [List.mem_append, hmem_s, hmem_r]
            constructor
            · rintro (⟨p', hp'L, hcv, rfl⟩ | ⟨p', hp'L, q', hq', hcv, rfl⟩)
              · exact ⟨p', hp'L, q, List.mem_cons_self, hcv, rfl⟩
              · exact ⟨p', hp'L, q', List.mem_cons_of_mem q hq', hcv, rfl⟩
            · rintro ⟨p', hp'L, q', hq', hcv, rfl⟩
              rcases List.mem_cons.mp hq' with rfl | hq''
              · exact Or.inl ⟨p', hp'L, hcv, rfl⟩
              · exact Or.inr ⟨p', hp'L, q', hq'', hcv, rfl⟩

private def dcPairsM {n : ℕ} (colors : Fin n → Color) (xs : List (Fin n)) :
    FreeM (CompOp n) (List (Fin n × Fin n) × List (Fin n)) :=
  if xs.length ≤ 1 then pure ([], xs)
  else do
    let mid := xs.length / 2
    let L := xs.take mid
    let R := xs.drop mid
    let (pairsL, yL) ← dcPairsM colors L
    let (pairsR, yR) ← dcPairsM colors R
    let (crossUp, yMerged) ← sweepPairsM false colors yL yR [] [] []
    let (crossDn, _) ← sweepPairsM true colors yL.reverse yR.reverse [] [] []
    pure (pairsL ++ pairsR ++ crossUp ++ crossDn, yMerged)
termination_by xs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- Direct `O(|Q| log(|Q| + 2) + h)` comparison-model algorithm reporting all visible red-blue
pairs in `Q` (`main.tex:351`). -/
def directVisiblePairsM {n : ℕ} (colors : Fin n → Color) (Q : List (Fin n)) :
    FreeM (CompOp n) (Finset (Fin n × Fin n)) := do
  let xs ← sortAxisM .x Q
  let (pairs, _) ← dcPairsM colors xs
  pure pairs.toFinset

private theorem dcPairsM_spec {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) :
    ∀ (m : ℕ) (xs : List (Fin n)), xs.length = m →
      xs.Pairwise (fun a b ↦ (σ a).x < (σ b).x) →
      let res := (dcPairsM (fun i ↦ (σ i).color) xs).eval (compOracle σ)
      res.2 ~ xs ∧
      res.2.Pairwise (yLtDir false σ) ∧
      res.1.Nodup ∧
      (∀ i j, (i, j) ∈ res.1 ↔
        i ∈ xs ∧ j ∈ xs ∧ (σ i).color = .red ∧ (σ j).color = .blue ∧
          VisibleIn (listPts σ xs) (σ i) (σ j)) ∧
      (dcPairsM (fun i ↦ (σ i).color) xs).countQueries (compOracle σ) ≤
        12 * xs.length * Nat.clog 2 xs.length + res.1.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro xs hlen hsortX
    subst hlen
    rw [dcPairsM]
    by_cases hle1 : xs.length ≤ 1
    · simp only [hle1, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, List.nodup_nil,
        List.not_mem_nil, false_iff, Nat.zero_le, and_true, true_and]
      refine ⟨List.Perm.refl _, ?_, fun i j h ↦ ?_⟩
      · match xs, hle1 with
        | [], _ => exact List.Pairwise.nil
        | [_], _ => exact List.pairwise_singleton _ _
      · rcases h with ⟨hi, hj, hcr, hcb, _⟩
        have hij : i = j := by
          match xs, hle1, hi, hj with
          | [_], _, hi', hj' => rw [List.mem_singleton.mp hi', List.mem_singleton.mp hj']
        rw [hij, hcb] at hcr; cases hcr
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
      obtain ⟨hyL_perm, hyL_sort, hndL, hmemL, hcostL⟩ := ih L.length hL_lt L rfl hL_sx
      obtain ⟨hyR_perm, hyR_sort, hndR, hmemR, hcostR⟩ := ih R.length hR_lt R rfl hR_sx
      set pL := ((dcPairsM (fun i ↦ (σ i).color) L).eval (compOracle σ)).1
      set yL := ((dcPairsM (fun i ↦ (σ i).color) L).eval (compOracle σ)).2
      set pR := ((dcPairsM (fun i ↦ (σ i).color) R).eval (compOracle σ)).1
      set yR := ((dcPairsM (fun i ↦ (σ i).color) R).eval (compOracle σ)).2
      have hEmpRed : ∀ r, ColorStackLInv r σ .red [] [] := fun _ ↦
        ⟨List.Pairwise.nil, List.Pairwise.nil, List.nodup_nil, by simp⟩
      have hEmpBlue : ∀ r, ColorStackLInv r σ .blue [] [] := fun _ ↦
        ⟨List.Pairwise.nil, List.Pairwise.nil, List.nodup_nil, by simp⟩
      have hEmpR : ∀ r, StackRInv r σ [] [] := fun _ ↦
        ⟨List.Pairwise.nil, List.Pairwise.nil, by simp⟩
      obtain ⟨hUp_perm, hUp_sort, hndUp, hmemUp⟩ :=
        sweepPairsM_spec false hgp hperm hsep (yL.length + yR.length) [] [] yL yR [] [] [] rfl
          hyL_perm hyR_perm hyL_sort hyR_sort (by simp) (by simp) (by simp) (by simp)
          (hEmpRed false) (hEmpBlue false) (hEmpR false)
      obtain ⟨_, _, hndDn, hmemDn⟩ :=
        sweepPairsM_spec true hgp hperm hsep (yL.reverse.length + yR.reverse.length) [] []
          yL.reverse yR.reverse [] [] [] rfl
          ((List.reverse_perm yL).trans hyL_perm) ((List.reverse_perm yR).trans hyR_perm)
          (pairwise_reverse_yLtDir hyL_sort) (pairwise_reverse_yLtDir hyR_sort)
          (by simp) (by simp) (by simp) (by simp)
          (hEmpRed true) (hEmpBlue true) (hEmpR true)
      have hcostUp := sweepPairsM_countQueries_le false (fun i ↦ (σ i).color) σ
        (yL.length + yR.length) yL yR [] [] [] rfl
      have hcostDn := sweepPairsM_countQueries_le true (fun i ↦ (σ i).color) σ
        (yL.reverse.length + yR.reverse.length) yL.reverse yR.reverse [] [] [] rfl
      have hdisjLR : ∀ a ∈ L, a ∉ R := fun a haL haR ↦ lt_irrefl _ (hsep a haL a haR)
      set cUp := ((sweepPairsM false (fun i ↦ (σ i).color) yL yR [] [] []).eval (compOracle σ)).1
      set cDn := ((sweepPairsM true (fun i ↦ (σ i).color)
        yL.reverse yR.reverse [] [] []).eval (compOracle σ)).1
      have hcUp_char : ∀ i j, (i, j) ∈ cUp ↔
          ((i ∈ L ∧ j ∈ R ∧ yLtDir false σ i j) ∨ (j ∈ L ∧ i ∈ R ∧ yLtDir false σ j i)) ∧
            (σ i).color = .red ∧ (σ j).color = .blue ∧
            VisibleIn (listPts σ (L ++ R)) (σ i) (σ j) := by
        intro i j
        rw [hmemUp]
        constructor
        · rintro ⟨p, hpL, q, hqyR, hcv, heq⟩
          have hqR := hyR_perm.mem_iff.mp hqyR
          cases hcq : (σ q).color <;>
            simp only [hcq, ↓reduceIte, reduceCtorEq, Prod.mk.injEq] at heq
          · rcases heq with ⟨rfl, rfl⟩
            have hcp : (σ j).color = .blue := by
              have hne := hcv.2.2.1
              cases h : (σ j).color <;> simp [h, hcq] at hne ⊢
            exact ⟨Or.inr ⟨hpL, hqR, hcv.2.2.2.1⟩, hcq, hcp, VisibleIn.symm hcv.2.2.2.2⟩
          · rcases heq with ⟨rfl, rfl⟩
            have hcp : (σ i).color = .red := by
              have hne := hcv.2.2.1
              cases h : (σ i).color <;> simp [h, hcq] at hne ⊢
            exact ⟨Or.inl ⟨hpL, hqR, hcv.2.2.2.1⟩, hcp, hcq, hcv.2.2.2.2⟩
        · rintro ⟨⟨hiL, hjR, hyij⟩ | ⟨hjL, hiR, hyji⟩, hcr, hcb, hvis⟩
          · exact ⟨i, hiL, j, hyR_perm.mem_iff.mpr hjR,
              ⟨hiL, hjR, by rw [hcr, hcb]; decide, hyij, hvis⟩, by simp [hcb]⟩
          · exact ⟨j, hjL, i, hyR_perm.mem_iff.mpr hiR,
              ⟨hjL, hiR, by rw [hcb, hcr]; decide, hyji, VisibleIn.symm hvis⟩, by simp [hcr]⟩
      have hcDn_char : ∀ i j, (i, j) ∈ cDn ↔
          ((i ∈ L ∧ j ∈ R ∧ yLtDir true σ i j) ∨ (j ∈ L ∧ i ∈ R ∧ yLtDir true σ j i)) ∧
            (σ i).color = .red ∧ (σ j).color = .blue ∧
            VisibleIn (listPts σ (L ++ R)) (σ i) (σ j) := by
        intro i j
        rw [hmemDn]
        constructor
        · rintro ⟨p, hpL, q, hqyR, hcv, heq⟩
          have hqR := hyR_perm.mem_iff.mp (List.mem_reverse.mp hqyR)
          cases hcq : (σ q).color <;>
            simp only [hcq, ↓reduceIte, reduceCtorEq, Prod.mk.injEq] at heq
          · rcases heq with ⟨rfl, rfl⟩
            have hcp : (σ j).color = .blue := by
              have hne := hcv.2.2.1
              cases h : (σ j).color <;> simp [h, hcq] at hne ⊢
            exact ⟨Or.inr ⟨hpL, hqR, hcv.2.2.2.1⟩, hcq, hcp, VisibleIn.symm hcv.2.2.2.2⟩
          · rcases heq with ⟨rfl, rfl⟩
            have hcp : (σ i).color = .red := by
              have hne := hcv.2.2.1
              cases h : (σ i).color <;> simp [h, hcq] at hne ⊢
            exact ⟨Or.inl ⟨hpL, hqR, hcv.2.2.2.1⟩, hcp, hcq, hcv.2.2.2.2⟩
        · rintro ⟨⟨hiL, hjR, hyij⟩ | ⟨hjL, hiR, hyji⟩, hcr, hcb, hvis⟩
          · exact ⟨i, hiL, j, List.mem_reverse.mpr (hyR_perm.mem_iff.mpr hjR),
              ⟨hiL, hjR, by rw [hcr, hcb]; decide, hyij, hvis⟩, by simp [hcb]⟩
          · exact ⟨j, hjL, i, List.mem_reverse.mpr (hyR_perm.mem_iff.mpr hiR),
              ⟨hjL, hiR, by rw [hcb, hcr]; decide, hyji, VisibleIn.symm hvis⟩, by simp [hcr]⟩
      have hnd_all : (pL ++ pR ++ cUp ++ cDn).Nodup := by
        rw [List.nodup_append, List.nodup_append, List.nodup_append]
        refine ⟨⟨⟨hndL, hndR, fun ⟨i, j⟩ h1 ⟨i', j'⟩ h2 heq ↦ ?_⟩,
          hndUp, fun ⟨i, j⟩ h1 ⟨i', j'⟩ h2 heq ↦ ?_⟩,
          hndDn, fun ⟨i, j⟩ h1 ⟨i', j'⟩ h2 heq ↦ ?_⟩
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hdisjLR i ((hmemL i j).mp h1).1 ((hmemR i j).mp h2).1
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rcases List.mem_append.mp h1 with hL1 | hR1
          · rcases ((hcUp_char i j).mp h2).1 with ⟨_, hjR, _⟩ | ⟨_, hiR, _⟩
            · exact hdisjLR j ((hmemL i j).mp hL1).2.1 hjR
            · exact hdisjLR i ((hmemL i j).mp hL1).1 hiR
          · rcases ((hcUp_char i j).mp h2).1 with ⟨hiL, _, _⟩ | ⟨hjL, _, _⟩
            · exact hdisjLR i hiL ((hmemR i j).mp hR1).1
            · exact hdisjLR j hjL ((hmemR i j).mp hR1).2.1
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rcases List.mem_append.mp h1 with hLR1 | hUp1
          · rcases List.mem_append.mp hLR1 with hL1 | hR1
            · rcases ((hcDn_char i j).mp h2).1 with ⟨_, hjR, _⟩ | ⟨_, hiR, _⟩
              · exact hdisjLR j ((hmemL i j).mp hL1).2.1 hjR
              · exact hdisjLR i ((hmemL i j).mp hL1).1 hiR
            · rcases ((hcDn_char i j).mp h2).1 with ⟨hiL, _, _⟩ | ⟨hjL, _, _⟩
              · exact hdisjLR i hiL ((hmemR i j).mp hR1).1
              · exact hdisjLR j hjL ((hmemR i j).mp hR1).2.1
          · rcases ((hcUp_char i j).mp hUp1).1 with ⟨hiL, hjR, hy1⟩ | ⟨hjL, hiR, hy1⟩ <;>
              rcases ((hcDn_char i j).mp h2).1 with ⟨hiL', hjR', hy2⟩ | ⟨hjL', hiR', hy2⟩
            · simp only [yLtDir_false_iff, yLtDir_true_iff]
              at hy1 hy2; linarith
            · exact hdisjLR i hiL hiR'
            · exact hdisjLR j hjL hjR'
            · simp only [yLtDir_false_iff, yLtDir_true_iff]
              at hy1 hy2; linarith
      refine ⟨hUp_perm.trans ((hyL_perm.append hyR_perm).trans (List.Perm.of_eq hLR)),
        hUp_sort, hnd_all, fun i j ↦ ?_, ?_⟩
      · simp only [List.mem_append, hmemL, hmemR, hcUp_char, hcDn_char]
        constructor
        · rintro (((⟨hiL, hjL, hcr, hcb, hvis⟩ | ⟨hiR, hjR, hcr, hcb, hvis⟩) |
            ⟨hpos, hcr, hcb, hvis⟩) | ⟨hpos, hcr, hcb, hvis⟩)
          · exact ⟨hLR ▸ List.mem_append_left R hiL, hLR ▸ List.mem_append_left R hjL, hcr, hcb,
              by rw [← hLR]; exact (visible_split_left hsep hiL hjL).mpr hvis⟩
          · exact ⟨hLR ▸ List.mem_append_right L hiR, hLR ▸ List.mem_append_right L hjR, hcr, hcb,
              by rw [← hLR]; exact (visible_split_right hsep hiR hjR).mpr hvis⟩
          · rcases hpos with ⟨hiL, hjR, _⟩ | ⟨hjL, hiR, _⟩
            · exact ⟨hLR ▸ List.mem_append_left R hiL, hLR ▸ List.mem_append_right L hjR,
                hcr, hcb, hLR ▸ hvis⟩
            · exact ⟨hLR ▸ List.mem_append_right L hiR, hLR ▸ List.mem_append_left R hjL,
                hcr, hcb, hLR ▸ hvis⟩
          · rcases hpos with ⟨hiL, hjR, _⟩ | ⟨hjL, hiR, _⟩
            · exact ⟨hLR ▸ List.mem_append_left R hiL, hLR ▸ List.mem_append_right L hjR,
                hcr, hcb, hLR ▸ hvis⟩
            · exact ⟨hLR ▸ List.mem_append_right L hiR, hLR ▸ List.mem_append_left R hjL,
                hcr, hcb, hLR ▸ hvis⟩
        · rintro ⟨hi, hj, hcr, hcb, hvis⟩
          rw [← hLR] at hi hj hvis
          rcases List.mem_append.mp hi with hiL | hiR <;>
            rcases List.mem_append.mp hj with hjL | hjR
          · left; left; left
            exact ⟨hiL, hjL, hcr, hcb, (visible_split_left hsep hiL hjL).mp hvis⟩
          · have hne : i ≠ j := fun h ↦ hdisjLR i hiL (h ▸ hjR)
            rcases yLtDir_trich (rev := false) hgp hperm hne with hlt | hgt
            · left; right; exact ⟨Or.inl ⟨hiL, hjR, hlt⟩, hcr, hcb, hvis⟩
            · right; exact ⟨Or.inl ⟨hiL, hjR, by simpa using hgt⟩, hcr, hcb, hvis⟩
          · have hne : j ≠ i := fun h ↦ hdisjLR j hjL (h ▸ hiR)
            rcases yLtDir_trich (rev := false) hgp hperm hne with hlt | hgt
            · left; right; exact ⟨Or.inr ⟨hjL, hiR, hlt⟩, hcr, hcb, hvis⟩
            · right; exact ⟨Or.inr ⟨hjL, hiR, by simpa using hgt⟩, hcr, hcb, hvis⟩
          · left; left; right
            exact ⟨hiR, hjR, hcr, hcb, (visible_split_right hsep hiR hjR).mp hvis⟩
      · have hyL_len : yL.length = L.length := hyL_perm.length_eq
        have hyR_len : yR.length = R.length := hyR_perm.length_eq
        have hclog := dc_clog_bound xs.length (by omega)
        simp only [List.length_nil, List.length_reverse] at hcostUp hcostDn
        simp only [List.length_append]
        have hsum_clog : 12 * L.length * Nat.clog 2 L.length +
            12 * R.length * Nat.clog 2 R.length + 12 * xs.length ≤
            12 * xs.length * Nat.clog 2 xs.length := by
          rw [hL_len, hR_len]
          calc 12 * mid * Nat.clog 2 mid + 12 * (xs.length - mid) * Nat.clog 2 (xs.length - mid) +
                12 * xs.length
              = 12 * (mid * Nat.clog 2 mid + (xs.length - mid) * Nat.clog 2 (xs.length - mid) +
                xs.length) := by ring
            _ ≤ 12 * (xs.length * Nat.clog 2 xs.length) := Nat.mul_le_mul_left 12 hclog
            _ = 12 * xs.length * Nat.clog 2 xs.length := by ring
        omega

/-- Correctness of `directVisiblePairsM`: returns the exact set of visible red-blue index pairs
in `listPts σ Q`. -/
theorem directVisiblePairsM_spec {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) {Q : List (Fin n)} (hnd : Q.Nodup) :
    ∀ i j : Fin n,
      (i, j) ∈ (directVisiblePairsM (fun k ↦ (σ k).color) Q).eval (compOracle σ) ↔
        i ∈ Q ∧ j ∈ Q ∧ (σ i).color = .red ∧ (σ j).color = .blue ∧
          VisibleIn (listPts σ Q) (σ i) (σ j) := by
  simp only [directVisiblePairsM, FreeM.eval_bind, FreeM.eval_pure, List.mem_toFinset]
  set xs := (sortAxisM .x Q).eval (compOracle σ)
  have hxs_perm : xs ~ Q := sortAxisM_perm .x σ Q
  have hxs_sort : xs.Pairwise (fun a b ↦ (σ a).x < (σ b).x) :=
    sortAxisM_sorted_lt .x hgp hperm hnd
  have hpts_eq : listPts σ xs = listPts σ Q := listPts_perm σ hxs_perm
  have hspec := (dcPairsM_spec hgp hperm xs.length xs rfl hxs_sort).2.2.2.1
  intro i j
  rw [hspec i j, hxs_perm.mem_iff, hxs_perm.mem_iff, hpts_eq]

/-- Query and RAM-step complexity of `directVisiblePairsM`:
at most `13 * |Q| * ⌈log₂ |Q|⌉ + |visibleRedBluePairs (listPts σ Q)|`. -/
theorem directVisiblePairsM_countQueries_le {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {Q : List (Fin n)} (hnd : Q.Nodup) :
    (directVisiblePairsM (fun k ↦ (σ k).color) Q).countQueries (compOracle σ) ≤
      13 * Q.length * Nat.clog 2 Q.length + (visibleRedBluePairs (listPts σ Q)).card := by
  classical
  simp only [directVisiblePairsM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  set xs := (sortAxisM .x Q).eval (compOracle σ)
  have hxs_len : xs.length = Q.length := sortAxisM_length .x σ Q
  have hxs_sort : xs.Pairwise (fun a b ↦ (σ a).x < (σ b).x) :=
    sortAxisM_sorted_lt .x hgp hperm hnd
  have h1 := sortAxisM_countQueries_le .x σ Q
  obtain ⟨_, _, hnd_p, hmem_p, h2⟩ := dcPairsM_spec hgp hperm xs.length xs rfl hxs_sort
  set pairs := ((dcPairsM (fun k ↦ (σ k).color) xs).eval (compOracle σ)).1
  have hpts_eq : listPts σ xs = listPts σ Q := listPts_perm σ (sortAxisM_perm .x σ Q)
  have hcard_eq : pairs.length = (visibleRedBluePairs (listPts σ Q)).card := by
    rw [← List.toFinset_card_of_nodup hnd_p]
    have himg : pairs.toFinset.image (fun p ↦ (σ p.1, σ p.2)) =
        visibleRedBluePairs (listPts σ Q) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, List.mem_toFinset, Prod.exists, Prod.mk.injEq,
        mem_visibleRedBluePairs_iff]
      constructor
      · rintro ⟨i, j, hij, rfl, rfl⟩
        obtain ⟨hi, hj, hcr, hcb, hvis⟩ := (hmem_p i j).mp hij
        rw [hpts_eq] at hvis
        exact ⟨hcr, hcb, hvis⟩
      · rintro ⟨hcr, hcb, hvis⟩
        obtain ⟨i, hi, rfl⟩ := (mem_listPts σ xs a).mp (hpts_eq.symm ▸ hvis.1)
        obtain ⟨j, hj, rfl⟩ := (mem_listPts σ xs b).mp (hpts_eq.symm ▸ hvis.2.1)
        exact ⟨i, j, (hmem_p i j).mpr ⟨hi, hj, hcr, hcb, hpts_eq.symm ▸ hvis⟩, rfl, rfl⟩
    rw [← himg, Finset.card_image_of_injective]
    intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hperm.1 h.1) (hperm.1 h.2)
  rw [hxs_len, hcard_eq] at h2
  have : 13 * Q.length * Nat.clog 2 Q.length =
      Q.length * Nat.clog 2 Q.length + 12 * Q.length * Nat.clog 2 Q.length := by ring
  omega

end Papers.arxiv_2106_05638
