module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06253.ContainerMultiRound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Multi-Round Container Stopping and Signature Determinism

This module proves that the multi-round container construction `(C1)–(C5)` of Campos, Coulson,
Serra, and Wötzel (`arXiv:2108.06253`) terminates with a non-zero profile and that the container
tuple `containerTuple` reconstructed from a signature `g(I)` matches the run starting from `I`,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».multiRoundStopStep_spec`:
  minimality, stopping condition, and non-zero profile at `multiRoundStopStep`.
* `Papers.«arxiv-2108.06253».containerTuple_apply_sig`:
  determinism formula showing `containerTuple ... (containerSig ... I)` equals the run-final
  container from `I`.

## Source correspondence

* `main.tex:1237-1269` — Subsection 5.4 (`\label{sec:constr-container}`): well-definedness of `f`
  from signatures `g(I)`.

## Formalization notes

See `ContainerCounterexample.lean` and `ContainerAlgorithm.lean` for the `#(S_r) ≤ r₀ * b`
signature bound in step `(C3)`.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset

private lemma dite_eq_then {α : Sort*} {P : Prop} [Decidable P] {t : P → α} {f : ¬ P → α}
    (h : P) : dite P t f = t h := by
  split_ifs
  rfl

private lemma dite_eq_else {α : Sort*} {P : Prop} [Decidable P] {t : P → α} {f : ¬ P → α}
    (h : ¬ P) : dite P t f = f h := by
  split_ifs
  rfl

/-- Schedule-parameterized minimality, stopping predicate, and non-zero profile specification at
`multiRoundStopStepWith`. -/
lemma multiRoundStopStepWith_spec {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (hα0 : α 0 = 1) (hα_pos : ∀ s, 0 < α s)
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (hb : 1 ≤ b) (hparts_b : ∀ j : Fin r, j.val + 1 < r → b ≤ #(parts j)) (hbm : b ≤ m)
    (hHne : H.edges.Nonempty)
    (hbddH : IsPartiteBounded H parts (topProfile r r₀))
    (hhitH : ∀ e ∈ H.edges, ∀ j : Fin r, j.val + 1 < r → 0 < topProfile r r₀ j →
      (H.inc e ∩ parts j).Nonempty)
    (hdegH : ∀ v ∈ codegreeProfiles (topProfile r r₀),
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts r₀ m b (topProfile r r₀) v)
    {I : Finset V} (hI : I ∈ indepSetsLastBounded H parts m)
    (hne_top : topProfile r r₀ ≠ 0) :
    let s := multiRoundStopStepWith α H parts r₀ m b I
    let st := multiRoundStateAtWith α H parts r₀ m b I s
    s ≤ r₀ + r - 1 ∧ shouldStopMultiRoundWith α H parts r₀ m b I st ∧
      (∀ k < s, ¬ shouldStopMultiRoundWith α H parts r₀ m b I
        (multiRoundStateAtWith α H parts r₀ m b I k)) ∧
      st.profile ≠ 0 := by
  classical
  have hhex : ∃ s ≤ r₀ + r - 1,
      shouldStopMultiRoundWith α H parts r₀ m b I
        (multiRoundStateAtWith α H parts r₀ m b I s) :=
    ⟨r₀ + r - 1, le_rfl,
      shouldStopMultiRoundWith_bound α hα0 H parts r₀ m b hbddH hhitH hdegH hI hne_top⟩
  have hs_def : multiRoundStopStepWith α H parts r₀ m b I = Nat.find hhex :=
    multiRoundStopStepWith_eq_find α H parts r₀ m b I hhex
  set s := multiRoundStopStepWith α H parts r₀ m b I
  have hfind := Nat.find_spec hhex
  have hs_le : s ≤ r₀ + r - 1 := hs_def ▸ hfind.1
  have hstop : shouldStopMultiRoundWith α H parts r₀ m b I
      (multiRoundStateAtWith α H parts r₀ m b I s) :=
    hs_def ▸ hfind.2
  have hmin : ∀ k < s,
      ¬ shouldStopMultiRoundWith α H parts r₀ m b I
        (multiRoundStateAtWith α H parts r₀ m b I k) := by
    intro k hk
    rw [hs_def] at hk
    intro hks
    exact Nat.find_min hhex hk ⟨hk.le.trans hfind.1, hks⟩
  have hne : (multiRoundStateAtWith α H parts r₀ m b I s).profile ≠ 0 := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · have hst0 : (multiRoundStateAtWith α H parts r₀ m b I s).profile = topProfile r r₀ := by
        rw [hs0, multiRoundStateAtWith_zero, initMultiRoundState_profile]
      rw [hst0]
      exact hne_top
    · have hprev_not : ¬ shouldStopMultiRoundWith α H parts r₀ m b I
          (multiRoundStateAtWith α H parts r₀ m b I (s - 1)) :=
        hmin (s - 1) (Nat.sub_lt hs_pos Nat.one_pos)
      have hst_prev : multiRoundStateAtWith α H parts r₀ m b I s =
          multiRoundStepWith α H parts r₀ m b I
            (multiRoundStateAtWith α H parts r₀ m b I (s - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hs_pos]
        exact multiRoundStateAtWith_succ_of_not_stop hprev_not
      have hinv_prev := multiRoundStateAtWith_invariants α hα0 H parts r₀ m b hbddH hhitH hdegH hI
        hne_top (s - 1)
      have hne_prev := profile_ne_zero_of_not_stopWith hprev_not
      have hinv_s := multiRoundStateAtWith_invariants α hα0 H parts r₀ m b hbddH hhitH hdegH hI
        hne_top s
      intro h0
      obtain ⟨⟨_, _⟩, _, hhyp0⟩ := hinv_s.2.2.2.2.2.1 h0
      set st_prev := multiRoundStateAtWith α H parts r₀ m b I (s - 1)
      set ip := minPosIndex st_prev.profile hne_prev
      set xp := st_prev.profile - basisVec ip
      set outp := roundOut H st_prev.hyp parts r₀ m b xp ip I
      have hnot_lt_p :
          ¬ (#outp.edges : ℝ) <
            containerBetaWith α parts r₀ m b (st_prev.step + 1) xp * (#H.edges : ℝ) :=
        fun hlt ↦ hprev_not
          ((shouldStopMultiRoundWith_iff_of_ne_zero α H parts r₀ m b I hne_prev).mpr hlt)
      have hhyp_eq : (multiRoundStateAtWith α H parts r₀ m b I s).hyp = outp := by
        rw [hst_prev, multiRoundStepWith_of_ne_zero α H parts r₀ m b I hne_prev]
        rw [ite_eq_right_iff.mpr fun hlt ↦ False.elim (hnot_lt_p hlt)]
      have hcard_ge :
          containerBetaWith α parts r₀ m b (st_prev.step + 1) xp * (#H.edges : ℝ) ≤
            (#(multiRoundStateAtWith α H parts r₀ m b I s).hyp.edges : ℝ) := by
        rw [hhyp_eq]
        exact le_of_not_gt hnot_lt_p
      have hpos_beta := containerBetaWith_pos parts r₀ m b (st_prev.step + 1)
        (hα_pos (st_prev.step + 1)) hb hparts_b hbm xp
      have hpos_H : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr hHne.card_pos
      rw [hhyp0, card_empty, Nat.cast_zero] at hcard_ge
      linarith [mul_pos hpos_beta hpos_H]
  exact ⟨hs_le, hstop, hmin, hne⟩

/-- Minimality, stopping predicate, and non-zero profile specification at `multiRoundStopStep`. -/
lemma multiRoundStopStep_spec {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (hb : 1 ≤ b) (hparts_b : ∀ j : Fin r, j.val + 1 < r → b ≤ #(parts j)) (hbm : b ≤ m)
    (hHne : H.edges.Nonempty)
    (hbddH : IsPartiteBounded H parts (topProfile r r₀))
    (hhitH : ∀ e ∈ H.edges, ∀ j : Fin r, j.val + 1 < r → 0 < topProfile r r₀ j →
      (H.inc e ∩ parts j).Nonempty)
    (hdegH : ∀ v ∈ codegreeProfiles (topProfile r r₀),
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts r₀ m b (topProfile r r₀) v)
    {I : Finset V} (hI : I ∈ indepSetsLastBounded H parts m)
    (hne_top : topProfile r r₀ ≠ 0) :
    let s := multiRoundStopStep H parts r₀ m b I
    let st := multiRoundStateAt H parts r₀ m b I s
    s ≤ r₀ + r - 1 ∧ shouldStopMultiRound H parts r₀ m b I st ∧
      (∀ k < s, ¬ shouldStopMultiRound H parts r₀ m b I (multiRoundStateAt H parts r₀ m b I k)) ∧
      st.profile ≠ 0 := by
  simpa only [multiRoundStopStep_eq_with, multiRoundStateAt_eq_with,
    shouldStopMultiRound_eq_with] using
    multiRoundStopStepWith_spec (containerAlpha r r₀) (containerAlpha_zero r r₀)
      (containerAlpha_pos r r₀) H parts r₀ m b hb hparts_b hbm hHne hbddH hhitH hdegH
      hI hne_top

private lemma containerSigWith_eq_imp_run_eq {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (hα0 : α 0 = 1) (hα_pos : ∀ s, 0 < α s)
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (hb : 1 ≤ b) (hparts_b : ∀ j : Fin r, j.val + 1 < r → b ≤ #(parts j)) (hbm : b ≤ m)
    (hHne : H.edges.Nonempty)
    (hbddH : IsPartiteBounded H parts (topProfile r r₀))
    (hhitH : ∀ e ∈ H.edges, ∀ j : Fin r, j.val + 1 < r → 0 < topProfile r r₀ j →
      (H.inc e ∩ parts j).Nonempty)
    (hdegH : ∀ v ∈ codegreeProfiles (topProfile r r₀),
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts r₀ m b (topProfile r r₀) v)
    (hne_top : topProfile r r₀ ≠ 0)
    {I I' : Finset V} (hI : I ∈ indepSetsLastBounded H parts m)
    (hI' : I' ∈ indepSetsLastBounded H parts m)
    (hS : containerSigWith α H parts r₀ m b I = containerSigWith α H parts r₀ m b I') :
    ∀ s : ℕ,
      (s ≤ multiRoundStopStepWith α H parts r₀ m b I →
        s ≤ multiRoundStopStepWith α H parts r₀ m b I' ∧
        multiRoundStateAtWith α H parts r₀ m b I s =
          multiRoundStateAtWith α H parts r₀ m b I' s) ∧
      (s = multiRoundStopStepWith α H parts r₀ m b I →
        s = multiRoundStopStepWith α H parts r₀ m b I' ∧
        multiRoundStepWith α H parts r₀ m b I (multiRoundStateAtWith α H parts r₀ m b I s) =
          multiRoundStepWith α H parts r₀ m b I' (multiRoundStateAtWith α H parts r₀ m b I' s) ∧
        let st := multiRoundStateAtWith α H parts r₀ m b I s
        ∀ hne : st.profile ≠ 0,
          roundWasteVerts H st.hyp parts r₀ m b (st.profile - basisVec (minPosIndex st.profile hne))
              (minPosIndex st.profile hne) I =
            roundWasteVerts H st.hyp parts r₀ m b
              (st.profile - basisVec (minPosIndex st.profile hne))
              (minPosIndex st.profile hne) I') := by
  have hspecI := multiRoundStopStepWith_spec α hα0 hα_pos H parts r₀ m b hb hparts_b hbm hHne hbddH
    hhitH hdegH hI hne_top
  have hspecI' := multiRoundStopStepWith_spec α hα0 hα_pos H parts r₀ m b hb hparts_b hbm hHne
    hbddH hhitH hdegH hI' hne_top
  set sI := multiRoundStopStepWith α H parts r₀ m b I
  set sI' := multiRoundStopStepWith α H parts r₀ m b I'
  have hsig_sub_run : ∀ (J : Finset V) (hJ : J ∈ indepSetsLastBounded H parts m) (s : ℕ)
      (k : Fin r),
      (multiRoundStateAtWith α H parts r₀ m b J s).sig k ⊆
        containerSigWith α H parts r₀ m b J k := by
    intro J hJ s k
    set sJ := multiRoundStopStepWith α H parts r₀ m b J
    have hspecJ := multiRoundStopStepWith_spec α hα0 hα_pos H parts r₀ m b hb hparts_b hbm hHne
      hbddH hhitH hdegH hJ hne_top
    have hstep_sub : ∀ t, (multiRoundStateAtWith α H parts r₀ m b J t).sig k ⊆
        (multiRoundStateAtWith α H parts r₀ m b J (t + 1)).sig k := by
      intro t
      by_cases hst : shouldStopMultiRoundWith α H parts r₀ m b J
          (multiRoundStateAtWith α H parts r₀ m b J t)
      · rw [multiRoundStateAtWith_succ_of_stop hst]
      · rw [multiRoundStateAtWith_succ_of_not_stop hst]
        have h0 := profile_ne_zero_of_not_stopWith hst
        rw [multiRoundStepWith_sig_eq α H parts r₀ m b J h0 k]
        split_ifs
        · exact subset_union_left
        · exact Subset.rfl
    have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → (multiRoundStateAtWith α H parts r₀ m b J t₁).sig k ⊆
        (multiRoundStateAtWith α H parts r₀ m b J t₂).sig k := by
      intro t₁ t₂ hle
      induction hle with
      | refl => exact Subset.rfl
      | @step m _ ihm => exact ihm.trans (hstep_sub m)
    have hfinal : (multiRoundStateAtWith α H parts r₀ m b J sJ).sig k ⊆
        containerSigWith α H parts r₀ m b J k := by
      rw [containerSigWith_def]
      rw [multiRoundStepWith_sig_eq α H parts r₀ m b J hspecJ.2.2.2 k]
      split_ifs
      · exact subset_union_left
      · exact Subset.rfl
    rcases le_total s sJ with hle | hge
    · exact (hmono s sJ hle).trans hfinal
    · have hfreeze : ∀ t ≥ sJ, multiRoundStateAtWith α H parts r₀ m b J t =
          multiRoundStateAtWith α H parts r₀ m b J sJ := by
        intro t ht
        induction ht with
        | refl => rfl
        | @step m _ ih =>
            rw [multiRoundStateAtWith_succ_of_stop (ih.symm ▸ hspecJ.2.1), ih]
      rw [hfreeze s hge]
      exact hfinal
  have hS_sub_run : ∀ (J : Finset V) (hJ : J ∈ indepSetsLastBounded H parts m) (k : Fin r),
      containerSigWith α H parts r₀ m b J k ⊆ J ∩ parts k := by
    intro J hJ k
    set sJ := multiRoundStopStepWith α H parts r₀ m b J
    have hspecJ := multiRoundStopStepWith_spec α hα0 hα_pos H parts r₀ m b hb hparts_b hbm hHne
      hbddH hhitH hdegH hJ hne_top
    have hinvJ := multiRoundStateAtWith_invariants α hα0 H parts r₀ m b hbddH hhitH hdegH hJ
      hne_top sJ
    rw [containerSigWith_def, multiRoundStepWith_sig_eq α H parts r₀ m b J hspecJ.2.2.2 k]
    split_ifs with hki
    · subst hki
      exact union_subset (hinvJ.2.1 _) (roundSigVerts_subset H _ parts r₀ m b _ _ J)
    · exact hinvJ.2.1 k
  have hround_agree : ∀ s, multiRoundStateAtWith α H parts r₀ m b I s =
      multiRoundStateAtWith α H parts r₀ m b I' s →
      (∀ hne : (multiRoundStateAtWith α H parts r₀ m b I s).profile ≠ 0,
        let st := multiRoundStateAtWith α H parts r₀ m b I s
        let i' := minPosIndex st.profile hne
        let x' := st.profile - basisVec i'
        roundSigVerts H st.hyp parts r₀ m b x' i' I =
          roundSigVerts H st.hyp parts r₀ m b x' i' I') := by
    intro s hst_eq hne
    dsimp only
    set st := multiRoundStateAtWith α H parts r₀ m b I s
    set i' := minPosIndex st.profile hne
    set x' := st.profile - basisVec i'
    have hround_sub_sig : ∀ (J : Finset V) (hJ : J ∈ indepSetsLastBounded H parts m)
        (hstJ : multiRoundStateAtWith α H parts r₀ m b J s = st),
        roundSigVerts H st.hyp parts r₀ m b x' i' J ⊆
          containerSigWith α H parts r₀ m b J i' := by
      intro J hJ hstJ
      set sJ := multiRoundStopStepWith α H parts r₀ m b J
      have hspecJ := multiRoundStopStepWith_spec α hα0 hα_pos H parts r₀ m b hb hparts_b hbm hHne
        hbddH hhitH hdegH hJ hne_top
      have hneJ : (multiRoundStateAtWith α H parts r₀ m b J s).profile ≠ 0 := hstJ.symm ▸ hne
      have hsig_step_at : ∀ {t}
          (ht : (multiRoundStateAtWith α H parts r₀ m b J t).profile ≠ 0)
          (ht_eq : multiRoundStateAtWith α H parts r₀ m b J t = st),
          roundSigVerts H st.hyp parts r₀ m b x' i' J ⊆
            (multiRoundStepWith α H parts r₀ m b J
              (multiRoundStateAtWith α H parts r₀ m b J t)).sig i' := by
        intro t ht ht_eq
        have hi_t :
            minPosIndex (multiRoundStateAtWith α H parts r₀ m b J t).profile ht = i' := by
          simp only [i']
          exact minPosIndex_congr (congrArg MultiRoundState.profile ht_eq) ht hne
        rw [multiRoundStepWith_sig_eq α H parts r₀ m b J ht i',
          ite_eq_left_iff.mpr fun h ↦ absurd hi_t.symm h]
        have hhyp : st.hyp = (multiRoundStateAtWith α H parts r₀ m b J t).hyp :=
          congrArg MultiRoundState.hyp ht_eq.symm
        have hprof : st.profile = (multiRoundStateAtWith α H parts r₀ m b J t).profile :=
          congrArg MultiRoundState.profile ht_eq.symm
        have hx' : x' = (multiRoundStateAtWith α H parts r₀ m b J t).profile -
            basisVec (minPosIndex (multiRoundStateAtWith α H parts r₀ m b J t).profile ht) :=
          congrArg₂ (fun p i ↦ p - basisVec i) hprof hi_t.symm
        have hrv : roundSigVerts H st.hyp parts r₀ m b x' i' J =
            roundSigVerts H (multiRoundStateAtWith α H parts r₀ m b J t).hyp parts r₀ m b
              ((multiRoundStateAtWith α H parts r₀ m b J t).profile -
                basisVec (minPosIndex
                  (multiRoundStateAtWith α H parts r₀ m b J t).profile ht))
              (minPosIndex (multiRoundStateAtWith α H parts r₀ m b J t).profile ht) J := by
          rw [hhyp, hx', ← hi_t]
        rw [hrv]
        exact subset_union_right
      rcases lt_trichotomy s sJ with hlt | h_eq | hgt
      · have hnot_stop := hspecJ.2.2.1 s hlt
        have hsub1 : roundSigVerts H st.hyp parts r₀ m b x' i' J ⊆
            (multiRoundStateAtWith α H parts r₀ m b J (s + 1)).sig i' := by
          rw [multiRoundStateAtWith_succ_of_not_stop hnot_stop]
          exact hsig_step_at hneJ hstJ
        exact hsub1.trans (hsig_sub_run J hJ (s + 1) i')
      · rw [containerSigWith_def,
          show multiRoundStopStepWith α H parts r₀ m b J = s from h_eq.symm]
        exact hsig_step_at hneJ hstJ
      · have hfreeze : multiRoundStateAtWith α H parts r₀ m b J s =
            multiRoundStateAtWith α H parts r₀ m b J sJ := by
          have hinv_seq : ∀ t ≥ sJ, multiRoundStateAtWith α H parts r₀ m b J t =
              multiRoundStateAtWith α H parts r₀ m b J sJ := by
            intro t ht
            induction ht with
            | refl => rfl
            | @step m _ ih =>
                rw [multiRoundStateAtWith_succ_of_stop (ih.symm ▸ hspecJ.2.1), ih]
          exact hinv_seq s hgt.le
        rw [containerSigWith_def]
        exact hsig_step_at hspecJ.2.2.2 (hfreeze.symm.trans hstJ)
    have hsub_I : roundSigVerts H st.hyp parts r₀ m b x' i' I ⊆
        containerSigWith α H parts r₀ m b I i' :=
      hround_sub_sig I hI rfl
    have hsub_I' : roundSigVerts H st.hyp parts r₀ m b x' i' I' ⊆
        containerSigWith α H parts r₀ m b I' i' :=
      hround_sub_sig I' hI' hst_eq.symm
    have hseq : ∀ j, roundStateAt H st.hyp parts r₀ m b x' i' I j =
        roundStateAt H st.hyp parts r₀ m b x' i' I' j := fun j ↦ by
      induction j with
      | zero => rw [roundStateAt_zero, roundStateAt_zero]
      | succ j ihj =>
        by_cases hstopj : shouldStopRound b parts i'
            (roundStateAt H st.hyp parts r₀ m b x' i' I j)
        · rw [roundStateAt_succ_of_stop hstopj, roundStateAt_succ_of_stop (ihj ▸ hstopj), ihj]
        · have hstopj' : ¬ shouldStopRound b parts i'
              (roundStateAt H st.hyp parts r₀ m b x' i' I' j) := ihj ▸ hstopj
          have hjcap : j + 1 ≤ #(parts i') := Nat.succ_le_of_lt (lt_of_not_ge fun hge ↦ hstopj
            ((roundStateAt_mono H st.hyp parts r₀ m b x' i' I hge).2.2.2
              (shouldStopRound_card_part H st.hyp parts r₀ m b x' i' I) ▸
              shouldStopRound_card_part H st.hyp parts r₀ m b x' i' I))
          rw [roundStateAt_succ_of_not_stop hstopj, roundStateAt_succ_of_not_stop hstopj']
          let stj := roundStateAt H st.hyp parts r₀ m b x' i' I j
          let u := pickMaxDegVert stj.active st.hyp.verts (parts i' \ stj.used)
            (rem_nonempty_of_not_shouldStopRound hstopj)
          have hu_used : u ∈ (roundStateAt H st.hyp parts r₀ m b x' i' I #(parts i')).used := by
            refine (roundStateAt_mono H st.hyp parts r₀ m b x' i' I hjcap).2.2.1 ?_
            rw [roundStateAt_succ_of_not_stop hstopj, roundStep_def]; exact mem_insert_self u _
          have hu_used' :
              u ∈ (roundStateAt H st.hyp parts r₀ m b x' i' I' #(parts i')).used := by
            refine (roundStateAt_mono H st.hyp parts r₀ m b x' i' I' hjcap).2.2.1 ?_
            rw [roundStateAt_succ_of_not_stop hstopj', roundStep_def]
            simp [← ihj, stj, u]
          have hu_iff : u ∈ I ↔ u ∈ I' := by
            constructor
            · intro huI
              have hu_sig : u ∈ roundSigVerts H st.hyp parts r₀ m b x' i' I := by
                rw [roundSigVerts_def, roundStateAt_roundStopStep_eq_card_part]
                exact mem_inter.mpr ⟨hu_used, huI⟩
              have hu_S' : u ∈ containerSigWith α H parts r₀ m b I' i' := hS ▸ hsub_I hu_sig
              exact (mem_inter.mp (hS_sub_run I' hI' i' hu_S')).1
            · intro huI'
              have hu_sig' : u ∈ roundSigVerts H st.hyp parts r₀ m b x' i' I' := by
                rw [roundSigVerts_def, roundStateAt_roundStopStep_eq_card_part]
                exact mem_inter.mpr ⟨hu_used', huI'⟩
              have hu_S : u ∈ containerSigWith α H parts r₀ m b I i' :=
                hS.symm ▸ hsub_I' hu_sig'
              exact (mem_inter.mp (hS_sub_run I hI i' hu_S)).1
          rw [roundStep_def, roundStep_def]
          simp only [← ihj]
          by_cases huI : u ∈ I
          · have huI' : u ∈ I' := hu_iff.mp huI
            simp only [u, stj] at huI huI'; simp [huI, huI']
          · have huI' : u ∉ I' := mt hu_iff.mpr huI
            simp only [u, stj] at huI huI'; simp [huI, huI']
    have hL : roundStopStep H st.hyp parts r₀ m b x' i' I =
        roundStopStep H st.hyp parts r₀ m b x' i' I' := by
      have hstopI' : shouldStopRound b parts i'
          (roundStateAt H st.hyp parts r₀ m b x' i' I
            (roundStopStep H st.hyp parts r₀ m b x' i' I')) := by
        rw [hseq]; exact shouldStopRound_roundStopStep H st.hyp parts r₀ m b x' i' I'
      have hstopI : shouldStopRound b parts i'
          (roundStateAt H st.hyp parts r₀ m b x' i' I'
            (roundStopStep H st.hyp parts r₀ m b x' i' I)) := by
        rw [← hseq]; exact shouldStopRound_roundStopStep H st.hyp parts r₀ m b x' i' I
      exact le_antisymm
        (Nat.le_of_not_lt fun hlt ↦ not_shouldStopRound_of_lt_roundStopStep hlt hstopI')
        (Nat.le_of_not_lt fun hlt ↦ not_shouldStopRound_of_lt_roundStopStep hlt hstopI)
    have husedL : (roundStateAt H st.hyp parts r₀ m b x' i' I
          (roundStopStep H st.hyp parts r₀ m b x' i' I)).used =
        (roundStateAt H st.hyp parts r₀ m b x' i' I'
          (roundStopStep H st.hyp parts r₀ m b x' i' I')).used := by
      rw [hL, hseq]
    rw [roundSigVerts_def, roundSigVerts_def, husedL]
    ext w
    simp only [mem_inter]
    constructor
    · rintro ⟨hw_used, hwI⟩
      have hw_sig : w ∈ roundSigVerts H st.hyp parts r₀ m b x' i' I := by
        rw [roundSigVerts_def, husedL]
        exact mem_inter.mpr ⟨hw_used, hwI⟩
      exact ⟨hw_used, (mem_inter.mp (hS_sub_run I' hI' i' (hS ▸ hsub_I hw_sig))).1⟩
    · rintro ⟨hw_used, hwI'⟩
      have hw_sig' : w ∈ roundSigVerts H st.hyp parts r₀ m b x' i' I' := by
        rw [roundSigVerts_def]
        exact mem_inter.mpr ⟨hw_used, hwI'⟩
      exact ⟨hw_used, (mem_inter.mp (hS_sub_run I hI i' (hS.symm ▸ hsub_I' hw_sig'))).1⟩
  have hprefix : ∀ s, s ≤ sI → s ≤ sI' ∧
      multiRoundStateAtWith α H parts r₀ m b I s =
        multiRoundStateAtWith α H parts r₀ m b I' s := by
    intro s hs
    induction s with
    | zero =>
      exact ⟨Nat.zero_le _, by rw [multiRoundStateAtWith_zero, multiRoundStateAtWith_zero]⟩
    | succ s ih =>
      have hs_le : s ≤ sI := Nat.le_of_succ_le hs
      have hs_lt : s < sI := hs
      obtain ⟨hs_le', hst_eq⟩ := ih hs_le
      have hnot_I :
          ¬ shouldStopMultiRoundWith α H parts r₀ m b I
            (multiRoundStateAtWith α H parts r₀ m b I s) :=
        hspecI.2.2.1 s hs_lt
      have hne_s : (multiRoundStateAtWith α H parts r₀ m b I s).profile ≠ 0 :=
        profile_ne_zero_of_not_stopWith hnot_I
      have hsig_eq := hround_agree s hst_eq hne_s
      have hdet := obs_round_determined_by_sig H
        (multiRoundStateAtWith α H parts r₀ m b I s).hyp parts r₀ m b
        ((multiRoundStateAtWith α H parts r₀ m b I s).profile -
          basisVec (minPosIndex _ hne_s)) (minPosIndex _ hne_s) hsig_eq
      have hstop_iff :
          shouldStopMultiRoundWith α H parts r₀ m b I
            (multiRoundStateAtWith α H parts r₀ m b I s) ↔
          shouldStopMultiRoundWith α H parts r₀ m b I'
            (multiRoundStateAtWith α H parts r₀ m b I' s) := by
        have hne_s' : (multiRoundStateAtWith α H parts r₀ m b I' s).profile ≠ 0 := hst_eq ▸ hne_s
        rw [shouldStopMultiRoundWith_iff_of_ne_zero α H parts r₀ m b I hne_s,
          shouldStopMultiRoundWith_iff_of_ne_zero α H parts r₀ m b I' hne_s']
        have hi_eq : minPosIndex (multiRoundStateAtWith α H parts r₀ m b I' s).profile hne_s' =
            minPosIndex (multiRoundStateAtWith α H parts r₀ m b I s).profile hne_s :=
          minPosIndex_congr (congrArg MultiRoundState.profile hst_eq.symm) _ _
        have hout_eq :
            roundOut H (multiRoundStateAtWith α H parts r₀ m b I s).hyp parts r₀ m b
              ((multiRoundStateAtWith α H parts r₀ m b I s).profile -
                basisVec (minPosIndex _ hne_s)) (minPosIndex _ hne_s) I =
            roundOut H (multiRoundStateAtWith α H parts r₀ m b I' s).hyp parts r₀ m b
              ((multiRoundStateAtWith α H parts r₀ m b I' s).profile -
                basisVec (minPosIndex _ hne_s')) (minPosIndex _ hne_s') I' := by
          have hhyp_eq : (multiRoundStateAtWith α H parts r₀ m b I' s).hyp =
              (multiRoundStateAtWith α H parts r₀ m b I s).hyp :=
            congrArg MultiRoundState.hyp hst_eq.symm
          have hprof_eq : (multiRoundStateAtWith α H parts r₀ m b I' s).profile =
              (multiRoundStateAtWith α H parts r₀ m b I s).profile :=
            congrArg MultiRoundState.profile hst_eq.symm
          rw [hdet.2.2.1, hhyp_eq, hi_eq, hprof_eq]
        have hstep_eq : (multiRoundStateAtWith α H parts r₀ m b I s).step =
            (multiRoundStateAtWith α H parts r₀ m b I' s).step :=
          congrArg MultiRoundState.step hst_eq
        have hprof_eq : (multiRoundStateAtWith α H parts r₀ m b I s).profile =
            (multiRoundStateAtWith α H parts r₀ m b I' s).profile :=
          congrArg MultiRoundState.profile hst_eq
        have hx'_eq : (multiRoundStateAtWith α H parts r₀ m b I s).profile -
              basisVec (minPosIndex _ hne_s) =
            (multiRoundStateAtWith α H parts r₀ m b I' s).profile -
              basisVec (minPosIndex _ hne_s') :=
          congrArg₂ (fun p i ↦ p - basisVec i) hprof_eq hi_eq.symm
        rw [hout_eq, hstep_eq, hx'_eq]
      have hnot_I' : ¬ shouldStopMultiRoundWith α H parts r₀ m b I'
          (multiRoundStateAtWith α H parts r₀ m b I' s) :=
        fun hs' ↦ hnot_I (hstop_iff.mpr hs')
      have hs_lt' : s < sI' := by
        rcases lt_or_eq_of_le hs_le' with hlt | rfl
        · exact hlt
        · exact False.elim (hnot_I' hspecI'.2.1)
      refine ⟨Nat.succ_le_of_lt hs_lt', ?_⟩
      rw [multiRoundStateAtWith_succ_of_not_stop hnot_I,
        multiRoundStateAtWith_succ_of_not_stop hnot_I']
      set st := multiRoundStateAtWith α H parts r₀ m b I s
      set i' := minPosIndex st.profile hne_s
      set x' := st.profile - basisVec i'
      have hne_s' : (multiRoundStateAtWith α H parts r₀ m b I' s).profile ≠ 0 := hst_eq ▸ hne_s
      have hi_eq : minPosIndex (multiRoundStateAtWith α H parts r₀ m b I' s).profile hne_s' =
          i' :=
        minPosIndex_congr (congrArg MultiRoundState.profile hst_eq.symm) _ _
      have hstep_eq : (multiRoundStateAtWith α H parts r₀ m b I' s).step = st.step :=
        congrArg MultiRoundState.step hst_eq.symm
      have hprof_eq : (multiRoundStateAtWith α H parts r₀ m b I' s).profile = st.profile :=
        congrArg MultiRoundState.profile hst_eq.symm
      have hhyp_eq : (multiRoundStateAtWith α H parts r₀ m b I' s).hyp = st.hyp :=
        congrArg MultiRoundState.hyp hst_eq.symm
      have hsig_st : (multiRoundStateAtWith α H parts r₀ m b I' s).sig = st.sig :=
        congrArg MultiRoundState.sig hst_eq.symm
      rw [multiRoundStepWith_of_ne_zero α H parts r₀ m b I hne_s,
        multiRoundStepWith_of_ne_zero α H parts r₀ m b I' hne_s']
      rw [hi_eq, hprof_eq, hhyp_eq, hstep_eq, hsig_st]
      have hout_eq : roundOut H st.hyp parts r₀ m b x' i' I =
          roundOut H st.hyp parts r₀ m b x' i' I' := hdet.2.2.1
      rw [hout_eq, hsig_eq]
  intro s
  refine ⟨hprefix s, ?_⟩
  rintro rfl
  obtain ⟨hsI_le, hst_eq⟩ := hprefix sI le_rfl
  have hs_eq : sI = sI' := by
    by_contra hne_step
    have hlt : sI < sI' := lt_of_le_of_ne hsI_le hne_step
    have hne_sI : (multiRoundStateAtWith α H parts r₀ m b I sI).profile ≠ 0 := hspecI.2.2.2
    have hsig_eq := hround_agree sI hst_eq hne_sI
    have hdet := obs_round_determined_by_sig H
      (multiRoundStateAtWith α H parts r₀ m b I sI).hyp parts r₀ m b
      ((multiRoundStateAtWith α H parts r₀ m b I sI).profile -
        basisVec (minPosIndex _ hne_sI)) (minPosIndex _ hne_sI) hsig_eq
    have hne_sI' : (multiRoundStateAtWith α H parts r₀ m b I' sI).profile ≠ 0 :=
      hst_eq ▸ hne_sI
    have hi_eq : minPosIndex (multiRoundStateAtWith α H parts r₀ m b I' sI).profile hne_sI' =
        minPosIndex (multiRoundStateAtWith α H parts r₀ m b I sI).profile hne_sI :=
      minPosIndex_congr (congrArg MultiRoundState.profile hst_eq.symm) _ _
    have hstop_sI := hspecI.2.1
    rw [shouldStopMultiRoundWith_iff_of_ne_zero α H parts r₀ m b I hne_sI] at hstop_sI
    have hnot_sI' := hspecI'.2.2.1 sI hlt
    rw [shouldStopMultiRoundWith_iff_of_ne_zero α H parts r₀ m b I' hne_sI'] at hnot_sI'
    have hout_eq :
        roundOut H (multiRoundStateAtWith α H parts r₀ m b I sI).hyp parts r₀ m b
          ((multiRoundStateAtWith α H parts r₀ m b I sI).profile -
            basisVec (minPosIndex _ hne_sI)) (minPosIndex _ hne_sI) I =
        roundOut H (multiRoundStateAtWith α H parts r₀ m b I' sI).hyp parts r₀ m b
          ((multiRoundStateAtWith α H parts r₀ m b I' sI).profile -
            basisVec (minPosIndex _ hne_sI')) (minPosIndex _ hne_sI') I' := by
      have hhyp_eq : (multiRoundStateAtWith α H parts r₀ m b I' sI).hyp =
          (multiRoundStateAtWith α H parts r₀ m b I sI).hyp :=
        congrArg MultiRoundState.hyp hst_eq.symm
      have hprof_eq : (multiRoundStateAtWith α H parts r₀ m b I' sI).profile =
          (multiRoundStateAtWith α H parts r₀ m b I sI).profile :=
        congrArg MultiRoundState.profile hst_eq.symm
      rw [hdet.2.2.1, hhyp_eq, hi_eq, hprof_eq]
    have hstep_eq := congrArg MultiRoundState.step hst_eq
    have hprof_eq := congrArg MultiRoundState.profile hst_eq
    have hx'_eq : (multiRoundStateAtWith α H parts r₀ m b I sI).profile -
          basisVec (minPosIndex _ hne_sI) =
        (multiRoundStateAtWith α H parts r₀ m b I' sI).profile -
          basisVec (minPosIndex _ hne_sI') :=
      congrArg₂ (fun p i ↦ p - basisVec i) hprof_eq hi_eq.symm
    rw [← hout_eq, ← hstep_eq, ← hx'_eq] at hnot_sI'
    exact hnot_sI' hstop_sI
  have hne_sI : (multiRoundStateAtWith α H parts r₀ m b I sI).profile ≠ 0 := hspecI.2.2.2
  have hsig_eq := hround_agree sI hst_eq hne_sI
  have hdet := obs_round_determined_by_sig H (multiRoundStateAtWith α H parts r₀ m b I sI).hyp
    parts r₀ m b ((multiRoundStateAtWith α H parts r₀ m b I sI).profile -
      basisVec (minPosIndex _ hne_sI)) (minPosIndex _ hne_sI) hsig_eq
  refine ⟨hs_eq, ?_, ?_⟩
  · set st := multiRoundStateAtWith α H parts r₀ m b I sI
    set i' := minPosIndex st.profile hne_sI
    set x' := st.profile - basisVec i'
    have hne_sI' : (multiRoundStateAtWith α H parts r₀ m b I' sI).profile ≠ 0 :=
      hst_eq ▸ hne_sI
    have hi_eq : minPosIndex (multiRoundStateAtWith α H parts r₀ m b I' sI).profile hne_sI' =
        i' :=
      minPosIndex_congr (congrArg MultiRoundState.profile hst_eq.symm) _ _
    have hstep_eq : (multiRoundStateAtWith α H parts r₀ m b I' sI).step = st.step :=
      congrArg MultiRoundState.step hst_eq.symm
    have hprof_eq : (multiRoundStateAtWith α H parts r₀ m b I' sI).profile = st.profile :=
      congrArg MultiRoundState.profile hst_eq.symm
    have hhyp_eq : (multiRoundStateAtWith α H parts r₀ m b I' sI).hyp = st.hyp :=
      congrArg MultiRoundState.hyp hst_eq.symm
    have hsig_st : (multiRoundStateAtWith α H parts r₀ m b I' sI).sig = st.sig :=
      congrArg MultiRoundState.sig hst_eq.symm
    rw [multiRoundStepWith_of_ne_zero α H parts r₀ m b I hne_sI,
      multiRoundStepWith_of_ne_zero α H parts r₀ m b I' hne_sI']
    rw [hi_eq, hprof_eq, hhyp_eq, hstep_eq, hsig_st]
    have hout_eq : roundOut H st.hyp parts r₀ m b x' i' I =
        roundOut H st.hyp parts r₀ m b x' i' I' := hdet.2.2.1
    rw [hout_eq, hsig_eq]
  · dsimp only
    intro hne
    have hsig_eq' :
        roundSigVerts H (multiRoundStateAtWith α H parts r₀ m b I sI).hyp parts r₀ m b
          ((multiRoundStateAtWith α H parts r₀ m b I sI).profile - basisVec (minPosIndex _ hne))
          (minPosIndex _ hne) I =
        roundSigVerts H (multiRoundStateAtWith α H parts r₀ m b I sI).hyp parts r₀ m b
          ((multiRoundStateAtWith α H parts r₀ m b I sI).profile - basisVec (minPosIndex _ hne))
          (minPosIndex _ hne) I' :=
      hround_agree sI hst_eq hne
    exact (obs_round_determined_by_sig _ _ _ _ _ _ _ _ hsig_eq').2.2.2

/-- Schedule-parameterized determinism of `containerTupleWith` applied to `containerSigWith`. -/
lemma containerTupleWith_apply_sig {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (hα0 : α 0 = 1) (hα_pos : ∀ s, 0 < α s)
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (hb : 1 ≤ b) (hparts_b : ∀ j : Fin r, j.val + 1 < r → b ≤ #(parts j)) (hbm : b ≤ m)
    (hHne : H.edges.Nonempty)
    (hbddH : IsPartiteBounded H parts (topProfile r r₀))
    (hhitH : ∀ e ∈ H.edges, ∀ j : Fin r, j.val + 1 < r → 0 < topProfile r r₀ j →
      (H.inc e ∩ parts j).Nonempty)
    (hdegH : ∀ v ∈ codegreeProfiles (topProfile r r₀),
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts r₀ m b (topProfile r r₀) v)
    (hne_top : topProfile r r₀ ≠ 0)
    {I : Finset V} (hI : I ∈ indepSetsLastBounded H parts m) :
    let s := multiRoundStopStepWith α H parts r₀ m b I
    let st := multiRoundStateAtWith α H parts r₀ m b I s
    ∃ hne : st.profile ≠ 0,
      let i' := minPosIndex st.profile hne
      let x' := st.profile - basisVec i'
      let W := roundWasteVerts H st.hyp parts r₀ m b x' i' I
      containerTupleWith α H parts r₀ m b (containerSigWith α H parts r₀ m b I) =
        fun k ↦ if k = i' then parts k \ W else parts k := by
  classical
  have hspec := multiRoundStopStepWith_spec α hα0 hα_pos H parts r₀ m b hb hparts_b hbm hHne hbddH
    hhitH hdegH hI hne_top
  refine ⟨hspec.2.2.2, ?_⟩
  have hex : ∃ J ∈ indepSetsLastBounded H parts m,
      containerSigWith α H parts r₀ m b J = containerSigWith α H parts r₀ m b I := ⟨I, hI, rfl⟩
  rw [containerTupleWith_def, @dite_eq_then _ _ (Classical.dec _) _ _ hex]
  set J := Classical.choose hex
  have hJ_spec := Classical.choose_spec hex
  have hrun := (containerSigWith_eq_imp_run_eq α hα0 hα_pos H parts r₀ m b hb hparts_b hbm hHne
    hbddH hhitH hdegH hne_top hJ_spec.1 hI hJ_spec.2
    (multiRoundStopStepWith α H parts r₀ m b J)).2 rfl
  obtain ⟨hs_eq, _, hW_eq⟩ := hrun
  set sJ := multiRoundStopStepWith α H parts r₀ m b J
  set stJ := multiRoundStateAtWith α H parts r₀ m b J sJ
  set sI := multiRoundStopStepWith α H parts r₀ m b I
  set stI := multiRoundStateAtWith α H parts r₀ m b I sI
  have hst_eq : stJ = stI := by
    have hp := (containerSigWith_eq_imp_run_eq α hα0 hα_pos H parts r₀ m b hb hparts_b hbm hHne
      hbddH hhitH hdegH hne_top hJ_spec.1 hI hJ_spec.2 sJ).1 le_rfl
    calc stJ = multiRoundStateAtWith α H parts r₀ m b J sJ := rfl
      _ = multiRoundStateAtWith α H parts r₀ m b I sJ := hp.2
      _ = stI := by rw [hs_eq]
  have hJ_ne : stJ.profile ≠ 0 := hst_eq ▸ hspec.2.2.2
  rw [dite_eq_else hJ_ne]
  have hi_eq : minPosIndex stJ.profile hJ_ne = minPosIndex stI.profile hspec.2.2.2 :=
    minPosIndex_congr (congrArg MultiRoundState.profile hst_eq) _ _
  have hW_eq' :
      roundWasteVerts H stJ.hyp parts r₀ m b
          (stJ.profile - basisVec (minPosIndex stJ.profile hJ_ne))
          (minPosIndex stJ.profile hJ_ne) J =
        roundWasteVerts H stI.hyp parts r₀ m b
          (stI.profile - basisVec (minPosIndex stI.profile hspec.2.2.2))
          (minPosIndex stI.profile hspec.2.2.2) I := by
    have h1 := hW_eq hJ_ne
    have hhyp : stJ.hyp = stI.hyp := congrArg MultiRoundState.hyp hst_eq
    have hprof : stJ.profile = stI.profile := congrArg MultiRoundState.profile hst_eq
    have hx' : stJ.profile - basisVec (minPosIndex stJ.profile hJ_ne) =
        stI.profile - basisVec (minPosIndex stI.profile hspec.2.2.2) :=
      congrArg₂ (fun p i ↦ p - basisVec i) hprof hi_eq
    calc roundWasteVerts H stJ.hyp parts r₀ m b
            (stJ.profile - basisVec (minPosIndex stJ.profile hJ_ne))
            (minPosIndex stJ.profile hJ_ne) J
        = roundWasteVerts H stJ.hyp parts r₀ m b
            (stJ.profile - basisVec (minPosIndex stJ.profile hJ_ne))
            (minPosIndex stJ.profile hJ_ne) I := h1
      _ = roundWasteVerts H stI.hyp parts r₀ m b
            (stI.profile - basisVec (minPosIndex stI.profile hspec.2.2.2))
            (minPosIndex stI.profile hspec.2.2.2) I := by rw [hhyp, hx', hi_eq]
  funext k
  rw [hW_eq', hi_eq]

/-- Determinism of `containerTuple` applied to `containerSig`: the reconstructed container equals
the container obtained by running `(C1)–(C5)` directly on `I`. -/
lemma containerTuple_apply_sig {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (hb : 1 ≤ b) (hparts_b : ∀ j : Fin r, j.val + 1 < r → b ≤ #(parts j)) (hbm : b ≤ m)
    (hHne : H.edges.Nonempty)
    (hbddH : IsPartiteBounded H parts (topProfile r r₀))
    (hhitH : ∀ e ∈ H.edges, ∀ j : Fin r, j.val + 1 < r → 0 < topProfile r r₀ j →
      (H.inc e ∩ parts j).Nonempty)
    (hdegH : ∀ v ∈ codegreeProfiles (topProfile r r₀),
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts r₀ m b (topProfile r r₀) v)
    (hne_top : topProfile r r₀ ≠ 0)
    {I : Finset V} (hI : I ∈ indepSetsLastBounded H parts m) :
    let s := multiRoundStopStep H parts r₀ m b I
    let st := multiRoundStateAt H parts r₀ m b I s
    ∃ hne : st.profile ≠ 0,
      let i' := minPosIndex st.profile hne
      let x' := st.profile - basisVec i'
      let W := roundWasteVerts H st.hyp parts r₀ m b x' i' I
      containerTuple H parts r₀ m b (containerSig H parts r₀ m b I) =
        fun k ↦ if k = i' then parts k \ W else parts k := by
  simpa only [multiRoundStopStep_eq_with, multiRoundStateAt_eq_with,
    containerTuple_eq_with, containerSig_eq_with] using
    containerTupleWith_apply_sig (containerAlpha r r₀) (containerAlpha_zero r r₀)
      (containerAlpha_pos r r₀) H parts r₀ m b hb hparts_b hbm hHne hbddH
      hhitH hdegH hne_top hI

end Papers.arxiv_2108_06253
