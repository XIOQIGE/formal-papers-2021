module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02555.BipartiteLattice
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Constrained Gale–Shapley for the Doubled Bipartite Lattice

Implements constrained Gale–Shapley `gsFrom J p t`, computing the proposer-optimal bipartite stable
matching of a well-formed SRI instance `J` in which proposer `p` receives a partner at 1-based rank
`≥ t + 1` (via the filtered proposer preference lists `prefFiltered J p t`), together with full
soundness (`gsFrom_sound`) and completeness/minimality (`gsFrom_complete_and_minimal`).

## Main definitions

* `prefFiltered`, `gsStep`, `gsFrom`.

## Main results

* `gsFrom_sound`, `gsFrom_complete_and_minimal`.
-/

public section

namespace Papers.arxiv_2110_02555

open SRIInstance

/-! ### Constrained Gale–Shapley `gsFrom J p t` -/

/-- Filtered proposer preference list for constrained Gale–Shapley requiring proposer `p` to
receive a partner at 0-based index `≥ t`: drops indices `< t` from `p`'s list, and drops from
every proposer `q`'s list any receiver `r` ranked `≤ t` by `p` whom `r` prefers `p` over `q`. -/
@[expose] def prefFiltered (J : SRIInstance) (p t q : ℕ) : List ℕ :=
  (J.prefList q).filter fun r =>
    if q = p then decide (t + 1 ≤ J.rank p r)
    else !(decide (0 < J.rank p r) && decide (J.rank p r ≤ t) && J.prefersBool r p q)

/-- One proposal step of constrained Gale–Shapley on `prefFiltered J p t`. State is
`((next, propMate), recMate)` with all three lists of length `J.numAgents`. -/
@[expose] def gsStep (J : SRIInstance) (p t : ℕ)
    (st : (List ℕ × List (Option ℕ)) × List (Option ℕ)) :
    (List ℕ × List (Option ℕ)) × List (Option ℕ) :=
  let next := st.1.1
  let propMate := st.1.2
  let recMate := st.2
  match (List.range J.numAgents).find? fun q =>
      (propMate.getD q none).isNone &&
        decide (next.getD q 0 < (prefFiltered J p t q).length) with
  | none => st
  | some q =>
    let idx := next.getD q 0
    let r := (prefFiltered J p t q).getD idx 0
    let next' := next.set q (idx + 1)
    match recMate.getD r none with
    | none => ((next', propMate.set q (some r)), recMate.set r (some q))
    | some q' =>
      if J.prefersBool r q q' then
        ((next', (propMate.set q' none).set q (some r)), recMate.set r (some q))
      else
        ((next', propMate), recMate)

/-- Constrained Gale–Shapley computing the proposer-optimal bipartite stable matching of `J`
assigning proposer `p` a partner of 1-based rank `≥ t + 1` (or `none` if none exists). -/
@[expose] def gsFrom (J : SRIInstance) (p t : ℕ) : Option (List (Option ℕ)) :=
  let n := J.numAgents
  let init : (List ℕ × List (Option ℕ)) × List (Option ℕ) :=
    ((List.replicate n 0, List.replicate n none), List.replicate n none)
  let fin := (gsStep J p t)^[n * n] init
  let pm := fin.1.2
  if (List.range n).all fun q => (J.prefList q).isEmpty || (pm.getD q none).isSome then
    some pm
  else none

private def GSInv (J : SRIInstance) (p t : ℕ)
    (st : (List ℕ × List (Option ℕ)) × List (Option ℕ)) : Prop :=
  st.1.1.length = J.numAgents ∧
  st.1.2.length = J.numAgents ∧
  st.2.length = J.numAgents ∧
  (∀ q < J.numAgents, st.1.1.getD q 0 ≤ (prefFiltered J p t q).length) ∧
  (∀ q r, st.1.2.getD q none = some r →
    q < J.numAgents ∧ r < J.numAgents ∧ st.2.getD r none = some q) ∧
  (∀ r q, st.2.getD r none = some q →
    q < J.numAgents ∧ r < J.numAgents ∧ st.1.2.getD q none = some r) ∧
  (∀ q < J.numAgents, ∀ r, st.1.2.getD q none = some r →
    r ∈ prefFiltered J p t q ∧ (prefFiltered J p t q).idxOf r + 1 = st.1.1.getD q 0) ∧
  (∀ q < J.numAgents, ∀ k < st.1.1.getD q 0, ∀ (hk : k < (prefFiltered J p t q).length),
    st.1.2.getD q none ≠ some ((prefFiltered J p t q)[k]) →
    ∃ q' < J.numAgents, st.2.getD ((prefFiltered J p t q)[k]) none = some q' ∧
      J.Prefers ((prefFiltered J p t q)[k]) q' q)

private theorem getD_set_eq {α : Type*} (l : List α) (d : α) {i j : ℕ} (v : α)
    (hi : i < l.length) :
    (l.set i v).getD j d = if j = i then v else l.getD j d := by
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]
  · simp only [hji, ↓reduceIte]
    by_cases hj : j < l.length
    · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
        List.getElem_set_ne (Ne.symm hji)]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem prefers_trans {J : SRIInstance} {a x y z : ℕ}
    (h1 : J.Prefers a x y) (h2 : J.Prefers a y z) : J.Prefers a x z :=
  ⟨h1.1, h2.2.1, lt_trans h1.2.2 h2.2.2⟩

private theorem gsInv_init (J : SRIInstance) (p t : ℕ) :
    GSInv J p t ((List.replicate J.numAgents 0, List.replicate J.numAgents none),
      List.replicate J.numAgents none) := by
  refine ⟨by simp, by simp, by simp, fun q _ => ?_, fun q r h => ?_, fun r q h => ?_,
    fun q _ r h => ?_, fun q _ k hk _ => ?_⟩
  · by_cases hq : q < J.numAgents
    · rw [List.getD_eq_getElem _ _ (by simp [hq])]; simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp
  · by_cases hq : q < J.numAgents
    · rw [List.getD_eq_getElem _ _ (by simp [hq])] at h; simp at h
    · rw [List.getD_eq_default _ _ (by simp; omega)] at h; simp at h
  · by_cases hr : r < J.numAgents
    · rw [List.getD_eq_getElem _ _ (by simp [hr])] at h; simp at h
    · rw [List.getD_eq_default _ _ (by simp; omega)] at h; simp at h
  · by_cases hq : q < J.numAgents
    · rw [List.getD_eq_getElem _ _ (by simp [hq])] at h; simp at h
    · rw [List.getD_eq_default _ _ (by simp; omega)] at h; simp at h
  · by_cases hq : q < J.numAgents
    · rw [List.getD_eq_getElem _ _ (by simp [hq])] at hk; simp at hk
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hk; simp at hk

private theorem gsInv_step {J : SRIInstance} (hwf : J.IsWellFormed) (p t : ℕ)
    {st : (List ℕ × List (Option ℕ)) × List (Option ℕ)} (hinv : GSInv J p t st) :
    GSInv J p t (gsStep J p t st) := by
  obtain ⟨hln, hlpm, hlrm, hle, hpr, hrp, hidx, hrej⟩ := hinv
  unfold gsStep
  dsimp only
  cases hfind : (List.range J.numAgents).find? (fun q =>
      (st.1.2.getD q none).isNone &&
        decide (st.1.1.getD q 0 < (prefFiltered J p t q).length)) with
  | none => exact ⟨hln, hlpm, hlrm, hle, hpr, hrp, hidx, hrej⟩
  | some q =>
    dsimp only
    have hq_lt : q < J.numAgents := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hq_prop := List.find?_some hfind
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hq_prop
    obtain ⟨hq_free, hidx_lt⟩ := hq_prop
    set idx := st.1.1.getD q 0
    set r := (prefFiltered J p t q).getD idx 0
    have hr_eq : r = (prefFiltered J p t q)[idx]'hidx_lt := List.getD_eq_getElem _ _ hidx_lt
    have hr_mem_f : r ∈ prefFiltered J p t q := hr_eq ▸ List.getElem_mem hidx_lt
    have hr_mem_J : r ∈ J.prefList q := (List.mem_filter.mp hr_mem_f).1
    have hr_lt : r < J.numAgents := (hwf.2.1 q hq_lt r hr_mem_J).1
    have hq_in_r : q ∈ J.prefList r := (hwf.2.2 q hq_lt r hr_lt).mp hr_mem_J
    have hnd_f : (prefFiltered J p t q).Nodup := (hwf.1 q hq_lt).filter _
    have hr_idx : (prefFiltered J p t q).idxOf r = idx := by
      rw [hr_eq]; exact List.Nodup.idxOf_getElem hnd_f idx hidx_lt
    have hnext_le : ∀ u < J.numAgents,
        (st.1.1.set q (idx + 1)).getD u 0 ≤ (prefFiltered J p t u).length := by
      intro u hu
      rw [getD_set_eq _ _ _ (by omega)]
      split_ifs with hqu
      · subst hqu; omega
      · exact hle u hu
    cases hrm : st.2.getD r none with
    | none =>
      refine ⟨by simp [hln], by simp [hlpm], by simp [hlrm], hnext_le, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        rw [getD_set_eq _ _ _ (by omega)] at hab
        rw [getD_set_eq _ _ _ (by omega)]
        by_cases ha : a = q
        · subst ha; simp only [↓reduceIte, Option.some.injEq] at hab
          subst hab; simp [hq_lt, hr_lt]
        · simp only [ha, ↓reduceIte] at hab
          obtain ⟨ha_lt, hb_lt, hbr⟩ := hpr a b hab
          have hbr_ne : b ≠ r := fun h => by rw [h, hrm] at hbr; cases hbr
          exact ⟨ha_lt, hb_lt, by simp only [hbr_ne, ↓reduceIte]; exact hbr⟩
      · intro b a hba
        rw [getD_set_eq _ _ _ (by omega)] at hba
        rw [getD_set_eq _ _ _ (by omega)]
        by_cases hb : b = r
        · subst hb; simp only [↓reduceIte, Option.some.injEq] at hba
          subst hba; simp [hq_lt, hr_lt]
        · simp only [hb, ↓reduceIte] at hba
          obtain ⟨ha_lt, hb_lt, hab⟩ := hrp b a hba
          have ha_ne : a ≠ q := fun h => by rw [h, hq_free] at hab; cases hab
          exact ⟨ha_lt, hb_lt, by simp only [ha_ne, ↓reduceIte]; exact hab⟩
      · intro a ha b hab
        rw [getD_set_eq _ _ _ (by omega)] at hab
        rw [getD_set_eq _ _ _ (by omega)]
        by_cases haq : a = q
        · subst haq; simp only [↓reduceIte, Option.some.injEq] at hab ⊢
          subst hab; exact ⟨hr_mem_f, by omega⟩
        · simp only [haq, ↓reduceIte] at hab ⊢
          exact hidx a ha b hab
      · intro a ha k hk hk_len hne
        rw [getD_set_eq _ _ _ (by omega)] at hk hne
        by_cases haq : a = q
        · subst a; simp only [↓reduceIte] at hk hne
          by_cases hki : k = idx
          · subst k; exact absurd (by simp [hr_eq]) hne
          · obtain ⟨q', hq'lt, hq'rm, hpref⟩ :=
              hrej q hq_lt k (by omega) hk_len (by rw [hq_free]; simp)
            refine ⟨q', hq'lt, ?_, hpref⟩
            rw [getD_set_eq _ _ _ (by omega)]
            have hne_r : (prefFiltered J p t q)[k]'hk_len ≠ r := fun h => by
              rw [h, hrm] at hq'rm; cases hq'rm
            simp only [hne_r, ↓reduceIte]; exact hq'rm
        · simp only [haq, ↓reduceIte] at hk hne
          obtain ⟨q', hq'lt, hq'rm, hpref⟩ := hrej a ha k hk hk_len hne
          refine ⟨q', hq'lt, ?_, hpref⟩
          rw [getD_set_eq _ _ _ (by omega)]
          have hne_r : (prefFiltered J p t a)[k]'hk_len ≠ r := fun h => by
            rw [h, hrm] at hq'rm; cases hq'rm
          simp only [hne_r, ↓reduceIte]; exact hq'rm
    | some q' =>
      obtain ⟨hq'_lt, _, hq'_pm⟩ := hrp r q' hrm
      have hq_ne_q' : q ≠ q' := fun h => by rw [h, hq'_pm] at hq_free; cases hq_free
      have hq'_in_r : q' ∈ J.prefList r :=
        (hwf.2.2 q' hq'_lt r hr_lt).mp (List.mem_filter.mp (hidx q' hq'_lt r hq'_pm).1).1
      by_cases hpref_b : J.prefersBool r q q' = true
      · have hpref_qq' : J.Prefers r q q' := prefersBool_eq_true_iff.mp hpref_b
        simp only [hpref_b, ↓reduceIte]
        refine ⟨by simp [hln], by simp [hlpm], by simp [hlrm], hnext_le, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          rw [getD_set_eq _ _ _ (by simp [hlpm]; omega),
            getD_set_eq _ _ _ (by omega)] at hab
          rw [getD_set_eq _ _ _ (by omega)]
          by_cases ha : a = q
          · subst ha; simp only [↓reduceIte, Option.some.injEq] at hab
            subst hab; simp [hq_lt, hr_lt]
          · simp only [ha, ↓reduceIte] at hab
            by_cases ha' : a = q'
            · simp [ha'] at hab
            · simp only [ha', ↓reduceIte] at hab
              obtain ⟨ha_lt, hb_lt, hbr⟩ := hpr a b hab
              have hbr_ne : b ≠ r := fun h => by
                rw [h, hrm] at hbr; exact ha' (Option.some.inj hbr.symm)
              exact ⟨ha_lt, hb_lt, by simp only [hbr_ne, ↓reduceIte]; exact hbr⟩
        · intro b a hba
          rw [getD_set_eq _ _ _ (by omega)] at hba
          rw [getD_set_eq _ _ _ (by simp [hlpm]; omega), getD_set_eq _ _ _ (by omega)]
          by_cases hb : b = r
          · subst hb; simp only [↓reduceIte, Option.some.injEq] at hba
            subst hba; simp [hq_lt, hr_lt]
          · simp only [hb, ↓reduceIte] at hba
            obtain ⟨ha_lt, hb_lt, hab⟩ := hrp b a hba
            have ha_ne : a ≠ q := fun h => by rw [h, hq_free] at hab; cases hab
            have ha_ne' : a ≠ q' := fun h => by
              rw [h, hq'_pm] at hab; exact hb (Option.some.inj hab).symm
            exact ⟨ha_lt, hb_lt, by simp only [ha_ne, ha_ne', ↓reduceIte]; exact hab⟩
        · intro a ha b hab
          rw [getD_set_eq _ _ _ (by simp [hlpm]; omega),
            getD_set_eq _ _ _ (by omega)] at hab
          rw [getD_set_eq _ _ _ (by omega)]
          by_cases haq : a = q
          · subst haq; simp only [↓reduceIte, Option.some.injEq] at hab ⊢
            subst hab; exact ⟨hr_mem_f, by omega⟩
          · simp only [haq, ↓reduceIte] at hab ⊢
            by_cases ha' : a = q'
            · simp [ha'] at hab
            · simp only [ha', ↓reduceIte] at hab
              exact hidx a ha b hab
        · intro a ha k hk hk_len hne
          rw [getD_set_eq _ _ _ (by omega)] at hk
          rw [getD_set_eq _ _ _ (by simp [hlpm]; omega), getD_set_eq _ _ _ (by omega)] at hne
          by_cases haq : a = q
          · subst a; simp only [↓reduceIte] at hk hne
            by_cases hki : k = idx
            · subst k; exact absurd (by simp [hr_eq]) hne
            · obtain ⟨u, hult, hurm, hup⟩ :=
                hrej q hq_lt k (by omega) hk_len (by rw [hq_free]; simp)
              rw [getD_set_eq _ _ _ (by omega)]
              by_cases hkr : (prefFiltered J p t q)[k]'hk_len = r
              · rw [hkr, hrm] at hurm; cases Option.some.inj hurm
                exact ⟨q, hq_lt, by simp only [hkr, ↓reduceIte],
                  hkr ▸ prefers_trans hpref_qq' (hkr ▸ hup)⟩
              · exact ⟨u, hult, by simp only [hkr, ↓reduceIte]; exact hurm, hup⟩
          · simp only [haq, ↓reduceIte] at hk hne
            by_cases ha' : a = q'
            · subst a
              by_cases hkr : (prefFiltered J p t q')[k]'hk_len = r
              · refine ⟨q, hq_lt, ?_, hkr ▸ hpref_qq'⟩
                rw [getD_set_eq _ _ _ (by omega)]; simp [hkr]
              · have hne_old : st.1.2.getD q' none ≠ some ((prefFiltered J p t q')[k]'hk_len) := by
                  rw [hq'_pm]; exact fun h => hkr (Option.some.inj h).symm
                obtain ⟨u, hult, hurm, hup⟩ := hrej q' hq'_lt k hk hk_len hne_old
                refine ⟨u, hult, ?_, hup⟩
                rw [getD_set_eq _ _ _ (by omega)]; simp only [hkr, ↓reduceIte]; exact hurm
            · simp only [ha', ↓reduceIte] at hne
              obtain ⟨u, hult, hurm, hup⟩ := hrej a ha k hk hk_len hne
              rw [getD_set_eq _ _ _ (by omega)]
              by_cases hkr : (prefFiltered J p t a)[k]'hk_len = r
              · rw [hkr, hrm] at hurm; cases Option.some.inj hurm
                exact ⟨q, hq_lt, by simp only [hkr, ↓reduceIte],
                  hkr ▸ prefers_trans hpref_qq' (hkr ▸ hup)⟩
              · exact ⟨u, hult, by simp only [hkr, ↓reduceIte]; exact hurm, hup⟩
      · have hnot_pref : ¬ J.Prefers r q q' := fun hp =>
          hpref_b (prefersBool_eq_true_iff.mpr hp)
        have hpref_q'q : J.Prefers r q' q := by
          have hne_rk : J.rank r q' ≠ J.rank r q := fun h =>
            hq_ne_q' ((rank_eq_rank_iff hq'_in_r hq_in_r).mp h).symm
          have hnot_lt : ¬ J.rank r q < J.rank r q' := fun h =>
            hnot_pref ((rank_lt_rank_iff_prefers hq_in_r hq'_in_r).mp h)
          exact (rank_lt_rank_iff_prefers hq'_in_r hq_in_r).mp (by omega)
        simp only [hpref_b, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp [hln], hlpm, hlrm, hnext_le, hpr, hrp, ?_, ?_⟩
        · intro a ha b hab
          rw [getD_set_eq _ _ _ (by omega)]
          have haq : a ≠ q := fun h => by rw [h, hq_free] at hab; cases hab
          simp only [haq, ↓reduceIte]
          exact hidx a ha b hab
        · intro a ha k hk hk_len hne
          rw [getD_set_eq _ _ _ (by omega)] at hk
          by_cases haq : a = q
          · subst a; simp only [↓reduceIte] at hk
            by_cases hki : k = idx
            · subst k
              exact ⟨q', hq'_lt, by rw [← hr_eq]; exact hrm, by rw [← hr_eq]; exact hpref_q'q⟩
            · exact hrej q hq_lt k (by omega) hk_len hne
          · simp only [haq, ↓reduceIte] at hk
            exact hrej a ha k hk hk_len hne

private theorem gsStep_iter_inv {J : SRIInstance} (hwf : J.IsWellFormed) (p t m : ℕ) :
    GSInv J p t ((gsStep J p t)^[m]
      ((List.replicate J.numAgents 0, List.replicate J.numAgents none),
        List.replicate J.numAgents none)) := by
  induction m with
  | zero => exact gsInv_init J p t
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact gsInv_step hwf p t ih

private theorem sum_set_succ (l : List ℕ) {q : ℕ} (hq : q < l.length) :
    (l.set q (l.getD q 0 + 1)).sum = l.sum + 1 := by
  induction l generalizing q with
  | nil => cases hq
  | cons x xs ih =>
    cases q with
    | zero => simp only [List.set_cons_zero, List.getD_cons_zero, List.sum_cons]; omega
    | succ q' =>
      simp only [List.set_cons_succ, List.sum_cons, List.getD_cons_succ]
      rw [ih (by simpa using hq)]; omega

private theorem length_le_numAgents_of_wf {J : SRIInstance} (hwf : J.IsWellFormed) {q : ℕ}
    (hq : q < J.numAgents) : (J.prefList q).length ≤ J.numAgents := by
  rw [← List.toFinset_card_of_nodup (hwf.1 q hq), ← Finset.card_range J.numAgents]
  exact Finset.card_le_card fun x hx =>
    Finset.mem_range.mpr (hwf.2.1 q hq x (List.mem_toFinset.mp hx)).1

private theorem gsStep_eq_self_of_none {J : SRIInstance} {p t : ℕ}
    {st : (List ℕ × List (Option ℕ)) × List (Option ℕ)}
    (h : (List.range J.numAgents).find? (fun q =>
      (st.1.2.getD q none).isNone &&
        decide (st.1.1.getD q 0 < (prefFiltered J p t q).length)) = none) :
    gsStep J p t st = st := by
  unfold gsStep; dsimp only; rw [h]

private theorem gsStep_sum_of_some {J : SRIInstance} {p t q : ℕ}
    {st : (List ℕ × List (Option ℕ)) × List (Option ℕ)}
    (hlen : st.1.1.length = J.numAgents) (hq_lt : q < J.numAgents)
    (h : (List.range J.numAgents).find? (fun u =>
      (st.1.2.getD u none).isNone &&
        decide (st.1.1.getD u 0 < (prefFiltered J p t u).length)) = some q) :
    (gsStep J p t st).1.1.sum = st.1.1.sum + 1 := by
  unfold gsStep; dsimp only; rw [h]; dsimp only
  cases st.2.getD ((prefFiltered J p t q).getD (st.1.1.getD q 0) 0) none with
  | none => exact sum_set_succ _ (by rw [hlen]; exact hq_lt)
  | some q' => dsimp only; split_ifs <;> exact sum_set_succ _ (by rw [hlen]; exact hq_lt)

private theorem gsFrom_terminates {J : SRIInstance} (hwf : J.IsWellFormed) (p t : ℕ) :
    let init : (List ℕ × List (Option ℕ)) × List (Option ℕ) :=
      ((List.replicate J.numAgents 0, List.replicate J.numAgents none),
        List.replicate J.numAgents none)
    let fin := (gsStep J p t)^[J.numAgents * J.numAgents] init
    (List.range J.numAgents).find? (fun q =>
      (fin.1.2.getD q none).isNone &&
        decide (fin.1.1.getD q 0 < (prefFiltered J p t q).length)) = none := by
  intro init fin
  by_contra hne
  have hno_idle : ∀ k ≤ J.numAgents * J.numAgents,
      (List.range J.numAgents).find? (fun q =>
        (((gsStep J p t)^[k] init).1.2.getD q none).isNone &&
          decide (((gsStep J p t)^[k] init).1.1.getD q 0 < (prefFiltered J p t q).length)) ≠
        none := by
    intro k hk hnone
    have hfix : ∀ d, (gsStep J p t)^[k + d] init = (gsStep J p t)^[k] init := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply', ih]
        exact gsStep_eq_self_of_none hnone
    have hfin := hfix (J.numAgents * J.numAgents - k)
    rw [show k + (J.numAgents * J.numAgents - k) = J.numAgents * J.numAgents by omega] at hfin
    exact hne (by simpa only [fin, hfin] using hnone)
  have hsum_k : ∀ k ≤ J.numAgents * J.numAgents, ((gsStep J p t)^[k] init).1.1.sum = k := by
    intro k hk; induction k with
    | zero => simp [init]
    | succ m ih =>
      have hm_lt : m ≤ J.numAgents * J.numAgents := by omega
      have hne_m := hno_idle m hm_lt
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne_m
      have hinv_m := gsStep_iter_inv hwf p t m
      have hq_lt : q < J.numAgents := List.mem_range.mp (List.mem_of_find?_eq_some hq)
      rw [Function.iterate_succ_apply', gsStep_sum_of_some hinv_m.1 hq_lt hq, ih hm_lt]
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
  have hinv_f := gsStep_iter_inv hwf p t (J.numAgents * J.numAgents)
  have hq_lt : q < J.numAgents := List.mem_range.mp (List.mem_of_find?_eq_some hq)
  have hq_lt_len : fin.1.1.getD q 0 < (prefFiltered J p t q).length := by
    have hp := List.find?_some hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2
  have hsum_strict : fin.1.1.sum < J.numAgents * J.numAgents := by
    have hsum_lt : ∀ (l : List ℕ) (B : ℕ) (idx : ℕ), idx < l.length →
        (∀ i < l.length, l.getD i 0 ≤ B) → l.getD idx 0 < B → l.sum < l.length * B := by
      intro l B; induction l with
      | nil => intro _ hi; cases hi
      | cons x xs ih =>
        intro idx hidx hall hlt
        cases idx with
        | zero =>
          have hxs : xs.sum ≤ xs.length * B := by
            have h1 : ∀ (ys : List ℕ), (∀ i < ys.length, ys.getD i 0 ≤ B) →
                ys.sum ≤ ys.length * B := by
              intro ys; induction ys with
              | nil => intro _; simp
              | cons a as iha =>
                intro h
                have ha : a ≤ B := h 0 (Nat.zero_lt_succ _)
                have has := iha fun i hi => by simpa using h (i + 1) (Nat.succ_lt_succ hi)
                simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
            exact h1 xs fun i hi => by simpa using hall (i + 1) (Nat.succ_lt_succ hi)
          simp only [List.getD_cons_zero] at hlt
          simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        | succ idx' =>
          have hx : x ≤ B := hall 0 (Nat.zero_lt_succ _)
          have hxs := ih idx' (by simpa using hidx)
            (fun i hi => by simpa using hall (i + 1) (Nat.succ_lt_succ hi))
            (by simpa using hlt)
          simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    have h1 := hsum_lt fin.1.1 J.numAgents q (by rw [hinv_f.1]; exact hq_lt)
      (fun i hi => by
        rw [hinv_f.1] at hi
        exact (hinv_f.2.2.2.1 i hi).trans
          ((List.length_filter_le _ _).trans (length_le_numAgents_of_wf hwf hi)))
      (lt_of_lt_of_le hq_lt_len
        ((List.length_filter_le _ _).trans (length_le_numAgents_of_wf hwf hq_lt)))
    rwa [hinv_f.1] at h1
  have hsum_eq : fin.1.1.sum = J.numAgents * J.numAgents :=
    hsum_k (J.numAgents * J.numAgents) le_rfl
  omega

/-- **Soundness of constrained Gale–Shapley**: whenever `gsFrom J p t = some μ` on a well-formed
instance `J`, `μ` is bipartite stable in `J`, and if `p < J.numAgents` has a non-empty preference
list, `p` receives a partner of 1-based rank `≥ t + 1`. -/
theorem gsFrom_sound {J : SRIInstance} (hwf : J.IsWellFormed) {p t : ℕ} {μ : List (Option ℕ)}
    (hgs : gsFrom J p t = some μ) :
    IsBipStable J μ ∧
    (p < J.numAgents → J.prefList p ≠ [] →
      ∃ r, μ.getD p none = some r ∧ t + 1 ≤ J.rank p r) := by
  unfold gsFrom at hgs
  dsimp only at hgs
  set init : (List ℕ × List (Option ℕ)) × List (Option ℕ) :=
    ((List.replicate J.numAgents 0, List.replicate J.numAgents none),
      List.replicate J.numAgents none)
  set fin := (gsStep J p t)^[J.numAgents * J.numAgents] init
  split_ifs at hgs with hall
  have hμ_eq : fin.1.2 = μ := Option.some.inj hgs
  subst hμ_eq
  have hinv_fin : GSInv J p t fin := gsStep_iter_inv hwf p t (J.numAgents * J.numAgents)
  obtain ⟨hln, hlpm, hlrm, hle, hpr, hrp, hidx, hrej⟩ := hinv_fin
  have hmatch : IsBipMatching J fin.1.2 := by
    refine ⟨hlpm, fun i hi => ⟨fun hemp => ?_, fun hne => ?_⟩, fun i₁ _ i₂ _ j h1 h2 => ?_⟩
    · cases h : fin.1.2.getD i none with
      | none => rfl
      | some r =>
        have hmem := (List.mem_filter.mp (hidx i hi r h).1).1
        rw [hemp] at hmem; simp at hmem
    · have ha := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
      simp only [Bool.or_eq_true, List.isEmpty_iff] at ha
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (ha.resolve_left hne)
      exact ⟨r, (List.mem_filter.mp (hidx i hi r hr).1).1, hr⟩
    · have s1 := (hpr i₁ j h1).2.2; have s2 := (hpr i₂ j h2).2.2
      rw [s1] at s2; exact Option.some.inj s2
  have hstab : IsBipStable J fin.1.2 := by
    refine ⟨hmatch, fun q hq r hr_in r' q' hpm hinv ⟨hpq, hpr_pref⟩ => ?_⟩
    obtain ⟨hq'_lt, hq'_pm⟩ := (bipInv_eq_some_iff hmatch).mp hinv
    have hr_lt : r < J.numAgents := (hwf.2.1 q hq r hr_in).1
    have hrm_r : fin.2.getD r none = some q' := (hpr q' r hq'_pm).2.2
    have hq'_f : r ∈ prefFiltered J p t q' := (hidx q' hq'_lt r hq'_pm).1
    by_cases hrf : r ∈ prefFiltered J p t q
    · have hsub : (prefFiltered J p t q).Sublist (J.prefList q) := List.filter_sublist
      have hr'_f : r' ∈ prefFiltered J p t q := (hidx q hq r' hpm).1
      have hlt_idx : (prefFiltered J p t q).idxOf r < (prefFiltered J p t q).idxOf r' :=
        (prefers_of_sublist (hwf.1 q hq) hsub hrf hr'_f).mpr hpq
      have hlt_next : (prefFiltered J p t q).idxOf r < fin.1.1.getD q 0 := by
        have := (hidx q hq r' hpm).2; omega
      have hlen_f : (prefFiltered J p t q).idxOf r < (prefFiltered J p t q).length :=
        List.idxOf_lt_length_of_mem hrf
      have hget_r : (prefFiltered J p t q)[(prefFiltered J p t q).idxOf r]'hlen_f = r :=
        List.getElem_idxOf hlen_f
      have hne_rr' : r ≠ r' := fun h => by subst h; exact Nat.lt_irrefl _ hpq.2.2
      obtain ⟨u, _, hurm, hup⟩ :=
        hrej q hq ((prefFiltered J p t q).idxOf r) hlt_next hlen_f
          (by rw [hget_r, hpm]; simp [hne_rr'.symm])
      rw [hget_r] at hurm hup
      rw [hrm_r] at hurm
      cases Option.some.inj hurm
      exact Nat.lt_asymm hpr_pref.2.2 hup.2.2
    · rw [prefFiltered, List.mem_filter] at hrf hq'_f
      have hfilt_false : (if q = p then decide (t + 1 ≤ J.rank p r)
          else !(decide (0 < J.rank p r) && decide (J.rank p r ≤ t) && J.prefersBool r p q)) =
          false := Bool.eq_false_iff.mpr fun ht => hrf ⟨hr_in, ht⟩
      have hr_rk_bounds : 0 < J.rank p r ∧ J.rank p r ≤ t ∧ (q = p ∨ J.Prefers r p q) := by
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte, decide_eq_false_iff_not] at hfilt_false
          have hpos : 0 < J.rank q r := by unfold rank; simp only [hr_in, ↓reduceIte]; omega
          exact ⟨hpos, by omega, Or.inl rfl⟩
        · simp only [hqp, ↓reduceIte, Bool.not_eq_false', Bool.and_eq_true,
            decide_eq_true_eq, prefersBool_eq_true_iff] at hfilt_false
          exact ⟨hfilt_false.1.1, hfilt_false.1.2, Or.inr hfilt_false.2⟩
      have hp_in_r : p ∈ J.prefList r := by
        have hr_in_p : r ∈ J.prefList p := by
          unfold rank at hr_rk_bounds
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hr_rk_bounds; omega
        have hp_lt : p < J.numAgents := by
          by_contra hge
          have hemp : J.prefList p = [] := by
            unfold prefList; exact List.getD_eq_default _ _ (by unfold numAgents at hge; omega)
          rw [hemp] at hr_in_p; simp at hr_in_p
        exact (hwf.2.2 p hp_lt r hr_lt).mp hr_in_p
      have hq'_in_r : q' ∈ J.prefList r := (hwf.2.2 q' hq'_lt r hr_lt).mp hq'_f.1
      have hq'_ne_p : q' ≠ p := by
        intro hEq; subst hEq
        have hf := hq'_f.2
        simp only [↓reduceIte, decide_eq_true_eq] at hf; omega
      have hnot_pq' : ¬ J.Prefers r p q' := by
        have hf := hq'_f.2
        simp only [hq'_ne_p, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, hr_rk_bounds.1, hr_rk_bounds.2.1, not_true_eq_false,
          false_or] at hf
        intro hp; rw [prefersBool_eq_true_iff.mpr hp] at hf; cases hf
      have hq'_beats_p : J.Prefers r q' p := by
        have hne_rk : J.rank r q' ≠ J.rank r p := fun h =>
          hq'_ne_p ((rank_eq_rank_iff hq'_in_r hp_in_r).mp h)
        have hnot_lt : ¬ J.rank r p < J.rank r q' := fun h =>
          hnot_pq' ((rank_lt_rank_iff_prefers hp_in_r hq'_in_r).mp h)
        exact (rank_lt_rank_iff_prefers hq'_in_r hp_in_r).mp (by omega)
      rcases hr_rk_bounds.2.2 with rfl | h_pq
      · exact Nat.lt_asymm hpr_pref.2.2 hq'_beats_p.2.2
      · exact Nat.lt_asymm hpr_pref.2.2 (prefers_trans hq'_beats_p h_pq).2.2
  refine ⟨hstab, fun hp hne => ?_⟩
  obtain ⟨r, hr_in, hpm⟩ := (hmatch.2.1 p hp).2 hne
  have hrf := (hidx p hp r hpm).1
  rw [prefFiltered, List.mem_filter] at hrf
  have hf := hrf.2
  simp only [↓reduceIte, decide_eq_true_eq] at hf
  exact ⟨r, hpm, hf⟩

private def GSBelow (J : SRIInstance) (p t : ℕ) (ν : List (Option ℕ))
    (st : (List ℕ × List (Option ℕ)) × List (Option ℕ)) : Prop :=
  ∀ q < J.numAgents, ∀ r_star, ν.getD q none = some r_star →
    st.1.1.getD q 0 ≤ (prefFiltered J p t q).idxOf r_star + 1 ∧
    (st.1.1.getD q 0 = (prefFiltered J p t q).idxOf r_star + 1 →
      st.1.2.getD q none = some r_star)

/-- **Completeness and proposer-optimality of constrained Gale–Shapley**: if `ν` is any bipartite
stable matching of `J` with `p`'s partner at 1-based rank `≥ t + 1` (or `J.prefList p = []`), then
`gsFrom J p t = some μ` succeeds and satisfies `J.rank q (μ q) ≤ J.rank q (ν q)` for every matched
proposer `q`. -/
theorem gsFrom_complete_and_minimal {J : SRIInstance} (hwf : J.IsWellFormed) {p t : ℕ}
    {ν : List (Option ℕ)} (hν : IsBipStable J ν)
    (hp_cond : p < J.numAgents → J.prefList p ≠ [] →
      ∃ r, ν.getD p none = some r ∧ t + 1 ≤ J.rank p r) :
    ∃ μ, gsFrom J p t = some μ ∧
      ∀ q < J.numAgents, ∀ a b, μ.getD q none = some a → ν.getD q none = some b →
        J.rank q a ≤ J.rank q b := by
  have hν_in_f : ∀ q < J.numAgents, ∀ r_star, ν.getD q none = some r_star →
      r_star ∈ prefFiltered J p t q := by
    intro q hq r_star hνq
    have hr_in : r_star ∈ J.prefList q := hν.1.mem_pref_of_eq_some hq hνq
    rw [prefFiltered, List.mem_filter]
    refine ⟨hr_in, ?_⟩
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte, decide_eq_true_eq]
      obtain ⟨r, hr, hrk⟩ := hp_cond hq (List.ne_nil_of_mem hr_in)
      rw [hνq] at hr; cases Option.some.inj hr; exact hrk
    · simp only [hqp, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      by_cases hrk : 0 < J.rank p r_star ∧ J.rank p r_star ≤ t
      · right
        apply Bool.eq_false_iff.mpr
        intro hpb
        have hpref_r : J.Prefers r_star p q := prefersBool_eq_true_iff.mp hpb
        have hr_in_p : r_star ∈ J.prefList p := by
          unfold rank at hrk; by_contra hnot; simp [hnot] at hrk
        have hp_lt : p < J.numAgents := by
          by_contra hge
          have hemp : J.prefList p = [] := by
            unfold prefList; exact List.getD_eq_default _ _ (by unfold numAgents at hge; omega)
          rw [hemp] at hr_in_p; simp at hr_in_p
        obtain ⟨rp, hrp, hrp_rk⟩ := hp_cond hp_lt (List.ne_nil_of_mem hr_in_p)
        have hrp_in : rp ∈ J.prefList p := hν.1.mem_pref_of_eq_some hp_lt hrp
        have hpref_p : J.Prefers p r_star rp :=
          (rank_lt_rank_iff_prefers hr_in_p hrp_in).mp (by omega)
        exact hν.2 p hp_lt r_star hr_in_p rp q hrp ((bipInv_eq_some_iff hν.1).mpr ⟨hq, hνq⟩)
          ⟨hpref_p, hpref_r⟩
      · left
        by_cases h1 : 0 < J.rank p r_star
        · right; intro h2; exact hrk ⟨h1, h2⟩
        · left; exact h1
  have hbelow_step : ∀ {st}, GSInv J p t st → GSBelow J p t ν st →
      GSBelow J p t ν (gsStep J p t st) := by
    intro st hinv hbel
    obtain ⟨hln, hlpm, hlrm, hle, hpr, hrp, hidx, _⟩ := hinv
    unfold gsStep
    dsimp only
    cases hfind : (List.range J.numAgents).find? (fun q =>
        (st.1.2.getD q none).isNone &&
          decide (st.1.1.getD q 0 < (prefFiltered J p t q).length)) with
    | none => exact hbel
    | some q =>
      dsimp only
      have hq_lt : q < J.numAgents := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hq_prop := List.find?_some hfind
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hq_prop
      obtain ⟨hq_free, hidx_lt⟩ := hq_prop
      set idx := st.1.1.getD q 0
      set r := (prefFiltered J p t q).getD idx 0
      have hr_eq : r = (prefFiltered J p t q)[idx]'hidx_lt := List.getD_eq_getElem _ _ hidx_lt
      have hr_mem_f : r ∈ prefFiltered J p t q := hr_eq ▸ List.getElem_mem hidx_lt
      have hr_mem_J : r ∈ J.prefList q := (List.mem_filter.mp hr_mem_f).1
      have hr_lt : r < J.numAgents := (hwf.2.1 q hq_lt r hr_mem_J).1
      have hnd_f : (prefFiltered J p t q).Nodup := (hwf.1 q hq_lt).filter _
      have hr_idx : (prefFiltered J p t q).idxOf r = idx := by
        rw [hr_eq]; exact List.Nodup.idxOf_getElem hnd_f idx hidx_lt
      obtain ⟨rq, hrq_in, hνq⟩ := (hν.1.2.1 q hq_lt).2 (List.ne_nil_of_mem hr_mem_J)
      have hq_bel := hbel q hq_lt rq hνq
      have hidx_le_rq : idx ≤ (prefFiltered J p t q).idxOf rq := by
        have hne_eq : idx ≠ (prefFiltered J p t q).idxOf rq + 1 := fun h => by
          have := hq_bel.2 h; rw [hq_free] at this; cases this
        omega
      cases hrm : st.2.getD r none with
      | none =>
        intro u hu ru hνu
        rw [getD_set_eq _ _ _ (by omega), getD_set_eq _ _ _ (by omega)]
        by_cases huq : u = q
        · subst u
          have hru_eq : ru = rq := Option.some.inj (hνu.symm.trans hνq)
          subst ru
          refine ⟨by simp; omega, fun heq => ?_⟩
          simp only [↓reduceIte] at heq ⊢
          have hr_rq : r = rq := by
            rw [hr_eq, ← List.getElem_idxOf
              (List.idxOf_lt_length_of_mem (hν_in_f q hq_lt rq hνq))]
            congr 1; omega
          simp [hr_rq]
        · simp only [huq, ↓reduceIte]; exact hbel u hu ru hνu
      | some q' =>
        obtain ⟨hq'_lt, _, hq'_pm⟩ := hrp r q' hrm
        have hq_ne_q' : q ≠ q' := fun h => by rw [h, hq'_pm] at hq_free; cases hq_free
        have hq'_f := hidx q' hq'_lt r hq'_pm
        obtain ⟨rq', hrq'_in, hνq'⟩ :=
          (hν.1.2.1 q' hq'_lt).2 (List.ne_nil_of_mem (List.mem_filter.mp hq'_f.1).1)
        by_cases hpref_b : J.prefersBool r q q' = true
        · have hpref_qq' : J.Prefers r q q' := prefersBool_eq_true_iff.mp hpref_b
          have hr_ne_rq' : r ≠ rq' := by
            intro hEq; subst hEq
            have hr_ne_rq : r ≠ rq := fun h =>
              hq_ne_q' (hν.1.2.2 q hq_lt q' hq'_lt r (h ▸ hνq) hνq')
            have hlt_q : (prefFiltered J p t q).idxOf r < (prefFiltered J p t q).idxOf rq := by
              have hne_i : idx ≠ (prefFiltered J p t q).idxOf rq := fun h => by
                have h1 := List.getElem_idxOf
                  (List.idxOf_lt_length_of_mem (hν_in_f q hq_lt rq hνq))
                have h2 : (prefFiltered J p t q)[idx]'hidx_lt =
                    (prefFiltered J p t q)[(prefFiltered J p t q).idxOf rq]'(
                      List.idxOf_lt_length_of_mem (hν_in_f q hq_lt rq hνq)) := by congr 1
                rw [← hr_eq, h1] at h2; exact hr_ne_rq h2
              omega
            have hpq : J.Prefers q r rq :=
              (prefers_of_sublist (hwf.1 q hq_lt) List.filter_sublist hr_mem_f
                (hν_in_f q hq_lt rq hνq)).mp hlt_q
            exact hν.2 q hq_lt r hr_mem_J rq q' hνq ((bipInv_eq_some_iff hν.1).mpr ⟨hq'_lt, hνq'⟩)
              ⟨hpq, hpref_qq'⟩
          simp only [hpref_b, ↓reduceIte]
          intro u hu ru hνu
          rw [getD_set_eq _ _ _ (by omega), getD_set_eq _ _ _ (by simp [hlpm]; omega),
            getD_set_eq _ _ _ (by omega)]
          by_cases huq : u = q
          · subst u
            have hru_eq : ru = rq := Option.some.inj (hνu.symm.trans hνq)
            subst ru
            refine ⟨by simp; omega, fun heq => ?_⟩
            simp only [↓reduceIte] at heq ⊢
            have hr_rq : r = rq := by
              rw [hr_eq, ← List.getElem_idxOf
                (List.idxOf_lt_length_of_mem (hν_in_f q hq_lt rq hνq))]
              congr 1; omega
            simp [hr_rq]
          · simp only [huq, ↓reduceIte]
            by_cases hu' : u = q'
            · subst u
              have hru_eq : ru = rq' := Option.some.inj (hνu.symm.trans hνq')
              subst ru
              have hb' := hbel q' hq'_lt rq' hνq'
              refine ⟨hb'.1, fun heq => ?_⟩
              have := hb'.2 heq; rw [hq'_pm] at this
              exact absurd (Option.some.inj this) hr_ne_rq'
            · simp only [hu', ↓reduceIte]; exact hbel u hu ru hνu
        · have hnot_pref : ¬ J.Prefers r q q' := fun hp =>
            hpref_b (prefersBool_eq_true_iff.mpr hp)
          have hq_in_r : q ∈ J.prefList r := (hwf.2.2 q hq_lt r hr_lt).mp hr_mem_J
          have hq'_in_r : q' ∈ J.prefList r :=
            (hwf.2.2 q' hq'_lt r hr_lt).mp (List.mem_filter.mp hq'_f.1).1
          have hpref_q'q : J.Prefers r q' q := by
            have hne_rk : J.rank r q' ≠ J.rank r q := fun h =>
              hq_ne_q' ((rank_eq_rank_iff hq'_in_r hq_in_r).mp h).symm
            have hnot_lt : ¬ J.rank r q < J.rank r q' := fun h =>
              hnot_pref ((rank_lt_rank_iff_prefers hq_in_r hq'_in_r).mp h)
            exact (rank_lt_rank_iff_prefers hq'_in_r hq_in_r).mp (by omega)
          have hr_ne_rq : r ≠ rq := by
            intro hEq; subst hEq
            have hr_ne_rq' : r ≠ rq' := fun h =>
              hq_ne_q' (hν.1.2.2 q hq_lt q' hq'_lt r hνq (h ▸ hνq'))
            have hbel' := (hbel q' hq'_lt rq' hνq').1
            have hlt_q' : (prefFiltered J p t q').idxOf r < (prefFiltered J p t q').idxOf rq' := by
              have hne_i : (prefFiltered J p t q').idxOf r ≠ (prefFiltered J p t q').idxOf rq' :=
                fun h => by
                  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hq'_f.1)
                  have h2 := List.getElem_idxOf
                    (List.idxOf_lt_length_of_mem (hν_in_f q' hq'_lt rq' hνq'))
                  exact hr_ne_rq' (by rw [← h1, ← h2]; congr 1)
              have := hq'_f.2; omega
            have hpq' : J.Prefers q' r rq' :=
              (prefers_of_sublist (hwf.1 q' hq'_lt) List.filter_sublist hq'_f.1
                (hν_in_f q' hq'_lt rq' hνq')).mp hlt_q'
            exact hν.2 q' hq'_lt r (List.mem_filter.mp hq'_f.1).1 rq' q hνq'
              ((bipInv_eq_some_iff hν.1).mpr ⟨hq_lt, hνq⟩) ⟨hpq', hpref_q'q⟩
          simp only [hpref_b, Bool.false_eq_true, ↓reduceIte]
          intro u hu ru hνu
          rw [getD_set_eq _ _ _ (by omega)]
          by_cases huq : u = q
          · subst u
            have hru_eq : ru = rq := Option.some.inj (hνu.symm.trans hνq)
            subst ru
            have hidx_ne_rq : idx ≠ (prefFiltered J p t q).idxOf rq := fun h => by
              have h1 := List.getElem_idxOf
                (List.idxOf_lt_length_of_mem (hν_in_f q hq_lt rq hνq))
              have h2 : (prefFiltered J p t q)[idx]'hidx_lt =
                  (prefFiltered J p t q)[(prefFiltered J p t q).idxOf rq]'(
                    List.idxOf_lt_length_of_mem (hν_in_f q hq_lt rq hνq)) := by congr 1
              rw [← hr_eq, h1] at h2; exact hr_ne_rq h2
            refine ⟨by simp; omega, fun heq => by simp only [↓reduceIte] at heq; omega⟩
          · simp only [huq, ↓reduceIte]; exact hbel u hu ru hνu
  set init : (List ℕ × List (Option ℕ)) × List (Option ℕ) :=
    ((List.replicate J.numAgents 0, List.replicate J.numAgents none),
      List.replicate J.numAgents none)
  have hbel_iter : ∀ m, GSBelow J p t ν ((gsStep J p t)^[m] init) := by
    intro m; induction m with
    | zero =>
      intro q hq r_star _
      have h0 : init.1.1.getD q 0 = 0 := by
        dsimp only [init]; rw [List.getD_eq_getElem _ _ (by simp [hq])]; simp
      change init.1.1.getD q 0 ≤ _ ∧ (init.1.1.getD q 0 = _ → _)
      exact ⟨by omega, fun h => by omega⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hbelow_step (gsStep_iter_inv hwf p t k) ih
  set fin := (gsStep J p t)^[J.numAgents * J.numAgents] init
  have hbel_fin : GSBelow J p t ν fin := hbel_iter (J.numAgents * J.numAgents)
  have hinv_fin : GSInv J p t fin := gsStep_iter_inv hwf p t (J.numAgents * J.numAgents)
  have hterm : (List.range J.numAgents).find? (fun q =>
      (fin.1.2.getD q none).isNone &&
        decide (fin.1.1.getD q 0 < (prefFiltered J p t q).length)) = none :=
    gsFrom_terminates hwf p t
  have hall : ((List.range J.numAgents).all fun q =>
      (J.prefList q).isEmpty || (fin.1.2.getD q none).isSome) = true := by
    rw [List.all_eq_true]
    intro q hq_r
    have hq : q < J.numAgents := List.mem_range.mp hq_r
    simp only [Bool.or_eq_true, List.isEmpty_iff]
    by_cases hemp : J.prefList q = []
    · exact Or.inl hemp
    · right
      by_contra hnot
      have hnone : fin.1.2.getD q none = none := by
        cases h : fin.1.2.getD q none <;> simp_all
      obtain ⟨r_star, _, hνq⟩ := (hν.1.2.1 q hq).2 hemp
      have hrf := hν_in_f q hq r_star hνq
      have hbel_q := hbel_fin q hq r_star hνq
      have hne_eq : fin.1.1.getD q 0 ≠ (prefFiltered J p t q).idxOf r_star + 1 := fun h => by
        have := hbel_q.2 h; rw [hnone] at this; cases this
      have hlt_len : fin.1.1.getD q 0 < (prefFiltered J p t q).length := by
        have := List.idxOf_lt_length_of_mem hrf; omega
      have hbad := List.find?_eq_none.mp hterm q (List.mem_range.mpr hq)
      rw [hnone] at hbad
      simp only [Option.isNone_none, Bool.true_and, decide_eq_true_eq] at hbad
      exact hbad hlt_len
  refine ⟨fin.1.2, by unfold gsFrom; dsimp only; rw [hall]; rfl, fun q hq a b ha hb => ?_⟩
  have hrf_a := hinv_fin.2.2.2.2.2.2.1 q hq a ha
  have hrf_b := hν_in_f q hq b hb
  have hbel_q := (hbel_fin q hq b hb).1
  have hle_idx : (prefFiltered J p t q).idxOf a ≤ (prefFiltered J p t q).idxOf b := by
    have := hrf_a.2; omega
  rcases lt_or_eq_of_le hle_idx with hlt | hEq
  · exact ((rank_lt_rank_iff_prefers (List.mem_filter.mp hrf_a.1).1
      (List.mem_filter.mp hrf_b).1).mpr
      ((prefers_of_sublist (hwf.1 q hq) List.filter_sublist hrf_a.1 hrf_b).mp hlt)).le
  · have hab : a = b := by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hrf_a.1)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hrf_b)
      rw [← h1, ← h2]; congr 1
    rw [hab]

end Papers.arxiv_2110_02555
