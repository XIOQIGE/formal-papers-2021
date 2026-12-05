module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09602.Preliminaries
public import Papers.arxiv_2105_09602.RingOfSets

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Irreducible Super-stable Matchings and Algorithm 1

This module formalizes Section 3 of Hu and Garg, `arXiv:2105.09602`:

* The reduced instance `G'` constructed by Algorithm 1 (`main.tex:125-147`).
* **Lemma 5** (`lem:super-stable-necc`, `main.tex:149-156`): removing `(m, w)` from any super-stable
  `(m, w)`-matching yields a super-stable matching of `G'`.
* **Lemma 6** (`lem:super-stable-suff`, `main.tex:158-163`): if some `M'` in `G'` extends to a
  super-stable matching `M' ∪ {(m, w)}` in `G`, then every super-stable matching `N'` in `G'`
  extends to a super-stable matching `N' ∪ {(m, w)}` in `G`; if `G'` has none, then `G` has no
  super-stable `(m, w)`-matching.
* **Theorem 7** (`main.tex:165-170`): Algorithm 1 computes a man-optimal super-stable
  `(m, w)`-matching (or decides none exists) in $O(m)$ operations.
* The ring of sets `pSetRing I hne` of `P`-sets of super-stable matchings, its order isomorphism
  with `SuperStableMatching I`, and the exact characterization of its irreducibles via
  man-optimal `(m, w)`-matchings.
* **Theorem 8** (`main.tex:172-177`): the poset `(I(ℳ_G), ≤)` of irreducible super-stable
  matchings is constructed in $O(n m^2)$ operations.
-/

public section

namespace Papers.arxiv_2105_09602

section EdgeOperations

variable {A B : Type*}

/-- Remove the endpoints `m` and `w` (in particular `(m, w)`) from a partial matching `M`. -/
noncomputable def eraseEdge (M : A ≃. B) (m : A) (w : B) : A ≃. B := by
  classical
  exact SMTIInstance.pequivOfInjOn
    (fun m' => if m' = m then none else if M m' = some w then none else M m')
    (fun m₁ m₂ w' h₁ h₂ => by
      by_cases h1a : m₁ = m
      · rw [ite_eq_left h1a] at h₁; cases h₁
      · rw [ite_eq_right h1a] at h₁
        by_cases h1b : M m₁ = some w
        · rw [ite_eq_left h1b] at h₁; cases h₁
        · rw [ite_eq_right h1b] at h₁
          by_cases h2a : m₂ = m
          · rw [ite_eq_left h2a] at h₂; cases h₂
          · rw [ite_eq_right h2a] at h₂
            by_cases h2b : M m₂ = some w
            · rw [ite_eq_left h2b] at h₂; cases h₂
            · rw [ite_eq_right h2b] at h₂
              exact M.inj h₁ h₂)

/-- `eraseEdge M m w` leaves `m` unmatched. -/
@[simp] theorem eraseEdge_self (M : A ≃. B) (m : A) (w : B) : eraseEdge M m w m = none := by
  classical simp [eraseEdge]

/-- `eraseEdge M m w` leaves `w` unmatched. -/
@[simp] theorem eraseEdge_symm_self (M : A ≃. B) (m : A) (w : B) :
    (eraseEdge M m w).symm w = none := by
  classical
  cases h : (eraseEdge M m w).symm w with
  | none => rfl
  | some m' =>
    have hf := (eraseEdge M m w).eq_some_iff.1 h
    unfold eraseEdge at hf
    rw [SMTIInstance.pequivOfInjOn_apply] at hf
    by_cases h1 : m' = m
    · rw [ite_eq_left h1] at hf; cases hf
    · rw [ite_eq_right h1] at hf
      by_cases h2 : M m' = some w
      · rw [ite_eq_left h2] at hf; cases hf
      · rw [ite_eq_right h2] at hf; exact False.elim (h2 hf)

/-- When `M m = some w`, `eraseEdge M m w` agrees with `M` on all `m' ≠ m`. -/
theorem eraseEdge_apply_ne {M : A ≃. B} {m m' : A} {w : B} (hMw : M m = some w) (hne : m' ≠ m) :
    eraseEdge M m w m' = M m' := by
  classical
  unfold eraseEdge
  rw [SMTIInstance.pequivOfInjOn_apply]
  rw [ite_eq_right hne, ite_eq_right (show M m' ≠ some w from fun h => hne (M.inj h hMw))]

/-- When `M m = some w`, `(eraseEdge M m w).symm` agrees with `M.symm` on all `w' ≠ w`. -/
theorem eraseEdge_symm_apply_ne {M : A ≃. B} {m : A} {w w' : B} (hMw : M m = some w)
    (hne : w' ≠ w) : (eraseEdge M m w).symm w' = M.symm w' := by
  cases hM' : M.symm w' with
  | none =>
    cases hE : (eraseEdge M m w).symm w' with
    | none => rfl
    | some a =>
      have ha : eraseEdge M m w a = some w' := (eraseEdge M m w).eq_some_iff.1 hE
      have ha_ne : a ≠ m := fun h => by subst h; simp at ha
      rw [eraseEdge_apply_ne hMw ha_ne] at ha
      have hcontr := M.eq_some_iff.2 ha
      rw [hM'] at hcontr; cases hcontr
  | some a =>
    have ha : M a = some w' := M.eq_some_iff.1 hM'
    have ha_ne : a ≠ m := fun h => by
      subst h; exact hne (Option.some.inj (ha.symm.trans hMw))
    exact (eraseEdge M m w).eq_some_iff.2 ((eraseEdge_apply_ne hMw ha_ne).trans ha)

/-- Insert the matched pair `(m, w)` into a partial matching `M'` leaving `m` and `w` unmatched. -/
noncomputable def insertEdge (M' : A ≃. B) (m : A) (w : B) (_hm : M' m = none)
    (hw : M'.symm w = none) : A ≃. B := by
  classical
  exact SMTIInstance.pequivOfInjOn (fun m' => if m' = m then some w else M' m')
    (fun m₁ m₂ w' h₁ h₂ => by
      split_ifs at h₁ with h1 <;> split_ifs at h₂ with h2
      · exact h1.trans h2.symm
      · cases Option.some.inj h₁
        have hcontr := M'.eq_some_iff.2 h₂
        rw [hw] at hcontr; cases hcontr
      · cases Option.some.inj h₂
        have hcontr := M'.eq_some_iff.2 h₁
        rw [hw] at hcontr; cases hcontr
      · exact M'.inj h₁ h₂)

/-- `insertEdge` maps `m` to `some w`. -/
@[simp] theorem insertEdge_self (M' : A ≃. B) (m : A) (w : B) (hm : M' m = none)
    (hw : M'.symm w = none) : insertEdge M' m w hm hw m = some w := by
  classical simp [insertEdge]

/-- `(insertEdge ...).symm` maps `w` to `some m`. -/
@[simp] theorem insertEdge_symm_self (M' : A ≃. B) (m : A) (w : B) (hm : M' m = none)
    (hw : M'.symm w = none) : (insertEdge M' m w hm hw).symm w = some m :=
  (insertEdge M' m w hm hw).eq_some_iff.2 (insertEdge_self M' m w hm hw)

/-- `insertEdge` agrees with `M'` on all `m' ≠ m`. -/
theorem insertEdge_apply_ne (M' : A ≃. B) {m m' : A} (w : B) (hm : M' m = none)
    (hw : M'.symm w = none) (hne : m' ≠ m) : insertEdge M' m w hm hw m' = M' m' := by
  classical
  unfold insertEdge
  rw [SMTIInstance.pequivOfInjOn_apply, ite_eq_right hne]

/-- `(insertEdge ...).symm` agrees with `M'.symm` on all `w' ≠ w`. -/
theorem insertEdge_symm_apply_ne (M' : A ≃. B) (m : A) {w w' : B} (hm : M' m = none)
    (hw : M'.symm w = none) (hne : w' ≠ w) :
    (insertEdge M' m w hm hw).symm w' = M'.symm w' := by
  cases hM' : M'.symm w' with
  | none =>
    cases hI : (insertEdge M' m w hm hw).symm w' with
    | none => rfl
    | some a =>
      have ha := (insertEdge M' m w hm hw).eq_some_iff.1 hI
      by_cases ham : a = m
      · subst ham; rw [insertEdge_self] at ha; exact False.elim (hne (Option.some.inj ha).symm)
      · rw [insertEdge_apply_ne M' w hm hw ham] at ha
        have hcontr := M'.eq_some_iff.2 ha
        rw [hM'] at hcontr; cases hcontr
  | some a =>
    have ha : M' a = some w' := M'.eq_some_iff.1 hM'
    have ham : a ≠ m := fun h => by subst h; rw [hm] at ha; cases ha
    exact (insertEdge M' m w hm hw).eq_some_iff.2 ((insertEdge_apply_ne M' w hm hw ham).trans ha)

/-- `eraseEdge` is a left inverse to `insertEdge`. -/
theorem eraseEdge_insertEdge (M' : A ≃. B) (m : A) (w : B) (hm : M' m = none)
    (hw : M'.symm w = none) : eraseEdge (insertEdge M' m w hm hw) m w = M' := by
  ext m'
  by_cases h : m' = m
  · subst h; rw [eraseEdge_self, hm]
  · rw [eraseEdge_apply_ne (insertEdge_self M' m w hm hw) h, insertEdge_apply_ne M' w hm hw h]

/-- `insertEdge` is a left inverse to `eraseEdge` whenever `M m = some w`. -/
theorem insertEdge_eraseEdge {M : A ≃. B} {m : A} {w : B} (hMw : M m = some w) :
    insertEdge (eraseEdge M m w) m w (eraseEdge_self M m w) (eraseEdge_symm_self M m w) = M := by
  ext m'
  by_cases h : m' = m
  · subst h; rw [insertEdge_self, hMw]
  · rw [insertEdge_apply_ne _ _ _ _ h, eraseEdge_apply_ne hMw h]

end EdgeOperations

namespace SMTIInstance

section ReducedGraph

variable {A B : Type*} (I : SMTIInstance A B)

/-- The reduced SMTI instance `G'` constructed by Algorithm 1 (`main.tex:128-138`) for a target
pair `(m, w)`: removes `m` and `w` (all incident edges), removes every `(m', w')` such that
`(m', w) ∈ E ∧ m ⪯_w m' ∧ w ⪰_{m'} w'`, and removes every `(m', w')` such that
`(m, w') ∈ E ∧ w ⪯_m w' ∧ m ⪰_{w'} m'`. -/
@[expose] noncomputable def reducedInstance (m : A) (w : B) : SMTIInstance A B where
  adj m' w' :=
    I.adj m' w' ∧ m' ≠ m ∧ w' ≠ w ∧
    ¬ (I.adj m' w ∧ I.WomanWeakPref w m' m ∧ I.ManWeakPref m' w w') ∧
    ¬ (I.adj m w' ∧ I.ManWeakPref m w' w ∧ I.WomanWeakPref w' m m')
  decAdj := fun _ _ => Classical.propDecidable _
  manRank := I.manRank
  womanRank := I.womanRank

/-- Any edge of `I.reducedInstance m w` is an edge of `I`. -/
theorem adj_of_reducedInstance {m m' : A} {w w' : B}
    (h : (I.reducedInstance m w).adj m' w') : I.adj m' w' :=
  h.1

/-- `m` is unmatched in any valid matching of `I.reducedInstance m w`. -/
theorem apply_eq_none_of_valid_reducedInstance {m : A} {w : B} {M' : A ≃. B}
    (hvalid : (I.reducedInstance m w).IsValidMatching M') : M' m = none := by
  cases h : M' m with
  | none => rfl
  | some w' => exact False.elim ((hvalid m w' h).2.1 rfl)

/-- `w` is unmatched in any valid matching of `I.reducedInstance m w`. -/
theorem symm_apply_eq_none_of_valid_reducedInstance {m : A} {w : B} {M' : A ≃. B}
    (hvalid : (I.reducedInstance m w).IsValidMatching M') : M'.symm w = none := by
  cases h : M'.symm w with
  | none => rfl
  | some m' => exact False.elim ((hvalid m' w (M'.eq_some_iff.1 h)).2.2.1 rfl)

/-- The reduced instance has at most as many edges as `I`. -/
theorem numEdges_reducedInstance_le [Fintype A] [Fintype B] (m : A) (w : B) :
    (I.reducedInstance m w).numEdges ≤ I.numEdges := by
  classical
  exact Finset.card_le_card fun e he =>
    I.mem_edgeFinset.2 (((I.reducedInstance m w).mem_edgeFinset.1 he).1)

/-- **Lemma 5 (`lem:super-stable-necc`, `main.tex:149-156`)**:
if `M` is a super-stable `(m, w)`-matching of `I`, then `M' = M \ {(m, w)}` is a super-stable
matching in the reduced instance `I.reducedInstance m w`. -/
theorem eraseEdge_isSuperStable_reducedInstance {M : A ≃. B} {m : A} {w : B}
    (hM : I.IsSuperStable M) (hMw : M m = some w) :
    (I.reducedInstance m w).IsSuperStable (eraseEdge M m w) := by
  have hMsw : M.symm w = some m := M.eq_some_iff.2 hMw
  refine ⟨fun m' w' h => ?_, fun a b ⟨hadj, hne, hm_pref, hw_pref⟩ => ?_⟩
  · have hm'_ne : m' ≠ m := fun heq => by subst heq; simp at h
    have hMm' : M m' = some w' := by rwa [eraseEdge_apply_ne hMw hm'_ne] at h
    have hw'_ne : w' ≠ w := fun heq => by
      subst heq; exact hm'_ne (M.inj hMm' hMw)
    refine ⟨hM.1 m' w' hMm', hm'_ne, hw'_ne, ?_, ?_⟩
    · rintro ⟨hadj_m'w, hw_pref, hm'_pref⟩
      exact hM.2 m' w ⟨hadj_m'w, fun heq => hm'_ne (M.inj heq hMw),
        by rw [hMm']; exact hm'_pref, by rw [hMsw]; exact hw_pref⟩
    · rintro ⟨hadj_mw', hm_pref, hw'_pref⟩
      exact hM.2 m w' ⟨hadj_mw', fun heq => hw'_ne (Option.some.inj (heq.symm.trans hMw)),
        by rw [hMw]; exact hm_pref, by rw [M.eq_some_iff.2 hMm']; exact hw'_pref⟩
  · obtain ⟨hadjI, ha_ne, hb_ne, -, -⟩ := hadj
    rw [eraseEdge_apply_ne hMw ha_ne] at hne hm_pref
    rw [eraseEdge_symm_apply_ne hMw hb_ne] at hw_pref
    exact hM.2 a b ⟨hadjI, hne, hm_pref, hw_pref⟩

/-- **Lemma 6 (`lem:super-stable-suff`, Part 1, `main.tex:158-163`)**:
if `M'` is a super-stable matching in `I.reducedInstance m w` whose extension `M' ∪ {(m, w)}` is
super-stable in `I`, then for every super-stable matching `N'` in `I.reducedInstance m w`,
`N' ∪ {(m, w)}` is super-stable in `I`. -/
theorem insertEdge_isSuperStable_of_reducedInstance [Finite A] [Finite B]
    {m : A} {w : B} {M' N' : A ≃. B}
    (hM' : (I.reducedInstance m w).IsSuperStable M')
    (hM : I.IsSuperStable (insertEdge M' m w
      (I.apply_eq_none_of_valid_reducedInstance hM'.1)
      (I.symm_apply_eq_none_of_valid_reducedInstance hM'.1)))
    (hN' : (I.reducedInstance m w).IsSuperStable N') :
    I.IsSuperStable (insertEdge N' m w
      (I.apply_eq_none_of_valid_reducedInstance hN'.1)
      (I.symm_apply_eq_none_of_valid_reducedInstance hN'.1)) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  set hmM := I.apply_eq_none_of_valid_reducedInstance hM'.1
  set hwM := I.symm_apply_eq_none_of_valid_reducedInstance hM'.1
  set hmN := I.apply_eq_none_of_valid_reducedInstance hN'.1
  set hwN := I.symm_apply_eq_none_of_valid_reducedInstance hN'.1
  set M := insertEdge M' m w hmM hwM
  set N := insertEdge N' m w hmN hwN
  have hsameA : matchedMen M' = matchedMen N' := same_matchedMen_of_isSuperStable hM' hN'
  have hsameB : matchedWomen M' = matchedWomen N' := same_matchedWomen_of_isSuperStable hM' hN'
  have hadj_mw : I.adj m w := hM.1 m w (insertEdge_self M' m w hmM hwM)
  refine ⟨fun a b h => ?_, fun a b ⟨hadj, hne, ha_pref, hb_pref⟩ => ?_⟩
  · by_cases ham : a = m
    · subst ham
      rw [insertEdge_self] at h
      cases Option.some.inj h
      exact hadj_mw
    · rw [insertEdge_apply_ne N' w hmN hwN ham] at h
      exact (hN'.1 a b h).1
  · by_cases hred : (I.reducedInstance m w).adj a b
    · have ha_ne : a ≠ m := hred.2.1
      have hb_ne : b ≠ w := hred.2.2.1
      rw [insertEdge_apply_ne N' w hmN hwN ha_ne] at hne ha_pref
      rw [insertEdge_symm_apply_ne N' m hmN hwN hb_ne] at hb_pref
      exact hN'.2 a b ⟨hred, hne, ha_pref, hb_pref⟩
    · by_cases ham : a = m
      · rcases ham with rfl
        have hb_ne : b ≠ w := fun h =>
          hne (by rcases h with rfl; exact insertEdge_self N' a b hmN hwN)
        rw [insertEdge_self] at ha_pref
        rw [insertEdge_symm_apply_ne N' a hmN hwN hb_ne] at hb_pref
        cases hNb : N'.symm b with
        | some a' =>
          have hred' := hN'.1 a' b (N'.eq_some_iff.1 hNb)
          rw [hNb] at hb_pref
          exact hred'.2.2.2.2 ⟨hadj, ha_pref, hb_pref⟩
        | none =>
          have hb_notN : b ∉ matchedWomen N' := by simp [hNb]
          rw [← hsameB] at hb_notN
          have hMb : M'.symm b = none :=
            Option.not_isSome_iff_eq_none.1 (by simpa using hb_notN)
          exact hM.2 a b ⟨hadj, fun h => hb_ne (Option.some.inj
              (h.symm.trans (insertEdge_self M' a w hmM hwM))),
            by rw [insertEdge_self]; exact ha_pref,
            by rw [insertEdge_symm_apply_ne M' a hmM hwM hb_ne, hMb]; trivial⟩
      · by_cases hbw : b = w
        · rcases hbw with rfl
          rw [insertEdge_symm_self] at hb_pref
          rw [insertEdge_apply_ne N' b hmN hwN ham] at ha_pref
          cases hNa : N' a with
          | some b' =>
            have hred' := hN'.1 a b' hNa
            rw [hNa] at ha_pref
            exact hred'.2.2.2.1 ⟨hadj, hb_pref, ha_pref⟩
          | none =>
            have ha_notN : a ∉ matchedMen N' := by simp [hNa]
            rw [← hsameA] at ha_notN
            have hMa : M' a = none :=
              Option.not_isSome_iff_eq_none.1 (by simpa using ha_notN)
            exact hM.2 a b ⟨hadj, fun h => ham (M.inj h (insertEdge_self M' m b hmM hwM)),
              by rw [insertEdge_apply_ne M' b hmM hwM ham, hMa]; trivial,
              by rw [insertEdge_symm_self]; exact hb_pref⟩
        · have hcl : (I.adj a w ∧ I.WomanWeakPref w a m ∧ I.ManWeakPref a w b) ∨
              (I.adj m b ∧ I.ManWeakPref m b w ∧ I.WomanWeakPref b m a) := by
            by_contra hno
            push Not at hno
            exact hred ⟨hadj, ham, hbw, fun h => hno.1 h.1 h.2.1 h.2.2,
              fun h => hno.2 h.1 h.2.1 h.2.2⟩
          rw [insertEdge_apply_ne N' w hmN hwN ham] at ha_pref
          rw [insertEdge_symm_apply_ne N' m hmN hwN hbw] at hb_pref
          rcases hcl with ⟨hadj_aw, hw_pref, hm_pref⟩ | ⟨hadj_mb, hm_pref, hw_pref⟩
          · cases hNa : N' a with
            | some b' =>
              have hred' := hN'.1 a b' hNa
              rw [hNa] at ha_pref
              exact hred'.2.2.2.1 ⟨hadj_aw, hw_pref, le_trans hm_pref ha_pref⟩
            | none =>
              have ha_notN : a ∉ matchedMen N' := by simp [hNa]
              rw [← hsameA] at ha_notN
              have hMa : M' a = none :=
                Option.not_isSome_iff_eq_none.1 (by simpa using ha_notN)
              exact hM.2 a w ⟨hadj_aw, fun h => ham (M.inj h (insertEdge_self M' m w hmM hwM)),
                by rw [insertEdge_apply_ne M' w hmM hwM ham, hMa]; trivial,
                by rw [insertEdge_symm_self]; exact hw_pref⟩
          · cases hNb : N'.symm b with
            | some a' =>
              have hred' := hN'.1 a' b (N'.eq_some_iff.1 hNb)
              rw [hNb] at hb_pref
              exact hred'.2.2.2.2 ⟨hadj_mb, hm_pref, le_trans hw_pref hb_pref⟩
            | none =>
              have hb_notN : b ∉ matchedWomen N' := by simp [hNb]
              rw [← hsameB] at hb_notN
              have hMb : M'.symm b = none :=
                Option.not_isSome_iff_eq_none.1 (by simpa using hb_notN)
              exact hM.2 m b ⟨hadj_mb, fun h => hbw (Option.some.inj
                  (h.symm.trans (insertEdge_self M' m w hmM hwM))),
                by rw [insertEdge_self]; exact hm_pref,
                by rw [insertEdge_symm_apply_ne M' m hmM hwM hbw, hMb]; trivial⟩

/-- **Lemma 6 (`lem:super-stable-suff`, Part 2, `main.tex:159-160`)**:
if `I.reducedInstance m w` has no super-stable matching, then `I` has no super-stable
`(m, w)`-matching. -/
theorem not_exists_edgeMatching_of_no_reduced {m : A} {w : B}
    (hno : ∀ M', ¬ (I.reducedInstance m w).IsSuperStable M') :
    ∀ M, ¬ (I.IsSuperStable M ∧ M m = some w) := fun M ⟨hM, hMw⟩ =>
  hno (eraseEdge M m w) (I.eraseEdge_isSuperStable_reducedInstance hM hMw)

end ReducedGraph

section Algorithm1

variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Algorithm 1** (`alg:man-super-stable`, `main.tex:125-147`):
constructs `G' = I.reducedInstance m w`, computes a man-optimal super-stable matching `M'` of `G'`
using the Irving–Manlove algorithm, and returns `M' ∪ {(m, w)}` if it is super-stable in `I`, or
`none` otherwise. -/
noncomputable def manOptimalEdgeAlg (I : SMTIInstance A B) (m : A) (w : B) : Option (A ≃. B) := by
  classical
  exact match h : manOptimalAlg (I.reducedInstance m w) with
  | none => none
  | some M' =>
    have hM' := ((manOptimalAlg_spec (I.reducedInstance m w)).1 M' h).1
    let M := insertEdge M' m w
      (I.apply_eq_none_of_valid_reducedInstance hM'.1)
      (I.symm_apply_eq_none_of_valid_reducedInstance hM'.1)
    if I.IsSuperStable M then some M else none

/-- Elementary operation cost of Algorithm 1:
- `3 * |E|` edge inspections to construct `G'` (incident edges + two linear-pass removal loops);
- `manOptimalCost G'` (`≤ 3 * |E'| ≤ 3 * |E|`) for Irving–Manlove on `G'`;
- `|E|` edge checks to verify super-stability of `M' ∪ {(m, w)}` in `I`. -/
noncomputable def manOptimalEdgeCost (I : SMTIInstance A B) (m : A) (w : B) : ℕ :=
  3 * I.numEdges + manOptimalCost (I.reducedInstance m w) + I.numEdges

/-- Exact linear operation bound for Algorithm 1: at most `7 * |E|` elementary operations. -/
theorem manOptimalEdgeCost_le (I : SMTIInstance A B) (m : A) (w : B) :
    I.manOptimalEdgeCost m w ≤ 7 * I.numEdges := by
  have h1 := manOptimalAlg_cost_le (I.reducedInstance m w)
  have h2 := I.numEdges_reducedInstance_le m w
  unfold manOptimalEdgeCost
  omega

/-- **Theorem 7 (Correctness, `main.tex:165-170`)**:
Algorithm 1 returns `some M` iff `M` is the man-optimal super-stable `(m, w)`-matching of `I`, and
returns `none` iff no super-stable `(m, w)`-matching exists. -/
theorem manOptimalEdgeAlg_spec (I : SMTIInstance A B) (m : A) (w : B) :
    (∀ M, I.manOptimalEdgeAlg m w = some M → I.IsManOptimalEdgeMatching m w M) ∧
    (I.manOptimalEdgeAlg m w = none → ∀ M, ¬ (I.IsSuperStable M ∧ M m = some w)) := by
  classical
  have ⟨hsome, hnone⟩ := manOptimalAlg_spec (I.reducedInstance m w)
  constructor
  · intro M halg
    unfold manOptimalEdgeAlg at halg
    split at halg
    · cases halg
    · rename_i M' hM'alg
      have hM'opt := hsome M' hM'alg
      dsimp only at halg
      split_ifs at halg with hstab
      cases Option.some.inj halg
      refine ⟨hstab, insertEdge_self _ _ _ _ _, fun N hN hNw => ?_⟩
      have hN' := I.eraseEdge_isSuperStable_reducedInstance hN hNw
      have hdom' := hM'opt.2 (eraseEdge N m w) hN'
      intro a
      by_cases ham : a = m
      · subst ham; rw [insertEdge_self, hNw]; exact le_rfl
      · rw [insertEdge_apply_ne _ _ _ _ ham]
        have hd := hdom' a
        rwa [eraseEdge_apply_ne hNw ham] at hd
  · intro hhalg N ⟨hN, hNw⟩
    unfold manOptimalEdgeAlg at hhalg
    split at hhalg
    · rename_i hno
      exact hnone hno (eraseEdge N m w) (I.eraseEdge_isSuperStable_reducedInstance hN hNw)
    · rename_i M' hM'alg
      have hM'opt := hsome M' hM'alg
      dsimp only at hhalg
      split_ifs at hhalg with hstab
      have hN' := I.eraseEdge_isSuperStable_reducedInstance hN hNw
      have hN_eq : insertEdge (eraseEdge N m w) m w
          (I.apply_eq_none_of_valid_reducedInstance hN'.1)
          (I.symm_apply_eq_none_of_valid_reducedInstance hN'.1) = N :=
        insertEdge_eraseEdge hNw
      exact hstab (I.insertEdge_isSuperStable_of_reducedInstance hN' (hN_eq.symm ▸ hN) hM'opt.1)

/-- **Theorem 7 (Running Time, `main.tex:165-170`)**:
across all finite SMTI instances of arbitrary dimensions `(nA, nB)` and all pairs `(m, w)`,
Algorithm 1 runs in $O(m)$ operations where `m = |E|`. -/
theorem manOptimalEdgeCost_isBigO :
    Cslib.CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun x : Σ p : ℕ × ℕ, SMTIInstance (Fin p.1) (Fin p.2) × Fin p.1 × Fin p.2 =>
        x.2.1.numEdges)
      (fun x => x.2.1.manOptimalEdgeCost x.2.2.1 x.2.2.2) :=
  Cslib.CostIsBigO.of_le_add_mul 0 7 (fun x => by
    simpa using x.2.1.manOptimalEdgeCost_le x.2.2.1 x.2.2.2)

end Algorithm1

section IrreduciblePoset

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The ring of sets `ℱ(I) = {I.pSet M | I.IsSuperStable M}` of `P`-sets of super-stable
matchings of `I` (Section 3, `main.tex:121`). -/
noncomputable def pSetRing [DecidableEq A] [DecidableEq B] (I : SMTIInstance A B)
    (hne : ∃ M, I.IsSuperStable M) : RingOfSets (A × B) := by
  classical
  have : Finite (A ≃. B) :=
    Finite.of_injective (fun f : A ≃. B => (f : A → Option B)) fun f g h =>
      PEquiv.ext fun a => congrFun h a
  have : Fintype (A ≃. B) := Fintype.ofFinite (A ≃. B)
  refine
    { sets := (Finset.univ.filter fun M : A ≃. B => I.IsSuperStable M).image I.pSet
      nonempty := by
        obtain ⟨M, hM⟩ := hne
        exact ⟨I.pSet M, Finset.mem_image.2
          ⟨M, Finset.mem_filter.2 ⟨Finset.mem_univ M, hM⟩, rfl⟩⟩
      union_mem := by
        intro s t hs ht
        obtain ⟨M, hM, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨N, hN, rfl⟩ := Finset.mem_image.1 ht
        have hMs := (Finset.mem_filter.1 hM).2
        have hNs := (Finset.mem_filter.1 hN).2
        refine Finset.mem_image.2 ⟨manMeet hMs hNs,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, isSuperStable_manMeet hMs hNs⟩,
          pSet_manMeet hMs hNs⟩
      inter_mem := by
        intro s t hs ht
        obtain ⟨M, hM, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨N, hN, rfl⟩ := Finset.mem_image.1 ht
        have hMs := (Finset.mem_filter.1 hM).2
        have hNs := (Finset.mem_filter.1 hN).2
        refine Finset.mem_image.2 ⟨manJoin hMs hNs,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, isSuperStable_manJoin hMs hNs⟩,
          pSet_manJoin hMs hNs⟩ }

/-- Membership in `(I.pSetRing hne).sets`. -/
theorem mem_pSetRing_sets [DecidableEq A] [DecidableEq B] {I : SMTIInstance A B}
    {hne : ∃ M, I.IsSuperStable M} {s : Finset (A × B)} :
    s ∈ (I.pSetRing hne).sets ↔ ∃ M : A ≃. B, I.IsSuperStable M ∧ I.pSet M = s := by
  classical
  simp [pSetRing]

/-- Order isomorphism between `(SuperStableMatching I, ≤)` (ordered by man-dominance `M ⪰ N`)
and the ring of `P`-sets `(I.pSetRing hne).sets` ordered by `⊆`. -/
noncomputable def orderIsoPSetRing [DecidableEq A] [DecidableEq B] (I : SMTIInstance A B)
    (hne : ∃ M, I.IsSuperStable M) :
    SuperStableMatching I ≃o {s : Finset (A × B) // s ∈ (I.pSetRing hne).sets} := by
  refine RelIso.ofSurjective
    { toFun := fun M => ⟨I.pSet M.matching,
        mem_pSetRing_sets.2 ⟨M.matching, M.isSuperStable, rfl⟩⟩
      inj' := fun M₁ M₂ h => SuperStableMatching.ext
        (pSet_injective M₁.isSuperStable M₂.isSuperStable (congrArg Subtype.val h))
      map_rel_iff' := fun {M₁ M₂} =>
        pSet_subset_iff_dominates M₁.isSuperStable M₂.isSuperStable } ?_
  intro ⟨s, hs⟩
  obtain ⟨M, hM, rfl⟩ := mem_pSetRing_sets.1 hs
  exact ⟨⟨M, hM⟩, rfl⟩

/-- The `P`-set of the man-optimal super-stable matching equals `botElem` of `I.pSetRing hne`. -/
theorem pSet_manOptimal_eq_botElem [DecidableEq A] [DecidableEq B] {I : SMTIInstance A B}
    {hne : ∃ M, I.IsSuperStable M} {M₀ : A ≃. B} (hM₀ : I.IsManOptimal M₀) :
    I.pSet M₀ = (I.pSetRing hne).botElem := by
  refine Finset.Subset.antisymm ?_
    ((I.pSetRing hne).botElem_subset (mem_pSetRing_sets.2 ⟨M₀, hM₀.1, rfl⟩))
  obtain ⟨N, hN, hN_eq⟩ := mem_pSetRing_sets.1 (I.pSetRing hne).botElem_mem
  rw [← hN_eq]
  exact (pSet_subset_iff_dominates hM₀.1 hN).2 (hM₀.2 N hN)

/-- The `P`-set of the woman-optimal super-stable matching equals `topElem` of `I.pSetRing hne`. -/
theorem pSet_womanOptimal_eq_topElem [DecidableEq A] [DecidableEq B] {I : SMTIInstance A B}
    {hne : ∃ M, I.IsSuperStable M} {M_z : A ≃. B} (hM_z : I.IsWomanOptimal M_z) :
    I.pSet M_z = (I.pSetRing hne).topElem := by
  refine Finset.Subset.antisymm
    ((I.pSetRing hne).subset_topElem (mem_pSetRing_sets.2 ⟨M_z, hM_z.1, rfl⟩)) ?_
  obtain ⟨M, hM, hMeq⟩ := mem_pSetRing_sets.1 (I.pSetRing hne).topElem_mem
  rw [← hMeq]
  refine (pSet_subset_iff_dominates hM hM_z.1).2 fun m => ?_
  have h := womanOptWeakPref_of_dominates ((I.isSuperStable_swap_iff M_z).2 hM_z.1)
    ((I.isSuperStable_swap_iff M).2 hM) (fun w => hM_z.2 M hM w) m
  simpa only [PEquiv.symm_symm, womanOptWeakPref_swap_iff] using h

/-- For super-stable matchings `M` and `N`, `I.pSet M ⊂ I.pSet N ↔ I.StrictDominates M N`. -/
theorem pSet_ssubset_iff_strictDominates {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    I.pSet M ⊂ I.pSet N ↔ I.StrictDominates M N := by
  rw [Finset.ssubset_iff_subset_ne, pSet_subset_iff_dominates hM hN]
  constructor
  · rintro ⟨hdom, hne_p⟩
    refine ⟨hdom, ?_⟩
    by_contra hno; push Not at hno
    have hdom2 : I.Dominates N M := fun m => by
      have h1 := hdom m; have h2 := hno m
      cases hMm : M m <;> cases hNm : N m <;>
        simp only [hMm, hNm, manOptWeakPref_none_right, manOptWeakPref_none_some,
          manOptWeakPref_some_some, manOptPref_none_left, manOptPref_some_none,
          manOptPref_some_some] at h1 h2 ⊢
      · trivial
      · omega
    exact hne_p (congrArg I.pSet (eq_of_dominates_antisymm hM hN hdom hdom2))
  · rintro ⟨hdom, m, hm_lt⟩
    refine ⟨hdom, fun heq => ?_⟩
    have hMN : M = N := pSet_injective hM hN heq
    subst hMN
    cases h : M m with
    | none => rw [h] at hm_lt; exact hm_lt
    | some w => rw [h] at hm_lt; exact Nat.lt_irrefl _ hm_lt

/-- Covering in `I.pSetRing hne` is equivalent to `I.IsStrictSuccessor` on super-stable
matchings. -/
theorem isCover_pSetRing_iff_isStrictSuccessor [DecidableEq A] [DecidableEq B]
    {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    (I.pSetRing hne).IsCover (I.pSet M) (I.pSet N) ↔ I.IsStrictSuccessor M N := by
  constructor
  · rintro ⟨-, -, hssub, hno⟩
    refine ⟨hM, hN, (pSet_ssubset_iff_strictDominates hM hN).1 hssub, fun K hK hMK hKN =>
      hno (I.pSet K) (mem_pSetRing_sets.2 ⟨K, hK, rfl⟩)
        ((pSet_ssubset_iff_strictDominates hM hK).2 hMK)
        ((pSet_ssubset_iff_strictDominates hK hN).2 hKN)⟩
  · rintro ⟨-, -, hstrict, hno⟩
    refine ⟨mem_pSetRing_sets.2 ⟨M, hM, rfl⟩, mem_pSetRing_sets.2 ⟨N, hN, rfl⟩,
      (pSet_ssubset_iff_strictDominates hM hN).2 hstrict, fun u hu hMu huN => ?_⟩
    obtain ⟨K, hK, rfl⟩ := mem_pSetRing_sets.1 hu
    exact hno K hK ((pSet_ssubset_iff_strictDominates hM hK).1 hMu)
      ((pSet_ssubset_iff_strictDominates hK hN).1 huN)

/-- The `P`-set of any man-optimal `(m, w)`-matching `M` equals `minContaining (m, w)` and is
therefore irreducible in `I.pSetRing hne` (`main.tex:121`). -/
theorem pSet_manOptimalEdgeMatching_eq_minContaining [DecidableEq A] [DecidableEq B]
    {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M} {m : A} {w : B} {M : A ≃. B}
    (hopt : I.IsManOptimalEdgeMatching m w M) :
    ∃ ha : ((I.pSetRing hne).containing (m, w)).Nonempty,
      I.pSet M = (I.pSetRing hne).minContaining (m, w) ha := by
  have hmem_M : (m, w) ∈ I.pSet M :=
    mem_pSet.2 ⟨hopt.1.1 m w hopt.2.1, by rw [hopt.2.1]; exact le_rfl⟩
  have hM_ring : I.pSet M ∈ (I.pSetRing hne).sets := mem_pSetRing_sets.2 ⟨M, hopt.1, rfl⟩
  have ha : ((I.pSetRing hne).containing (m, w)).Nonempty :=
    ⟨I.pSet M, (I.pSetRing hne).mem_containing.2 ⟨hM_ring, hmem_M⟩⟩
  refine ⟨ha, Finset.Subset.antisymm ?_ ((I.pSetRing hne).minContaining_subset ha hM_ring hmem_M)⟩
  obtain ⟨N, hN, hN_eq⟩ := mem_pSetRing_sets.1 ((I.pSetRing hne).minContaining_mem (m, w) ha)
  have hmw_N : (m, w) ∈ I.pSet N := hN_eq.symm ▸ (I.pSetRing hne).mem_minContaining (m, w) ha
  have hsameA := same_matchedMen_of_isSuperStable hopt.1 hN
  have hm_N : m ∈ matchedMen N := hsameA ▸ mem_matchedMen.2 (by simp [hopt.2.1])
  obtain ⟨w', hNw'⟩ := Option.isSome_iff_exists.1 (mem_matchedMen.1 hm_N)
  have hle : I.manRank m w ≤ I.manRank m w' := by
    have h := (mem_pSet.1 hmw_N).2
    rwa [hNw'] at h
  let K := manJoin hopt.1 hN
  have hK : I.IsSuperStable K := isSuperStable_manJoin hopt.1 hN
  have hKm : K m = some w := by
    have hK_dom_M : I.Dominates K M := (manJoin_spec hopt.1 hN).1
    have hsameK := same_matchedMen_of_isSuperStable hopt.1 hK
    have hm_K : m ∈ matchedMen K := hsameK ▸ mem_matchedMen.2 (by simp [hopt.2.1])
    obtain ⟨wK, hKwK⟩ := Option.isSome_iff_exists.1 (mem_matchedMen.1 hm_K)
    have hmw_K : (m, w) ∈ I.pSet K := by
      rw [pSet_manJoin hopt.1 hN]
      exact Finset.mem_inter.2 ⟨hmem_M, hmw_N⟩
    have hle1 : I.manRank m w ≤ I.manRank m wK := by
      have h := (mem_pSet.1 hmw_K).2
      rwa [hKwK] at h
    have hle2 : I.manRank m wK ≤ I.manRank m w := by
      have h := hK_dom_M m
      rwa [hKwK, hopt.2.1] at h
    have heq_w : wK = w :=
      eq_of_manIndiff_isSuperStable hK hopt.1 hKwK hopt.2.1 (le_antisymm hle2 hle1)
    exact heq_w ▸ hKwK
  have hM_dom_K : I.Dominates M K := hopt.2.2 K hK hKm
  have hK_dom_N : I.Dominates K N := (manJoin_spec hopt.1 hN).2.1
  rw [← hN_eq]
  exact (pSet_subset_iff_dominates hopt.1 hN).2 (I.dominates_trans hM_dom_K hK_dom_N)

/-- Every man-optimal `(m, w)`-matching yields an irreducible element of `I.pSetRing hne`. -/
theorem pSet_manOptimalEdgeMatching_mem_irreducibles [DecidableEq A] [DecidableEq B]
    {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M} {m : A} {w : B} {M : A ≃. B}
    (hopt : I.IsManOptimalEdgeMatching m w M) :
    I.pSet M ∈ (I.pSetRing hne).irreducibles := by
  obtain ⟨ha, heq⟩ := pSet_manOptimalEdgeMatching_eq_minContaining (hne := hne) hopt
  exact (I.pSetRing hne).mem_irreducibles_iff.2 ⟨(m, w), ha, heq⟩

/-- Conversely, every join-irreducible element `F ∈ I*(ℱ)` is `I.pSet M` for a man-optimal
`(m, w)`-matching `M` (and `botElem ∈ I(ℱ)` iff `(I.pSet M₀).Nonempty`). -/
theorem exists_manOptimalEdgeMatching_of_mem_joinIrreducibles [DecidableEq A] [DecidableEq B]
    {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M} {s : Finset (A × B)}
    (hs : s ∈ (I.pSetRing hne).joinIrreducibles) :
    ∃ m w M, I.adj m w ∧ I.IsManOptimalEdgeMatching m w M ∧ I.pSet M = s := by
  obtain ⟨⟨m, w⟩, ha, hnotbot, rfl⟩ := (I.pSetRing hne).mem_joinIrreducibles_iff_exists.1 hs
  obtain ⟨M, hM, hM_eq⟩ := mem_pSetRing_sets.1 ((I.pSetRing hne).minContaining_mem (m, w) ha)
  have hmw_M : (m, w) ∈ I.pSet M := hM_eq.symm ▸ (I.pSetRing hne).mem_minContaining (m, w) ha
  cases hMm : M m with
  | none =>
    exfalso
    obtain ⟨M₀, hM₀, hM₀_eq⟩ := mem_pSetRing_sets.1 (I.pSetRing hne).botElem_mem
    have hsameA := same_matchedMen_of_isSuperStable hM hM₀
    have hm_not : m ∉ matchedMen M₀ := hsameA ▸ by simp [hMm]
    have hM₀m : M₀ m = none := Option.not_isSome_iff_eq_none.1 (by simpa using hm_not)
    have hmw_bot : (m, w) ∈ (I.pSetRing hne).botElem := by
      rw [← hM₀_eq]
      exact mem_pSet.2 ⟨(mem_pSet.1 hmw_M).1, by rw [hM₀m]; trivial⟩
    exact hnotbot hmw_bot
  | some w' =>
    have hopt_ex : ∃ M₁, I.IsManOptimalEdgeMatching m w' M₁ := by
      cases halg : I.manOptimalEdgeAlg m w' with
      | some M₁ => exact ⟨M₁, (I.manOptimalEdgeAlg_spec m w').1 M₁ halg⟩
      | none => exact False.elim ((I.manOptimalEdgeAlg_spec m w').2 halg M ⟨hM, hMm⟩)
    obtain ⟨M₁, hM₁⟩ := hopt_ex
    refine ⟨m, w', M₁, hM.1 m w' hMm, hM₁, ?_⟩
    have hle_ww' : I.manRank m w ≤ I.manRank m w' := by
      have h := (mem_pSet.1 hmw_M).2
      rwa [hMm] at h
    have hmw_M₁ : (m, w) ∈ I.pSet M₁ :=
      mem_pSet.2 ⟨(mem_pSet.1 hmw_M).1, by rw [hM₁.2.1]; exact hle_ww'⟩
    have hsub1 : I.pSet M₁ ⊆ (I.pSetRing hne).minContaining (m, w) ha := by
      rw [← hM_eq]
      exact (pSet_subset_iff_dominates hM₁.1 hM).2 (hM₁.2.2 M hM hMm)
    have hsub2 : (I.pSetRing hne).minContaining (m, w) ha ⊆ I.pSet M₁ :=
      (I.pSetRing hne).minContaining_subset ha (mem_pSetRing_sets.2 ⟨M₁, hM₁.1, rfl⟩) hmw_M₁
    exact Finset.Subset.antisymm hsub1 hsub2

/-- Output of the irreducible-poset construction algorithm (Theorem 8, `main.tex:172-177`):
the list of irreducible super-stable matchings together with their pairwise dominance relation. -/
@[ext]
structure IrreduciblePosetOutput (A B : Type*) where
  /-- The finite set of irreducible super-stable matchings `I(ℳ_G)`. -/
  elems : Finset (A ≃. B)
  /-- The pairwise dominance relation `M₁ ≤ M₂ ↔ M₁ ⪰ M₂` on `elems`. -/
  rel : Finset ((A ≃. B) × (A ≃. B))

/-- Algorithm for constructing `(I(ℳ_G), ≤)` (Theorem 8, `main.tex:172-177`):
1. Run `manOptimalAlg I` to obtain `M₀` (or detect no super-stable matching exists).
2. Run Algorithm 1 (`manOptimalEdgeAlg I m w`) for every `(m, w) ∈ I.edgeFinset`.
3. Include `M₀` if `(I.pSet M₀).Nonempty` (needed only when `M₀ = ∅` and `E ≠ ∅`).
4. Check pairwise man-dominance `I.Dominates M₁ M₂` on the resulting `≤ m` elements. -/
noncomputable def irreduciblePosetAlg (I : SMTIInstance A B) : IrreduciblePosetOutput A B := by
  classical
  exact match manOptimalAlg I with
  | none => ⟨∅, ∅⟩
  | some M₀ =>
    let fromEdges : Finset (A ≃. B) :=
      I.edgeFinset.biUnion fun e =>
        match I.manOptimalEdgeAlg e.1 e.2 with
        | none => ∅
        | some M => {M}
    let elems := if (I.pSet M₀).Nonempty then insert M₀ fromEdges else fromEdges
    let rel := (elems ×ˢ elems).filter fun p => I.Dominates p.1 p.2
    ⟨elems, rel⟩

/-- Elementary operation cost of `irreduciblePosetAlg I`:
- `manOptimalCost I` (`≤ 3 * m`) for `M₀`;
- `∑ e ∈ I.edgeFinset, I.manOptimalEdgeCost e.1 e.2` (`≤ 7 * m^2`) for all `m` runs of Algorithm 1;
- `I.numEdges` (`m`) to check `(I.pSet M₀).Nonempty`;
- `(elems.card)^2 * |A|` (`≤ m^2 * n`) to test pairwise dominance over all pairs in `elems`. -/
noncomputable def irreduciblePosetCost (I : SMTIInstance A B) : ℕ :=
  manOptimalCost I +
  (∑ e ∈ I.edgeFinset, I.manOptimalEdgeCost e.1 e.2) +
  I.numEdges +
  (I.irreduciblePosetAlg.elems.card ^ 2) * Fintype.card A

/-- Cardinality bound `|(I.irreduciblePosetAlg).elems| ≤ I.numEdges` (`main.tex:176`). -/
theorem card_irreduciblePosetAlg_elems_le (I : SMTIInstance A B) :
    I.irreduciblePosetAlg.elems.card ≤ I.numEdges := by
  classical
  unfold irreduciblePosetAlg
  cases hM₀ : manOptimalAlg I with
  | none => simp
  | some M₀ =>
    dsimp only
    have hM₀opt := (manOptimalAlg_spec I).1 M₀ hM₀
    let fromEdges : Finset (A ≃. B) :=
      I.edgeFinset.biUnion fun e =>
        match I.manOptimalEdgeAlg e.1 e.2 with
        | none => ∅
        | some M => {M}
    have hfrom_le : fromEdges.card ≤ I.numEdges := by
      let g : A × B → Finset (A ≃. B) := fun e =>
        match I.manOptimalEdgeAlg e.1 e.2 with
        | none => ∅
        | some M => {M}
      calc fromEdges.card
          ≤ ∑ e ∈ I.edgeFinset, (g e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ I.edgeFinset, 1 := Finset.sum_le_sum fun e _ => by
              dsimp only [g]; cases I.manOptimalEdgeAlg e.1 e.2 <;> simp
        _ = I.numEdges := by simp [numEdges_eq_card_edgeFinset]
    split_ifs with hne
    · by_cases hmatched : ∃ m w, M₀ m = some w
      · obtain ⟨m, w, hmw⟩ := hmatched
        have he : (m, w) ∈ I.edgeFinset := I.mem_edgeFinset.2 (hM₀opt.1.1 m w hmw)
        have hM₀_in : M₀ ∈ fromEdges := by
          refine Finset.mem_biUnion.2 ⟨(m, w), he, ?_⟩
          cases halg : I.manOptimalEdgeAlg m w with
          | none => exact False.elim ((I.manOptimalEdgeAlg_spec m w).2 halg M₀ ⟨hM₀opt.1, hmw⟩)
          | some M₁ =>
            have hM₁ := (I.manOptimalEdgeAlg_spec m w).1 M₁ halg
            have heq : M₁ = M₀ := eq_of_dominates_antisymm hM₁.1 hM₀opt.1
              (hM₁.2.2 M₀ hM₀opt.1 hmw) (hM₀opt.2 M₁ hM₁.1)
            simp [heq]
        rw [Finset.insert_eq_of_mem hM₀_in]
        exact hfrom_le
      · push Not at hmatched
        have hfrom_empty : fromEdges = ∅ := by
          ext M
          simp only [Finset.notMem_empty, iff_false]
          intro hM
          obtain ⟨⟨m, w⟩, -, hM'⟩ := Finset.mem_biUnion.1 hM
          cases halg : I.manOptimalEdgeAlg m w with
          | none => simp [halg] at hM'
          | some M₁ =>
            have hM₁ := (I.manOptimalEdgeAlg_spec m w).1 M₁ halg
            have hsameA := same_matchedMen_of_isSuperStable hM₀opt.1 hM₁.1
            have hm_in : m ∈ matchedMen M₀ := hsameA ▸ mem_matchedMen.2 (by simp [hM₁.2.1])
            obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (mem_matchedMen.1 hm_in)
            exact hmatched m w' hw'
        obtain ⟨e, he⟩ := hne
        have he_edge : e ∈ I.edgeFinset := I.mem_edgeFinset.2 (mem_pSet.1 he).1
        have hpos : 1 ≤ I.numEdges := Finset.card_pos.2 ⟨e, he_edge⟩
        change (insert M₀ fromEdges).card ≤ I.numEdges
        rw [hfrom_empty]
        simpa using hpos
    · exact hfrom_le

/-- Exact polynomial operation bound for `irreduciblePosetAlg I`:
at most `4 * m + 7 * m^2 + n * m^2` elementary operations. -/
theorem irreduciblePosetCost_le (I : SMTIInstance A B) :
    I.irreduciblePosetCost ≤
      4 * I.numEdges + 7 * I.numEdges ^ 2 + numVertices (A := A) (B := B) * I.numEdges ^ 2 := by
  have h1 := manOptimalAlg_cost_le I
  have h2 : ∑ e ∈ I.edgeFinset, I.manOptimalEdgeCost e.1 e.2 ≤ 7 * I.numEdges ^ 2 := by
    calc ∑ e ∈ I.edgeFinset, I.manOptimalEdgeCost e.1 e.2
        ≤ ∑ _e ∈ I.edgeFinset, 7 * I.numEdges :=
          Finset.sum_le_sum fun e _ => I.manOptimalEdgeCost_le e.1 e.2
      _ = I.numEdges * (7 * I.numEdges) := by simp [numEdges_eq_card_edgeFinset]
      _ = 7 * I.numEdges ^ 2 := by ring
  have h3 := I.card_irreduciblePosetAlg_elems_le
  have h4 : I.irreduciblePosetAlg.elems.card ^ 2 ≤ I.numEdges ^ 2 := Nat.pow_le_pow_left h3 2
  have h5 : Fintype.card A ≤ numVertices (A := A) (B := B) := by
    rw [numVertices_eq_add_card]; omega
  have h6 : I.irreduciblePosetAlg.elems.card ^ 2 * Fintype.card A ≤
      I.numEdges ^ 2 * numVertices (A := A) (B := B) :=
    Nat.mul_le_mul h4 h5
  unfold irreduciblePosetCost
  nlinarith

/-- **Theorem 8 (Correctness, `main.tex:172-177`)**:
when `I` admits a super-stable matching, `irreduciblePosetAlg I` computes the exact set
`I(ℳ_G)` of irreducible super-stable matchings (whose `P`-sets equal
`(I.pSetRing hne).irreducibles`) together with their exact dominance partial order `≤`. -/
theorem irreduciblePosetAlg_spec [DecidableEq A] [DecidableEq B] (I : SMTIInstance A B)
    (hne : ∃ M, I.IsSuperStable M) :
    (∀ M ∈ I.irreduciblePosetAlg.elems, I.IsSuperStable M) ∧
    I.irreduciblePosetAlg.elems.image I.pSet = (I.pSetRing hne).irreducibles ∧
    (∀ M₁ M₂, (M₁, M₂) ∈ I.irreduciblePosetAlg.rel ↔
      M₁ ∈ I.irreduciblePosetAlg.elems ∧ M₂ ∈ I.irreduciblePosetAlg.elems ∧ I.Dominates M₁ M₂) := by
  classical
  cases hM₀ : manOptimalAlg I with
  | none =>
    obtain ⟨M, hM⟩ := hne
    exact False.elim ((manOptimalAlg_spec I).2 hM₀ M hM)
  | some M₀ =>
    have hM₀opt := (manOptimalAlg_spec I).1 M₀ hM₀
    have hbot : I.pSet M₀ = (I.pSetRing hne).botElem := pSet_manOptimal_eq_botElem hM₀opt
    have heq_alg : I.irreduciblePosetAlg =
        let fromEdges : Finset (A ≃. B) :=
          I.edgeFinset.biUnion fun e =>
            match I.manOptimalEdgeAlg e.1 e.2 with
            | none => ∅
            | some M => {M}
        let elems := if (I.pSet M₀).Nonempty then insert M₀ fromEdges else fromEdges
        ⟨elems, (elems ×ˢ elems).filter fun p => I.Dominates p.1 p.2⟩ := by
      unfold irreduciblePosetAlg; rw [hM₀]
    have hmem_elems_st : ∀ M ∈ I.irreduciblePosetAlg.elems, I.IsSuperStable M := by
      intro M hM
      rw [heq_alg] at hM
      dsimp only at hM
      have hfrom_st : ∀ N ∈ I.edgeFinset.biUnion (fun e =>
          match I.manOptimalEdgeAlg e.1 e.2 with | none => ∅ | some K => {K}),
          I.IsSuperStable N := by
        intro N hN
        obtain ⟨⟨m, w⟩, -, hN'⟩ := Finset.mem_biUnion.1 hN
        cases halg : I.manOptimalEdgeAlg m w with
        | none => simp [halg] at hN'
        | some K =>
          rw [halg] at hN'
          rw [Finset.mem_singleton.1 hN']
          exact ((I.manOptimalEdgeAlg_spec m w).1 K halg).1
      split_ifs at hM with hne0
      · rcases Finset.mem_insert.1 hM with rfl | hM'
        · exact hM₀opt.1
        · exact hfrom_st M hM'
      · exact hfrom_st M hM
    refine ⟨hmem_elems_st, ?_, fun M₁ M₂ => by
      rw [heq_alg]; simp only [Finset.mem_filter, Finset.mem_product]; tauto⟩
    ext s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨M, hM, rfl⟩
      rw [heq_alg] at hM
      dsimp only at hM
      have hfrom_irred : ∀ N ∈ I.edgeFinset.biUnion (fun e =>
          match I.manOptimalEdgeAlg e.1 e.2 with | none => ∅ | some K => {K}),
          I.pSet N ∈ (I.pSetRing hne).irreducibles := by
        intro N hN
        obtain ⟨⟨m, w⟩, -, hN'⟩ := Finset.mem_biUnion.1 hN
        cases halg : I.manOptimalEdgeAlg m w with
        | none => simp [halg] at hN'
        | some K =>
          rw [halg] at hN'
          rw [Finset.mem_singleton.1 hN']
          exact pSet_manOptimalEdgeMatching_mem_irreducibles
            ((I.manOptimalEdgeAlg_spec m w).1 K halg)
      split_ifs at hM with hne0
      · rcases Finset.mem_insert.1 hM with rfl | hM'
        · obtain ⟨e, he⟩ := hne0
          have he_bot : e ∈ (I.pSetRing hne).botElem := hbot ▸ he
          have ha : ((I.pSetRing hne).containing e).Nonempty :=
            ⟨(I.pSetRing hne).botElem,
              (I.pSetRing hne).mem_containing.2 ⟨(I.pSetRing hne).botElem_mem, he_bot⟩⟩
          have hmin : I.pSet M = (I.pSetRing hne).minContaining e ha := by
            rw [hbot]
            exact Finset.Subset.antisymm
              ((I.pSetRing hne).botElem_subset ((I.pSetRing hne).minContaining_mem e ha))
              ((I.pSetRing hne).minContaining_subset ha (I.pSetRing hne).botElem_mem he_bot)
          exact (I.pSetRing hne).mem_irreducibles_iff.2 ⟨e, ha, hmin⟩
        · exact hfrom_irred M hM'
      · exact hfrom_irred M hM
    · intro hs
      by_cases hs_bot : s = (I.pSetRing hne).botElem
      · subst hs_bot
        obtain ⟨e, ha, hmin⟩ := (I.pSetRing hne).mem_irreducibles_iff.1 hs
        have hne0 : (I.pSet M₀).Nonempty :=
          ⟨e, hbot.symm ▸ hmin.symm ▸ (I.pSetRing hne).mem_minContaining e ha⟩
        refine ⟨M₀, ?_, hbot⟩
        rw [heq_alg]; dsimp only; rw [ite_eq_left hne0]; exact Finset.mem_insert_self _ _
      · have hsJ : s ∈ (I.pSetRing hne).joinIrreducibles :=
          (I.pSetRing hne).mem_joinIrreducibles_iff.2 ⟨hs, hs_bot⟩
        obtain ⟨m, w, M, hadj, hMopt, hMpSet⟩ :=
          exists_manOptimalEdgeMatching_of_mem_joinIrreducibles hsJ
        cases halg : I.manOptimalEdgeAlg m w with
        | none => exact False.elim ((I.manOptimalEdgeAlg_spec m w).2 halg M ⟨hMopt.1, hMopt.2.1⟩)
        | some K =>
          have hKopt := (I.manOptimalEdgeAlg_spec m w).1 K halg
          have hKM : K = M := eq_of_dominates_antisymm hKopt.1 hMopt.1
            (hKopt.2.2 M hMopt.1 hMopt.2.1) (hMopt.2.2 K hKopt.1 hKopt.2.1)
          refine ⟨K, ?_, hKM ▸ hMpSet⟩
          have hK_from : K ∈ I.edgeFinset.biUnion (fun e =>
              match I.manOptimalEdgeAlg e.1 e.2 with | none => ∅ | some L => {L}) :=
            Finset.mem_biUnion.2 ⟨(m, w), I.mem_edgeFinset.2 hadj,
              by rw [halg]; exact Finset.mem_singleton_self K⟩
          rw [heq_alg]; dsimp only
          split_ifs
          · exact Finset.mem_insert_of_mem hK_from
          · exact hK_from

/-- **Theorem 8 (Running Time, `main.tex:172-177`)**:
across all finite SMTI instances of arbitrary dimensions `(nA, nB)`, constructing `(I(ℳ_G), ≤)`
takes $O(n m^2)$ operations where `n = |V|` and `m = |E|`. -/
theorem irreduciblePosetCost_isBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ) ^ 2)
      (fun x : Σ p : ℕ × ℕ, SMTIInstance (Fin p.1) (Fin p.2) =>
        (numVertices (A := Fin x.1.1) (B := Fin x.1.2), x.2.numEdges))
      (fun x => x.2.irreduciblePosetCost) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ => 4 * p.2 + 7 * p.2 ^ 2 + p.1 * p.2 ^ 2) ?_ ?_
    (fun x => x.2.irreduciblePosetCost_le)
  · intro p q ⟨h1, h2⟩
    have hsq : p.2 ^ 2 ≤ q.2 ^ 2 := Nat.pow_le_pow_left h2 2
    have hmul : p.1 * p.2 ^ 2 ≤ q.1 * q.2 ^ 2 := Nat.mul_le_mul h1 hsq
    dsimp only
    omega
  · refine Asymptotics.IsBigO.of_bound 12 ?_
    filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ))] with p hp
    have h1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
    have h2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith [sq_nonneg (p.2 : ℝ)]

end IrreduciblePoset

end SMTIInstance

end Papers.arxiv_2105_09602
