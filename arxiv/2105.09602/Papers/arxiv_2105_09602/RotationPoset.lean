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

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2105_09602.Rotations

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rotation Poset Construction Algorithm in $O(mn)$ (Section 4.3, Theorem 18)

This module formalizes the $O(mn)$ rotation-poset construction algorithm of Hu and Garg
(`arXiv:2105.09602`, Section 4.3, Theorem 18, `main.tex:311-321`), combining Algorithm 2 with the
$O(m)$ edge-labeling scan to construct `(D(ℳ_G), E)` whose transitive closure equals `(D(ℳ_G), ≺)`.

## Main definitions

* `SMTIInstance.RotationPosetOutput`: rotations list and generating precedence edges `E = E₁ ∪ E₂`.
* `SMTIInstance.buildRotEdgesFromSeq`: $O(m)$ Type 1 and tie-aware Type 2 labeling pass.
* `SMTIInstance.buildRotationPoset`, `SMTIInstance.buildRotationPosetCost`: full $O(mn)$ algorithm
  and its elementary-operation cost.

## Main results

* `SMTIInstance.buildRotationPoset_spec`, `SMTIInstance.buildRotationPosetCost_le`,
  `SMTIInstance.buildRotationPosetCost_isBigO` (**Theorem 18**, `main.tex:316-321`).
-/

public section

namespace Papers.arxiv_2105_09602

namespace SMTIInstance

section AlgorithmAndTheorem18

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Output of the $O(mn)$ rotation-poset construction algorithm (Theorem 18, `main.tex:316-321`):
the list of rotations (minimal differences) `D(ℳ_G)` and the generating directed edge set
`E = E₁ ∪ E₂` whose transitive closure is `(D(ℳ_G), ≺)`. -/
@[ext]
structure RotationPosetOutput (A B : Type*) where
  /-- List of all minimal differences `D(ℳ_G)` in the order produced by Algorithm 2. -/
  rotations : List (Finset (A × B))
  /-- Exact directed precedence graph edges `E = E₁ ∪ E₂` on `rotations`. -/
  edges : Finset (Finset (A × B) × Finset (A × B))

/-- Exact $O(m)$ edge-labeling construction from a maximal sequence `L` of super-stable matchings
(`main.tex:311`): scans each edge `(m, w) ∈ E` once for Type 1 labels (`rotPlusOf`, `rotMinusOf`)
and once for Type 2 labels (`rotBelowOf`, `rotAboveOf`), emitting `≤ 2 * m` edges in `E₁ ∪ E₂`. -/
noncomputable def buildRotEdgesFromSeq (I : SMTIInstance A B) (L : List (A ≃. B)) :
    Finset (Finset (A × B) × Finset (A × B)) := by
  classical
  let stepDiff (j : Fin (L.length - 1)) : Finset (A × B) :=
    I.pSet (L[j.1 + 1]'(by omega)) \ I.pSet (L[j.1]'(by omega))
  let rotPlusOf (e : A × B) : Option (Fin (L.length - 1)) :=
    if h : ∃ j : Fin (L.length - 1),
        (L[j.1 + 1]'(by omega)) e.1 = some e.2 ∧ (L[j.1]'(by omega)) e.1 ≠ some e.2 then
      some h.choose
    else none
  let rotMinusOf (e : A × B) : Option (Fin (L.length - 1)) :=
    if h : ∃ j : Fin (L.length - 1),
        (L[j.1]'(by omega)) e.1 = some e.2 ∧ (L[j.1 + 1]'(by omega)) e.1 ≠ some e.2 then
      some h.choose
    else none
  let rotBelowOf (e : A × B) : Option (Fin (L.length - 1)) :=
    if h : ∃ j : Fin (L.length - 1),
        e ∈ stepDiff j ∧
        ¬ ((L[j.1 + 1]'(by omega)) e.1 = some e.2 ∧ (L[j.1]'(by omega)) e.1 ≠ some e.2) then
      some h.choose
    else none
  let rotAboveOf (e : A × B) : Option (Fin (L.length - 1)) :=
    if h : ∃ j : Fin (L.length - 1),
        ∃ m₁ m₂, (L[j.1]'(by omega)) m₁ = some e.2 ∧ (L[j.1 + 1]'(by omega)) m₁ ≠ some e.2 ∧
          (L[j.1 + 1]'(by omega)) m₂ = some e.2 ∧ (L[j.1]'(by omega)) m₂ ≠ some e.2 ∧
          I.WomanWeakPref e.2 e.1 m₁ ∧ I.WomanPref e.2 m₂ e.1 then
      some h.choose
    else none
  let edges1 : Finset (Finset (A × B) × Finset (A × B)) :=
    I.edgeFinset.biUnion fun e =>
      match rotPlusOf e, rotMinusOf e with
      | some j', some j => {(stepDiff j', stepDiff j)}
      | _, _ => ∅
  let edges2 : Finset (Finset (A × B) × Finset (A × B)) :=
    I.edgeFinset.biUnion fun e =>
      match rotAboveOf e, rotBelowOf e with
      | some j', some j => if j' ≠ j then {(stepDiff j', stepDiff j)} else ∅
      | _, _ => ∅
  exact edges1 ∪ edges2

/-- Full $O(mn)$ rotation-poset algorithm (Section 4.3, Theorem 18, `main.tex:316-321`):
runs Algorithm 2 (`computeMaximalSequence`) and builds `(D(ℳ_G), E)` via `buildRotEdgesFromSeq`. -/
noncomputable def buildRotationPoset (I : SMTIInstance A B) : Option (RotationPosetOutput A B) :=
  match I.computeMaximalSequence with
  | none => none
  | some L => some ⟨RingOfSets.chainDiffList (L.map I.pSet), I.buildRotEdgesFromSeq L⟩

omit [DecidableEq A] [DecidableEq B] in
/-- Exact elementary-operation cost of `buildRotationPoset`:
Algorithm 2 (`seqAlgCost I`) plus `6 * I.numEdges` (`O(m)` for Type 1 and Type 2 labeling and
edge emission over `I.edgeFinset`). -/
noncomputable def buildRotationPosetCost (I : SMTIInstance A B) : ℕ :=
  I.seqAlgCost + 6 * I.numEdges

/-- **Theorem 18 (Correctness, `main.tex:316-321`)**:
when `I` admits a super-stable matching, `buildRotationPoset I = some out` computes:
1. the exact set of rotations `out.rotations.toFinset = (I.pSetRing hne).minimalDifferences`,
2. at most `2 * I.numEdges` generating edges `out.edges` (with both endpoints in `D(ℳ_G)`), and
3. the transitive closure of `out.edges` equals `RingOfSets.DiffPrec` (`≺`) on `D(ℳ_G)`.
When `I` admits no super-stable matching, `buildRotationPoset I = none`. -/
theorem buildRotationPoset_spec (I : SMTIInstance A B) :
    (∀ hne : ∃ M, I.IsSuperStable M, ∃ out, I.buildRotationPoset = some out ∧
      out.rotations.toFinset = (I.pSetRing hne).minimalDifferences ∧
      out.edges.card ≤ 2 * I.numEdges ∧
      (∀ D₁ D₂ : (I.pSetRing hne).MinimalDiff,
        (D₁.val, D₂.val) ∈ out.edges ↔ I.RotEdge hne D₁ D₂) ∧
      (∀ D₁ D₂ : (I.pSetRing hne).MinimalDiff,
        Relation.TransGen (fun x y => (x, y) ∈ out.edges) D₁.val D₂.val ↔
          (I.pSetRing hne).DiffPrec D₁.val D₂.val)) ∧
    (I.buildRotationPoset = none → ∀ M, ¬ I.IsSuperStable M) := by
  classical
  constructor
  · intro hne
    obtain ⟨L, hLalg, hLmax⟩ := I.computeMaximalSequence_isMaximalChain hne
    obtain ⟨hLne, -, -, hLst, hLstep⟩ := (I.computeMaximalSequence_spec).1 L hLalg
    -- First establish the 1-to-1 edge equivalence `(D₁.val, D₂.val) ∈ buildRotEdgesFromSeq I L ↔
    -- RotEdge`.
    have hedge_iff : ∀ D₁ D₂ : (I.pSetRing hne).MinimalDiff,
        (D₁.val, D₂.val) ∈ I.buildRotEdgesFromSeq L ↔ I.RotEdge hne D₁ D₂ := by
      have hstep_inj : ∀ j₁ j₂ : Fin (L.length - 1),
          I.pSet (L[j₁.1 + 1]'(by omega)) \ I.pSet (L[j₁.1]'(by omega)) =
          I.pSet (L[j₂.1 + 1]'(by omega)) \ I.pSet (L[j₂.1]'(by omega)) → j₁ = j₂ := by
        intro j₁ j₂ heq
        have hnodup := (I.pSetRing hne).chainDiffList_nodup_of_saturatedChain hLmax.1
        have hlen := RingOfSets.length_chainDiffList (L.map I.pSet)
        rw [List.length_map] at hlen
        have h1 := RingOfSets.getElem_chainDiffList (L.map I.pSet) j₁.1 (by omega)
        have h2 := RingOfSets.getElem_chainDiffList (L.map I.pSet) j₂.1 (by omega)
        simp only [List.getElem_map] at h1 h2
        have hidx := (List.nodup_iff_injective_getElem.1 hnodup)
          (a₁ := ⟨j₁.1, by omega⟩) (a₂ := ⟨j₂.1, by omega⟩) (h1.trans (heq.trans h2.symm))
        exact Fin.ext (by simpa using congrArg Fin.val hidx)
      have hL_mono : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < L.length),
          I.Dominates (L[a]'(by omega)) (L[b]'hb) := by
        intro a b hab hb
        have hsub := (I.pSetRing hne).saturatedChain_mono hLmax.1 hab
          (by rw [List.length_map]; omega)
        simp only [List.getElem_map] at hsub
        exact (pSet_subset_iff_dominates (hLst _ (List.getElem_mem ..))
          (hLst _ (List.getElem_mem ..))).1 hsub
      have huniq_plus : ∀ (e : A × B) (j₁ j₂ : Fin (L.length - 1)),
          ((L[j₁.1 + 1]'(by omega)) e.1 = some e.2 ∧ (L[j₁.1]'(by omega)) e.1 ≠ some e.2) →
          ((L[j₂.1 + 1]'(by omega)) e.1 = some e.2 ∧ (L[j₂.1]'(by omega)) e.1 ≠ some e.2) →
          j₁ = j₂ := by
        intro ⟨m, w⟩ j₁ j₂ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
        by_contra hne_j
        wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
        · exact this j₂ j₁ h2a h2b h1a h1b (Ne.symm hne_j) (by omega)
        have hdom1 := hL_mono (show j₁.1 + 1 ≤ j₂.1 by omega) (by omega) m
        have hdom2 := (hLstep j₂.1 (by omega)).2.2.1.1 m
        cases hL2 : (L[j₂.1]'(by omega)) m with
        | none =>
          have hsame := same_matchedMen_of_isSuperStable (hLstep j₂.1 (by omega)).1
            (hLstep j₂.1 (by omega)).2.1
          have hmem : m ∈ matchedMen (L[j₂.1 + 1]'(by omega)) := by simp [h2a]
          rw [← hsame] at hmem; simp [hL2] at hmem
        | some w' =>
          rw [h1a, hL2] at hdom1; rw [hL2, h2a] at hdom2
          have heq_w : w' = w := eq_of_manIndiff_isSuperStable (hLstep j₂.1 (by omega)).1
            (hLstep j₂.1 (by omega)).2.1 hL2 h2a (le_antisymm hdom2 hdom1)
          exact h2b (hL2.trans (congrArg some heq_w))
      have huniq_minus : ∀ (e : A × B) (j₁ j₂ : Fin (L.length - 1)),
          ((L[j₁.1]'(by omega)) e.1 = some e.2 ∧ (L[j₁.1 + 1]'(by omega)) e.1 ≠ some e.2) →
          ((L[j₂.1]'(by omega)) e.1 = some e.2 ∧ (L[j₂.1 + 1]'(by omega)) e.1 ≠ some e.2) →
          j₁ = j₂ := by
        intro ⟨m, w⟩ j₁ j₂ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
        by_contra hne_j
        wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
        · exact this j₂ j₁ h2a h2b h1a h1b (Ne.symm hne_j) (by omega)
        have hdom1 := (hLstep j₁.1 (by omega)).2.2.1.1 m
        have hdom2 := hL_mono (show j₁.1 + 1 ≤ j₂.1 by omega) (by omega) m
        cases hL1 : (L[j₁.1 + 1]'(by omega)) m with
        | none =>
          have hsame := same_matchedMen_of_isSuperStable (hLstep j₁.1 (by omega)).1
            (hLstep j₁.1 (by omega)).2.1
          have hmem : m ∈ matchedMen (L[j₁.1]'(by omega)) := by simp [h1a]
          rw [hsame] at hmem; simp [hL1] at hmem
        | some w' =>
          rw [h1a, hL1] at hdom1; rw [hL1, h2a] at hdom2
          have heq_w : w' = w := eq_of_manIndiff_isSuperStable (hLstep j₁.1 (by omega)).2.1
            (hLstep j₁.1 (by omega)).1 hL1 h1a (le_antisymm hdom2 hdom1)
          exact h1b (hL1.trans (congrArg some heq_w))
      have huniq_below : ∀ (e : A × B) (j₁ j₂ : Fin (L.length - 1)),
          e ∈ I.pSet (L[j₁.1 + 1]'(by omega)) \ I.pSet (L[j₁.1]'(by omega)) →
          e ∈ I.pSet (L[j₂.1 + 1]'(by omega)) \ I.pSet (L[j₂.1]'(by omega)) → j₁ = j₂ := by
        intro e j₁ j₂ h1 h2
        by_contra hne_j
        wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
        · exact this j₂ j₁ h2 h1 (Ne.symm hne_j) (by omega)
        have hsub := (pSet_subset_iff_dominates (hLst _ (List.getElem_mem ..))
          (hLst _ (List.getElem_mem ..))).2 (hL_mono (show j₁.1 + 1 ≤ j₂.1 by omega) (by omega))
        exact (Finset.mem_sdiff.1 h2).2 (hsub (Finset.mem_sdiff.1 h1).1)
      have huniq_above : ∀ (e : A × B) (j₁ j₂ : Fin (L.length - 1)),
          (∃ m₁ m₂, (L[j₁.1]'(by omega)) m₁ = some e.2 ∧ (L[j₁.1 + 1]'(by omega)) m₁ ≠ some e.2 ∧
            (L[j₁.1 + 1]'(by omega)) m₂ = some e.2 ∧ (L[j₁.1]'(by omega)) m₂ ≠ some e.2 ∧
            I.WomanWeakPref e.2 e.1 m₁ ∧ I.WomanPref e.2 m₂ e.1) →
          (∃ m₁ m₂, (L[j₂.1]'(by omega)) m₁ = some e.2 ∧ (L[j₂.1 + 1]'(by omega)) m₁ ≠ some e.2 ∧
            (L[j₂.1 + 1]'(by omega)) m₂ = some e.2 ∧ (L[j₂.1]'(by omega)) m₂ ≠ some e.2 ∧
            I.WomanWeakPref e.2 e.1 m₁ ∧ I.WomanPref e.2 m₂ e.1) → j₁ = j₂ := by
        rintro ⟨m, w⟩ j₁ j₂ ⟨a₁, a₂, ha1, ha1n, ha2, ha2n, ha_le, ha_lt⟩
          ⟨b₁, b₂, hb1, hb1n, hb2, hb2n, hb_le, hb_lt⟩
        by_contra hne_j
        wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂ a₁ a₂ b₁ b₂
        · exact this j₂ j₁ b₁ b₂ hb1 hb1n hb2 hb2n hb_le hb_lt
            a₁ a₂ ha1 ha1n ha2 ha2n ha_le ha_lt (Ne.symm hne_j) (by omega)
        have hw_dom := womanOptWeakPref_of_dominates (hLst _ (List.getElem_mem ..))
          (hLst _ (List.getElem_mem ..)) (hL_mono (show j₁.1 + 1 ≤ j₂.1 by omega) (by omega)) w
        rw [(L[j₁.1 + 1]'(by omega)).eq_some_iff.2 ha2,
          (L[j₂.1]'(by omega)).eq_some_iff.2 hb1] at hw_dom
        have h1 : I.womanRank w b₁ ≤ I.womanRank w a₂ := hw_dom
        have h2 : I.womanRank w m ≤ I.womanRank w b₁ := hb_le
        have h3 : I.womanRank w a₂ < I.womanRank w m := ha_lt
        omega
      have hD_idx : ∀ D : (I.pSetRing hne).MinimalDiff,
          ∃ j : Fin (L.length - 1),
            I.pSet (L[j.1 + 1]'(by omega)) \ I.pSet (L[j.1]'(by omega)) = D.val := by
        intro D
        obtain ⟨hi, hdiff⟩ := idxOf_minimalDiff_spec hLmax D
        rw [List.length_map] at hi
        refine ⟨⟨(RingOfSets.chainDiffList (L.map I.pSet)).idxOf D.val, by omega⟩, ?_⟩
        simpa using hdiff
      intro D₁ D₂
      obtain ⟨j₁, hj₁⟩ := hD_idx D₁
      obtain ⟨j₂, hj₂⟩ := hD_idx D₂
      unfold buildRotEdgesFromSeq
      simp only [Finset.mem_union, Finset.mem_biUnion, I.mem_edgeFinset]
      constructor
      · rintro (⟨⟨m, w⟩, hadj, hm1⟩ | ⟨⟨m, w⟩, hadj, hm2⟩)
        · left
          split_ifs at hm1 with hP hM
          · obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_singleton.1 hm1)
            have hj1' : hP.choose = j₁ := hstep_inj _ _ (h1.symm.trans hj₁.symm)
            have hj2' : hM.choose = j₂ := hstep_inj _ _ (h2.symm.trans hj₂.symm)
            exact ⟨m, w, (mem_rotPlus_iff (hLstep j₁.1 (by omega)) hj₁).2 (hj1' ▸ hP.choose_spec),
              (mem_rotMinus_iff (hLstep j₂.1 (by omega)) hj₂).2 (hj2' ▸ hM.choose_spec)⟩
          · simp at hm1
          · simp at hm1
          · simp at hm1
        · right
          split_ifs at hm2 with hA hB
          · dsimp only at hm2
            split_ifs at hm2 with hne_ab
            · obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_singleton.1 hm2)
              have hj1' : hA.choose = j₁ := hstep_inj _ _ (h1.symm.trans hj₁.symm)
              have hj2' : hB.choose = j₂ := hstep_inj _ _ (h2.symm.trans hj₂.symm)
              have hneD : D₁ ≠ D₂ := fun heq => hne_ab (by
                rw [hj1', hj2']
                exact hstep_inj _ _
                  (hj₁.trans ((congrArg RingOfSets.MinimalDiff.val heq).trans hj₂.symm)))
              obtain ⟨hmw_b, hnot_p⟩ := hj2' ▸ hB.choose_spec
              obtain ⟨m₁, m₂, h1a, h1b, h2a, h2b, hwl, hwt⟩ := hj1' ▸ hA.choose_spec
              exact ⟨hneD, m, w, hj₂ ▸ hmw_b,
                fun hp => hnot_p ((mem_rotPlus_iff (hLstep j₂.1 (by omega)) hj₂).1 hp),
                m₁, m₂, (mem_rotMinus_iff (hLstep j₁.1 (by omega)) hj₁).2 ⟨h1a, h1b⟩,
                (mem_rotPlus_iff (hLstep j₁.1 (by omega)) hj₁).2 ⟨h2a, h2b⟩, hwl, hwt⟩
            · simp at hm2
          · simp at hm2
          · simp at hm2
          · simp at hm2
      · rintro (⟨m, w, hP, hM⟩ | ⟨hneD, m, w, hmwD, hnotP, m₁, m₂, hm1, hm2, hwl, hwt⟩)
        · left
          obtain ⟨hP1, hP2⟩ := (mem_rotPlus_iff (hLstep j₁.1 (by omega)) hj₁).1 hP
          obtain ⟨hM1, hM2⟩ := (mem_rotMinus_iff (hLstep j₂.1 (by omega)) hj₂).1 hM
          refine ⟨(m, w), (hLstep j₁.1 (by omega)).2.1.1 m w hP1, ?_⟩
          have hexP : ∃ j : Fin (L.length - 1),
              (L[j.1 + 1]'(by omega)) m = some w ∧ (L[j.1]'(by omega)) m ≠ some w := ⟨j₁, hP1, hP2⟩
          have hexM : ∃ j : Fin (L.length - 1),
              (L[j.1]'(by omega)) m = some w ∧ (L[j.1 + 1]'(by omega)) m ≠ some w := ⟨j₂, hM1, hM2⟩
          simp only [dite_eq_left hexP, dite_eq_left hexM, Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨by rw [huniq_plus (m, w) hexP.choose j₁ hexP.choose_spec ⟨hP1, hP2⟩, hj₁],
                 by rw [huniq_minus (m, w) hexM.choose j₂ hexM.choose_spec ⟨hM1, hM2⟩, hj₂]⟩
        · right
          obtain ⟨h1a, h1b⟩ := (mem_rotMinus_iff (hLstep j₁.1 (by omega)) hj₁).1 hm1
          obtain ⟨h2a, h2b⟩ := (mem_rotPlus_iff (hLstep j₁.1 (by omega)) hj₁).1 hm2
          have hadj : I.adj m w := (mem_minimalDiff_val_iff D₂).1 hmwD |>.1
          refine ⟨(m, w), hadj, ?_⟩
          have hexA : ∃ j : Fin (L.length - 1), ∃ a₁ a₂,
              (L[j.1]'(by omega)) a₁ = some w ∧ (L[j.1 + 1]'(by omega)) a₁ ≠ some w ∧
              (L[j.1 + 1]'(by omega)) a₂ = some w ∧ (L[j.1]'(by omega)) a₂ ≠ some w ∧
              I.WomanWeakPref w m a₁ ∧ I.WomanPref w a₂ m :=
            ⟨j₁, m₁, m₂, h1a, h1b, h2a, h2b, hwl, hwt⟩
          have hexB : ∃ j : Fin (L.length - 1),
              (m, w) ∈ I.pSet (L[j.1 + 1]'(by omega)) \ I.pSet (L[j.1]'(by omega)) ∧
              ¬ ((L[j.1 + 1]'(by omega)) m = some w ∧ (L[j.1]'(by omega)) m ≠ some w) :=
            ⟨j₂, hj₂.symm ▸ hmwD,
              fun hp => hnotP ((mem_rotPlus_iff (hLstep j₂.1 (by omega)) hj₂).2 hp)⟩
          have hA_eq : hexA.choose = j₁ := huniq_above (m, w) hexA.choose j₁ hexA.choose_spec
            ⟨m₁, m₂, h1a, h1b, h2a, h2b, hwl, hwt⟩
          have hB_eq : hexB.choose = j₂ := huniq_below (m, w) hexB.choose j₂ hexB.choose_spec.1
            (hj₂.symm ▸ hmwD)
          have hne_j : hexA.choose ≠ hexB.choose := fun heq =>
            hneD (RingOfSets.MinimalDiff.ext (by rw [← hj₁, ← hj₂, ← hA_eq, ← hB_eq, heq]))
          simp only [dite_eq_left hexA, dite_eq_left hexB, ite_eq_left hne_j,
            Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨by rw [hA_eq, hj₁], by rw [hB_eq, hj₂]⟩
    refine ⟨⟨RingOfSets.chainDiffList (L.map I.pSet), I.buildRotEdgesFromSeq L⟩,
      by simp [buildRotationPoset, hLalg], ?_, ?_, hedge_iff, ?_⟩
    · -- `out.rotations.toFinset = minimalDifferences`.
      dsimp only
      ext D
      constructor
      · intro hD
        obtain ⟨i, hi, rfl⟩ := RingOfSets.mem_chainDiffList_iff.1 (List.mem_toFinset.1 hD)
        exact (I.pSetRing hne).mem_minimalDifferences_iff.2 ⟨_, _, hLmax.1.2.2 i hi, rfl⟩
      · intro hD
        obtain ⟨hi, hdiff⟩ := idxOf_minimalDiff_spec hLmax ⟨D, hD⟩
        exact List.mem_toFinset.2 (RingOfSets.mem_chainDiffList_iff.2 ⟨_, hi, hdiff⟩)
    · -- `out.edges.card ≤ 2 * I.numEdges`.
      unfold buildRotEdgesFromSeq
      dsimp only
      have h1 : ∀ f : A × B → Finset (Finset (A × B) × Finset (A × B)),
          (∀ e, (f e).card ≤ 1) → (I.edgeFinset.biUnion f).card ≤ I.numEdges := by
        intro f hf
        calc (I.edgeFinset.biUnion f).card
            ≤ ∑ e ∈ I.edgeFinset, (f e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ I.edgeFinset, 1 := Finset.sum_le_sum fun e _ => hf e
          _ = I.numEdges := by simp [numEdges_eq_card_edgeFinset]
      have hc1 := h1 (fun e => match (if h : ∃ j : Fin (L.length - 1),
          (L[j.1 + 1]'(by omega)) e.1 = some e.2 ∧ (L[j.1]'(by omega)) e.1 ≠ some e.2 then
            some h.choose else none), (if h : ∃ j : Fin (L.length - 1),
          (L[j.1]'(by omega)) e.1 = some e.2 ∧ (L[j.1 + 1]'(by omega)) e.1 ≠ some e.2 then
            some h.choose else none) with
        | some j', some j => {(I.pSet (L[j'.1 + 1]'(by omega)) \ I.pSet (L[j'.1]'(by omega)),
            I.pSet (L[j.1 + 1]'(by omega)) \ I.pSet (L[j.1]'(by omega)))}
        | _, _ => ∅) (fun e => by split <;> simp)
      have hc2 := h1 (fun e => match (if h : ∃ j : Fin (L.length - 1),
          ∃ m₁ m₂, (L[j.1]'(by omega)) m₁ = some e.2 ∧ (L[j.1 + 1]'(by omega)) m₁ ≠ some e.2 ∧
            (L[j.1 + 1]'(by omega)) m₂ = some e.2 ∧ (L[j.1]'(by omega)) m₂ ≠ some e.2 ∧
            I.WomanWeakPref e.2 e.1 m₁ ∧ I.WomanPref e.2 m₂ e.1 then some h.choose else none),
          (if h : ∃ j : Fin (L.length - 1),
            e ∈ I.pSet (L[j.1 + 1]'(by omega)) \ I.pSet (L[j.1]'(by omega)) ∧
            ¬ ((L[j.1 + 1]'(by omega)) e.1 = some e.2 ∧ (L[j.1]'(by omega)) e.1 ≠ some e.2) then
              some h.choose else none) with
        | some j', some j => if j' ≠ j then
            {(I.pSet (L[j'.1 + 1]'(by omega)) \ I.pSet (L[j'.1]'(by omega)),
              I.pSet (L[j.1 + 1]'(by omega)) \ I.pSet (L[j.1]'(by omega)))} else ∅
        | _, _ => ∅) (fun e => by split <;> [split_ifs <;> simp; simp])
      exact le_trans (Finset.card_union_le _ _) (by omega)
    · -- Transitive closure of `out.edges` equals `DiffPrec`!
      intro D₁ D₂
      have hedges_mem : ∀ x y, (x, y) ∈ I.buildRotEdgesFromSeq L →
          x ∈ (I.pSetRing hne).minimalDifferences ∧ y ∈ (I.pSetRing hne).minimalDifferences := by
        intro x y hxy
        have hstep_m : ∀ j : Fin (L.length - 1),
            I.pSet (L[j.1 + 1]'(by omega)) \ I.pSet (L[j.1]'(by omega)) ∈
              (I.pSetRing hne).minimalDifferences := fun j =>
          (I.pSetRing hne).mem_minimalDifferences_iff.2 ⟨I.pSet (L[j.1]'(by omega)),
            I.pSet (L[j.1 + 1]'(by omega)),
            (isCover_pSetRing_iff_isStrictSuccessor (hLst _ (List.getElem_mem ..))
              (hLst _ (List.getElem_mem ..))).2 (hLstep j.1 (by omega)), rfl⟩
        unfold buildRotEdgesFromSeq at hxy
        simp only [Finset.mem_union, Finset.mem_biUnion] at hxy
        rcases hxy with ⟨e, -, h1⟩ | ⟨e, -, h2⟩
        · split_ifs at h1 with hP hM
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 h1)
            exact ⟨hstep_m _, hstep_m _⟩
          · simp at h1
          · simp at h1
          · simp at h1
        · split_ifs at h2 with hA hB
          · dsimp only at h2
            split_ifs at h2 with hne_ab
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 h2)
              exact ⟨hstep_m _, hstep_m _⟩
            · simp at h2
          · simp at h2
          · simp at h2
          · simp at h2
      rw [← transGen_rotEdge_iff_diffPrec D₁ D₂]
      constructor
      · intro h
        have hlift : ∀ x y, Relation.TransGen (fun u v => (u, v) ∈ I.buildRotEdgesFromSeq L) x y →
            ∀ (hx : x ∈ (I.pSetRing hne).minimalDifferences)
              (hy : y ∈ (I.pSetRing hne).minimalDifferences),
            Relation.TransGen (I.RotEdge hne) ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y htr
          induction htr with
          | @single b he =>
            intro hx hb
            exact Relation.TransGen.single ((hedge_iff ⟨x, hx⟩ ⟨b, hb⟩).1 he)
          | @tail b c _ hbc ih =>
            intro hx hc
            have hb := (hedges_mem b c hbc).1
            exact (ih hx hb).tail ((hedge_iff ⟨b, hb⟩ ⟨c, hc⟩).1 hbc)
        exact hlift D₁.val D₂.val h D₁.mem D₂.mem
      · intro h
        induction h with
        | single he => exact Relation.TransGen.single ((hedge_iff _ _).2 he)
        | tail _ he ih => exact ih.tail ((hedge_iff _ _).2 he)
  · intro hnone M hM
    unfold buildRotationPoset at hnone
    cases hL : I.computeMaximalSequence with
    | none => exact (I.computeMaximalSequence_spec).2 hL M hM
    | some L => simp [hL] at hnone

omit [DecidableEq A] [DecidableEq B] in
/-- **Theorem 18 (Concrete Bound, `main.tex:316-321`)**:
`I.buildRotationPosetCost ≤ (17 * numVertices + 34) * I.numEdges`. -/
theorem buildRotationPosetCost_le (I : SMTIInstance A B) :
    I.buildRotationPosetCost ≤ (17 * numVertices (A := A) (B := B) + 34) * I.numEdges := by
  have hseq := I.seqAlgCost_le
  unfold buildRotationPosetCost
  have hlin : (17 * numVertices (A := A) (B := B) + 34) * I.numEdges =
      (17 * numVertices (A := A) (B := B) + 28) * I.numEdges + 6 * I.numEdges := by ring
  omega

/-- **Theorem 18 (Asymptotic $O(mn)$ Running Time, `main.tex:316-321`)**:
across all finite SMTI instances of arbitrary dimensions `(nA, nB)`, constructing the rotation
poset `(D(ℳ_G), ≺)` takes $O(mn)$ time where `n = |V|` and `m = |E|`. -/
theorem buildRotationPosetCost_isBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ))
      (fun x : Σ p : ℕ × ℕ, SMTIInstance (Fin p.1) (Fin p.2) =>
        (numVertices (A := Fin x.1.1) (B := Fin x.1.2), x.2.numEdges))
      (fun x => x.2.buildRotationPosetCost) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ => (17 * p.1 + 34) * p.2) ?_ ?_
    (fun x => x.2.buildRotationPosetCost_le)
  · intro p q ⟨h1, h2⟩
    exact Nat.mul_le_mul (by omega) h2
  · refine Asymptotics.IsBigO.of_bound 51 ?_
    filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ))] with p hp
    have h1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
    have h2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith

end AlgorithmAndTheorem18

end SMTIInstance

end Papers.arxiv_2105_09602
