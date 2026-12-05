module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Caraceni, Michael Fuchs,
   Guan-Ru Yu, "Bijections for Ranked Tree-Child Networks", arXiv:2105.10137 (v2),
   https://arxiv.org/abs/2105.10137 (Discrete Mathematics 345(9), 112944, 2022,
   https://doi.org/10.1016/j.disc.2022.112944). Original paper copyright (c) 2021-2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors or licensors is implied.
-/

public import Papers.arxiv_2105_10137.CanonicalNetworkIso

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Equivalence Between Bottom-Up Lineage Coordinates and Ranked Tree-Child Networks

This module establishes the canonical bijection between the inductive bottom-up planar
lineage-coordinate carrier `RtcnCoords ℓ` of Caraceni, Fuchs, and Yu (`arXiv:2105.10137v2`,
`Section 1` and `Section 3`) and the canonical DAG-based ranked tree-child phylogenetic network
carrier `PhylogeneticTree.RankedTreeChildNetwork ℓ` (`ℓ ≥ 2`), together with preservation of
reticulation and branching event counts, event profiles, binary-tree subtypes, recursive
extension operations, and the uniform probability measure `rtcMeasure`.

All definitions and theorems are proved unconditionally in Lean 4 under standard Lean axioms.

## Main declarations

- `canonicalRtcnToCoords`, `coordsEquivRtcn`, `rtcnEquivCoords`: canonical equivalences
  `RtcnCoords ℓ ≃ PhylogeneticTree.RankedTreeChildNetwork ℓ` and its inverse for `2 ≤ ℓ`.
- `forwardHistoryReticCount`, `card_isReticNode_eq_forwardHistoryReticCount`,
  `card_isReticNode_eq_numReticulations`: identification of the DAG reticulation vertex count
  with `numReticulations`.
- `canonicalNumReticulations`, `canonicalNumBranchingEvents`, `canonicalProfile`,
  `CanonicalRankedBinaryTree`, `coordsBinaryTreeEquivCanonical`, `canonicalBinaryTreeEquivCoords`,
  `canonicalExtStepEquiv`, `canonicalExtStepIccEquiv`, `canonicalCard_eq`: transported event
  counts, profiles, ranked binary tree equivalence, recursive extension step, and closed-form count.
- `rtcnCoordsMeasure`, `measurePreserving_coordsEquivRtcn`, `measurePreserving_rtcnEquivCoords`:
  measure-preserving transport between the uniform probability measure on `RtcnCoords ℓ` and
  `PhylogeneticTree.rtcMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2105_10137

open MeasureTheory PhylogeneticTree
open scoped Finset

/-! ### 0. Local Unfolding Lemmas for `ForwardHistory` Internals -/

private theorem srcRaw_eq (n : ℕ) (l : Lineage) :
    ForwardHistory.srcRaw n l =
      if hl : l.1 < n - 1 then
        match l.2 with
        | .b0 | .b1 => some (.branchNode ⟨l.1, hl⟩)
        | .o0 => some (.reticLeft ⟨l.1, hl⟩)
        | .o1 => some (.reticRight ⟨l.1, hl⟩)
        | .mid => some (.reticMid ⟨l.1, hl⟩)
      else none := rfl

private theorem rawEdge_root {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n) :
    h.rawEdge u .root = False := rfl

private theorem rawEdge_leaf {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n)
    (i : Fin n) :
    h.rawEdge u (.leaf i) = (ForwardHistory.srcRaw n (h.extLineages i) = some u) := rfl

private theorem rawEdge_branchNode {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n)
    (e : Fin (n - 1)) :
    h.rawEdge u (.branchNode e) =
      match h.events e with
      | .initBranch => u = .root
      | .branch p => ForwardHistory.srcRaw n p = some u
      | .retic _ _ => False := rfl

private theorem rawEdge_reticLeft {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n)
    (e : Fin (n - 1)) :
    h.rawEdge u (.reticLeft e) =
      match h.events e with
      | .retic p1 _ => ForwardHistory.srcRaw n p1 = some u
      | _ => False := rfl

private theorem rawEdge_reticRight {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n)
    (e : Fin (n - 1)) :
    h.rawEdge u (.reticRight e) =
      match h.events e with
      | .retic _ p2 => ForwardHistory.srcRaw n p2 = some u
      | _ => False := rfl

private theorem rawEdge_reticMid {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n)
    (e : Fin (n - 1)) :
    h.rawEdge u (.reticMid e) =
      ((h.events e).isRetic = true ∧ (u = .reticLeft e ∨ u = .reticRight e)) := rfl

private theorem consumes_root {n : ℕ} (h : ForwardHistory n) (l : Lineage)
    (hv : h.isValidVertex .root = true) :
    h.consumes l ⟨.root, hv⟩ = False := rfl

private theorem consumes_branchNode {n : ℕ} (h : ForwardHistory n) (l : Lineage)
    (e : Fin (n - 1)) (hv : h.isValidVertex (.branchNode e) = true) :
    h.consumes l ⟨.branchNode e, hv⟩ = (h.events e = .branch l) := rfl

private theorem consumes_reticLeft {n : ℕ} (h : ForwardHistory n) (l : Lineage)
    (e : Fin (n - 1)) (hv : h.isValidVertex (.reticLeft e) = true) :
    h.consumes l ⟨.reticLeft e, hv⟩ = (∃ p2, h.events e = .retic l p2) := rfl

private theorem consumes_reticRight {n : ℕ} (h : ForwardHistory n) (l : Lineage)
    (e : Fin (n - 1)) (hv : h.isValidVertex (.reticRight e) = true) :
    h.consumes l ⟨.reticRight e, hv⟩ = (∃ p1, h.events e = .retic p1 l) := rfl

private theorem consumes_reticMid {n : ℕ} (h : ForwardHistory n) (l : Lineage)
    (e : Fin (n - 1)) (hv : h.isValidVertex (.reticMid e) = true) :
    h.consumes l ⟨.reticMid e, hv⟩ = False := rfl

private theorem valid_reticMid {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    h.isValidVertex (.reticMid e) = (h.events e).isRetic := rfl

/-! ### 5. Canonical Equivalence Between `RtcnCoords` and `RankedTreeChildNetwork` -/

/-- Canonical map sending a ranked tree-child network `R : RankedTreeChildNetwork ℓ` to its
bottom-up planar lineage-coordinate representation `RtcnCoords ℓ`. -/
noncomputable def canonicalRtcnToCoords {ℓ : ℕ} : RankedTreeChildNetwork ℓ → RtcnCoords ℓ :=
  Quotient.lift forwardPairToRtcnCoords fun _ _ hxy ↦
    forwardPairToRtcnCoords_eq_of_rankedNetworkIso hxy

/-- Evaluation of `canonicalRtcnToCoords` on a quotient class representative. -/
@[simp, grind =]
theorem canonicalRtcnToCoords_mk {ℓ : ℕ} (x : ForwardHistory ℓ × Equiv.Perm (Fin ℓ)) :
    canonicalRtcnToCoords (Quotient.mk (rankedNetworkSetoid ℓ) x) = forwardPairToRtcnCoords x :=
  rfl

/-- `canonicalRtcnToCoords` is a left inverse to `RtcnCoords.toCanonicalRtcn`. -/
@[simp, grind =]
theorem canonicalRtcnToCoords_toCanonicalRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    canonicalRtcnToCoords (N.toCanonicalRtcn hℓ) = N :=
  forwardPairToRtcnCoords_toForwardPair hℓ N

/-- For `2 ≤ ℓ`, `RankedTreeChildNetwork ℓ` and `RtcnCoords ℓ` have the exact same cardinality. -/
theorem card_rankedTreeChildNetwork_eq_card_rtcnCoords {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Fintype.card (RankedTreeChildNetwork ℓ) = Fintype.card (RtcnCoords ℓ) := by
  apply Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) (ℓ - 1))
  rw [card_rankedTreeChildNetwork ℓ hℓ, mul_comm (Fintype.card (RtcnCoords ℓ)),
    RtcnCoords.two_pow_mul_card (by omega)]

/-- `RtcnCoords.toCanonicalRtcn hℓ` is bijective for every `2 ≤ ℓ`. -/
theorem bijective_toCanonicalRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Bijective (RtcnCoords.toCanonicalRtcn hℓ) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Function.LeftInverse.injective (canonicalRtcnToCoords_toCanonicalRtcn hℓ),
     (card_rankedTreeChildNetwork_eq_card_rtcnCoords hℓ).symm⟩

/-- Canonical equivalence between bottom-up planar lineage coordinates `RtcnCoords ℓ` and ranked
tree-child phylogenetic networks `RankedTreeChildNetwork ℓ` for `2 ≤ ℓ`. -/
noncomputable def coordsEquivRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RtcnCoords ℓ ≃ RankedTreeChildNetwork ℓ where
  toFun := RtcnCoords.toCanonicalRtcn hℓ
  invFun := canonicalRtcnToCoords
  left_inv := canonicalRtcnToCoords_toCanonicalRtcn hℓ
  right_inv R := by
    obtain ⟨N, rfl⟩ := (bijective_toCanonicalRtcn hℓ).2 R
    rw [canonicalRtcnToCoords_toCanonicalRtcn]

/-- Canonical equivalence from `RankedTreeChildNetwork ℓ` to `RtcnCoords ℓ` for `2 ≤ ℓ`. -/
noncomputable def rtcnEquivCoords {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RankedTreeChildNetwork ℓ ≃ RtcnCoords ℓ :=
  (coordsEquivRtcn hℓ).symm

@[grind =]
theorem coordsEquivRtcn_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    coordsEquivRtcn hℓ N = N.toCanonicalRtcn hℓ := rfl

@[grind =]
theorem coordsEquivRtcn_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (R : RankedTreeChildNetwork ℓ) :
    (coordsEquivRtcn hℓ).symm R = canonicalRtcnToCoords R := rfl

@[grind =]
theorem rtcnEquivCoords_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (R : RankedTreeChildNetwork ℓ) :
    rtcnEquivCoords hℓ R = canonicalRtcnToCoords R := rfl

@[grind =]
theorem rtcnEquivCoords_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    (rtcnEquivCoords hℓ).symm N = N.toCanonicalRtcn hℓ := rfl

@[simp, grind =]
theorem coordsEquivRtcn_rtcnEquivCoords {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (R : RankedTreeChildNetwork ℓ) :
    coordsEquivRtcn hℓ (rtcnEquivCoords hℓ R) = R :=
  (coordsEquivRtcn hℓ).apply_symm_apply R

@[simp, grind =]
theorem rtcnEquivCoords_coordsEquivRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    rtcnEquivCoords hℓ (coordsEquivRtcn hℓ N) = N :=
  (coordsEquivRtcn hℓ).symm_apply_apply N

/-! ### 6. Event Counts, Profiles, Binary Trees, Recursive Extension, and Measure Preservation -/

/-- Number of reticulation steps in a forward evolutionary history `h`. -/
def forwardHistoryReticCount : {ℓ : ℕ} → ForwardHistory ℓ → ℕ
  | _, .init => 0
  | _, .step h (i, j) => (if i = j then 0 else 1) + forwardHistoryReticCount h

@[simp, grind =]
theorem forwardHistoryReticCount_init : forwardHistoryReticCount ForwardHistory.init = 0 := rfl

@[simp, grind =]
theorem forwardHistoryReticCount_step {k : ℕ} (h : ForwardHistory k) (i j : Fin k) :
    forwardHistoryReticCount (.step h (i, j)) =
      (if i = j then 0 else 1) + forwardHistoryReticCount h := rfl

/-- The number of reticulation events in `forwardPairToRtcnCoords (h, π)` equals
`forwardHistoryReticCount h`. -/
theorem numReticulations_forwardPairToRtcnCoords {ℓ : ℕ}
    (h : ForwardHistory ℓ) (π : Equiv.Perm (Fin ℓ)) :
    (forwardPairToRtcnCoords (h, π)).numReticulations = forwardHistoryReticCount h := by
  revert π
  induction h with
  | init => intro _; rfl
  | @step k h p ih =>
    intro π; rcases p with ⟨i, j⟩; have hk := h.two_le
    obtain _ | m := k
    · omega
    · by_cases hij : i = j
      · subst hij
        rw [forwardPairToRtcnCoords_step_eq, forwardHistoryReticCount_step]
        simp only [↓reduceIte, zero_add]
        exact branchStepCoords_numReticulations h π i _ ih
      · rw [forwardPairToRtcnCoords_step_ne _ hij, forwardHistoryReticCount_step]
        simp only [hij, ↓reduceIte]
        exact reticStepCoords_numReticulations h π i j hij _ ih

private theorem srcRaw_eq_some_reticMid_iff {ℓ : ℕ} (l : Lineage) (e : Fin (ℓ - 1)) :
    ForwardHistory.srcRaw ℓ l = some (.reticMid e) ↔ l = (e.val, .mid) := by
  rcases l with ⟨r, s⟩; rw [srcRaw_eq]
  by_cases hr : r < ℓ - 1
  · simp only [hr, ↓reduceDIte]; cases s <;> simp [Fin.ext_iff, Prod.ext_iff, eq_comm]
  · simp only [hr, ↓reduceDIte, reduceCtorEq, false_iff, Prod.mk.injEq]
    rintro ⟨rfl, _⟩; exact hr e.isLt

private theorem isReticNode_iff_exists_reticMid {ℓ : ℕ} (h : ForwardHistory ℓ)
    (v : ForwardHistory.ForwardVertex h) :
    h.toPhylogeneticNetwork.IsReticNode v ↔ ∃ e : Fin (ℓ - 1), v.1 = .reticMid e := by
  let D := h.toPhylogeneticNetwork.digraph
  refine ⟨fun hr ↦ ?_, ?_⟩
  · rw [PhylogeneticNetwork.isReticNode_iff, D.inDegree_eq_card_filter v] at hr
    rcases v with ⟨vr, hvr⟩
    cases vr with
    | root =>
      have hemp : Finset.univ.filter (fun u : ForwardHistory.ForwardVertex h ↦
          D.Adj u ⟨.root, hvr⟩) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D,
          ForwardHistory.toPhylogeneticNetwork_adj, Finset.notMem_empty, iff_false]
        rw [rawEdge_root]; exact id
      rw [hemp, Finset.card_empty] at hr; omega
    | leaf i =>
      have hle : (Finset.univ.filter (fun u : ForwardHistory.ForwardVertex h ↦
          D.Adj u ⟨.leaf i, hvr⟩)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D,
          ForwardHistory.toPhylogeneticNetwork_adj] at hu₁ hu₂
        rw [rawEdge_leaf] at hu₁ hu₂
        exact Subtype.ext (Option.some.inj (hu₁.symm.trans hu₂))
      omega
    | branchNode e =>
      have hle : (Finset.univ.filter (fun u : ForwardHistory.ForwardVertex h ↦
          D.Adj u ⟨.branchNode e, hvr⟩)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D,
          ForwardHistory.toPhylogeneticNetwork_adj] at hu₁ hu₂
        rw [rawEdge_branchNode] at hu₁ hu₂
        cases hev : h.events e with
        | initBranch => rw [hev] at hu₁ hu₂; exact Subtype.ext (hu₁.trans hu₂.symm)
        | branch p => rw [hev] at hu₁ hu₂; exact Subtype.ext (Option.some.inj (hu₁.symm.trans hu₂))
        | retic _ _ => rw [hev] at hu₁; exact False.elim hu₁
      omega
    | reticLeft e =>
      have hle : (Finset.univ.filter (fun u : ForwardHistory.ForwardVertex h ↦
          D.Adj u ⟨.reticLeft e, hvr⟩)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D,
          ForwardHistory.toPhylogeneticNetwork_adj] at hu₁ hu₂
        rw [rawEdge_reticLeft] at hu₁ hu₂
        cases hev : h.events e with
        | initBranch | branch _ => rw [hev] at hu₁; exact False.elim hu₁
        | retic p1 _ =>
          rw [hev] at hu₁ hu₂; exact Subtype.ext (Option.some.inj (hu₁.symm.trans hu₂))
      omega
    | reticRight e =>
      have hle : (Finset.univ.filter (fun u : ForwardHistory.ForwardVertex h ↦
          D.Adj u ⟨.reticRight e, hvr⟩)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D,
          ForwardHistory.toPhylogeneticNetwork_adj] at hu₁ hu₂
        rw [rawEdge_reticRight] at hu₁ hu₂
        cases hev : h.events e with
        | initBranch | branch _ => rw [hev] at hu₁; exact False.elim hu₁
        | retic _ p2 =>
          rw [hev] at hu₁ hu₂; exact Subtype.ext (Option.some.inj (hu₁.symm.trans hu₂))
      omega
    | reticMid e => exact ⟨e, rfl⟩
  · rintro ⟨e, he⟩
    rcases v with ⟨vr, hvr⟩
    dsimp only at he; subst he
    rw [PhylogeneticNetwork.isReticNode_iff, D.inDegree_eq_card_filter, D.outDegree_eq_card_filter]
    let uL : ForwardHistory.ForwardVertex h := ⟨.reticLeft e, hvr⟩
    let uR : ForwardHistory.ForwardVertex h := ⟨.reticRight e, hvr⟩
    have hne : uL ≠ uR := fun hEq ↦ by cases congrArg Subtype.val hEq
    have hin : Finset.univ.filter (fun u : ForwardHistory.ForwardVertex h ↦
        D.Adj u ⟨.reticMid e, hvr⟩) = {uL, uR} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, D, ForwardHistory.toPhylogeneticNetwork_adj, uL, uR, Subtype.ext_iff]
      rw [rawEdge_reticMid]
      exact ⟨fun h1 ↦ h1.2, fun h2 ↦ ⟨hvr, h2⟩⟩
    obtain ⟨wm, hwm, huniqm⟩ := h.lineage_unique_consumer e .mid
      (EventRecord.validSlot_of_isRetic hvr (Or.inr (Or.inl rfl)))
    have hout : Finset.univ.filter (fun w : ForwardHistory.ForwardVertex h ↦
        D.Adj ⟨.reticMid e, hvr⟩ w) = {wm} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, D,
        ForwardHistory.toPhylogeneticNetwork_adj]
      have hiff : h.rawEdge (.reticMid e) w.1 ↔ h.consumes (e.val, .mid) w := by
        rcases w with ⟨wr, hw⟩
        cases wr with
        | root => rw [rawEdge_root, consumes_root]
        | reticMid e' => rw [rawEdge_reticMid, consumes_reticMid]; simp
        | leaf i => exact srcRaw_eq_some_reticMid_iff (h.extLineages i) e
        | branchNode e' =>
          rw [rawEdge_branchNode, consumes_branchNode]
          cases h.events e' with
          | initBranch | retic _ _ => simp
          | branch p =>
            exact (srcRaw_eq_some_reticMid_iff p e).trans
              ⟨fun h1 ↦ by rw [h1], fun h2 ↦ EventRecord.branch.inj h2⟩
        | reticLeft e' =>
          rw [rawEdge_reticLeft, consumes_reticLeft]
          cases h.events e' with
          | initBranch | branch _ => simp
          | retic p1 p2 =>
            exact (srcRaw_eq_some_reticMid_iff p1 e).trans
              ⟨fun h1 ↦ ⟨p2, by rw [h1]⟩, fun ⟨_, h2⟩ ↦ (EventRecord.retic.inj h2).1⟩
        | reticRight e' =>
          rw [rawEdge_reticRight, consumes_reticRight]
          cases h.events e' with
          | initBranch | branch _ => simp
          | retic p1 p2 =>
            exact (srcRaw_eq_some_reticMid_iff p2 e).trans
              ⟨fun h1 ↦ ⟨p1, by rw [h1]⟩, fun ⟨_, h2⟩ ↦ (EventRecord.retic.inj h2).2⟩
      rw [hiff]
      exact ⟨huniqm w, fun hEq ↦ hEq ▸ hwm⟩
    rw [hin, Finset.card_pair hne, hout, Finset.card_singleton]
    exact ⟨rfl, rfl⟩

private theorem card_events_isRetic_eq_forwardHistoryReticCount {ℓ : ℕ}
    (h : ForwardHistory ℓ) :
    #{e : Fin (ℓ - 1) | (h.events e).isRetic = true} = forwardHistoryReticCount h := by
  induction h with
  | init => decide
  | @step k h p ih =>
    rcases p with ⟨i, j⟩
    have hk := h.two_le
    obtain _ | m := k
    · omega
    · have hsub : (m + 1 + 1) - 1 = m + 1 := rfl
      rw [forwardHistoryReticCount_step, ← ih, Finset.card_filter, Finset.card_filter]
      have hsum :
          (∑ e : Fin ((m + 1 + 1) - 1),
            if ((ForwardHistory.step h (i, j)).events e).isRetic = true then 1 else 0) =
          (∑ e : Fin (m + 1),
            if ((ForwardHistory.step h (i, j)).events ⟨e.val, by omega⟩).isRetic = true
            then 1 else 0) :=
        Fintype.sum_equiv (Fin.castOrderIso hsub).toEquiv _ _ (fun _ ↦ rfl)
      rw [hsum, Fin.sum_univ_castSucc]
      have hcast :
          (∑ e : Fin m,
            if ((ForwardHistory.step h (i, j)).events ⟨e.castSucc.val, by omega⟩).isRetic = true
            then 1 else 0) =
          (∑ e : Fin m, if (h.events e).isRetic = true then 1 else 0) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [ForwardHistory.events_step_lt h i j ⟨e.castSucc.val, by omega⟩ e.isLt]; rfl
      have hlast :
          (if ((ForwardHistory.step h (i, j)).events ⟨(Fin.last m).val, by omega⟩).isRetic = true
            then 1 else 0) =
          (if i = j then 0 else 1) := by
        have heq : (⟨(Fin.last m).val, by omega⟩ : Fin (m + 1)) = ⟨(m + 1) - 1, by omega⟩ := rfl
        rw [heq, ForwardHistory.events_step_last]
        by_cases hij : i = j <;> simp [hij]
      rw [hcast, hlast]
      exact Nat.add_comm _ _

private noncomputable def reticNodeEquivEvent {ℓ : ℕ} (h : ForwardHistory ℓ) :
    {v : ForwardHistory.ForwardVertex h // h.toPhylogeneticNetwork.IsReticNode v} ≃
      {e : Fin (ℓ - 1) // (h.events e).isRetic = true} where
  toFun := fun ⟨v, hv⟩ ↦
    ⟨((isReticNode_iff_exists_reticMid h v).mp hv).choose, by
      have he := ((isReticNode_iff_exists_reticMid h v).mp hv).choose_spec
      have hv2 : h.isValidVertex v.1 = true := v.2
      rw [he, valid_reticMid] at hv2; exact hv2⟩
  invFun := fun ⟨e, he⟩ ↦
    ⟨⟨.reticMid e, he⟩, (isReticNode_iff_exists_reticMid h ⟨.reticMid e, he⟩).mpr ⟨e, rfl⟩⟩
  left_inv := fun ⟨v, hv⟩ ↦ by
    ext1; exact Subtype.ext (((isReticNode_iff_exists_reticMid h v).mp hv).choose_spec.symm)
  right_inv := fun ⟨e, he⟩ ↦ by
    ext1
    exact ForwardHistory.RawVertex.reticMid.inj
      ((((isReticNode_iff_exists_reticMid h ⟨.reticMid e, he⟩).mp
        ((isReticNode_iff_exists_reticMid h ⟨.reticMid e, he⟩).mpr ⟨e, rfl⟩)).choose_spec).symm)

/-- The number of reticulation vertices in the canonical DAG realization `h.toPhylogeneticNetwork`
equals `forwardHistoryReticCount h`. -/
theorem card_isReticNode_eq_forwardHistoryReticCount {ℓ : ℕ} (h : ForwardHistory ℓ) :
    #{v : ForwardHistory.ForwardVertex h | h.toPhylogeneticNetwork.IsReticNode v} =
      forwardHistoryReticCount h := by
  rw [← card_events_isRetic_eq_forwardHistoryReticCount h, ← Fintype.card_subtype,
    ← Fintype.card_subtype]
  exact Fintype.card_congr (reticNodeEquivEvent h)

/-- For every leaf-labeled forward history `(h, π)`, the number of reticulation vertices in
`h.toPhylogeneticNetwork` equals `(forwardPairToRtcnCoords (h, π)).numReticulations`. -/
theorem card_isReticNode_eq_numReticulations {ℓ : ℕ}
    (h : ForwardHistory ℓ) (π : Equiv.Perm (Fin ℓ)) :
    #{v : ForwardHistory.ForwardVertex h | h.toPhylogeneticNetwork.IsReticNode v} =
      (forwardPairToRtcnCoords (h, π)).numReticulations := by
  rw [card_isReticNode_eq_forwardHistoryReticCount h, numReticulations_forwardPairToRtcnCoords h π]

/-- Number of reticulation events of a canonical ranked tree-child network
`R : RankedTreeChildNetwork ℓ`. -/
noncomputable def canonicalNumReticulations {ℓ : ℕ} (R : RankedTreeChildNetwork ℓ) : ℕ :=
  (canonicalRtcnToCoords R).numReticulations

/-- Number of branching events of a canonical ranked tree-child network
`R : RankedTreeChildNetwork ℓ`. -/
noncomputable def canonicalNumBranchingEvents {ℓ : ℕ} (R : RankedTreeChildNetwork ℓ) : ℕ :=
  (canonicalRtcnToCoords R).numBranchingEvents

/-- `canonicalNumReticulations` on a quotient representative agrees with
`forwardHistoryReticCount`. -/
theorem canonicalNumReticulations_mk {ℓ : ℕ} (h : ForwardHistory ℓ) (π : Equiv.Perm (Fin ℓ)) :
    canonicalNumReticulations (Quotient.mk (rankedNetworkSetoid ℓ) (h, π)) =
      forwardHistoryReticCount h := by
  simp [canonicalNumReticulations, numReticulations_forwardPairToRtcnCoords]

/-- `coordsEquivRtcn` preserves the number of reticulation events. -/
@[simp, grind =]
theorem canonicalNumReticulations_coordsEquivRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    canonicalNumReticulations (coordsEquivRtcn hℓ N) = N.numReticulations := by
  simp [canonicalNumReticulations, coordsEquivRtcn_apply]

/-- `coordsEquivRtcn` preserves the number of branching events. -/
@[simp, grind =]
theorem canonicalNumBranchingEvents_coordsEquivRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    canonicalNumBranchingEvents (coordsEquivRtcn hℓ N) = N.numBranchingEvents := by
  simp [canonicalNumBranchingEvents, coordsEquivRtcn_apply]

/-- Partition of the `ℓ - 1` evolutionary events of `R : RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`) into
branching and reticulation events. -/
theorem canonicalNumBranchingEvents_add_canonicalNumReticulations {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (R : RankedTreeChildNetwork ℓ) :
    canonicalNumBranchingEvents R + canonicalNumReticulations R = ℓ - 1 :=
  (canonicalRtcnToCoords R).numBranchingEvents_add_numReticulations (by omega)

/-- Canonical bottom-up event profile `(q_0, ..., q_{ℓ - 2}) : Fin (ℓ - 1) → Fin 2` of
`R : RankedTreeChildNetwork ℓ`, equal to `0` at branching events and `1` at reticulation events. -/
noncomputable def canonicalProfile {ℓ : ℕ} (R : RankedTreeChildNetwork ℓ) :
    Fin (ℓ - 1) → Fin 2 :=
  (canonicalRtcnToCoords R).profile

/-- `coordsEquivRtcn` preserves the bottom-up event profile `profile`. -/
@[simp, grind =]
theorem canonicalProfile_coordsEquivRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    canonicalProfile (coordsEquivRtcn hℓ N) = N.profile := by
  simp [canonicalProfile, coordsEquivRtcn_apply]

/-- Canonical ranked binary tree on `ℓ` leaves, realized as the subtype of
`RankedTreeChildNetwork ℓ` with `canonicalNumReticulations R = 0`. -/
abbrev CanonicalRankedBinaryTree (ℓ : ℕ) : Type :=
  {R : RankedTreeChildNetwork ℓ // canonicalNumReticulations R = 0}

/-- Canonical equivalence between bottom-up binary tree coordinates `RtcnBinaryTreeCoords ℓ` and
`CanonicalRankedBinaryTree ℓ` for `2 ≤ ℓ`. -/
noncomputable def coordsBinaryTreeEquivCanonical {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RtcnBinaryTreeCoords ℓ ≃ CanonicalRankedBinaryTree ℓ where
  toFun T := ⟨coordsEquivRtcn hℓ T.val, by simp [T.2]⟩
  invFun R := ⟨rtcnEquivCoords hℓ R.val, by
    have hR := R.2
    simpa [canonicalNumReticulations, rtcnEquivCoords_apply] using hR⟩
  left_inv T := Subtype.ext (rtcnEquivCoords_coordsEquivRtcn hℓ T.val)
  right_inv R := Subtype.ext (coordsEquivRtcn_rtcnEquivCoords hℓ R.val)

@[simp, grind =]
theorem val_coordsBinaryTreeEquivCanonical_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T : RtcnBinaryTreeCoords ℓ) :
    (coordsBinaryTreeEquivCanonical hℓ T).val = coordsEquivRtcn hℓ T.val := rfl

@[simp, grind =]
theorem val_coordsBinaryTreeEquivCanonical_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (R : CanonicalRankedBinaryTree ℓ) :
    ((coordsBinaryTreeEquivCanonical hℓ).symm R).val = rtcnEquivCoords hℓ R.val := rfl

/-- Canonical equivalence from `CanonicalRankedBinaryTree ℓ` to `RtcnBinaryTreeCoords ℓ` for
`2 ≤ ℓ`. -/
noncomputable def canonicalBinaryTreeEquivCoords {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    CanonicalRankedBinaryTree ℓ ≃ RtcnBinaryTreeCoords ℓ :=
  (coordsBinaryTreeEquivCanonical hℓ).symm

@[simp, grind =]
theorem val_canonicalBinaryTreeEquivCoords_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (R : CanonicalRankedBinaryTree ℓ) :
    (canonicalBinaryTreeEquivCoords hℓ R).val = rtcnEquivCoords hℓ R.val := rfl

@[simp, grind =]
theorem val_canonicalBinaryTreeEquivCoords_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T : RtcnBinaryTreeCoords ℓ) :
    ((canonicalBinaryTreeEquivCoords hℓ).symm T).val = coordsEquivRtcn hℓ T.val := rfl

/-- Canonical recursive bijection between `RankedTreeChildNetwork ℓ × RtcnExtOp ℓ` and
`RankedTreeChildNetwork (ℓ + 1)` for `2 ≤ ℓ`, conjugated from `RtcnCoords.extStepEquiv` via
`coordsEquivRtcn`. -/
noncomputable def canonicalExtStepEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RankedTreeChildNetwork ℓ × RtcnExtOp ℓ ≃ RankedTreeChildNetwork (ℓ + 1) :=
  (Equiv.prodCongr (rtcnEquivCoords hℓ) (Equiv.refl _)).trans
    ((RtcnCoords.extStepEquiv (by omega)).trans (coordsEquivRtcn (by omega)))

/-- `1`-indexed counterpart of `canonicalExtStepEquiv` with operations drawn from
`RtcnExtOpIcc ℓ`. -/
noncomputable def canonicalExtStepIccEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RankedTreeChildNetwork ℓ × RtcnExtOpIcc ℓ ≃ RankedTreeChildNetwork (ℓ + 1) :=
  (Equiv.prodCongr (Equiv.refl _) (RtcnExtOp.equivIcc ℓ).symm).trans (canonicalExtStepEquiv hℓ)

/-- Closed-form cardinality `|RTCN_ℓ| = ℓ! * (ℓ - 1)! ^ 2 / 2 ^ (ℓ - 1)` for `2 ≤ ℓ`. -/
theorem canonicalCard_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Fintype.card (RankedTreeChildNetwork ℓ) =
      ℓ.factorial * (ℓ - 1).factorial ^ 2 / 2 ^ (ℓ - 1) := by
  rw [card_rankedTreeChildNetwork_eq_card_rtcnCoords hℓ, RtcnCoords.card_eq (by omega)]

/-- Discrete measurable space on `RtcnCoords ℓ`. -/
instance RtcnCoords.instMeasurableSpace (ℓ : ℕ) : MeasurableSpace (RtcnCoords ℓ) := ⊤

/-- Discrete measurable singletons on `RtcnCoords ℓ`. -/
instance RtcnCoords.instMeasurableSingletonClass (ℓ : ℕ) :
    MeasurableSingletonClass (RtcnCoords ℓ) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on `RtcnCoords n.1` for `n : {m : ℕ // 2 ≤ m}`. -/
noncomputable def rtcnCoordsMeasure (n : {m : ℕ // 2 ≤ m}) : Measure (RtcnCoords n.1) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Unfolding characterization of `rtcnCoordsMeasure`. -/
theorem rtcnCoordsMeasure_def (n : {m : ℕ // 2 ≤ m}) :
    rtcnCoordsMeasure n = ProbabilityTheory.uniformOn Set.univ := rfl

private theorem uniformOn_univ_eq_uniformOfFinset {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    (ProbabilityTheory.uniformOn (Set.univ : Set α)) =
      Measure.uniformOfFinset (Finset.univ : Finset α) := by
  classical
  ext S _
  rw [ProbabilityTheory.uniformOn_univ, Measure.uniformOfFinset_apply, Measure.count_apply_finite]
  · congr 1
    have hset : (Set.toFinite S).toFinset = Finset.univ.filter (· ∈ S) := by ext x; simp
    rw [hset]
  · exact Set.toFinite S

private theorem measurePreserving_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (e : α ≃ β) (hcard : Fintype.card β = Fintype.card α) :
    MeasurePreserving e (ProbabilityTheory.uniformOn (Set.univ : Set α))
      (Measure.uniformOfFinset (Finset.univ : Finset β)) := by
  classical
  refine ⟨Measurable.of_discrete, ?_⟩
  ext S _
  have hm : Measurable e := Measurable.of_discrete
  have hS : MeasurableSet S := .of_discrete
  rw [Measure.map_apply hm hS, uniformOn_univ_eq_uniformOfFinset, Measure.uniformOfFinset_apply,
    Measure.uniformOfFinset_apply]
  simp only [Finset.card_univ, hcard]
  congr 2
  refine Finset.card_bij (fun a _ ↦ e a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ hEq; exact e.injective hEq
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply b⟩
    simpa only [Set.mem_preimage, e.apply_symm_apply] using hb

/-- The canonical equivalence `coordsEquivRtcn` is measure-preserving from the uniform
probability measure on `RtcnCoords n.1` to `rtcMeasure n`. -/
theorem measurePreserving_coordsEquivRtcn (n : {m : ℕ // 2 ≤ m}) :
    MeasurePreserving (coordsEquivRtcn n.2)
      (ProbabilityTheory.uniformOn (Set.univ : Set (RtcnCoords n.1)))
      (rtcMeasure n) := by
  rw [rtcMeasure_def]
  exact measurePreserving_of_equiv (coordsEquivRtcn n.2)
    (card_rankedTreeChildNetwork_eq_card_rtcnCoords n.2)

/-- The inverse canonical equivalence `rtcnEquivCoords` is measure-preserving from
`rtcMeasure n` to the uniform probability measure on `RtcnCoords n.1`. -/
theorem measurePreserving_rtcnEquivCoords (n : {m : ℕ // 2 ≤ m}) :
    MeasurePreserving (rtcnEquivCoords n.2)
      (rtcMeasure n)
      (ProbabilityTheory.uniformOn (Set.univ : Set (RtcnCoords n.1))) := by
  let e : RtcnCoords n.1 ≃ᵐ RankedTreeChildNetwork n.1 :=
    ⟨coordsEquivRtcn n.2, Measurable.of_discrete, Measurable.of_discrete⟩
  have hmp : MeasurePreserving e
      (ProbabilityTheory.uniformOn (Set.univ : Set (RtcnCoords n.1)))
      (rtcMeasure n) :=
    measurePreserving_coordsEquivRtcn n
  exact hmp.symm

end Papers.arxiv_2105_10137
