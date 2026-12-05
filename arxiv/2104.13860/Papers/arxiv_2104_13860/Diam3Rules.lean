module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13860.Defs
public import Papers.arxiv_2104_13860.Diam3Primitives
public import Papers.arxiv_2104_13860.Edwards
import Papers.arxiv_2104_13860.LayerStructure

/-!
# Case A and Case B branching soundness for Section 3

This module proves measure-drop and soundness lemmas for Case A (high-degree branching) and Case B
(closed-ball enumeration + Edwards 2-list leaf termination) of the Section 3 algorithm.
-/

public section

namespace Papers.arxiv_2104_13860

open FinListGraph

section Diam3Rules

/-- In Case A, branch 0 reduces `μ` by at least `max 1 (D / 2)` (assuming `2 ≤ D`) and branch 1
reduces `μ` by at least `1`. -/
theorem caseA_measure_drops {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (hP1 : H.HasPropertyP1) (hDN : H.HasDistinctNeighborhoods)
    (r : RawInstance) (hr : RawValid q r) {v : Fin r.1} {D : ℕ}
    (_hD2 : 2 ≤ D) (hv2 : 2 ≤ rawListSize q r v.val) (hdeg : D ≤ rawVge2Deg q r v.val) :
    let a := rawPickBranchColor H r v.val D
    let r0 := rawReduceR1 H (rawFixColor q r v.val a)
    let r1 := rawReduceR1 H (rawDelColor q r v.val a)
    rawMeasure q r0 + max 1 (D / 2) ≤ rawMeasure q r ∧
      rawMeasure q r1 + 1 ≤ rawMeasure q r ∧
      max 1 (D / 2) ≤ rawMeasure q r ∧
      (∃ hr0 : RawValid q r0, ∃ hr1 : RawValid q r1,
        (HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
          (rawToFinListGraph r hr).listFinset ↔
         HasListHomomorphism (rawToFinListGraph r0 hr0).toSimpleGraph H
          (rawToFinListGraph r0 hr0).listFinset ∨
         HasListHomomorphism (rawToFinListGraph r1 hr1).toSimpleGraph H
          (rawToFinListGraph r1 hr1).listFinset)) := by
  intro a r0 r1
  obtain ⟨ha_lt, ha_mem, hgain⟩ := rawPickBranchColor_spec H hP1 hDN r hr hv2 hdeg
  have hr0_pre := rawFixColor_valid r hr v.val a
  have hr1_pre := rawDelColor_valid r hr v.val a
  obtain ⟨hr0, hG0, hsub0, hhom0, hR1_0⟩ := rawReduceR1_spec H (rawFixColor q r v.val a) hr0_pre
  obtain ⟨hr1, hG1, hsub1, hhom1, _⟩ := rawReduceR1_spec H (rawDelColor q r v.val a) hr1_pre
  -- Subset of lists relative to `r`.
  have hsub_r0 :
      ∀ u < r.1, ∀ c < q, rawHasColor q r0 u c = true → rawHasColor q r u c = true := by
    intro u hu c hc h
    have h1 := hsub0 ⟨u, hu⟩
      ((FinListGraph.mem_listFinset (rawToFinListGraph r0 hr0) ⟨u, hu⟩ ⟨c, hc⟩).mpr h)
    have h2 := (FinListGraph.mem_listFinset _ _ _).mp h1
    change rawHasColor q (rawFixColor q r v.val a) u c = true at h2
    rw [rawFixColor_getD r v.val a hu hc] at h2
    split_ifs at h2
    · exact (Bool.and_eq_true _ _).mp h2 |>.1
    · exact h2
  have hsub_r1 :
      ∀ u < r.1, ∀ c < q, rawHasColor q r1 u c = true → rawHasColor q r u c = true := by
    intro u hu c hc h
    have h1 := hsub1 ⟨u, hu⟩
      ((FinListGraph.mem_listFinset (rawToFinListGraph r1 hr1) ⟨u, hu⟩ ⟨c, hc⟩).mpr h)
    have h2 := (FinListGraph.mem_listFinset _ _ _).mp h1
    change rawHasColor q (rawDelColor q r v.val a) u c = true at h2
    rw [rawDelColor_getD r v.val a hu hc] at h2
    split_ifs at h2
    · exact (Bool.and_eq_true _ _).mp h2 |>.1
    · exact h2
  -- Strict drop at `v` in `r0` and `r1`.
  have hv_card_le1_r0 : rawListSize q r0 v.val ≤ 1 := by
    rw [rawListSize_eq_card r0 hr0 v]
    have hsub_s : (rawToFinListGraph r0 hr0).listFinset v ⊆ {⟨a, ha_lt⟩} := by
      intro c hc
      have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hsub0 v hc)
      change rawHasColor q (rawFixColor q r v.val a) v.val c.val = true at h1
      simp only [rawFixColor_getD r v.val a v.isLt c.isLt, beq_self_eq_true, ite_true,
        Bool.and_eq_true, beq_iff_eq] at h1
      exact Finset.mem_singleton.mpr (Fin.ext h1.2)
    exact (Finset.card_le_card hsub_s).trans (by simp)
  have hv_drop_r1 : rawListSize q r1 v.val < rawListSize q r v.val := by
    rw [rawListSize_eq_card r1 hr1 v, rawListSize_eq_card r hr v]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro c hc
      exact (FinListGraph.mem_listFinset _ _ _).mpr
        (hsub_r1 v.val v.isLt c.val c.isLt ((FinListGraph.mem_listFinset _ _ _).mp hc))
    · intro heq
      have hmem : (⟨a, ha_lt⟩ : Fin q) ∈ (rawToFinListGraph r hr).listFinset v :=
        (FinListGraph.mem_listFinset _ _ _).mpr ha_mem
      rw [← heq] at hmem
      have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hsub1 v hmem)
      change rawHasColor q (rawDelColor q r v.val a) v.val a = true at h1
      rw [rawDelColor_getD r v.val a v.isLt ha_lt] at h1
      simp [a] at h1
  -- Set of gained neighbors of `v` in `r0`.
  let Gset : Finset (Fin r.1) := Finset.univ.filter fun w =>
    rawAdj r v.val w.val = true ∧ 2 ≤ rawListSize q r w.val ∧
      ((List.range q).any fun c => rawHasColor q r w.val c && !(rawHAdj H a c)) = true
  have hGset_card : rawBranchGain H r v.val a = Gset.card := by
    rw [rawBranchGain_eq_countP, List.countP_eq_length_filter]
    have hnd : ((List.range r.1).filter (fun w =>
        rawAdj r v.val w && decide (2 ≤ rawListSize q r w) &&
          (List.range q).any fun c => rawHasColor q r w c && !(rawHAdj H a c))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun w hw => ⟨w, by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hw; exact hw.1⟩)
      (fun w hw => by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hw
        simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw.2.1.1, hw.2.1.2, hw.2.2⟩)
      (fun w1 _ w2 _ h => congrArg Fin.val h)
      (fun w hw => by
        simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨w.val, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨w.isLt, ⟨hw.1, hw.2.1⟩, hw.2.2⟩)
  -- Since `rawR1Step` is parallel, step 1 sees `L_pre(v) = {a}` (size 1) and kills every bad color
  -- `c` at every neighbor `w ∈ Gset` immediately, even if `L(v)` later becomes empty.
  have hGset_drop : ∀ w ∈ Gset, 2 ≤ rawListSize q r w.val ∧
      rawListSize q r0 w.val < rawListSize q r w.val := by
    intro w hw
    simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hadj, hw2, hc_ex⟩ := hw
    refine ⟨hw2, ?_⟩
    rw [List.any_eq_true] at hc_ex
    obtain ⟨c0, hc0_mem, hc0_p⟩ := hc_ex
    have hc0_lt : c0 < q := List.mem_range.mp hc0_mem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc0_p
    -- In step 1 of `rawReduceR1`, `(rawFixColor q r v.val a)` has `rawListSize = 1` at `v`!
    have hstep1_false : (rawR1Step H (r.1, r.2.1) (rawFixColor q r v.val a).2.2).getD
        (w.val * q + c0) false = false := by
      rw [rawR1Step_getD H _ _ w.isLt hc0_lt]
      have hcard_v : (List.range q).countP
          (fun x => (rawFixColor q r v.val a).2.2.getD (v.val * q + x) false) = 1 := by
        let vf : Fin (rawToFinListGraph (rawFixColor q r v.val a) hr0_pre).n := ⟨v.val, v.isLt⟩
        have h := rawListSize_eq_card (rawFixColor q r v.val a) hr0_pre vf
        have hset : (rawToFinListGraph (rawFixColor q r v.val a) hr0_pre).listFinset vf =
            {⟨a, ha_lt⟩} := by
          ext x
          rw [FinListGraph.mem_listFinset, Finset.mem_singleton]
          change rawHasColor q (rawFixColor q r v.val a) v.val x.val = true ↔ _
          simp only [rawFixColor_getD r v.val a v.isLt x.isLt, beq_self_eq_true, ite_true,
            Bool.and_eq_true, beq_iff_eq]
          exact ⟨fun h => Fin.ext h.2, fun h => by subst h; exact ⟨ha_mem, rfl⟩⟩
        change rawListSize q (rawFixColor q r v.val a) v.val = 1
        rw [h, hset, Finset.card_singleton]
      have hnotall : ((List.range r.1).all fun u =>
          if r.2.1.getD (u * r.1 + w.val) false &&
              ((List.range q).countP
                (fun x => (rawFixColor q r v.val a).2.2.getD (u * q + x) false) == 1) then
            (List.range q).all fun x =>
              !((rawFixColor q r v.val a).2.2.getD (u * q + x) false) || rawHAdj H x c0
          else true) = false := by
        rw [List.all_eq_false]
        refine ⟨v.val, List.mem_range.mpr v.isLt, ?_⟩
        have hcond : (r.2.1.getD (v.val * r.1 + w.val) false &&
            ((List.range q).countP
              (fun x => (rawFixColor q r v.val a).2.2.getD (v.val * q + x) false) == 1)) =
            true := by
          change (rawAdj r v.val w.val && _) = true
          rw [hadj, hcard_v]; rfl
        simp only [hcond, ite_true]
        intro hall
        rw [List.all_eq_true] at hall
        have ha0 := hall a (List.mem_range.mpr ha_lt)
        have hget_a : (rawFixColor q r v.val a).2.2.getD (v.val * q + a) false = true := by
          change rawHasColor q (rawFixColor q r v.val a) v.val a = true
          rw [rawFixColor_getD r v.val a v.isLt ha_lt]
          simp [a, ha_mem]
        simp only [hget_a, hc0_p.2, Bool.not_true, Bool.false_or] at ha0
        exact absurd ha0 (by decide)
      rw [hnotall, Bool.and_false]
    have hr0_false : rawHasColor q r0 w.val c0 = false := by
      have hpos_it : 1 ≤ r.1 * q :=
        Nat.mul_pos (Nat.pos_of_ne_zero (by have := v.isLt; omega)) (by have := ha_lt; omega)
      have hmono : ∀ k (lb : List Bool),
          lb.getD (w.val * q + c0) false = false →
          ((rawR1Step H (r.1, r.2.1))^[k] lb).getD (w.val * q + c0) false = false := by
        intro k
        induction k with
        | zero => intro lb h; exact h
        | succ k ih =>
          intro lb h
          rw [Function.iterate_succ_apply', rawR1Step_getD H _ _ w.isLt hc0_lt, ih lb h,
            Bool.false_and]
      have hsplit : r.1 * q = (r.1 * q - 1) + 1 := by omega
      change ((rawR1Step H (r.1, r.2.1))^[r.1 * q] (rawFixColor q r v.val a).2.2).getD
        (w.val * q + c0) false = false
      rw [hsplit, Function.iterate_succ_apply]
      exact hmono (r.1 * q - 1) _ hstep1_false
    rw [rawListSize_eq_card r0 hr0 w, rawListSize_eq_card r hr w]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro c hc
      exact (FinListGraph.mem_listFinset _ _ _).mpr
        (hsub_r0 w.val w.isLt c.val c.isLt ((FinListGraph.mem_listFinset _ _ _).mp hc))
    · intro heq
      have hmem : (⟨c0, hc0_lt⟩ : Fin q) ∈ (rawToFinListGraph r hr).listFinset w :=
        (FinListGraph.mem_listFinset _ _ _).mpr hc0_p.1
      rw [← heq] at hmem
      have hmem' :=
        (FinListGraph.mem_listFinset (rawToFinListGraph r0 hr0) w ⟨c0, hc0_lt⟩).mp hmem
      change rawHasColor q r0 w.val c0 = true at hmem'
      rw [hr0_false] at hmem'
      exact absurd hmem' (by decide)
  have hv_not_mem : v ∉ Gset := by
    intro h
    simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at h
    have hirr := hr.adj_irrefl v
    change rawAdj r v.val v.val = false at hirr
    rw [hirr] at h
    exact absurd h.1 (by decide)
  have hdrop0 := rawMeasure_drop_le r r0 rfl hsub_r0 (insert v Gset) fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | huG
    · exact ⟨hv2, by omega⟩
    · exact hGset_drop u huG
  rw [Finset.card_insert_of_notMem hv_not_mem, ← hGset_card] at hdrop0
  have hdrop1 := rawMeasure_drop_le r r1 rfl hsub_r1 {v} fun u hu => by
    rw [Finset.mem_singleton.mp hu]
    exact ⟨hv2, hv_drop_r1⟩
  rw [Finset.card_singleton] at hdrop1
  have hgain' : D ≤ 2 * rawBranchGain H r v.val a := hgain
  have hs_le : max 1 (D / 2) ≤ rawBranchGain H r v.val a + 1 := by omega
  refine ⟨by omega, hdrop1, by omega, hr0, hr1, ?_⟩
  rw [hhom0, hhom1]
  simp only [hasListHomomorphism_iff, isListHomomorphism_iff]
  constructor
  · rintro ⟨φ, hφ1, hφ2⟩
    by_cases hφv : (φ v).val = a
    · left
      refine ⟨φ, hφ1, fun u => ?_⟩
      rw [FinListGraph.mem_listFinset]
      change rawHasColor q (rawFixColor q r v.val a) u.val (φ u).val = true
      rw [rawFixColor_getD r v.val a u.isLt (φ u).isLt]
      by_cases huv : u = v
      · have hmv : rawHasColor q r v.val (φ v).val = true :=
          (FinListGraph.mem_listFinset _ _ _).mp (hφ2 v)
        rw [hφv] at hmv
        rw [huv, hφv]
        simp [hmv]
      · have hmemu : rawHasColor q r u.val (φ u).val = true :=
          (FinListGraph.mem_listFinset _ _ _).mp (hφ2 u)
        have hval : u.val ≠ v.val := fun h => huv (Fin.ext h)
        simp [hval, hmemu]
    · right
      refine ⟨φ, hφ1, fun u => ?_⟩
      rw [FinListGraph.mem_listFinset]
      change rawHasColor q (rawDelColor q r v.val a) u.val (φ u).val = true
      rw [rawDelColor_getD r v.val a u.isLt (φ u).isLt]
      by_cases huv : u = v
      · have hmv : rawHasColor q r v.val (φ v).val = true :=
          (FinListGraph.mem_listFinset _ _ _).mp (hφ2 v)
        rw [huv]; simp [hφv, hmv]
      · have hmemu : rawHasColor q r u.val (φ u).val = true :=
          (FinListGraph.mem_listFinset _ _ _).mp (hφ2 u)
        have hval : u.val ≠ v.val := fun h => huv (Fin.ext h)
        simp [hval, hmemu]
  · rintro (⟨φ, hφ1, hφ2⟩ | ⟨φ, hφ1, hφ2⟩)
    · refine ⟨φ, hφ1, fun u => ?_⟩
      have h := (FinListGraph.mem_listFinset _ _ _).mp (hφ2 u)
      change rawHasColor q (rawFixColor q r v.val a) u.val (φ u).val = true at h
      rw [rawFixColor_getD r v.val a u.isLt (φ u).isLt] at h
      rw [FinListGraph.mem_listFinset]
      split_ifs at h
      · exact (Bool.and_eq_true _ _).mp h |>.1
      · exact h
    · refine ⟨φ, hφ1, fun u => ?_⟩
      have h := (FinListGraph.mem_listFinset _ _ _).mp (hφ2 u)
      change rawHasColor q (rawDelColor q r v.val a) u.val (φ u).val = true at h
      rw [rawDelColor_getD r v.val a u.isLt (φ u).isLt] at h
      rw [FinListGraph.mem_listFinset]
      split_ifs at h
      · exact (Bool.and_eq_true _ _).mp h |>.1
      · exact h

/-- In Case B, the closed `(d-1)`-ball `xs = rawBallVge2 q d r v0` has length `≤ 1 + D ^ (d - 1)`,
and every child `rawReduceR1 H (rawFixBall q r xs idx)` is a leaf! -/
theorem caseB_spec {q : ℕ} (hq : 1 ≤ q) (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (hP1 : H.HasPropertyP1) {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    (r : RawInstance) (hr : RawValid q r) (D : ℕ)
    (hred : IsReducedH (rawToFinListGraph r hr).toSimpleGraph H
      (rawToFinListGraph r hr).listFinset)
    (hdiam : (rawToFinListGraph r hr).toSimpleGraph.ediam ≤ d)
    (hnoHigh : rawHighDegVertex q r D = none)
    (hv3_ex : rawHasVge3 q r = true) :
    let v0 := ((List.range r.1).find? fun u => decide (3 ≤ rawListSize q r u)).getD 0
    let xs := rawBallVge2 q d r v0
    xs.length ≤ 1 + D ^ (d - 1) ∧
      (∀ idx, (diam3Scheme H d).isLeaf (rawReduceR1 H (rawFixBall q r xs idx), D) = true) ∧
      (HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
        (rawToFinListGraph r hr).listFinset ↔
       ∃ idx < q ^ xs.length,
         (diam3Scheme H d).leaf (rawReduceR1 H (rawFixBall q r xs idx), D) = true) := by
  classical
  intro v0 xs
  let G := (rawToFinListGraph r hr).toSimpleGraph
  let L := (rawToFinListGraph r hr).listFinset
  have hv0_spec : ∃ hv0 : v0 < r.1, 3 ≤ rawListSize q r v0 := by
    rw [rawHasVge3_eq_any, List.any_eq_true] at hv3_ex
    obtain ⟨u, hum, hup⟩ := hv3_ex
    cases hf : (List.range r.1).find? (fun u => decide (3 ≤ rawListSize q r u)) with
    | none =>
      exact absurd (List.find?_eq_none.mp hf u hum) (by simp [hup])
    | some w =>
      have hv0_eq : v0 = w := by simp [v0, hf]
      rw [hv0_eq]
      exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf),
        by simpa only [decide_eq_true_eq] using List.find?_some hf⟩
  obtain ⟨hv0_lt, hv0_3⟩ := hv0_spec
  let v0f : Fin (rawToFinListGraph r hr).n := ⟨v0, hv0_lt⟩
  let Vge2 : Set (Fin (rawToFinListGraph r hr).n) := layerTwo L ∪ layerHigh L
  have hmem_Vge2 : ∀ u : Fin (rawToFinListGraph r hr).n,
      u ∈ Vge2 ↔ 2 ≤ rawListSize q r u.val := fun u => by
    rw [Set.mem_union, mem_layerTwo, mem_layerHigh, ← rawListSize_eq_card r hr u]
    omega
  -- Degree bound in `G.induce Vge2`.
  have hdeg_le : ∀ x : Vge2, (G.induce Vge2).degree x ≤ D := by
    intro x
    have hnone := List.find?_eq_none.mp hnoHigh x.1.val (List.mem_range.mpr x.1.isLt)
    have hx2 : 2 ≤ rawListSize q r x.1.val := (hmem_Vge2 x.1).mp x.2
    have hltD : rawVge2Deg q r x.1.val < D := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hx2, true_and, not_le] at hnone
      exact hnone
    have hcard_eq : (G.induce Vge2).degree x = rawVge2Deg q r x.1.val := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, rawVge2Deg_eq_countP,
        List.countP_eq_length_filter]
      have hnd : ((List.range r.1).filter
          (fun w => rawAdj r x.1.val w && decide (2 ≤ rawListSize q r w))).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun y _ => y.1.val) (fun y hy => ?_) (fun y1 _ y2 _ h => by
        exact Subtype.ext (Fin.ext h)) (fun w hw => ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hy
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨y.1.isLt, hy, (hmem_Vge2 y.1).mp y.2⟩
      · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hw
        refine ⟨⟨⟨w, hw.1⟩, (hmem_Vge2 ⟨w, hw.1⟩).mpr hw.2.2⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hw.2.1
    omega
  -- Correspondence between `xs` and the closed `(d - 1)`-ball in `G.induce Vge2`.
  have hv0_mem : v0f ∈ Vge2 := (hmem_Vge2 v0f).mpr (by dsimp [v0f]; omega)
  let Bball : Finset Vge2 :=
    Finset.univ.filter fun u : Vge2 =>
      (G.induce Vge2).edist ⟨v0f, hv0_mem⟩ u ≤ (d - 1 : ℕ)
  have hxs_iff : ∀ u : Fin (rawToFinListGraph r hr).n, u.val ∈ xs ↔
      ∃ hu : u ∈ Vge2,
        (G.induce Vge2).edist ⟨v0f, hv0_mem⟩ ⟨u, hu⟩ ≤ (d - 1 : ℕ) := by
    intro u
    have hul : u.val < r.1 := u.isLt
    simp only [xs, mem_rawBallVge2_iff, hul, true_and]
    have hd_cases : d = 2 ∨ d = 3 := by omega
    rcases hd_cases with rfl | rfl
    · simp only [beq_self_eq_true, ite_true, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hu2, hEq | hadj⟩
        · refine ⟨(hmem_Vge2 u).mpr hu2, ?_⟩
          have : (⟨u, (hmem_Vge2 u).mpr hu2⟩ : Vge2) = ⟨v0f, hv0_mem⟩ :=
            Subtype.ext (Fin.ext hEq)
          rw [this, SimpleGraph.edist_self]; exact bot_le
        · refine ⟨(hmem_Vge2 u).mpr hu2, ?_⟩
          have hadj' : (G.induce Vge2).Adj ⟨v0f, hv0_mem⟩ ⟨u, (hmem_Vge2 u).mpr hu2⟩ := hadj
          exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj' .nil)).trans
            (by simp [SimpleGraph.Walk.length_cons])
      · rintro ⟨huV, hed⟩
        refine ⟨(hmem_Vge2 u).mp huV, ?_⟩
        obtain ⟨w, hw⟩ := (G.induce Vge2).exists_walk_of_edist_ne_top
          (ne_top_of_le_ne_top (by decide) hed)
        have hlen : w.length ≤ 1 := by exact_mod_cast (hw ▸ hed : (w.length : ℕ∞) ≤ 1)
        cases w with
        | nil => exact Or.inl rfl
        | cons h1 rest =>
          cases rest with
          | nil => exact Or.inr h1
          | cons _ _ => simp at hlen
    · simp only [show (3 == 2) = false by decide, Bool.false_eq_true, ite_false,
        Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨hu2, (hEq | hadj) | ⟨w, hwl, ⟨hw2, h1⟩, h2⟩⟩
        · refine ⟨(hmem_Vge2 u).mpr hu2, ?_⟩
          have : (⟨u, (hmem_Vge2 u).mpr hu2⟩ : Vge2) = ⟨v0f, hv0_mem⟩ :=
            Subtype.ext (Fin.ext hEq)
          rw [this, SimpleGraph.edist_self]; exact bot_le
        · refine ⟨(hmem_Vge2 u).mpr hu2, ?_⟩
          have hadj' : (G.induce Vge2).Adj ⟨v0f, hv0_mem⟩ ⟨u, (hmem_Vge2 u).mpr hu2⟩ := hadj
          exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj' .nil)).trans
            (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add,
              Nat.cast_one]; exact one_le_two)
        · refine ⟨(hmem_Vge2 u).mpr hu2, ?_⟩
          let wf : Vge2 := ⟨⟨w, hwl⟩, (hmem_Vge2 ⟨w, hwl⟩).mpr hw2⟩
          have h1' : (G.induce Vge2).Adj ⟨v0f, hv0_mem⟩ wf := h1
          have h2' : (G.induce Vge2).Adj wf ⟨u, (hmem_Vge2 u).mpr hu2⟩ := h2
          exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons h1' (.cons h2' .nil))).trans
            (by simp [SimpleGraph.Walk.length_cons])
      · rintro ⟨huV, hed⟩
        refine ⟨(hmem_Vge2 u).mp huV, ?_⟩
        obtain ⟨w, hw⟩ := (G.induce Vge2).exists_walk_of_edist_ne_top
          (ne_top_of_le_ne_top (by decide) hed)
        have hlen : w.length ≤ 2 := by exact_mod_cast (hw ▸ hed : (w.length : ℕ∞) ≤ 2)
        cases w with
        | nil => exact Or.inl (Or.inl rfl)
        | @cons _ z _ h1 rest =>
          cases rest with
          | nil => exact Or.inl (Or.inr h1)
          | @cons _ _ _ h2 rest2 =>
            cases rest2 with
            | nil => exact Or.inr ⟨z.1.val, z.1.isLt, ⟨(hmem_Vge2 z.1).mp z.2, h1⟩, h2⟩
            | cons _ _ => simp at hlen
  have hxs_nodup : xs.Nodup := List.nodup_range.filter _
  have hxs_len : xs.length ≤ 1 + D ^ (d - 1) := by
    rw [← List.toFinset_card_of_nodup hxs_nodup]
    have hcard_eq : xs.toFinset.card = Bball.card := by
      refine Finset.card_bij (fun u hu =>
        ⟨⟨u, lt_of_mem_rawBallVge2 (List.mem_toFinset.mp hu)⟩,
          ((hxs_iff ⟨u, lt_of_mem_rawBallVge2 (List.mem_toFinset.mp hu)⟩).mp
            (List.mem_toFinset.mp hu)).1⟩)
        (fun u hu => by
          simp only [Bball, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((hxs_iff _).mp (List.mem_toFinset.mp hu)).2)
        (fun u1 _ u2 _ h => congrArg (fun z : Vge2 => z.1.val) h)
        (fun y hy => by
          simp only [Bball, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨y.1.val, List.mem_toFinset.mpr ((hxs_iff y.1).mpr ⟨y.2, hy⟩), rfl⟩)
    rw [hcard_eq]
    have hd_cases : d = 2 ∨ d = 3 := by omega
    rcases hd_cases with rfl | rfl
    · simpa [Bball] using card_closedBall_one_le (G.induce Vge2) hdeg_le ⟨v0f, hv0_mem⟩
    · simpa [Bball] using card_closedBall_two_le (G.induce Vge2) hdeg_le ⟨v0f, hv0_mem⟩
  -- Domination of `V_{≥3}` by `xs` from `cor_neighborhoods_H`.
  have hdom : ∀ u : Fin (rawToFinListGraph r hr).n, 3 ≤ rawListSize q r u.val →
      u.val ∈ xs ∨ ∃ x : Fin (rawToFinListGraph r hr).n, x.val ∈ xs ∧ G.Adj x u := by
    intro u hu3
    have huH : u ∈ layerHigh L := by
      rw [mem_layerHigh, ← rawListSize_eq_card r hr u]; exact hu3
    have hv0H : v0f ∈ layerHigh L := by
      rw [mem_layerHigh, ← rawListSize_eq_card r hr v0f]; exact hv0_3
    have hcor := cor_neighborhoods_H hP1 hred (by omega : d = 2 ∨ d = 3) hdiam hv0H
    rw [dominates_iff] at hcor
    rcases hcor u huH with ⟨⟨z, hzV⟩, hzB, rfl⟩ | ⟨x, ⟨⟨z, hzV⟩, hzB, rfl⟩, hadj⟩
    · exact Or.inl ((hxs_iff z).mpr ⟨hzV, mem_closedBall.mp hzB⟩)
    · exact Or.inr ⟨z, (hxs_iff z).mpr ⟨hzV, mem_closedBall.mp hzB⟩, hadj⟩
  -- Every child is a leaf!
  have hchild_leaf : ∀ idx,
      (diam3Scheme H d).isLeaf (rawReduceR1 H (rawFixBall q r xs idx), D) = true := by
    intro idx
    let rc := rawReduceR1 H (rawFixBall q r xs idx)
    have hpre := rawFixBall_valid r hr xs idx
    obtain ⟨hrc, hGc, hsubc, _, hR1c⟩ := rawReduceR1_spec H (rawFixBall q r xs idx) hpre
    simp only [diam3Scheme_isLeaf, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hemp : rawHasEmptyList q rc = true
    · exact Or.inl hemp
    · right
      rw [Bool.eq_false_iff]
      intro hv3c
      rw [rawHasVge3_eq_any, List.any_eq_true] at hv3c
      obtain ⟨u, hum, hu3c⟩ := hv3c
      have hul : u < r.1 := List.mem_range.mp hum
      have hu3c' : 3 ≤ rawListSize q rc u := of_decide_eq_true hu3c
      let uf : Fin (rawToFinListGraph rc hrc).n := ⟨u, hul⟩
      let ufr : Fin (rawToFinListGraph r hr).n := ⟨u, hul⟩
      have hsub_u : (rawToFinListGraph rc hrc).listFinset uf ⊆ L ufr := by
        intro c hc
        have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hsubc uf hc)
        change rawHasColor q (rawFixBall q r xs idx) u c.val = true at h1
        rw [rawFixBall_getD r xs idx hul c.isLt] at h1
        dsimp only [L]
        rw [FinListGraph.mem_listFinset]
        split_ifs at h1
        · exact (Bool.and_eq_true _ _).mp h1 |>.1
        · exact h1
      have hu3 : 3 ≤ rawListSize q r u := by
        rw [rawListSize_eq_card r hr ufr]
        have : 3 ≤ ((rawToFinListGraph rc hrc).listFinset uf).card := by
          rw [← rawListSize_eq_card rc hrc uf]; exact hu3c'
        exact this.trans (Finset.card_le_card hsub_u)
      have hxs_le1 : ∀ x : Fin (rawToFinListGraph rc hrc).n, x.val ∈ xs →
          ((rawToFinListGraph rc hrc).listFinset x).card ≤ 1 := by
        intro x hx
        have hpos_lt : xs.idxOf x.val < xs.length := List.idxOf_lt_length_iff.mpr hx
        have hdig_lt : min q ((idx / q ^ (xs.idxOf x.val)) % q) < q := by
          have : (idx / q ^ (xs.idxOf x.val)) % q < q := Nat.mod_lt _ hq
          omega
        have hsub_s : (rawToFinListGraph rc hrc).listFinset x ⊆
            {⟨min q ((idx / q ^ (xs.idxOf x.val)) % q), hdig_lt⟩} := by
          intro c hc
          have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hsubc x hc)
          change rawHasColor q (rawFixBall q r xs idx) x.val c.val = true at h1
          simp only [rawFixBall_getD r xs idx x.isLt c.isLt, hpos_lt, ite_true,
            Bool.and_eq_true, beq_iff_eq] at h1
          exact Finset.mem_singleton.mpr (Fin.ext h1.2)
        exact (Finset.card_le_card hsub_s).trans (by simp)
      rcases hdom ufr hu3 with hu_xs | ⟨x, hx_xs, hadj⟩
      · have hle1 := hxs_le1 uf hu_xs
        have hle1' : rawListSize q rc u ≤ 1 := by
          rw [rawListSize_eq_card rc hrc uf]; exact hle1
        omega
      · let xc : Fin (rawToFinListGraph rc hrc).n := ⟨x.val, x.isLt⟩
        have hle1 := hxs_le1 xc hx_xs
        have hne0 : ((rawToFinListGraph rc hrc).listFinset xc).card ≠ 0 := by
          intro h0
          apply hemp
          rw [rawHasEmptyList_eq_true_iff rc hrc]
          exact ⟨xc, h0⟩
        have hcard1 : xc ∈ layerOne (rawToFinListGraph rc hrc).listFinset := by
          rw [mem_layerOne]; omega
        have hle2 := card_list_le_two_of_adj_layerOne hP1 hR1c hcard1 (by rw [hGc]; exact hadj)
        have hle2' : rawListSize q rc u ≤ 2 := by
          rw [rawListSize_eq_card rc hrc uf]; exact hle2
        omega
  refine ⟨hxs_len, hchild_leaf, ?_⟩
  constructor
  · intro hhom
    obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp hhom
    rw [isListHomomorphism_iff] at hφ
    have hxs_lt : ∀ t : Fin xs.length, xs[t.val] < r.1 := fun t =>
      lt_of_mem_rawBallVge2 (List.getElem_mem t.isLt)
    obtain ⟨idx, hidx_lt, hidx_dig⟩ := exists_base_repr hq xs.length
      (fun t => φ ⟨xs[t.val], hxs_lt t⟩)
    refine ⟨idx, hidx_lt, ?_⟩
    let rc := rawReduceR1 H (rawFixBall q r xs idx)
    have hpre := rawFixBall_valid r hr xs idx
    obtain ⟨hrc, hGc, _, hhomc, _⟩ := rawReduceR1_spec H (rawFixBall q r xs idx) hpre
    have hhom_pre :
        HasListHomomorphism (rawToFinListGraph (rawFixBall q r xs idx) hpre).toSimpleGraph
          H (rawToFinListGraph (rawFixBall q r xs idx) hpre).listFinset := by
      refine hasListHomomorphism_iff.mpr
        ⟨φ, isListHomomorphism_iff.mpr ⟨hφ.1, fun u => ?_⟩⟩
      rw [FinListGraph.mem_listFinset]
      change rawHasColor q (rawFixBall q r xs idx) u.val (φ u).val = true
      rw [rawFixBall_getD r xs idx u.isLt (φ u).isLt]
      have hmemu : rawHasColor q r u.val (φ u).val = true :=
        (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 u)
      split_ifs with hpos
      · simp only [hmemu, Bool.true_and, beq_iff_eq]
        have hdig := hidx_dig ⟨xs.idxOf u.val, hpos⟩
        have hget : xs[xs.idxOf u.val]'hpos = u.val := List.getElem_idxOf hpos
        have heq_u :
            (⟨xs[(⟨xs.idxOf u.val, hpos⟩ : Fin xs.length).val],
              hxs_lt ⟨xs.idxOf u.val, hpos⟩⟩ : Fin (rawToFinListGraph r hr).n) = u :=
          Fin.ext hget
        rw [hdig, heq_u, Nat.min_eq_right (Nat.le_of_lt (φ u).isLt)]
      · exact hmemu
    have hhom_rc : HasListHomomorphism (rawToFinListGraph rc hrc).toSimpleGraph H
        (rawToFinListGraph rc hrc).listFinset := hhomc.mpr hhom_pre
    have hno_emp : rawHasEmptyList q rc = false := by
      cases h : rawHasEmptyList q rc
      · rfl
      · exfalso
        obtain ⟨u, hu0⟩ := (rawHasEmptyList_eq_true_iff rc hrc).mp h
        obtain ⟨ψ, hψ⟩ := hasListHomomorphism_iff.mp hhom_rc
        have hmem := (isListHomomorphism_iff.mp hψ).2 u
        rw [Finset.card_eq_zero.mp hu0] at hmem
        exact Finset.notMem_empty _ hmem
    have hle2_rc : ∀ u : Fin rc.1, ((rawToFinListGraph rc hrc).listFinset u).card ≤ 2 := by
      intro u
      have hleaf : (rawHasEmptyList q rc || !(rawHasVge3 q rc)) = true := hchild_leaf idx
      simp only [hno_emp, Bool.false_or, Bool.not_eq_true', rawHasVge3_eq_any,
        List.any_eq_false] at hleaf
      have hu := hleaf u.val (List.mem_range.mpr u.isLt)
      rw [← rawListSize_eq_card rc hrc u]
      have : ¬ (3 ≤ rawListSize q rc u.val) := by simpa using hu
      omega
    change (!rawHasEmptyList q rc && rawEdwardsSolveH H rc) = true
    simp only [hno_emp, Bool.not_false, Bool.true_and]
    exact (rawEdwardsSolveH_eq_true_iff H rc hrc hle2_rc).mpr hhom_rc
  · rintro ⟨idx, _, hleaf_true⟩
    let rc := rawReduceR1 H (rawFixBall q r xs idx)
    have hpre := rawFixBall_valid r hr xs idx
    obtain ⟨hrc, hGc, hsubc, hhomc, _⟩ := rawReduceR1_spec H (rawFixBall q r xs idx) hpre
    simp only [diam3Scheme_leaf, Bool.and_eq_true, Bool.not_eq_true'] at hleaf_true
    have hle2_rc : ∀ u : Fin rc.1, ((rawToFinListGraph rc hrc).listFinset u).card ≤ 2 := by
      intro u
      have hleaf := hchild_leaf idx
      simp only [diam3Scheme_isLeaf, hleaf_true.1, Bool.false_or, Bool.not_eq_true',
        rawHasVge3_eq_any, List.any_eq_false] at hleaf
      have hu := hleaf u.val (List.mem_range.mpr u.isLt)
      rw [← rawListSize_eq_card rc hrc u]
      have : ¬ (3 ≤ rawListSize q rc u.val) := by simpa using hu
      omega
    have hhom_rc := (rawEdwardsSolveH_eq_true_iff H rc hrc hle2_rc).mp hleaf_true.2
    have hhom_pre := hhomc.mp hhom_rc
    obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp hhom_pre
    rw [isListHomomorphism_iff] at hφ
    refine hasListHomomorphism_iff.mpr ⟨φ, isListHomomorphism_iff.mpr ⟨hφ.1, fun u => ?_⟩⟩
    have h := (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 u)
    change rawHasColor q (rawFixBall q r xs idx) u.val (φ u).val = true at h
    rw [rawFixBall_getD r xs idx u.isLt (φ u).isLt] at h
    rw [FinListGraph.mem_listFinset]
    split_ifs at h
    · exact (Bool.and_eq_true _ _).mp h |>.1
    · exact h

end Diam3Rules

end Papers.arxiv_2104_13860
