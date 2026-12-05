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
public import Papers.arxiv_2104_13860.Diam2Branching
public import Papers.arxiv_2104_13860.Diam2Recurrence
public import Papers.arxiv_2104_13860.Diam2Rules
public import Papers.arxiv_2104_13860.Edwards
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2104_13860.Diam3Primitives
import Papers.arxiv_2104_13860.LayerStructure
import Papers.arxiv_2104_13860.TechnicalLemma

/-!
# Soundness and measure-drop lemma for Section 4 Rule B4

This module proves `caseB4_spec`: when Rules B1–B3 do not apply, `lemma_technical_general`
guarantees that some enumerated `(a, S, S̃, φ|S̃)` branch reduces `|V_{≥3}|` by a factor of at
least `1 - 1 / (2q)` while preserving list-homomorphism solvability.
-/

public section

namespace Papers.arxiv_2104_13860

open FinListGraph

section Diam2RuleB4

/-! ### Case B4 (all of B0–B3 fail; invokes `lemma_technical_general`) -/

theorem caseB4_spec {q : ℕ} (hq : 3 ≤ q) (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (hP1 : H.HasPropertyP1) (hP2 : H.HasPropertyP2) (hP3 : H.HasPropertyP3)
    (r : RawInstance) (hr : RawValid q r)
    (hmu2 : 2 ≤ rawVge3Count q r)
    (hnoB1 : rawB1Vertex q r (rawVge3Count q r) = none)
    (hnoB2 : rawB2Vertex q r (rawVge3Count q r) = none)
    (hnoB3 : rawB3First q r (rawVge3Count q r) = none) :
    let mu := rawVge3Count q r
    let B := q * mu + 2
    let k := b4Cap q mu
    (∀ idx < B ^ (2 * k + 1),
      ∃ hc : RawValid q (childB4 H r mu idx),
        (childB4 H r mu idx).1 ≤ r.1 ∧
        (rawHasEmptyList q (childB4 H r mu idx) = true ∨
          (2 * q * rawVge3Count q (childB4 H r mu idx) ≤ (2 * q - 1) * mu ∧
            rawVge3Count q (childB4 H r mu idx) + 1 ≤ mu ∧
            (rawToFinListGraph (childB4 H r mu idx) hc).toSimpleGraph.ediam =
              (rawToFinListGraph r hr).toSimpleGraph.ediam ∧
            IsR1Closed (rawToFinListGraph (childB4 H r mu idx) hc).toSimpleGraph H
              (rawToFinListGraph (childB4 H r mu idx) hc).listFinset))) ∧
    (HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
        (rawToFinListGraph r hr).listFinset ↔
      ∃ idx < B ^ (2 * k + 1), ∃ hc : RawValid q (childB4 H r mu idx),
        HasListHomomorphism (rawToFinListGraph (childB4 H r mu idx) hc).toSimpleGraph H
          (rawToFinListGraph (childB4 H r mu idx) hc).listFinset) := by
  classical
  intro mu B k
  let G := (rawToFinListGraph r hr).toSimpleGraph
  let L := (rawToFinListGraph r hr).listFinset
  let vge3 := rawVge3List q r
  have hvge3_nodup : vge3.Nodup := List.nodup_range.filter _
  have hvge3_len : vge3.length = mu := rawVge3List_length q r
  refine ⟨fun idx _ => ?_, ?_⟩
  · -- Child validity & drop invariant (automatic from the `if` filter in `childB4`!).
    let a := min q ((idx % B) % q)
    let sL := rawB4DecodeS q mu k idx
    let stL := rawB4DecodeStilde q mu k idx
    let rc := rawReduceR1 H (rawFixB4Lists q a r vge3 sL stL)
    have hpre := rawFixB4Lists_valid a r hr vge3 sL stL
    obtain ⟨hrc, _, _, _, hR1c⟩ := rawReduceR1_spec H (rawFixB4Lists q a r vge3 sL stL) hpre
    by_cases hgood : 2 * q * rawVge3Count q rc ≤ (2 * q - 1) * mu
    · have hch : childB4 H r mu idx = rc := by
        simp [childB4_eq, B, k, vge3, a, sL, stL, rc, hgood]
      rw [hch]
      refine ⟨hrc, le_rfl, Or.inr ?_⟩
      have hlt : rawVge3Count q rc + 1 ≤ mu := by
        have h1 : (2 * q - 1) * mu + mu = 2 * q * mu := by
          have : 1 ≤ 2 * q := by omega
          zify [this]; ring
        have : 2 * q * rawVge3Count q rc + mu ≤ 2 * q * mu := by omega
        nlinarith
      exact ⟨hgood, hlt, ediam_eq_of_same_graph hrc hr rfl rfl, hR1c⟩
    · have hch : childB4 H r mu idx = rawFailInst q := by
        simp [childB4_eq, B, k, vge3, a, sL, stL, rc, hgood]
      rw [hch]
      have hr_pos : 1 ≤ r.1 := by have := rawVge3Count_le q r; omega
      exact ⟨rawFailInst_valid q, by rw [rawFailInst_fst]; omega,
        Or.inl (rawHasEmptyList_failInst q)⟩
  · constructor
    · -- Forward soundness: apply `lemma_technical_general` on `G[V_{≥3}]`!
      intro hhom
      obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp hhom
      rw [isListHomomorphism_iff] at hφ
      let V3 : Set (Fin (rawToFinListGraph r hr).n) := {x | 3 ≤ rawListSize q r x.val}
      let G3 := G.induce V3
      have hcardV3 : Fintype.card V3 = mu := by
        rw [Fintype.card_subtype, ← hvge3_len, ← List.toFinset_card_of_nodup hvge3_nodup]
        refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_)
          (fun _ _ _ _ h => Fin.ext h) (fun w hw => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, V3, Set.mem_ofPred_eq] at hx
          simp only [vge3, List.mem_toFinset, mem_rawVge3List_iff]
          exact ⟨x.isLt, hx⟩
        · simp only [vge3, List.mem_toFinset, mem_rawVge3List_iff] at hw
          refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
          simp [V3, hw.2]
      have hcard2 : 2 ≤ Fintype.card V3 := by omega
      -- Hypothesis (i): `Δ(G3) ≤ mu^{2/3}` from `hnoB1`.
      have hdeg3 : ∀ v : V3, (G3.degree v : ℝ) ≤ (Fintype.card V3 : ℝ) ^ (2 / 3 : ℝ) := by
        intro v
        have hnone := List.find?_eq_none.mp hnoB1 v.1.val (List.mem_range.mpr v.1.isLt)
        have hv2 : 2 ≤ rawListSize q r v.1.val := by
          have : 3 ≤ rawListSize q r v.1.val := v.2; omega
        have hle_cube : (rawVge3Deg q r v.1.val) ^ 3 ≤ mu * mu := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, hv2, true_and, not_lt] at hnone
          exact hnone
        have hdeg_eq : G3.degree v = rawVge3Deg q r v.1.val := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, rawVge3Deg_eq_countP,
            List.countP_eq_length_filter]
          have hnd : ((List.range r.1).filter
            (fun u => rawAdj r v.1.val u && decide (3 ≤ rawListSize q r u))).Nodup :=
            List.nodup_range.filter _
          rw [← List.toFinset_card_of_nodup hnd]
          refine Finset.card_bij (fun y _ => y.1.val) (fun y hy => ?_)
            (fun _ _ _ _ h => Subtype.ext (Fin.ext h)) (fun w hw => ?_)
          · rw [SimpleGraph.mem_neighborFinset] at hy
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨y.1.isLt, hy, y.2⟩
          · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq] at hw
            refine ⟨⟨⟨w, hw.1⟩, hw.2.2⟩, ?_, rfl⟩
            rw [SimpleGraph.mem_neighborFinset]; exact hw.2.1
        rw [hcardV3, hdeg_eq]
        have hcast : ((rawVge3Deg q r v.1.val : ℝ) ^ (3 : ℝ)) ≤ (mu : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast, sq]
          exact_mod_cast hle_cube
        calc (rawVge3Deg q r v.1.val : ℝ)
            = ((rawVge3Deg q r v.1.val : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ ((mu : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (by positivity) hcast (by norm_num)
          _ = (mu : ℝ) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
      -- Hypothesis (ii-closed): `|closedBall G3 2 v| ≥ mu - mu^{2/3}/(4 q²)` from `hnoB2`.
      have hball3 : ∀ v : V3,
          (Fintype.card V3 : ℝ) - (1 / (4 * (q : ℝ) ^ 2)) * (Fintype.card V3 : ℝ) ^ (2 / 3 : ℝ) ≤
            ((closedBall G3 2 v).ncard : ℝ) := by
        intro v
        have hnone := List.find?_eq_none.mp hnoB2 v.1.val (List.mem_range.mpr v.1.isLt)
        have hv3 : 3 ≤ rawListSize q r v.1.val := v.2
        have hle_cube : (4 * q * q * rawVge3Ball2Missing q r v.1.val) ^ 3 ≤ mu * mu := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, hv3, true_and, not_lt] at hnone
          exact hnone
        have hmiss_eq : Fintype.card V3 =
            (closedBall G3 2 v).ncard + rawVge3Ball2Missing q r v.1.val := by
          rw [Set.ncard_eq_toFinset_card' (closedBall G3 2 v)]
          have hcompl : (Finset.univ.filter fun u : V3 => u ∉ closedBall G3 2 v).card =
              rawVge3Ball2Missing q r v.1.val := by
            rw [rawVge3Ball2Missing_eq_countP, List.countP_eq_length_filter]
            have hnd : ((List.range r.1).filter (fun u =>
              decide (3 ≤ rawListSize q r u) &&
                !((u == v.1.val) || rawAdj r v.1.val u ||
                  (List.range r.1).any fun w =>
                    decide (3 ≤ rawListSize q r w) && rawAdj r v.1.val w &&
                      rawAdj r w u))).Nodup := List.nodup_range.filter _
            rw [← List.toFinset_card_of_nodup hnd]
            have hball_iff : ∀ u : V3, u ∈ closedBall G3 2 v ↔
                ((u.1.val == v.1.val) || rawAdj r v.1.val u.1.val ||
                  (List.range r.1).any fun w =>
                    decide (3 ≤ rawListSize q r w) && rawAdj r v.1.val w &&
                      rawAdj r w u.1.val) = true := by
              intro u
              rw [mem_closedBall]
              simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
                Bool.and_eq_true, decide_eq_true_eq]
              constructor
              · intro hed
                obtain ⟨wk, hwk⟩ := G3.exists_walk_of_edist_ne_top
                  (ne_top_of_le_ne_top (by decide) hed)
                have hlen : wk.length ≤ 2 := by exact_mod_cast (hwk ▸ hed : (wk.length : ℕ∞) ≤ 2)
                cases wk with
                | nil => exact Or.inl (Or.inl rfl)
                | @cons _ w _ h1 rest =>
                  cases rest with
                  | nil => exact Or.inl (Or.inr h1)
                  | @cons _ _ _ h2 rest2 =>
                    cases rest2 with
                    | nil => exact Or.inr ⟨w.1.val, w.1.isLt, ⟨w.2, h1⟩, h2⟩
                    | cons _ _ => simp at hlen
              · rintro ((heq | h1) | ⟨w, hwl, ⟨hw3, h1⟩, h2⟩)
                · have : u = v := Subtype.ext (Fin.ext heq)
                  rw [this, SimpleGraph.edist_self]; exact bot_le
                · have h1' : G3.Adj v u := h1
                  exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons h1' .nil)).trans
                    (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
                      zero_add, Nat.cast_one]; exact one_le_two)
                · let wf : V3 := ⟨⟨w, hwl⟩, hw3⟩
                  have h1' : G3.Adj v wf := h1
                  have h2' : G3.Adj wf u := h2
                  exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons h1' (.cons h2' .nil))).trans
                    (by simp [SimpleGraph.Walk.length_cons])
            refine Finset.card_bij (fun u _ => u.1.val) (fun u hu => ?_)
              (fun _ _ _ _ h => Subtype.ext (Fin.ext h)) (fun w hw => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
                decide_eq_true_eq, Bool.not_eq_true']
              refine ⟨u.1.isLt, u.2, ?_⟩
              cases h : ((u.1.val == v.1.val) || rawAdj r v.1.val u.1.val ||
                (List.range r.1).any fun w =>
                  decide (3 ≤ rawListSize q r w) && rawAdj r v.1.val w && rawAdj r w u.1.val)
              · rfl
              · exact absurd ((hball_iff u).mpr h) hu
            · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
                decide_eq_true_eq, Bool.not_eq_true'] at hw
              refine ⟨⟨⟨w, hw.1⟩, hw.2.1⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro hin
              have := (hball_iff ⟨⟨w, hw.1⟩, hw.2.1⟩).mp hin
              rw [hw.2.2] at this; exact absurd this (by decide)
          have hpart : (closedBall G3 2 v).toFinset.card +
              (Finset.univ.filter fun u : V3 => u ∉ closedBall G3 2 v).card = Fintype.card V3 := by
            rw [← Finset.card_union_of_disjoint]
            · convert Finset.card_univ
              ext x; simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_filter,
                Finset.mem_univ, true_and, iff_true]; exact em _
            · rw [Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Set.mem_toFinset] at hx1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
              exact hx2 hx1
          omega
        rw [hcardV3] at hmiss_eq ⊢
        have hmiss_le : (rawVge3Ball2Missing q r v.1.val : ℝ) ≤
            (1 / (4 * (q : ℝ) ^ 2)) * (mu : ℝ) ^ (2 / 3 : ℝ) := by
          have hcast : ((4 * (q : ℝ) ^ 2 * (rawVge3Ball2Missing q r v.1.val : ℝ)) ^ (3 : ℝ)) ≤
              (mu : ℝ) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, sq]
            have hc : (((4 * q * q * rawVge3Ball2Missing q r v.1.val) ^ 3 : ℕ) : ℝ) ≤
                ((mu * mu : ℕ) : ℝ) := by exact_mod_cast hle_cube
            push_cast at hc
            linarith [show (4 * (q : ℝ) * (q : ℝ) * (rawVge3Ball2Missing q r v.1.val : ℝ)) ^ 3 =
              (4 * (q : ℝ) ^ 2 * (rawVge3Ball2Missing q r v.1.val : ℝ)) ^ 3 by ring]
          have h1 : 4 * (q : ℝ) ^ 2 * (rawVge3Ball2Missing q r v.1.val : ℝ) ≤
              (mu : ℝ) ^ (2 / 3 : ℝ) := by
            calc 4 * (q : ℝ) ^ 2 * (rawVge3Ball2Missing q r v.1.val : ℝ)
                = ((4 * (q : ℝ) ^ 2 * (rawVge3Ball2Missing q r v.1.val : ℝ)) ^ (3 : ℝ)) ^
                    ((1 : ℝ) / 3) := by rw [← Real.rpow_mul (by positivity)]; norm_num
              _ ≤ ((mu : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) :=
                  Real.rpow_le_rpow (by positivity) hcast (by norm_num)
              _ = (mu : ℝ) ^ (2 / 3 : ℝ) := by
                  rw [← Real.rpow_mul (by positivity)]; norm_num
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        have hcast_eq : (mu : ℝ) = ((closedBall G3 2 v).ncard : ℝ) +
            (rawVge3Ball2Missing q r v.1.val : ℝ) := by exact_mod_cast hmiss_eq
        linarith
      -- Hypothesis (iii): common-neighbor domination ≤ `mu^{2/3}` from `hnoB3`.
      have hcomm3 : ∀ u v : V3, u ≠ v →
          ({w : V3 | ∃ z : V3, G3.Adj u z ∧ G3.Adj v z ∧ G3.Adj w z}.ncard : ℝ) ≤
            (Fintype.card V3 : ℝ) ^ (2 / 3 : ℝ) := by
        intro u v huv
        have hnone1 := List.find?_eq_none.mp hnoB3 u.1.val (List.mem_range.mpr u.1.isLt)
        have hu3 : 3 ≤ rawListSize q r u.1.val := u.2
        have hsec_none : rawB3Second q r mu u.1.val = none := by
          cases h : rawB3Second q r mu u.1.val
          · rfl
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq, hu3, true_and] at hnone1
            change ¬ (rawB3Second q r mu u.1.val).isSome = true at hnone1
            simp [h] at hnone1
        have hnone2 := List.find?_eq_none.mp hsec_none v.1.val (List.mem_range.mpr v.1.isLt)
        have hv3 : 3 ≤ rawListSize q r v.1.val := v.2
        have huv_val : u.1.val ≠ v.1.val := fun h => huv (Subtype.ext (Fin.ext h))
        have hle_cube : (rawCommon3Count q r u.1.val v.1.val) ^ 3 ≤ mu * mu := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, hv3, true_and, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hnone2
          exact Nat.le_of_not_lt fun hlt => hnone2 ⟨huv_val, hlt⟩
        have hncard_eq : {w : V3 | ∃ z : V3, G3.Adj u z ∧ G3.Adj v z ∧ G3.Adj w z}.ncard =
            rawCommon3Count q r u.1.val v.1.val := by
          rw [Set.ncard_eq_toFinset_card', rawCommon3Count_eq_countP, List.countP_eq_length_filter]
          have hnd : ((List.range r.1).filter (fun w =>
            decide (3 ≤ rawListSize q r w) &&
              (List.range r.1).any fun z =>
                decide (3 ≤ rawListSize q r z) && rawAdj r u.1.val z && rawAdj r v.1.val z &&
                  rawAdj r w z)).Nodup := List.nodup_range.filter _
          rw [← List.toFinset_card_of_nodup hnd]
          refine Finset.card_bij (fun w _ => w.1.val) (fun w hw => ?_)
            (fun _ _ _ _ h => Subtype.ext (Fin.ext h)) (fun w hw => ?_)
          · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hw
            obtain ⟨z, huz, hvz, hwz⟩ := hw
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq, List.any_eq_true]
            exact ⟨w.1.isLt, w.2, z.1.val, z.1.isLt, ⟨⟨⟨z.2, huz⟩, hvz⟩, hwz⟩⟩
          · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq, List.any_eq_true] at hw
            obtain ⟨hwl, hw3, z, hzl, ⟨⟨⟨hz3, huz⟩, hvz⟩, hwz⟩⟩ := hw
            refine ⟨⟨⟨w, hwl⟩, hw3⟩, ?_, rfl⟩
            simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
            exact ⟨⟨⟨z, hzl⟩, hz3⟩, huz, hvz, hwz⟩
        rw [hcardV3, hncard_eq]
        have hcast :
            ((rawCommon3Count q r u.1.val v.1.val : ℝ) ^ (3 : ℝ)) ≤ (mu : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast, sq]
          exact_mod_cast hle_cube
        calc (rawCommon3Count q r u.1.val v.1.val : ℝ)
            = ((rawCommon3Count q r u.1.val v.1.val : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ ((mu : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (by positivity) hcast (by norm_num)
          _ = (mu : ℝ) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
      -- Proper `q`-coloring of `G3` from `φ` and `(P3)`.
      let φ3 : G3.Coloring (Fin q) := SimpleGraph.Coloring.mk (fun v => φ v.1) fun {x y} hxy => by
        intro heq
        exact LoopGraph.hasPropertyP3_iff.mp hP3 (φ x.1) (heq ▸ hφ.1 x.1 y.1 hxy)
      -- Pigeonhole: most frequent color class `a : Fin q` satisfies `Fintype.card V3 ≤ q * |A|`.
      have hex_a : ∃ a : Fin q,
          Fintype.card V3 ≤ q * (Finset.univ.filter fun v : V3 => φ3 v = a).card := by
        have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image Finset.univ
          (fun c : Fin q => (Finset.univ.filter fun v : V3 => φ3 v = c).card) hne
        refine ⟨a, ?_⟩
        have hsum : Fintype.card V3 =
            ∑ c : Fin q, (Finset.univ.filter fun v : V3 => φ3 v = c).card := by
          rw [← Finset.card_univ]
          exact Finset.card_eq_sum_card_fiberwise (f := φ3) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
        calc Fintype.card V3 = ∑ c : Fin q, (Finset.univ.filter fun v : V3 => φ3 v = c).card := hsum
          _ ≤ ∑ _c : Fin q, (Finset.univ.filter fun v : V3 => φ3 v = a).card :=
              Finset.sum_le_sum fun c _ => ha_max c (Finset.mem_univ c)
          _ = q * (Finset.univ.filter fun v : V3 => φ3 v = a).card := by simp
      obtain ⟨a, ha_freq⟩ := hex_a
      -- Apply `lemma_technical_general`!
      obtain ⟨S, Stilde, hSA, hdisj, hS_card, hSt_card, hdom⟩ :=
        lemma_technical_general hq G3 hcard2 hdeg3 hball3 hcomm3 φ3 ha_freq
      -- Show `S.card ≤ k` and `Stilde.card ≤ k`.
      have hcap_ge :
          (technicalConst q : ℝ) * (mu : ℝ) ^ (1 / 3 : ℝ) * Real.log (mu : ℝ) ≤ (k : ℝ) := by
        have hc := (cbrtCeil_rpow_bounds (by omega : 1 ≤ mu)).1
        have hlog := nat_log_le_size (by omega : 1 ≤ mu)
        dsimp only [k]; rw [b4Cap_eq]; push_cast
        have hlog_nn : (0 : ℝ) ≤ Real.log (mu : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ mu))
        gcongr
      rw [hcardV3] at hS_card hSt_card hdom
      have hS_le_k : S.card ≤ k := by exact_mod_cast hS_card.trans hcap_ge
      have hSt_le_k : Stilde.card ≤ k := by exact_mod_cast hSt_card.trans hcap_ge
      -- Encode `(a, S, Stilde, φ|Stilde)` into `idx < B ^ (2 * k + 1)` via `exists_base_repr`.
      let SL : List V3 := S.toList
      let StL : List V3 := Stilde.toList
      have hSL_len : SL.length ≤ k := by simpa [SL] using hS_le_k
      have hStL_len : StL.length ≤ k := by simpa [StL] using hSt_le_k
      have hmem_vge3 : ∀ x : V3, x.1.val ∈ vge3 := fun x =>
        (mem_rawVge3List_iff q r x.1.val).mpr ⟨x.1.isLt, x.2⟩
      have hpos_lt : ∀ x : V3, vge3.idxOf x.1.val < mu := fun x => by
        rw [← hvge3_len]; exact List.idxOf_lt_length_iff.mpr (hmem_vge3 x)
      let digits : Fin (2 * k + 1) → Fin B := fun t =>
        if h0 : t.val = 0 then ⟨a.val, by dsimp [B]; have := a.isLt; nlinarith⟩
        else if h1 : t.val ≤ k then
          if hs : t.val - 1 < SL.length then
            ⟨vge3.idxOf (SL[t.val - 1]'hs).1.val, by
              have := hpos_lt (SL[t.val - 1]'hs); dsimp [B]; nlinarith⟩
          else ⟨mu, by dsimp [B]; nlinarith⟩
        else
          if hst : t.val - (k + 1) < StL.length then
            let y := StL[t.val - (k + 1)]'hst
            ⟨vge3.idxOf y.1.val * q + (φ y.1).val, by
              have hp := hpos_lt y; have hc := (φ y.1).isLt; dsimp [B]; nlinarith⟩
          else ⟨q * mu, by dsimp [B]; omega⟩
      have hB_pos : 1 ≤ B := by dsimp [B]; omega
      obtain ⟨idx, hidx_lt, hidx_dig⟩ := exists_base_repr hB_pos (2 * k + 1) digits
      -- Verify the decoded lists `sL`, `stL`, and `aDec`.
      set aDec := min q ((idx % B) % q)
      set sL := rawB4DecodeS q mu k idx
      set stL := rawB4DecodeStilde q mu k idx
      have haDec_eq : aDec = a.val := by
        have h0 := hidx_dig ⟨0, by omega⟩
        simp only [pow_zero, Nat.div_one, digits, dite_true] at h0
        dsimp [aDec]
        rw [h0, Nat.mod_eq_of_lt a.isLt, Nat.min_eq_right a.isLt.le]
      have hidx_inj : ∀ x y : V3, vge3.idxOf x.1.val = vge3.idxOf y.1.val → x = y := by
        intro x y h
        have hxlt : vge3.idxOf x.1.val < vge3.length :=
          List.idxOf_lt_length_iff.mpr (hmem_vge3 x)
        have hylt : vge3.idxOf y.1.val < vge3.length :=
          List.idxOf_lt_length_iff.mpr (hmem_vge3 y)
        have hgx := List.getElem_idxOf hxlt
        have hgy := List.getElem_idxOf hylt
        have heq : x.1.val = y.1.val := by rw [← hgx, ← hgy]; simp [h]
        exact Subtype.ext (Fin.ext heq)
      have hsL_iff : ∀ x : V3, (sL.any fun d => d == vge3.idxOf x.1.val) = true ↔ x ∈ S := by
        intro x
        simp only [sL, rawB4DecodeS_eq_map, List.any_eq_true, List.mem_map, List.mem_range,
          beq_iff_eq]
        constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, hdeq⟩
          have hdj := hidx_dig ⟨j + 1, by omega⟩
          have hne0 : j + 1 ≠ 0 := by omega
          have hlek : j + 1 ≤ k := by omega
          simp only [digits, hne0, dite_false, hlek, dite_true, Nat.add_sub_cancel] at hdj
          change min (mu + 1) ((idx / B ^ (j + 1)) % B) = vge3.idxOf x.1.val at hdeq
          rw [hdj] at hdeq
          by_cases hs : j < SL.length
          · simp only [hs, dite_true] at hdeq
            have hlt := hpos_lt (SL[j]'hs)
            rw [Nat.min_eq_right (by omega)] at hdeq
            rw [← hidx_inj (SL[j]'hs) x hdeq]
            exact Finset.mem_toList.mp (List.getElem_mem hs)
          · simp only [hs, dite_false] at hdeq
            rw [Nat.min_eq_right (by omega)] at hdeq
            have := hpos_lt x; omega
        · intro hxS
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hxS)
          have hj' : j < SL.length := hj
          have hjk : j < k := lt_of_lt_of_le hj' hSL_len
          refine ⟨vge3.idxOf x.1.val, ⟨j, hjk, ?_⟩, rfl⟩
          have hdj := hidx_dig ⟨j + 1, by omega⟩
          have hne0 : j + 1 ≠ 0 := by omega
          have hlek : j + 1 ≤ k := by omega
          simp only [digits, hne0, dite_false, hlek, dite_true, Nat.add_sub_cancel, hj'] at hdj
          change (idx / B ^ (j + 1)) % B = vge3.idxOf (SL[j]'hj').1.val at hdj
          have hget' : SL[j]'hj' = x := hget
          rw [hget'] at hdj
          change min (mu + 1) ((idx / B ^ (j + 1)) % B) = vge3.idxOf x.1.val
          rw [hdj, Nat.min_eq_right (by have := hpos_lt x; omega)]
      have hstL_mem : ∀ e, e ∈ stL → e < q * mu →
          ∃ y ∈ Stilde, e = vge3.idxOf y.1.val * q + (φ y.1).val := by
        intro e he hlt
        simp only [stL, rawB4DecodeStilde_eq_map, List.mem_map, List.mem_range] at he
        obtain ⟨j, hj, rfl⟩ := he
        have hdj := hidx_dig ⟨k + 1 + j, by omega⟩
        have hne0 : k + 1 + j ≠ 0 := by omega
        have hgtk : ¬ (k + 1 + j ≤ k) := by omega
        have hsub : k + 1 + j - (k + 1) = j := by omega
        simp only [digits, hne0, dite_false, hgtk, hsub] at hdj
        change min (q * mu + 1) ((idx / B ^ (k + 1 + j)) % B) < q * mu at hlt
        change ∃ y ∈ Stilde, min (q * mu + 1) ((idx / B ^ (k + 1 + j)) % B) = _
        rw [hdj] at hlt ⊢
        by_cases hst : j < StL.length
        · simp only [hst, dite_true] at hlt ⊢
          let y := StL[j]'hst
          have hy_lt : vge3.idxOf y.1.val * q + (φ y.1).val < q * mu := by
            have hp := hpos_lt y; have hc := (φ y.1).isLt; nlinarith only [hp, hc, hq]
          exact ⟨y, Finset.mem_toList.mp (List.getElem_mem hst), Nat.min_eq_right (by omega)⟩
        · simp only [hst, dite_false] at hlt
          rw [Nat.min_eq_right (by omega)] at hlt; omega
      have hstL_in : ∀ y ∈ Stilde, vge3.idxOf y.1.val * q + (φ y.1).val ∈ stL := by
        intro y hy
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hy)
        have hj' : j < StL.length := hj
        have hjk : j < k := lt_of_lt_of_le hj' hStL_len
        simp only [stL, rawB4DecodeStilde_eq_map, List.mem_map, List.mem_range]
        refine ⟨j, hjk, ?_⟩
        have hdj := hidx_dig ⟨k + 1 + j, by omega⟩
        have hne0 : k + 1 + j ≠ 0 := by omega
        have hgtk : ¬ (k + 1 + j ≤ k) := by omega
        have hsub : k + 1 + j - (k + 1) = j := by omega
        simp only [digits, hne0, dite_false, hgtk, hsub, hj', dite_true] at hdj
        change (idx / B ^ (k + 1 + j)) % B =
          vge3.idxOf (StL[j]'hj').1.val * q + (φ (StL[j]'hj').1).val at hdj
        have hget' : StL[j]'hj' = y := hget
        rw [hget'] at hdj
        have hy_lt : vge3.idxOf y.1.val * q + (φ y.1).val < q * mu := by
          have hp := hpos_lt y; have hc := (φ y.1).isLt; nlinarith only [hp, hc, hq]
        change min (q * mu + 1) ((idx / B ^ (k + 1 + j)) % B) = _
        rw [hdj, Nat.min_eq_right (by omega)]
      have hq_pos : 0 < q := by omega
      have hfc_spec : ∀ u : Fin (rawToFinListGraph r hr).n,
          rawB4FixedColor q aDec vge3 sL stL u.val = q ∨
            rawB4FixedColor q aDec vge3 sL stL u.val = (φ u).val := by
        intro u
        rw [rawB4FixedColor_eq]; dsimp only
        by_cases hpos : vge3.idxOf u.val < vge3.length
        · simp only [hpos, decide_true, ite_true]
          have hu_mem : u.val ∈ vge3 := List.idxOf_lt_length_iff.mp hpos
          have hu3 : 3 ≤ rawListSize q r u.val := ((mem_rawVge3List_iff q r u.val).mp hu_mem).2
          let uf : V3 := ⟨u, hu3⟩
          by_cases hs : (sL.any fun d => d == vge3.idxOf u.val) = true
          · simp only [hs, ite_true]
            right
            have huA := hSA ((hsL_iff uf).mp hs)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huA
            have hφu : φ u = a := huA
            rw [haDec_eq, hφu]
          · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ite_false]
            cases hfind : stL.find? (fun e =>
                decide (e < q * vge3.length) && (e / q == vge3.idxOf u.val) &&
                  (e % q != aDec)) with
            | none => exact Or.inl rfl
            | some e =>
              right; dsimp only [Option.elim]
              have hem := List.mem_of_find?_eq_some hfind
              have hep := List.find?_some hfind
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hvge3_len] at hep
              obtain ⟨y, _, he_eq⟩ := hstL_mem e hem hep.1.1
              have hdiv : e / q = vge3.idxOf y.1.val := by
                rw [he_eq, Nat.mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (φ y.1).isLt,
                  add_zero]
              have hmod : e % q = (φ y.1).val := by
                rw [he_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (φ y.1).isLt]
              rw [hmod, hidx_inj y uf (hdiv.symm.trans hep.1.2)]
        · simp [hpos]
      have hfc_S : ∀ x ∈ S, rawB4FixedColor q aDec vge3 sL stL x.1.val = a.val := by
        intro x hx
        rw [rawB4FixedColor_eq]; dsimp only
        have hlt : vge3.idxOf x.1.val < vge3.length := List.idxOf_lt_length_iff.mpr (hmem_vge3 x)
        have hs : (sL.any fun d => d == vge3.idxOf x.1.val) = true := (hsL_iff x).mpr hx
        simp only [hlt, decide_true, ite_true, hs, haDec_eq]
      have hfc_St : ∀ y ∈ Stilde,
          rawB4FixedColor q aDec vge3 sL stL y.1.val = (φ y.1).val ∧ φ y.1 ≠ a := by
        intro y hy
        have hy_notA : y ∉ Finset.univ.filter (fun v : V3 => φ3 v = a) :=
          Finset.disjoint_left.mp hdisj hy
        have hne_a : φ y.1 ≠ a := fun h => hy_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        refine ⟨?_, hne_a⟩
        have hs_f : (sL.any fun d => d == vge3.idxOf y.1.val) = false :=
          Bool.eq_false_iff.mpr (fun h => hy_notA (hSA ((hsL_iff y).mp h)))
        have hlt : vge3.idxOf y.1.val < vge3.length := List.idxOf_lt_length_iff.mpr (hmem_vge3 y)
        rw [rawB4FixedColor_eq]; dsimp only
        simp only [hlt, decide_true, ite_true, hs_f, Bool.false_eq_true, ite_false]
        let e0 := vge3.idxOf y.1.val * q + (φ y.1).val
        have he0_in : e0 ∈ stL := hstL_in y hy
        have he0_pred : (decide (e0 < q * vge3.length) && (e0 / q == vge3.idxOf y.1.val) &&
            (e0 % q != aDec)) = true := by
          have hp := hpos_lt y; have hc := (φ y.1).isLt
          have hdiv : e0 / q = vge3.idxOf y.1.val := by
            dsimp [e0]; rw [Nat.mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hc, add_zero]
          have hmod : e0 % q = (φ y.1).val := by
            dsimp [e0]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, hvge3_len, hdiv,
            hmod, haDec_eq]
          exact ⟨⟨by dsimp [e0]; nlinarith only [hp, hc, hq], trivial⟩, fun h => hne_a (Fin.ext h)⟩
        cases hfind : stL.find? (fun e =>
            decide (e < q * vge3.length) && (e / q == vge3.idxOf y.1.val) && (e % q != aDec)) with
        | none => exact absurd (List.find?_eq_none.mp hfind e0 he0_in) (by simp [he0_pred])
        | some e =>
          dsimp only [Option.elim]
          have hem := List.mem_of_find?_eq_some hfind
          have hep := List.find?_some hfind
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hvge3_len] at hep
          obtain ⟨y', _, he_eq⟩ := hstL_mem e hem hep.1.1
          have hdiv : e / q = vge3.idxOf y'.1.val := by
            rw [he_eq, Nat.mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (φ y'.1).isLt,
              add_zero]
          have hmod : e % q = (φ y'.1).val := by
            rw [he_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (φ y'.1).isLt]
          rw [hmod, hidx_inj y' y (hdiv.symm.trans hep.1.2)]
      -- Now verify `φ` survives `rawFixB4Lists` + `rawReduceR1`, and R1 drops all of `D`.
      let rpre := rawFixB4Lists q aDec r vge3 sL stL
      let rc := rawReduceR1 H rpre
      have hpre := rawFixB4Lists_valid aDec r hr vge3 sL stL
      obtain ⟨hrc, _, hsub_rc, hhom_rc, hR1c⟩ := rawReduceR1_spec H rpre hpre
      have hhom_pre : HasListHomomorphism (rawToFinListGraph rpre hpre).toSimpleGraph H
          (rawToFinListGraph rpre hpre).listFinset := by
        refine hasListHomomorphism_iff.mpr ⟨φ, isListHomomorphism_iff.mpr ⟨hφ.1, fun u => ?_⟩⟩
        rw [FinListGraph.mem_listFinset]
        change rawHasColor q rpre u.val (φ u).val = true
        rw [rawFixB4Lists_getD aDec r vge3 sL stL u.isLt (φ u).isLt]
        dsimp only
        have hmu_u : rawHasColor q r u.val (φ u).val = true :=
          (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 u)
        rcases hfc_spec u with hq_eq | hφ_eq
        · rw [hq_eq]; simp [hmu_u]
        · rw [hφ_eq]; simp [(φ u).isLt, hmu_u]
      have hhom_c : HasListHomomorphism (rawToFinListGraph rc hrc).toSimpleGraph H
          (rawToFinListGraph rc hrc).listFinset := hhom_rc.mpr hhom_pre
      have hne0_rc : ∀ u : Fin (rawToFinListGraph rc hrc).n,
          ((rawToFinListGraph rc hrc).listFinset u).card ≠ 0 := by
        intro u h0
        obtain ⟨ψ, hψ⟩ := hasListHomomorphism_iff.mp hhom_c
        have hmem := (isListHomomorphism_iff.mp hψ).2 u
        rw [Finset.card_eq_zero.mp h0] at hmem
        exact Finset.notMem_empty _ hmem
      have hsub_r : ∀ u < r.1, ∀ c < q,
          rawHasColor q rc u c = true → rawHasColor q r u c = true := by
        intro u hu c hc h
        have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hsub_rc ⟨u, hu⟩
          ((FinListGraph.mem_listFinset (rawToFinListGraph rc hrc) ⟨u, hu⟩ ⟨c, hc⟩).mpr h))
        change rawHasColor q rpre u c = true at h1
        rw [rawFixB4Lists_getD aDec r vge3 sL stL hu hc] at h1
        dsimp only at h1
        split_ifs at h1
        · exact (Bool.and_eq_true _ _).mp h1 |>.1
        · exact h1
      have hsing_S : ∀ x ∈ S,
          (rawToFinListGraph rc hrc).listFinset ⟨x.1.val, x.1.isLt⟩ = {a} := by
        intro x hx
        let xf : Fin (rawToFinListGraph rc hrc).n := ⟨x.1.val, x.1.isLt⟩
        have hsub_s : (rawToFinListGraph rc hrc).listFinset xf ⊆ {a} := by
          intro c hc
          have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hsub_rc xf hc)
          change rawHasColor q rpre x.1.val c.val = true at h1
          rw [rawFixB4Lists_getD aDec r vge3 sL stL x.1.isLt c.isLt] at h1
          dsimp only at h1
          rw [hfc_S x hx] at h1
          simp only [a.isLt, decide_true, ite_true, Bool.and_eq_true, beq_iff_eq] at h1
          exact Finset.mem_singleton.mpr (Fin.ext h1.2)
        have hne : ((rawToFinListGraph rc hrc).listFinset ⟨x.1.val, x.1.isLt⟩).card ≠ 0 :=
          hne0_rc xf
        exact Finset.eq_of_subset_of_card_le hsub_s (by rw [Finset.card_singleton]; omega)
      have hsing_St : ∀ y ∈ Stilde,
          (rawToFinListGraph rc hrc).listFinset ⟨y.1.val, y.1.isLt⟩ = {φ y.1} := by
        intro y hy
        let yf : Fin (rawToFinListGraph rc hrc).n := ⟨y.1.val, y.1.isLt⟩
        have hsub_s : (rawToFinListGraph rc hrc).listFinset yf ⊆ {φ y.1} := by
          intro c hc
          have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hsub_rc yf hc)
          change rawHasColor q rpre y.1.val c.val = true at h1
          rw [rawFixB4Lists_getD aDec r vge3 sL stL y.1.isLt c.isLt] at h1
          dsimp only at h1
          rw [(hfc_St y hy).1] at h1
          simp only [(φ y.1).isLt, decide_true, ite_true, Bool.and_eq_true, beq_iff_eq] at h1
          exact Finset.mem_singleton.mpr (Fin.ext h1.2)
        have hne : ((rawToFinListGraph rc hrc).listFinset ⟨y.1.val, y.1.isLt⟩).card ≠ 0 :=
          hne0_rc yf
        exact Finset.eq_of_subset_of_card_le hsub_s (by rw [Finset.card_singleton]; omega)
      let T : Set V3 := (S : Set V3) ∪ (Stilde : Set V3) ∪
        (setOpenNeighborhood G3 (S : Set V3) ∩ setOpenNeighborhood G3 (Stilde : Set V3))
      let Dset : Set V3 := setClosedNeighborhood G3 T
      have hT_l1 : ∀ z ∈ T,
          (⟨z.1.val, z.1.isLt⟩ : Fin (rawToFinListGraph rc hrc).n) ∈
            layerOne (rawToFinListGraph rc hrc).listFinset := by
        intro z hz
        let zf : Fin (rawToFinListGraph rc hrc).n := ⟨z.1.val, z.1.isLt⟩
        rw [mem_layerOne]
        rcases hz with (hzS | hzSt) | ⟨hzNS, hzNSt⟩
        · rw [hsing_S z hzS, Finset.card_singleton]
        · rw [hsing_St z hzSt, Finset.card_singleton]
        · obtain ⟨⟨x, hxS, hxz⟩, _⟩ := mem_setOpenNeighborhood.mp hzNS
          obtain ⟨⟨y, hySt, hyz⟩, _⟩ := mem_setOpenNeighborhood.mp hzNSt
          have hz_sub : (rawToFinListGraph rc hrc).listFinset zf ⊆
              Finset.univ.filter fun c : Fin q => H.Adj a c ∧ H.Adj (φ y.1) c := by
            intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨isR1Closed_iff.mp hR1c ⟨x.1.val, x.1.isLt⟩ a (hsing_S x hxS) zf hxz c hc,
              isR1Closed_iff.mp hR1c ⟨y.1.val, y.1.isLt⟩ (φ y.1) (hsing_St y hySt) zf hyz c hc⟩
          have hle1 : ((rawToFinListGraph rc hrc).listFinset ⟨z.1.val, z.1.isLt⟩).card ≤ 1 :=
            (Finset.card_le_card hz_sub).trans
              (card_inter_le_one_of_P2 hP2 (hfc_St y hySt).2.symm)
          have hne : ((rawToFinListGraph rc hrc).listFinset ⟨z.1.val, z.1.isLt⟩).card ≠ 0 :=
            hne0_rc zf
          omega
      let Dfin : Finset (Fin r.1) := Dset.toFinset.map
        ⟨fun w => ⟨w.1.val, w.1.isLt⟩, fun _ _ h => Subtype.ext (Fin.ext (congrArg Fin.val h))⟩
      have hDfin_card : Dfin.card = Dset.ncard := by
        rw [Finset.card_map, Set.ncard_eq_toFinset_card' Dset]
      have hdropD := rawVge3Count_drop_le r rc rfl hsub_r Dfin fun w hw => by
        obtain ⟨wf, hwfD, hweq⟩ := Finset.mem_map.mp hw
        have hwval : w.val = wf.1.val := congrArg Fin.val hweq.symm
        refine ⟨by rw [hwval]; exact wf.2, ?_⟩
        rw [rawListSize_eq_card rc hrc w]
        have hwf_mem : wf ∈ Dset := Set.mem_toFinset.mp hwfD
        rcases mem_setClosedNeighborhood.mp hwf_mem with hwT | ⟨z, hzT, hzw⟩
        · have hl1 := hT_l1 wf hwT
          rw [mem_layerOne] at hl1
          have hweq' : w = ⟨wf.1.val, wf.1.isLt⟩ := Fin.ext hwval
          have hcard1 : ((rawToFinListGraph rc hrc).listFinset w).card = 1 := by
            rw [hweq']; exact hl1
          omega
        · have hl1 := hT_l1 z hzT
          have hzw' : (rawToFinListGraph rc hrc).toSimpleGraph.Adj
              ⟨z.1.val, z.1.isLt⟩ w := by
            change rawAdj r z.1.val w.val = true
            rw [hwval]; exact hzw
          exact card_list_le_two_of_adj_layerOne hP1 hR1c hl1 hzw'
      rw [hDfin_card] at hdropD
      have hgood : 2 * q * rawVge3Count q rc ≤ (2 * q - 1) * mu := by
        have hcast1 : (rawVge3Count q rc : ℝ) + (Dset.ncard : ℝ) ≤ (mu : ℝ) := by
          exact_mod_cast hdropD
        have hmul : (mu : ℝ) ≤ 2 * (q : ℝ) * (Dset.ncard : ℝ) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hdom
          linarith
        have h2q : 2 * (q : ℝ) * (rawVge3Count q rc : ℝ) ≤ (2 * (q : ℝ) - 1) * (mu : ℝ) := by
          nlinarith only [hcast1, hmul, hq]
        have h2q_nat : 2 * q * rawVge3Count q rc ≤ (2 * q - 1) * mu := by
          have h1 : 1 ≤ 2 * q := by omega
          have hcast2 : ((2 * q * rawVge3Count q rc : ℕ) : ℝ) ≤ (((2 * q - 1) * mu : ℕ) : ℝ) := by
            push_cast [Nat.cast_sub h1]
            linarith
          exact_mod_cast hcast2
        exact h2q_nat
      have hch : childB4 H r mu idx = rc := by
        simp [childB4_eq, B, k, vge3, aDec, sL, stL, rpre, rc, hgood]
      refine ⟨idx, hidx_lt, hch ▸ hrc, ?_⟩
      exact (hasListHomomorphism_of_raw_eq hch _ hrc).mpr hhom_c
    · -- Backward soundness: `childB4` only removes colors (`L' ⊆ L`) or returns `rawFailInst`.
      rintro ⟨idx, _, hc, hhom⟩
      let a := min q ((idx % B) % q)
      let sL := rawB4DecodeS q mu k idx
      let stL := rawB4DecodeStilde q mu k idx
      let rc := rawReduceR1 H (rawFixB4Lists q a r vge3 sL stL)
      by_cases hgood : 2 * q * rawVge3Count q rc ≤ (2 * q - 1) * mu
      · have hch : childB4 H r mu idx = rc := by
          simp [childB4_eq, B, k, vge3, a, sL, stL, rc, hgood]
        have hpre := rawFixB4Lists_valid a r hr vge3 sL stL
        obtain ⟨hrc, _, _, hhom_rc, _⟩ := rawReduceR1_spec H (rawFixB4Lists q a r vge3 sL stL) hpre
        have hhom' := (hasListHomomorphism_of_raw_eq hch hc hrc).mp hhom
        obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp (hhom_rc.mp hhom')
        rw [isListHomomorphism_iff] at hφ
        refine hasListHomomorphism_iff.mpr ⟨φ, isListHomomorphism_iff.mpr ⟨hφ.1, fun u => ?_⟩⟩
        have h := (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 u)
        change rawHasColor q (rawFixB4Lists q a r vge3 sL stL) u.val (φ u).val = true at h
        rw [rawFixB4Lists_getD a r vge3 sL stL u.isLt (φ u).isLt] at h
        rw [FinListGraph.mem_listFinset]
        dsimp only at h
        split_ifs at h
        · exact (Bool.and_eq_true _ _).mp h |>.1
        · exact h
      · have hch : childB4 H r mu idx = rawFailInst q := by
          simp [childB4_eq, B, k, vge3, a, sL, stL, rc, hgood]
        exact absurd ((hasListHomomorphism_of_raw_eq hch hc (rawFailInst_valid q)).mp hhom)
          (not_hom_failInst H)

end Diam2RuleB4

end Papers.arxiv_2104_13860
