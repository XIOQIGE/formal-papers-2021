module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa, Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", arXiv:2107.00223,
   https://arxiv.org/abs/2107.00223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2107_00223.Defs
public import Papers.arxiv_2107_00223.BinarySearch

import CslibFrontier.Computability.Circuit.Depth
import Papers.arxiv_2107_00223.DiscretizedEmbed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold-Circuit Simulation of Discretized Circuits (Appendix 7.6)

Proves the main simulation theorem `exists_thresholdCircuit_simulating_discretized` of Appendix 7.6
of `arXiv:2107.00223` (`disj.tex:934-1065`), converting any discretized circuit with an interval
silent range into an equivalent threshold circuit with controlled size, depth, energy, and weight.
-/

public section

namespace Papers.arxiv_2107_00223

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-- Helper: transport a `Fin l.length` sum along a list equality `l₁ = l₂`. -/
private theorem sum_fin_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (f : α → ℝ) :
    (∑ r : Fin l₁.length, f (l₁[r])) = ∑ r : Fin l₂.length, f (l₂[r]) := by
  subst h; rfl

/-- Helper: sum over `Fin [x].length` evaluates at `x`. -/
private theorem sum_fin_singleton {α : Type*} (x : α) (f : α → ℝ) :
    (∑ r : Fin [x].length, f ([x][r])) = f x := by
  rw [← List.sum_ofFn]
  simp

/-- Helper: embed a binary-search tree for a finite set `P ⊆ A` (optionally sign-flipped via
`sgn : ℤ` with `sgn = 1` or `sgn = -1`) on top of an existing threshold program `p0`, producing
at most `2 * P.card` gates with exact leaf-sum evaluation and at most `H` active gates on `P`
(and `0` outside `P`). -/
private theorem embed_signed_bst
    {n M H prior D₀ : ℕ} {act : ℝ → ℝ} {α thr : ℝ}
    (p0 : Program WeightedThreshold.signature (2 * n) prior)
    (hp0W : HasSimpleIntWeightsLe p0 M)
    (wx : Fin (2 * n) → ℤ) (hwx : ∀ i, |wx i| ≤ (M : ℤ))
    (refs : List (Fin prior)) (hrefs_nodup : refs.Nodup)
    (hrefs_dep : ∀ j : Fin refs.length, p0.depths (refs[j]) ≤ D₀)
    (wg : Fin refs.length → ℤ) (hwg : ∀ j, |wg j| ≤ (M : ℤ))
    (pot : (Fin n → Bool) → (Fin n → Bool) → ℤ)
    (hpot_real : ∀ a b : Fin n → Bool,
      (pot a b : ℝ) =
        (∑ i : Fin (2 * n), (wx i : ℝ) *
          ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℝ)) +
        (∑ j : Fin refs.length, (wg j : ℝ) *
          ((p0.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs[j])).toNat : ℝ)))
    (A P : Finset ℤ) (hPA : P ⊆ A)
    (hpot_mem_A : ∀ a b, pot a b ∈ A)
    (hA_card : A.card ≤ M)
    (hM_margin : ∀ p ∈ A, ∀ q ∈ A, p - q < (M : ℤ))
    (hP_lt : ∀ p ∈ A, p ∉ P → ∀ q ∈ P, p < q)
    (hH_ge : Nat.clog 2 M + 1 ≤ H)
    (targetVal : ℤ → ℝ)
    (htarget_att : ∀ q ∈ P, ∃ a₀ b₀, targetVal q = targetVal (pot a₀ b₀)) :
    ∃ (add : ℕ) (prog : Program WeightedThreshold.signature (2 * n) (prior + add))
      (leaves : List (Fin (prior + add) × ℝ)),
      add ≤ 2 * P.card ∧
      (∀ x (j : Fin prior),
        prog.eval WeightedThreshold.interpretation x (j.castAdd add) =
          p0.eval WeightedThreshold.interpretation x j) ∧
      (∀ j : Fin prior, prog.depths (j.castAdd add) = p0.depths j) ∧
      (leaves.map Prod.fst).Nodup ∧
      (∀ p ∈ leaves, prior ≤ p.1.1) ∧
      (∀ p ∈ leaves, prog.depths p.1 ≤ D₀ + H) ∧
      (∀ p ∈ leaves, ∃ a₀ b₀, p.2 = targetVal (pot a₀ b₀)) ∧
      (∀ a b, (∑ r : Fin leaves.length, (leaves[r]).2 *
        ((prog.eval WeightedThreshold.interpretation
          (WeightedThreshold.inputOfSplit (splitInputs n) a b) (leaves[r]).1).toNat : ℝ)) =
        if pot a b ∈ P then targetVal (pot a b) else 0) ∧
      (∀ a b, (Finset.univ.filter fun k : Fin add =>
        prog.eval WeightedThreshold.interpretation
          (WeightedThreshold.inputOfSplit (splitInputs n) a b)
          (Fin.natAdd prior k) = true).card ≤
        if pot a b ∈ P then H else 0) ∧
      HasSimpleIntWeightsLe prog M := by
  classical
  have _ := (act, α, thr)
  by_cases hne : P.Nonempty
  · let T := BSTree.ofFinset P hne
    obtain ⟨hTv, hTo, hTc, hTh⟩ := BSTree.ofFinset_props P hne
    obtain ⟨emb⟩ := exists_embeddedBST p0 hp0W T wx hwx refs hrefs_nodup hrefs_dep wg hwg
      pot hpot_real
    have hadd_le : emb.added ≤ 2 * P.card := by rw [emb.added_eq, hTc]; omega
    have hTh_le : T.height ≤ Nat.clog 2 M :=
      hTh.trans (Nat.clog_mono_right 2 ((Finset.card_le_card hPA).trans hA_card))
    let lpSub : List { s : List Bool // s ∈ T.leafPaths } := T.leafPaths.attach.toList
    have hlpSub_nodup : lpSub.Nodup := Finset.nodup_toList _
    have hval_of_leaf : ∀ s ∈ T.leafPaths, s ∈ T.validPaths := fun s hs => by
      rw [T.validPaths_eq_union.1]; exact Finset.mem_union_right _ hs
    let leaves : List (Fin (prior + emb.added) × ℝ) :=
      lpSub.map fun s =>
        (Fin.natAdd prior (emb.nodeIdx ⟨s.1, hval_of_leaf s.1 s.2⟩), targetVal (T.pivotAt s.1))
    refine ⟨emb.added, emb.prog, leaves, hadd_le, emb.preserves_eval, emb.preserves_depths,
      ?_, ?_, ?_, ?_, ?_, ?_, emb.weights_ok⟩
    · simp only [leaves, List.map_map]
      refine hlpSub_nodup.map fun s₁ s₂ heq => ?_
      have h1 : emb.nodeIdx ⟨s₁.1, hval_of_leaf s₁.1 s₁.2⟩ =
          emb.nodeIdx ⟨s₂.1, hval_of_leaf s₂.1 s₂.2⟩ :=
        Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
      have h2 := emb.nodeIdx_bijective.1 h1
      exact Subtype.ext (congrArg (fun x : { s // s ∈ T.validPaths } => x.1) h2)
    · intro p hp
      rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
      simp
    · intro p hp
      rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
      have hd : emb.prog.depths (Fin.natAdd prior (emb.nodeIdx ⟨s.1, hval_of_leaf s.1 s.2⟩)) ≤
          D₀ + s.1.length + 1 := emb.depth_node ⟨s.1, hval_of_leaf s.1 s.2⟩
      have hlen := T.length_le_height (hval_of_leaf s.1 s.2)
      exact hd.trans (by omega)
    · intro p hp
      rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
      have hpiv_mem : T.pivotAt s.1 ∈ P := by
        rw [← hTv]; exact T.pivotAt_mem_values hTo (hval_of_leaf s.1 s.2)
      exact htarget_att _ hpiv_mem
    · intro a b
      have hpotA : pot a b ∈ A := hpot_mem_A a b
      have hsum_fin :
          (∑ r : Fin leaves.length, (leaves[r]).2 *
            ((emb.prog.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) (leaves[r]).1).toNat : ℝ)) =
          ∑ s ∈ T.leafPaths.attach,
            targetVal (T.pivotAt s.1) * ((bsEval T M (pot a b) s.1).toNat : ℝ) := by
        have hlist :
            (∑ r : Fin leaves.length, (leaves[r]).2 *
              ((emb.prog.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b) (leaves[r]).1).toNat : ℝ)) =
            (lpSub.map fun s =>
              targetVal (T.pivotAt s.1) * ((bsEval T M (pot a b) s.1).toNat : ℝ)).sum := by
          rw [← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp [leaves]) fun i hi1 hi2 => ?_
          simp only [List.getElem_ofFn, Fin.getElem_fin, leaves, List.getElem_map, emb.eval_node]
        rw [hlist, ← List.sum_toFinset _ hlpSub_nodup]
        simp only [lpSub, Finset.toList_toFinset]
      rw [hsum_fin]
      by_cases hmem : pot a b ∈ P
      · simp only [hmem, ↓reduceIte]
        have hpT : pot a b ∈ T.values := hTv.symm ▸ hmem
        have hW : ∀ q ∈ T.values, pot a b - q < (M : ℤ) := fun q hq =>
          hM_margin _ hpotA _ (hPA (hTv ▸ hq))
        obtain ⟨_, hleaf_iff⟩ := claim_t_max_le_p hTo (Int.natCast_nonneg M) hW hpT
        obtain ⟨hlp, hpiv, _⟩ := T.leafPathOf_props hTo hpT
        rw [Finset.sum_eq_single ⟨T.leafPathOf (pot a b), hlp⟩]
        · have ht : bsEval T M (pot a b) (T.leafPathOf (pot a b)) = true :=
            (hleaf_iff _ hlp).mpr rfl
          simp [hpiv, ht]
        · intro s _ hne'
          have hne'' : s.1 ≠ T.leafPathOf (pot a b) := fun h => hne' (Subtype.ext h)
          have hf : bsEval T M (pot a b) s.1 = false :=
            Bool.eq_false_iff.mpr fun ht => hne'' ((hleaf_iff s.1 s.2).mp ht)
          rw [hf]; simp
        · intro h; exact absurd (Finset.mem_attach _ _) h
      · simp only [hmem, ↓reduceIte]
        have hlt : ∀ q ∈ T.values, pot a b < q := fun q hq =>
          hP_lt (pot a b) hpotA hmem q (hTv ▸ hq)
        refine Finset.sum_eq_zero fun s _ => ?_
        have hf := claim_p_lt_t_max hTo (Int.natCast_nonneg M) hlt s.1 (hval_of_leaf s.1 s.2)
        rw [hf]; simp
    · intro a b
      have hpotA : pot a b ∈ A := hpot_mem_A a b
      have hcard_eq : (Finset.univ.filter fun k : Fin emb.added =>
          emb.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b)
            (Fin.natAdd prior k) = true).card =
          (T.validPaths.filter fun s => bsEval T M (pot a b) s = true).card := by
        refine Finset.card_nbij (fun k => (Equiv.ofBijective emb.nodeIdx
          emb.nodeIdx_bijective |>.symm k).1) ?_ ?_ ?_
        · intro k hk
          set s := (Equiv.ofBijective emb.nodeIdx emb.nodeIdx_bijective).symm k
          have hs_eq : emb.nodeIdx s = k :=
            (Equiv.ofBijective emb.nodeIdx emb.nodeIdx_bijective).apply_symm_apply k
          have hkt := (Finset.mem_filter.mp hk).2
          rw [← hs_eq, emb.eval_node] at hkt
          exact Finset.mem_filter.mpr ⟨s.2, hkt⟩
        · intro k₁ _ k₂ _ heq
          exact (Equiv.ofBijective emb.nodeIdx emb.nodeIdx_bijective).symm.injective
            (Subtype.ext heq)
        · intro s hs
          obtain ⟨hsv, hst⟩ := Finset.mem_filter.mp hs
          refine ⟨emb.nodeIdx ⟨s, hsv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [emb.eval_node]; exact hst
          · simp
      rw [hcard_eq]
      by_cases hmem : pot a b ∈ P
      · simp only [hmem, ↓reduceIte]
        have hpT : pot a b ∈ T.values := hTv.symm ▸ hmem
        have hW : ∀ q ∈ T.values, pot a b - q < (M : ℤ) := fun q hq =>
          hM_margin _ hpotA _ (hPA (hTv ▸ hq))
        have hact := card_active_bsEval_le hTo (Int.natCast_nonneg M) hW hpT
        have hTh' : T.height + 1 ≤ H := by omega
        exact hact.trans hTh'
      · simp only [hmem, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro s hs
        have hlt : ∀ q ∈ T.values, pot a b < q := fun q hq =>
          hP_lt (pot a b) hpotA hmem q (hTv ▸ hq)
        rw [claim_p_lt_t_max hTo (Int.natCast_nonneg M) hlt s hs]
        exact Bool.false_ne_true
  · refine ⟨0, p0, [], by simp, fun _ _ => rfl, fun _ => rfl, by simp,
      by simp, by simp, by simp, ?_, ?_, hp0W⟩
    · intro a b
      have hnot : pot a b ∉ P := fun h => hne ⟨pot a b, h⟩
      simp [hnot]
    · intro a b
      have hnot : pot a b ∉ P := fun h => hne ⟨pot a b, h⟩
      simp [hnot]

/-- Classifier-gate step for `SimPrefix`: appends 1 threshold gate computing the classifier
output of gate `gt = ⟨m, hm⟩`. -/
private theorem simPrefix_step_classifier
    {n M H m : ℕ} {act : ℝ → ℝ} {c : DiscretizedCircuit n} {α : ℝ}
    (hα : 0 < α) (hH_pos : 1 ≤ H) {hm : m + 1 ≤ c.size}
    (pref : SimPrefix act c α M M H m (Nat.le_of_succ_le hm))
    (wx : Fin (2 * n) → ℤ) (hwx_le_M : ∀ i, |wx i| ≤ (M : ℤ))
    (refs : List (Fin pref.total)) (hrefs_nodup : refs.Nodup)
    (wg : Fin refs.length → ℤ) (hwg_le : ∀ j, |wg j| ≤ (M : ℤ))
    (hrefs_dep : ∀ j : Fin refs.length,
      pref.prog.depths (refs[j]) ≤ (c.program.depths ⟨m, hm⟩ - 1) * H)
    (pot : (Fin n → Bool) → (Fin n → Bool) → ℤ)
    (hpot_real : ∀ a b : Fin n → Bool,
      (pot a b : ℝ) =
        (∑ i : Fin (2 * n), (wx i : ℝ) *
          ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℝ)) +
        (∑ j : Fin refs.length, (wg j : ℝ) *
          ((pref.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs[j])).toNat : ℝ)))
    (hpot_disc : ∀ a b : Fin n → Bool,
      (pot a b : ℝ) = α * (∑ idx : Fin (c.program.lines ⟨m, hm⟩).op.arity,
        (c.program.lines ⟨m, hm⟩).op.weight idx *
          Wire.elim (realInputOfSplit n a b)
            (c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b))
            ((c.program.lines ⟨m, hm⟩).wires idx)))
    (hclf_gt : (c.program.lines ⟨m, hm⟩).op.isClassifier = true) :
    Nonempty (SimPrefix act c α M M H (m + 1) hm) := by
  classical
  let gt : Fin c.size := ⟨m, hm⟩
  let spec : SparseGateSpec n pref.total :=
    { wx := wx
      gateRefs := refs
      gateRefs_nodup := hrefs_nodup
      wg := wg
      threshold := α * (c.program.lines gt).op.threshold }
  let progNew := pref.prog.gate spec.toLine
  have hnew_eval : ∀ a b : Fin n → Bool,
      progNew.eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs n) a b) (Fin.last pref.total) =
      decide (c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b) gt ≠ 0) := by
    intro a b
    rw [Program.eval_gate_last, SparseGateSpec.toLine_eval, ← hpot_real, hpot_disc]
    dsimp only [gt]
    rw [discretizedEval_classifier act c.program (realInputOfSplit n a b) ⟨m, hm⟩ hclf_gt]
    have hiff : α * (c.program.lines ⟨m, hm⟩).op.threshold ≤
        α * (∑ idx : Fin (c.program.lines ⟨m, hm⟩).op.arity,
          (c.program.lines ⟨m, hm⟩).op.weight idx *
            Wire.elim (realInputOfSplit n a b)
              (c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b))
              ((c.program.lines ⟨m, hm⟩).wires idx)) ↔
        0 ≤ (∑ idx : Fin (c.program.lines ⟨m, hm⟩).op.arity,
          (c.program.lines ⟨m, hm⟩).op.weight idx *
            Wire.elim (realInputOfSplit n a b)
              (c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b))
              ((c.program.lines ⟨m, hm⟩).wires idx)) - (c.program.lines ⟨m, hm⟩).op.threshold := by
      rw [mul_le_mul_iff_right₀ hα, sub_nonneg]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hiff]
    split_ifs with h0
    · exact ⟨fun _ => one_ne_zero, fun _ => h0⟩
    · exact ⟨fun h => absurd h h0, fun h => absurd rfl h⟩
  have hnew_dep : progNew.depths (Fin.last pref.total) ≤ c.program.depths gt * H := by
    have hd := spec.depths_gate_last_le pref.prog hrefs_dep
    have hdpos : 1 ≤ c.program.depths gt := c.program.depths_pos gt
    have hmul : (c.program.depths gt - 1) * H + H = c.program.depths gt * H := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hdpos]
    dsimp only [progNew, gt] at hd hmul ⊢
    omega
  let gtLeaves : List (Fin (pref.total + 1) × ℝ) :=
    if ∃ a₀ b₀, c.program.eval (discretizedInterpretation act)
        (realInputOfSplit n a₀ b₀) gt ≠ 0 then
      [(Fin.last pref.total, 1)]
    else []
  refine ⟨{
    total := pref.total + 1
    prog := progNew
    leaves := Fin.lastCases gtLeaves (fun g =>
      (pref.leaves g).map fun p => (p.1.castAdd 1, p.2))
    leaves_nodup := by
      intro g
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · simp only [Fin.lastCases_last, gtLeaves]
        split_ifs <;> simp
      · simp only [Fin.lastCases_castSucc, List.map_map]
        have hcomp : (Prod.fst ∘ fun p : Fin pref.total × ℝ => (p.1.castAdd 1, p.2)) =
            (Fin.castAdd 1 ∘ Prod.fst) := rfl
        rw [hcomp, ← List.map_map]
        exact (pref.leaves_nodup g').map (Fin.castAdd_injective pref.total 1)
    leaves_disjoint := by
      intro g₁ g₂ hne x hx1 hx2
      revert hne hx1 hx2
      refine Fin.lastCases ?_ (fun g₁' => ?_) g₁
      · refine Fin.lastCases ?_ (fun g₂' => ?_) g₂
        · intro h _ _; exact absurd rfl h
        · intro _ h1 h2
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc, gtLeaves] at h1 h2
          split_ifs at h1
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h1
            rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
            rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
            have hv := congrArg Fin.val h1
            simp only [Fin.val_last, Fin.val_castAdd] at hv
            omega
          · simp at h1
      · refine Fin.lastCases ?_ (fun g₂' => ?_) g₂
        · intro _ h1 h2
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc, gtLeaves] at h1 h2
          split_ifs at h2
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
            rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
            have hv := congrArg Fin.val h2
            simp only [Fin.val_last, Fin.val_castAdd] at hv
            omega
          · simp at h2
        · intro hne' h1 h2
          simp only [Fin.lastCases_castSucc, List.map_map] at h1 h2
          rcases List.mem_map.mp h1 with ⟨p₁, hp₁, rfl⟩
          rcases List.mem_map.mp h2 with ⟨p₂, hp₂, hpeq⟩
          have hp12 : p₁.1 = p₂.1 := Fin.castAdd_injective pref.total 1 hpeq.symm
          exact pref.leaves_disjoint (fun h => hne' (congrArg Fin.castSucc h)) p₁.1
            (List.mem_map.mpr ⟨p₁, hp₁, rfl⟩)
            (List.mem_map.mpr ⟨p₂, hp₂, hp12.symm⟩)
    leaves_depth := by
      intro g p hp
      revert hp
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · intro hp'
        simp only [Fin.lastCases_last, gtLeaves] at hp'
        split_ifs at hp'
        · simp only [List.mem_singleton] at hp'
          rw [hp']
          exact hnew_dep
        · simp at hp'
      · intro hp'
        simp only [Fin.lastCases_castSucc, List.mem_map] at hp'
        rcases hp' with ⟨q, hq, rfl⟩
        have h := Program.depthsWith_gate_castSucc 1 pref.prog spec.toLine q.1
        simp only [Program.depthsWith_one] at h
        change progNew.depths q.1.castSucc ≤ _
        rw [h]
        exact pref.leaves_depth g' q hq
    leaves_attained := by
      intro g p hp
      revert hp
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · intro hp'
        simp only [Fin.lastCases_last, gtLeaves] at hp'
        split_ifs at hp' with hex
        · simp only [List.mem_singleton] at hp'
          obtain ⟨a₀, b₀, hne0⟩ := hex
          refine ⟨a₀, b₀, ?_⟩
          rw [hp']
          simp only [Fin.val_last]
          symm
          dsimp only [gt] at hne0
          rw [discretizedEval_classifier act c.program (realInputOfSplit n a₀ b₀) ⟨m, hm⟩ hclf_gt]
            at hne0 ⊢
          split_ifs at hne0 ⊢
          · rfl
          · exact absurd rfl hne0
        · simp at hp'
      · intro hp'
        simp only [Fin.lastCases_castSucc, List.mem_map] at hp'
        rcases hp' with ⟨q, hq, rfl⟩
        exact pref.leaves_attained g' q hq
    leaves_eval_sum := by
      intro g a b
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · rw [sum_fin_list_eq (show Fin.lastCases gtLeaves
              (fun g => (pref.leaves g).map fun p => (p.1.castAdd 1, p.2)) (Fin.last m) =
              gtLeaves from Fin.lastCases_last)
            (fun p : Fin (pref.total + 1) × ℝ => p.2 *
              ((progNew.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b) p.1).toNat : ℝ))]
        simp only [Fin.val_last]
        by_cases hex : ∃ a₀ b₀, c.program.eval (discretizedInterpretation act)
            (realInputOfSplit n a₀ b₀) gt ≠ 0
        · rw [sum_fin_list_eq (show gtLeaves = [(Fin.last pref.total, 1)] by simp [gtLeaves, hex])
              (fun p : Fin (pref.total + 1) × ℝ => p.2 *
                ((progNew.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b) p.1).toNat : ℝ)),
            sum_fin_singleton (Fin.last pref.total, (1 : ℝ))
              (fun p : Fin (pref.total + 1) × ℝ => p.2 *
                ((progNew.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b) p.1).toNat : ℝ))]
          simp only [one_mul, hnew_eval a b]
          dsimp only [gt]
          rw [discretizedEval_classifier act c.program (realInputOfSplit n a b) ⟨m, hm⟩ hclf_gt]
          split_ifs <;> simp
        · rw [sum_fin_list_eq (show gtLeaves = [] by simp [gtLeaves, hex])
              (fun p : Fin (pref.total + 1) × ℝ => p.2 *
                ((progNew.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b) p.1).toNat : ℝ))]
          push Not at hex
          rw [Finset.sum_eq_zero (fun x _ => x.elim0)]
          exact (hex a b).symm
      · rw [sum_fin_list_eq (show Fin.lastCases gtLeaves
              (fun g => (pref.leaves g).map fun p => (p.1.castAdd 1, p.2)) g'.castSucc =
              (pref.leaves g').map fun p => (p.1.castAdd 1, p.2) from Fin.lastCases_castSucc g')
            (fun p : Fin (pref.total + 1) × ℝ => p.2 *
              ((progNew.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b) p.1).toNat : ℝ))]
        simp only [Fin.val_castSucc]
        have hlen : ((pref.leaves g').map fun p => (p.1.castAdd 1, p.2)).length =
            (pref.leaves g').length := List.length_map _
        rw [← pref.leaves_eval_sum g' a b]
        refine Fintype.sum_equiv (finCongr hlen) _ _ fun r => ?_
        have heq := Program.eval_gate_castSucc pref.prog spec.toLine
          WeightedThreshold.interpretation
          (WeightedThreshold.inputOfSplit (splitInputs n) a b)
          ((pref.leaves g')[r.1]'(hlen ▸ r.isLt)).1
        simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, List.getElem_map]
        exact congrArg (fun bv =>
          ((pref.leaves g')[r.1]'(hlen ▸ r.isLt)).2 * (bv.toNat : ℝ)) heq
    clfGate := Fin.lastCases (fun _ => Fin.last pref.total)
      (fun g' h => (pref.clfGate g' h).castSucc)
    clfGate_eval := by
      intro g hcl a b
      revert hcl
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · intro _
        simp only [Fin.lastCases_last, Fin.val_last]
        exact hnew_eval a b
      · intro hcl'
        simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
        exact (Program.eval_gate_castSucc pref.prog spec.toLine _ _ _).trans
          (pref.clfGate_eval g' hcl' a b)
    clfGate_depth := by
      intro g hcl
      revert hcl
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · intro _
        simp only [Fin.lastCases_last, Fin.val_last]
        exact hnew_dep
      · intro hcl'
        simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
        have h := Program.depthsWith_gate_castSucc 1 pref.prog spec.toLine
          (pref.clfGate g' hcl')
        simp only [Program.depthsWith_one] at h
        exact h.trans_le (pref.clfGate_depth g' hcl')
    total_le := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (c.program.lines
          ⟨(Fin.last m).1, lt_of_lt_of_le (Fin.last m).isLt hm⟩).op.isClassifier = true := hclf_gt
      simp only [hlast, ↓reduceIte, Fin.val_castSucc]
      exact Nat.add_le_add_right pref.total_le 1
    active_le := by
      intro a b
      have hsplit : (Finset.univ.filter fun j : Fin (pref.total + 1) =>
          progNew.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true).card =
          (Finset.univ.filter fun j : Fin pref.total =>
            pref.prog.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true).card +
          (progNew.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b)
            (Fin.last pref.total)).toNat := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Program.eval_gate_castSucc]
        · cases progNew.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (Fin.last pref.total) <;> rfl
      have hsplit_c : (Finset.univ.filter fun g : Fin (m + 1) =>
          c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
            ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ ≠ 0).card =
          (Finset.univ.filter fun g : Fin m =>
            c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
              ⟨g.1, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩ ≠ 0).card +
          (decide (c.program.eval (discretizedInterpretation act)
            (realInputOfSplit n a b) gt ≠ 0)).toNat := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
        congr 1
        simp only [Fin.val_last]
        change (if c.program.eval (discretizedInterpretation act)
            (realInputOfSplit n a b) gt ≠ 0 then 1 else 0) = _
        split_ifs with h0 <;> simp [h0]
      rw [hsplit, hsplit_c, mul_add, hnew_eval a b]
      have h1 := pref.active_le a b
      have h2 : (decide (c.program.eval (discretizedInterpretation act)
          (realInputOfSplit n a b) gt ≠ 0)).toNat ≤
          H * (decide (c.program.eval (discretizedInterpretation act)
            (realInputOfSplit n a b) gt ≠ 0)).toNat :=
        Nat.le_mul_of_pos_left _ hH_pos
      omega
    weights_ok := hasSimpleIntWeightsLe_gate_sparse pref.prog pref.weights_ok spec
      hwx_le_M hwg_le }⟩

/-- Non-classifier (`act`) gate step for `SimPrefix`: partitions active scaled potentials into
`Ppos` and `Pneg`, embeds two BSTs via `embed_signed_bst`, and merges their leaves. -/
private theorem simPrefix_step_act
    {n s w M H m : ℕ} {act : ℝ → ℝ} {I : Set ℝ} {c : DiscretizedCircuit n} {α : ℝ}
    (hsil : HasSilentRange act I) (hα : 0 < α)
    (hM_eq : M = 2 * (2 * n + s) * w + 1) (hH_eq : H = Nat.clog 2 M + 1)
    {hm : m + 1 ≤ c.size}
    (pref : SimPrefix act c α M M H m (Nat.le_of_succ_le hm))
    (wx : Fin (2 * n) → ℤ) (hwx_le_M : ∀ i, |wx i| ≤ (M : ℤ))
    (refs : List (Fin pref.total)) (hrefs_nodup : refs.Nodup)
    (wg : Fin refs.length → ℤ) (hwg_le : ∀ j, |wg j| ≤ (M : ℤ))
    (hrefs_dep : ∀ j : Fin refs.length,
      pref.prog.depths (refs[j]) ≤ (c.program.depths ⟨m, hm⟩ - 1) * H)
    (pot : (Fin n → Bool) → (Fin n → Bool) → ℤ)
    (hpot_real : ∀ a b : Fin n → Bool,
      (pot a b : ℝ) =
        (∑ i : Fin (2 * n), (wx i : ℝ) *
          ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℝ)) +
        (∑ j : Fin refs.length, (wg j : ℝ) *
          ((pref.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs[j])).toNat : ℝ)))
    (hpot_disc : ∀ a b : Fin n → Bool,
      (pot a b : ℝ) = α * (∑ idx : Fin (c.program.lines ⟨m, hm⟩).op.arity,
        (c.program.lines ⟨m, hm⟩).op.weight idx *
          Wire.elim (realInputOfSplit n a b)
            (c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b))
            ((c.program.lines ⟨m, hm⟩).wires idx)))
    (hpot_abs : ∀ a b : Fin n → Bool, |pot a b| ≤ ((2 * n + s) * w : ℤ))
    (hclf_gt : ¬ (c.program.lines ⟨m, hm⟩).op.isClassifier = true) :
    Nonempty (SimPrefix act c α M M H (m + 1) hm) := by
  classical
  let gt : Fin c.size := ⟨m, hm⟩
  have hclf_false : (c.program.lines gt).op.isClassifier = false := Bool.eq_false_iff.mpr hclf_gt
  have hgt_eval : ∀ a b : Fin n → Bool,
      c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b) gt =
        act ((pot a b : ℝ) / α - (c.program.lines gt).op.threshold) := by
    intro a b
    dsimp only [gt]
    rw [discretizedEval_act act c.program (realInputOfSplit n a b) ⟨m, hm⟩ hclf_false,
      hpot_disc a b, mul_div_cancel_left₀ _ hα.ne']
  let A : Finset ℤ :=
    (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))).image fun ab => pot ab.1 ab.2
  have hA_sub : A ⊆ Finset.Icc (-((2 * n + s) * w : ℤ)) (((2 * n + s) * w : ℤ)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, _, rfl⟩
    rw [Finset.mem_Icc]
    exact abs_le.mp (hpot_abs a b)
  have hA_card : A.card ≤ M := by
    calc A.card ≤ (Finset.Icc (-((2 * n + s) * w : ℤ)) (((2 * n + s) * w : ℤ))).card :=
          Finset.card_le_card hA_sub
      _ = M := by
          rw [Int.card_Icc, sub_neg_eq_add]
          have hcast : ((2 * n + s) * w : ℤ) + 1 + ((2 * n + s) * w : ℤ) = (M : ℤ) := by
            rw [hM_eq]; push_cast; ring
          rw [hcast, Int.toNat_natCast]
  obtain ⟨Ppos, Pneg, hPposA, hPnegA, hPdisj, hPiff, hPlt, hPgt⟩ :=
    split_active_potentials hsil.1 hα (t := (c.program.lines gt).op.threshold) A
  have hPsum_card : Ppos.card + Pneg.card ≤ M := by
    rw [← Finset.card_union_of_disjoint hPdisj]
    exact (Finset.card_le_card (Finset.union_subset hPposA hPnegA)).trans hA_card
  have hM_margin : ∀ p ∈ A, ∀ q ∈ A, p - q < (M : ℤ) := by
    intro p hp q hq
    have hpI := Finset.mem_Icc.mp (hA_sub hp)
    have hqI := Finset.mem_Icc.mp (hA_sub hq)
    have hMcast : (M : ℤ) = 2 * ((2 * n + s) * w : ℤ) + 1 := by
      rw [hM_eq]; push_cast; ring
    linarith
  let D₀ := (c.program.depths gt - 1) * H
  have hD₀_add_H : D₀ + H = c.program.depths gt * H := by
    simp only [D₀]
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (c.program.depths_pos gt)]
  -- Step 2a: embed `Ppos`.
  obtain ⟨add1, prog1, leaves1, hadd1_le, hp1_eval, hp1_dep, hl1_nodup, hl1_ge, hl1_dep,
    hl1_att, hl1_sum, hl1_act, hprog1W⟩ :=
    embed_signed_bst (act := act) (α := α) (thr := (c.program.lines gt).op.threshold)
      pref.prog pref.weights_ok wx hwx_le_M refs hrefs_nodup hrefs_dep wg hwg_le pot hpot_real
      A Ppos hPposA (fun a b => Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩)
      hA_card hM_margin hPlt (le_of_eq hH_eq.symm)
      (fun q => act ((q : ℝ) / α - (c.program.lines gt).op.threshold))
      (fun q hq => by
        rcases Finset.mem_image.mp (hPposA hq) with ⟨⟨a₀, b₀⟩, _, hpeq⟩
        exact ⟨a₀, b₀, by rw [hpeq]⟩)
  -- Step 2b: embed `-Pneg` with negated potentials `-pot a b`.
  let ANeg : Finset ℤ := A.image (-·)
  let PnegImg : Finset ℤ := Pneg.image (-·)
  have hPnegImg_card : PnegImg.card = Pneg.card := Finset.card_image_of_injective _ neg_injective
  have hANeg_card : ANeg.card ≤ M := by
    rw [Finset.card_image_of_injective _ neg_injective]; exact hA_card
  let refs1 : List (Fin (pref.total + add1)) := refs.map (Fin.castAdd add1)
  have hrefs1_nodup : refs1.Nodup := hrefs_nodup.map (Fin.castAdd_injective _ _)
  have hrefs1_dep : ∀ j : Fin refs1.length, prog1.depths (refs1[j]) ≤ D₀ := by
    intro j
    have hj : j.1 < refs.length := by simpa [refs1] using j.isLt
    simp only [refs1, Fin.getElem_fin, List.getElem_map, hp1_dep]
    exact hrefs_dep ⟨j.1, hj⟩
  let wleafNeg : Fin refs1.length → ℤ := fun j => -(wg ⟨j.1, by simpa [refs1] using j.isLt⟩)
  have hpotNeg_real : ∀ a b : Fin n → Bool,
      ((-pot a b : ℤ) : ℝ) =
        (∑ i : Fin (2 * n), ((-(wx i) : ℤ) : ℝ) *
          ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℝ)) +
        (∑ j : Fin refs1.length, (wleafNeg j : ℝ) *
          ((prog1.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs1[j])).toNat : ℝ)) := by
    intro a b
    have hlen1 : refs1.length = refs.length := List.length_map _
    rw [Int.cast_neg, hpot_real a b, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    · refine Fintype.sum_equiv (finCongr hlen1.symm) _ _ fun j => ?_
      simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, refs1, List.getElem_map,
        hp1_eval, wleafNeg, Int.cast_neg, neg_mul]
  obtain ⟨add2, prog2, leaves2, hadd2_le', hp2_eval, hp2_dep, hl2_nodup, hl2_ge, hl2_dep,
    hl2_att, hl2_sum, hl2_act, hprog2W⟩ :=
    embed_signed_bst (act := act) (α := α) (thr := (c.program.lines gt).op.threshold)
      prog1 hprog1W (fun i => -wx i) (fun i => by rw [abs_neg]; exact hwx_le_M i)
      refs1 hrefs1_nodup hrefs1_dep wleafNeg
      (fun j => by simp only [wleafNeg, abs_neg]; exact hwg_le _)
      (fun a b => -pot a b) hpotNeg_real
      ANeg PnegImg (Finset.image_subset_image hPnegA)
      (fun a b => Finset.mem_image.mpr ⟨pot a b,
        Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩, rfl⟩)
      hANeg_card
      (fun p hp q hq => by
        rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
        have := hM_margin q' hq' p' hp'; linarith)
      (fun p hp hnot q hq => by
        rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
        have hnot' : p' ∉ Pneg := fun h => hnot (Finset.mem_image.mpr ⟨p', h, rfl⟩)
        have := hPgt p' hp' hnot' q' hq'; linarith)
      (le_of_eq hH_eq.symm)
      (fun q => act (((-q : ℤ) : ℝ) / α - (c.program.lines gt).op.threshold))
      (fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
        rcases Finset.mem_image.mp (hPnegA hq') with ⟨⟨a₀, b₀⟩, _, hpeq⟩
        exact ⟨a₀, b₀, by rw [hpeq]⟩)
  have hadd2_le : add2 ≤ 2 * Pneg.card := hPnegImg_card ▸ hadd2_le'
  have hmem_PnegImg : ∀ z : ℤ, -z ∈ PnegImg ↔ z ∈ Pneg := fun z =>
    ⟨fun h => by
        rcases Finset.mem_image.mp h with ⟨y, hy, hyz⟩
        exact (neg_injective hyz) ▸ hy,
      fun h => Finset.mem_image.mpr ⟨z, h, rfl⟩⟩
  let leaves1' : List (Fin (pref.total + add1 + add2) × ℝ) :=
    leaves1.map fun p => (p.1.castAdd add2, p.2)
  let gtLeaves : List (Fin (pref.total + add1 + add2) × ℝ) := leaves1' ++ leaves2
  have hlift_eval : ∀ x (j : Fin pref.total),
      prog2.eval WeightedThreshold.interpretation x ((j.castAdd add1).castAdd add2) =
        pref.prog.eval WeightedThreshold.interpretation x j :=
    fun x j => (hp2_eval x (j.castAdd add1)).trans (hp1_eval x j)
  have hlift_dep : ∀ j : Fin pref.total,
      prog2.depths ((j.castAdd add1).castAdd add2) = pref.prog.depths j :=
    fun j => (hp2_dep (j.castAdd add1)).trans (hp1_dep j)
  refine ⟨{
    total := pref.total + add1 + add2
    prog := prog2
    leaves := Fin.lastCases gtLeaves (fun g =>
      (pref.leaves g).map fun p => ((p.1.castAdd add1).castAdd add2, p.2))
    leaves_nodup := by
      intro g
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · simp only [Fin.lastCases_last, gtLeaves, List.map_append, List.nodup_append]
        refine ⟨?_, hl2_nodup, ?_⟩
        · simp only [leaves1', List.map_map]
          have hc : (Prod.fst ∘ fun p : Fin (pref.total + add1) × ℝ =>
              (p.1.castAdd add2, p.2)) = (Fin.castAdd add2 ∘ Prod.fst) := rfl
          rw [hc, ← List.map_map]
          exact hl1_nodup.map (Fin.castAdd_injective _ _)
        · intro x hx1 y hy2 heq
          subst heq
          rcases List.mem_map.mp hx1 with ⟨p₁, hp₁, rfl⟩
          rcases List.mem_map.mp hp₁ with ⟨q₁, hq₁, rfl⟩
          rcases List.mem_map.mp hy2 with ⟨q₂, hq₂, hqeq⟩
          have h2 := hl2_ge q₂ hq₂
          have hv := congrArg Fin.val hqeq
          simp only [Fin.val_castAdd] at hv
          have := q₁.1.isLt
          omega
      · simp only [Fin.lastCases_castSucc, List.map_map]
        have hc : (Prod.fst ∘ fun p : Fin pref.total × ℝ =>
            ((p.1.castAdd add1).castAdd add2, p.2)) =
            ((Fin.castAdd add2 ∘ Fin.castAdd add1) ∘ Prod.fst) := rfl
        rw [hc, ← List.map_map]
        exact (pref.leaves_nodup g').map
          ((Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _))
    leaves_disjoint := by
      intro g₁ g₂ hne x hx1 hx2
      revert hne hx1 hx2
      refine Fin.lastCases ?_ (fun g₁' => ?_) g₁
      · refine Fin.lastCases ?_ (fun g₂' => ?_) g₂
        · intro h _ _; exact absurd rfl h
        · intro _ h1 h2
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc, gtLeaves,
            List.map_append, List.mem_append] at h1 h2
          rcases List.mem_map.mp h2 with ⟨p₂, hp₂, rfl⟩
          rcases List.mem_map.mp hp₂ with ⟨q₂, _, rfl⟩
          have hlt : q₂.1.1 < pref.total := q₂.1.isLt
          rcases h1 with h1a | h1b
          · rcases List.mem_map.mp h1a with ⟨p₁, hp₁, hp1eq⟩
            rcases List.mem_map.mp hp₁ with ⟨q₁, hq₁, rfl⟩
            have hge := hl1_ge q₁ hq₁
            have hv := congrArg Fin.val hp1eq
            simp only [Fin.val_castAdd] at hv
            omega
          · rcases List.mem_map.mp h1b with ⟨q₁, hq₁, hq1eq⟩
            have hge := hl2_ge q₁ hq₁
            have hv := congrArg Fin.val hq1eq
            simp only [Fin.val_castAdd] at hv
            omega
      · refine Fin.lastCases ?_ (fun g₂' => ?_) g₂
        · intro _ h1 h2
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc, gtLeaves,
            List.map_append, List.mem_append] at h1 h2
          rcases List.mem_map.mp h1 with ⟨p₁, hp₁, rfl⟩
          rcases List.mem_map.mp hp₁ with ⟨q₁, _, rfl⟩
          have hlt : q₁.1.1 < pref.total := q₁.1.isLt
          rcases h2 with h2a | h2b
          · rcases List.mem_map.mp h2a with ⟨p₂, hp₂, hp2eq⟩
            rcases List.mem_map.mp hp₂ with ⟨q₂, hq₂, rfl⟩
            have hge := hl1_ge q₂ hq₂
            have hv := congrArg Fin.val hp2eq
            simp only [Fin.val_castAdd] at hv
            omega
          · rcases List.mem_map.mp h2b with ⟨q₂, hq₂, hq2eq⟩
            have hge := hl2_ge q₂ hq₂
            have hv := congrArg Fin.val hq2eq
            simp only [Fin.val_castAdd] at hv
            omega
        · intro hne' h1 h2
          simp only [Fin.lastCases_castSucc, List.map_map] at h1 h2
          rcases List.mem_map.mp h1 with ⟨p₁, hp₁, rfl⟩
          rcases List.mem_map.mp h2 with ⟨p₂, hp₂, hpeq⟩
          have hp12 : p₁.1 = p₂.1 :=
            Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ hpeq.symm)
          exact pref.leaves_disjoint (fun h => hne' (congrArg Fin.castSucc h)) p₁.1
            (List.mem_map.mpr ⟨p₁, hp₁, rfl⟩)
            (List.mem_map.mpr ⟨p₂, hp₂, hp12.symm⟩)
    leaves_depth := by
      intro g p hp
      revert hp
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · intro hp'
        simp only [Fin.lastCases_last, Fin.val_last, gtLeaves, List.mem_append] at hp' ⊢
        rcases hp' with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
          rw [hp2_dep]
          exact (hl1_dep q hq).trans (le_of_eq hD₀_add_H)
        · exact (hl2_dep p h2).trans (le_of_eq hD₀_add_H)
      · intro hp'
        simp only [Fin.lastCases_castSucc, Fin.val_castSucc, List.mem_map] at hp' ⊢
        rcases hp' with ⟨q, hq, rfl⟩
        rw [hlift_dep]
        exact pref.leaves_depth g' q hq
    leaves_attained := by
      intro g p hp
      revert hp
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · intro hp'
        simp only [Fin.lastCases_last, Fin.val_last, gtLeaves, List.mem_append] at hp' ⊢
        rcases hp' with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
          obtain ⟨a₀, b₀, hq2⟩ := hl1_att q hq
          exact ⟨a₀, b₀, by rw [hgt_eval a₀ b₀]; exact hq2⟩
        · obtain ⟨a₀, b₀, hp2⟩ := hl2_att p h2
          exact ⟨a₀, b₀, by rw [hgt_eval a₀ b₀]; simpa using hp2⟩
      · intro hp'
        simp only [Fin.lastCases_castSucc, Fin.val_castSucc, List.mem_map] at hp' ⊢
        rcases hp' with ⟨q, hq, rfl⟩
        exact pref.leaves_attained g' q hq
    leaves_eval_sum := by
      intro g a b
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · rw [sum_fin_list_eq (show Fin.lastCases gtLeaves
              (fun g => (pref.leaves g).map fun p => ((p.1.castAdd add1).castAdd add2, p.2))
              (Fin.last m) = gtLeaves from Fin.lastCases_last)
            (fun p : Fin (pref.total + add1 + add2) × ℝ => p.2 *
              ((prog2.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b) p.1).toNat : ℝ))]
        simp only [Fin.val_last]
        have hsplit_sum :
            (∑ r : Fin gtLeaves.length, (gtLeaves[r]).2 *
              ((prog2.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                (gtLeaves[r]).1).toNat : ℝ)) =
            (∑ r : Fin leaves1.length, (leaves1[r]).2 *
              ((prog1.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                (leaves1[r]).1).toNat : ℝ)) +
            (∑ r : Fin leaves2.length, (leaves2[r]).2 *
              ((prog2.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                (leaves2[r]).1).toNat : ℝ)) := by
          let f2 : Fin (pref.total + add1 + add2) × ℝ → ℝ := fun p =>
            p.2 * ((prog2.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) p.1).toNat : ℝ)
          have h1 : (∑ r : Fin gtLeaves.length, f2 (gtLeaves[r])) = (gtLeaves.map f2).sum := by
            rw [← List.sum_ofFn]
            congr 1
            exact List.ext_getElem (by simp) fun i _ _ => by simp
          have h2 : (leaves1'.map f2).sum = ∑ r : Fin leaves1.length, (leaves1[r]).2 *
              ((prog1.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                (leaves1[r]).1).toNat : ℝ) := by
            rw [← List.sum_ofFn]
            congr 1
            refine List.ext_getElem (by simp [leaves1']) fun i _ _ => ?_
            simp [leaves1', f2, hp2_eval]
          have h3 : (leaves2.map f2).sum = ∑ r : Fin leaves2.length, (leaves2[r]).2 *
              ((prog2.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                (leaves2[r]).1).toNat : ℝ) := by
            rw [← List.sum_ofFn]
            congr 1
            exact List.ext_getElem (by simp) fun i _ _ => by simp [f2]
          exact h1.trans (by
            rw [show gtLeaves = leaves1' ++ leaves2 from rfl, List.map_append, List.sum_append,
              h2, h3])
        rw [hsplit_sum, hl1_sum a b, hl2_sum a b, hgt_eval a b]
        simp only [hmem_PnegImg, neg_neg]
        have hpotA : pot a b ∈ A := Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
        by_cases h1 : pot a b ∈ Ppos
        · have h2 : pot a b ∉ Pneg := Finset.disjoint_left.mp hPdisj h1
          simp [h1, h2]
        · by_cases h2 : pot a b ∈ Pneg
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, add_zero]
            have hnot : ¬ (pot a b ∈ Ppos ∨ pot a b ∈ Pneg) := by tauto
            have hI := not_not.mp ((mt (hPiff (pot a b) hpotA).mpr) hnot)
            exact ((hsil.2 _).mpr hI).symm
      · rw [sum_fin_list_eq (show Fin.lastCases gtLeaves
              (fun g => (pref.leaves g).map fun p => ((p.1.castAdd add1).castAdd add2, p.2))
              g'.castSucc =
              (pref.leaves g').map fun p => ((p.1.castAdd add1).castAdd add2, p.2) from
              Fin.lastCases_castSucc g')
            (fun p : Fin (pref.total + add1 + add2) × ℝ => p.2 *
              ((prog2.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b) p.1).toNat : ℝ))]
        simp only [Fin.val_castSucc]
        have hlen : ((pref.leaves g').map fun p =>
            ((p.1.castAdd add1).castAdd add2, p.2)).length = (pref.leaves g').length :=
          List.length_map _
        rw [← pref.leaves_eval_sum g' a b]
        refine Fintype.sum_equiv (finCongr hlen) _ _ fun r => ?_
        simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, List.getElem_map, hlift_eval]
    clfGate := Fin.lastCases (fun h => absurd h hclf_gt)
      (fun g' h => ((pref.clfGate g' h).castAdd add1).castAdd add2)
    clfGate_eval := by
      intro g hcl a b
      revert hcl
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · intro h; exact absurd h hclf_gt
      · intro hcl'
        simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
        exact (hlift_eval _ _).trans (pref.clfGate_eval g' hcl' a b)
    clfGate_depth := by
      intro g hcl
      revert hcl
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · intro h; exact absurd h hclf_gt
      · intro hcl'
        simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
        exact (hlift_dep _).trans_le (pref.clfGate_depth g' hcl')
    total_le := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (c.program.lines
          ⟨(Fin.last m).1, lt_of_lt_of_le (Fin.last m).isLt hm⟩).op.isClassifier = false :=
        hclf_false
      simp only [hlast, Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc]
      have hadd_sum : add1 + add2 ≤ 2 * M := by omega
      have := pref.total_le
      omega
    active_le := by
      intro a b
      have hpotA : pot a b ∈ A := Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
      have hsplit : (Finset.univ.filter fun j : Fin (pref.total + add1 + add2) =>
          prog2.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true).card =
          (Finset.univ.filter fun j : Fin pref.total =>
            pref.prog.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true).card +
          (Finset.univ.filter fun k : Fin add1 =>
            prog1.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b)
              (Fin.natAdd pref.total k) = true).card +
          (Finset.univ.filter fun k : Fin add2 =>
            prog2.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b)
              (Fin.natAdd (pref.total + add1) k) = true).card := by
        rw [Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_add, Finset.card_filter,
          Finset.card_filter, Finset.card_filter]
        congr 1
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by rw [hlift_eval]
        · refine Finset.sum_congr rfl fun k _ => by rw [hp2_eval]
      have hsplit_c : (Finset.univ.filter fun g : Fin (m + 1) =>
          c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
            ⟨g.1, lt_of_lt_of_le g.isLt hm⟩ ≠ 0).card =
          (Finset.univ.filter fun g : Fin m =>
            c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
              ⟨g.1, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩ ≠ 0).card +
          (decide (c.program.eval (discretizedInterpretation act)
            (realInputOfSplit n a b) gt ≠ 0)).toNat := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
        congr 1
        simp only [Fin.val_last]
        change (if c.program.eval (discretizedInterpretation act)
            (realInputOfSplit n a b) gt ≠ 0 then 1 else 0) = _
        split_ifs with h0 <;> simp [h0]
      rw [hsplit, hsplit_c, mul_add]
      have h1 := pref.active_le a b
      have ha1 := hl1_act a b
      have ha2 := hl2_act a b
      simp only [hmem_PnegImg] at ha2
      have hgt_nz : c.program.eval (discretizedInterpretation act)
          (realInputOfSplit n a b) gt ≠ 0 ↔ pot a b ∈ Ppos ∨ pot a b ∈ Pneg := by
        rw [hgt_eval a b, ne_eq, hsil.2, hPiff (pot a b) hpotA]
      by_cases hpos : pot a b ∈ Ppos
      · have hneg : pot a b ∉ Pneg := Finset.disjoint_left.mp hPdisj hpos
        have hnz : c.program.eval (discretizedInterpretation act)
            (realInputOfSplit n a b) gt ≠ 0 := hgt_nz.mpr (Or.inl hpos)
        simp only [hpos, hneg, ↓reduceIte] at ha1 ha2
        have hdec : (decide (c.program.eval (discretizedInterpretation act)
            (realInputOfSplit n a b) gt ≠ 0)).toNat = 1 := by simp [hnz]
        rw [hdec, mul_one]
        omega
      · by_cases hneg : pot a b ∈ Pneg
        · have hnz : c.program.eval (discretizedInterpretation act)
              (realInputOfSplit n a b) gt ≠ 0 := hgt_nz.mpr (Or.inr hneg)
          simp only [hpos, hneg, ↓reduceIte] at ha1 ha2
          have hdec : (decide (c.program.eval (discretizedInterpretation act)
              (realInputOfSplit n a b) gt ≠ 0)).toNat = 1 := by simp [hnz]
          rw [hdec, mul_one]
          omega
        · simp only [hpos, hneg, ↓reduceIte] at ha1 ha2
          omega
    weights_ok := hprog2W }⟩

/-- **Main Simulation Theorem (Appendix 7.6, `disj.tex:934-1065`)**: any discretized circuit `c`
whose activation `act` has an interval silent range `I`, with `c.size ≤ s`, `c.depth ≤ d`,
`discretizedEnergy act c ≤ e`, and `HasDiscretizedWeightBound act c w`, is simulated by a
threshold circuit `c' : ThresholdCircuit n` with:
* `M = 2 * (2 * n + s) * w + 1`, `H = Nat.clog 2 M + 1`,
* `c'.size ≤ 2 * s * M`, `c'.depth ≤ d * H`, `energy c' ≤ e * H`,
* `HasSimpleIntWeightsLe c'.program M`,
* `Computes c' (discretizedEvalPair act c)`. -/
theorem exists_thresholdCircuit_simulating_discretized
    {act : ℝ → ℝ} {I : Set ℝ} (hsil : HasSilentRange act I)
    {n s d e w : ℕ}
    (c : DiscretizedCircuit n) (hdisc : IsDiscretizedCircuit c)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : discretizedEnergy act c ≤ e) (hweight : HasDiscretizedWeightBound act c w) :
    let M := 2 * (2 * n + s) * w + 1
    let H := Nat.clog 2 M + 1
    ∃ c' : ThresholdCircuit n,
      HasGateOutput c' ∧
      c'.size ≤ 2 * s * M ∧
      c'.depth ≤ d * H ∧
      energy c' ≤ e * H ∧
      HasSimpleIntWeightsLe c'.program M ∧
      Computes c' (discretizedEvalPair act c) := by
  classical
  intro M H
  obtain ⟨gclf, hgclf_out, hgclf_true, _⟩ := hdisc
  obtain ⟨α, hα, hwin, hwg⟩ := hweight
  have hs1 : 1 ≤ s := le_trans (Fin.pos gclf) hsize
  have hM_ge_w : w ≤ M := by dsimp only [M]; nlinarith
  have hH_pos : 1 ≤ H := Nat.succ_le_succ (Nat.zero_le _)
  have hprefix : ∀ (m : ℕ) (hm : m ≤ c.size), Nonempty (SimPrefix act c α M M H m hm) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨{
        total := 0
        prog := Program.empty
        leaves := fun g => g.elim0
        leaves_nodup := fun g => g.elim0
        leaves_disjoint := fun {g} => g.elim0
        leaves_depth := fun g => g.elim0
        leaves_attained := fun g => g.elim0
        leaves_eval_sum := fun g => g.elim0
        clfGate := fun g => g.elim0
        clfGate_eval := fun g => g.elim0
        clfGate_depth := fun g => g.elim0
        total_le := by simp
        active_le := fun _ _ => by simp
        weights_ok := by rw [hasSimpleIntWeightsLe_iff]; intro g; exact g.elim0 }⟩
    | succ m ih =>
      intro hm
      obtain ⟨pref⟩ := ih (Nat.le_of_succ_le hm)
      let gt : Fin c.size := ⟨m, hm⟩
      have hdep_gt : ∀ g : Fin m,
          discGateWeight c.program gt ⟨g.1, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩ ≠ 0 →
          c.program.depths ⟨g.1, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩ <
            c.program.depths gt :=
        fun _ hne => depths_lt_of_discGateWeight_ne_zero c.program hne
      obtain ⟨refs, hrefs_nodup, wg, hwg_le, hrefs_dep, hrefs_sum⟩ :=
        flatten_prior_leaves pref gt w hM_ge_w hwg hdep_gt
      let wx : Fin (2 * n) → ℤ := fun i => Classical.choose (hwin gt i)
      have hwx_eq : ∀ i, (wx i : ℝ) = α * discInputWeight c.program gt i :=
        fun i => (Classical.choose_spec (hwin gt i)).1.symm
      have hwx_le_w : ∀ i, |wx i| ≤ (w : ℤ) :=
        fun i => (Classical.choose_spec (hwin gt i)).2
      have hwx_le_M : ∀ i, |wx i| ≤ (M : ℤ) :=
        fun i => (hwx_le_w i).trans (Int.ofNat_le.mpr hM_ge_w)
      let pot (a b : Fin n → Bool) : ℤ :=
        (∑ i : Fin (2 * n),
          wx i * ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℤ)) +
        ∑ j : Fin refs.length,
          wg j * ((pref.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs[j])).toNat : ℤ)
      have hpot_real : ∀ a b : Fin n → Bool,
          (pot a b : ℝ) =
            (∑ i : Fin (2 * n), (wx i : ℝ) *
              ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℝ)) +
            (∑ j : Fin refs.length, (wg j : ℝ) *
              ((pref.prog.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs[j])).toNat : ℝ)) := by
        intro a b; simp [pot]
      have hpot_disc : ∀ a b : Fin n → Bool,
          (pot a b : ℝ) = α * (∑ idx : Fin (c.program.lines gt).op.arity,
            (c.program.lines gt).op.weight idx *
              Wire.elim (realInputOfSplit n a b)
                (c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b))
                ((c.program.lines gt).wires idx)) := by
        intro a b
        rw [hpot_real, disc_potential_eq, mul_add α, hrefs_sum]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hwx_eq, realInputOfSplit_eq_toNat]; ring
        · congr 1
          have hzero_ge : ∀ h : Fin c.size, m ≤ h.1 →
              discGateWeight c.program gt h *
                c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b) h = 0 := by
            intro h hge
            rw [discGateWeight_eq_zero_of_le c.program (show gt ≤ h from hge), zero_mul]
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun h : Fin c.size => h.1 < m)
            (Finset.subset_univ _)]
          · refine Finset.sum_nbij (fun g : Fin m =>
                (⟨g.1, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩ : Fin c.size)) ?_ ?_ ?_ ?_
            · intro g _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.isLt⟩
            · intro g₁ _ g₂ _ heq
              dsimp only at heq
              exact Fin.ext (congrArg (fun x : Fin c.size => x.1) heq)
            · intro h hh
              exact ⟨⟨h.1, (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          · intro h _ hnot
            have hge : m ≤ h.1 := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
              exact hnot
            exact hzero_ge h hge
      have hpot_abs : ∀ a b : Fin n → Bool, |pot a b| ≤ ((2 * n + s) * w : ℤ) := by
        intro a b
        have h1 : |∑ i : Fin (2 * n), wx i *
            ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℤ)| ≤
            ((2 * n) * w : ℤ) := by
          calc
            |∑ i : Fin (2 * n), wx i *
                ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℤ)|
                ≤ ∑ i : Fin (2 * n), |wx i *
                    ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℤ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin (2 * n), (w : ℤ) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
                  cases WeightedThreshold.inputOfSplit (splitInputs n) a b i
                  · simp
                  · simpa using hwx_le_w i
            _ = ((2 * n) * w : ℤ) := by simp
        have h2_real : |(∑ j : Fin refs.length, (wg j : ℝ) *
            ((pref.prog.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs[j])).toNat : ℝ))| ≤
            ((s * w : ℕ) : ℝ) := by
          rw [hrefs_sum, Finset.mul_sum]
          calc
            |∑ g : Fin m, α * (discGateWeight c.program gt
                ⟨g.1, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩ *
                c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
                  ⟨g.1, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩)|
                ≤ ∑ g : Fin m, |α * (discGateWeight c.program gt
                    ⟨g.1, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩ *
                    c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b)
                      ⟨g.1, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _g : Fin m, (w : ℝ) := by
                  refine Finset.sum_le_sum fun g _ => ?_
                  obtain ⟨k, hk, hkle⟩ :=
                    hwg gt ⟨g.1, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩ a b
                  rw [hk, ← Int.cast_abs]
                  exact_mod_cast hkle
            _ = (m : ℝ) * (w : ℝ) := by simp
            _ ≤ ((s * w : ℕ) : ℝ) := by
                  have hms : m ≤ s := by omega
                  push_cast
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hms) (Nat.cast_nonneg w)
        have h2 : |∑ j : Fin refs.length, wg j *
            ((pref.prog.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs[j])).toNat : ℤ)| ≤
            ((s * w : ℕ) : ℤ) := by
          have : ((|∑ j : Fin refs.length, wg j *
              ((pref.prog.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                (refs[j])).toNat : ℤ)| : ℤ) : ℝ) ≤
              (((s * w : ℕ) : ℤ) : ℝ) := by
            simpa [Int.cast_abs] using h2_real
          exact Int.cast_le.mp this
        calc
          |pot a b| ≤ |∑ i : Fin (2 * n), wx i *
                ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℤ)| +
              |∑ j : Fin refs.length, wg j *
                ((pref.prog.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b) (refs[j])).toNat : ℤ)| :=
            abs_add_le _ _
          _ ≤ ((2 * n) * w : ℤ) + ((s * w : ℕ) : ℤ) := add_le_add h1 h2
          _ = ((2 * n + s) * w : ℤ) := by push_cast; ring
      by_cases hclf_gt : (c.program.lines gt).op.isClassifier = true
      · exact simPrefix_step_classifier hα hH_pos pref wx hwx_le_M refs hrefs_nodup wg hwg_le
          hrefs_dep pot hpot_real hpot_disc hclf_gt
      · exact simPrefix_step_act hsil hα rfl rfl pref wx hwx_le_M refs hrefs_nodup wg hwg_le
          hrefs_dep pot hpot_real hpot_disc hpot_abs hclf_gt
  obtain ⟨full⟩ := hprefix c.size le_rfl
  let gclfIdx : Fin full.total := full.clfGate gclf hgclf_true
  let c' : ThresholdCircuit n := ⟨full.prog, fun _ => .gate gclfIdx⟩
  refine ⟨c', hasGateOutput_iff.mpr ⟨gclfIdx, rfl⟩, ?_, ?_, ?_, full.weights_ok, ?_⟩
  · calc
      c'.size = full.total := rfl
      _ ≤ ∑ g : Fin c.size,
            if (c.program.lines g).op.isClassifier then 1 else 2 * M := full.total_le
      _ ≤ ∑ _g : Fin c.size, (2 * M) := by
            refine Finset.sum_le_sum fun g _ => ?_
            split_ifs
            · omega
            · exact le_rfl
      _ = c.size * (2 * M) := by simp
      _ ≤ s * (2 * M) := Nat.mul_le_mul_right _ hsize
      _ = 2 * s * M := by ring
  · have hc'_dep : c'.depth = full.prog.depths gclfIdx := by
      have h1 := c'.depthWith_eq_sup 1
      rw [Circuit.depthWith_one] at h1
      rw [h1]
      simp [c']
    have hc_dep : c.depth = c.program.depths gclf := by
      have h1 := c.depthWith_eq_sup 1
      rw [Circuit.depthWith_one] at h1
      rw [h1]
      simp [hgclf_out, Program.wireDepthsWith_one, Program.wireDepths]
    rw [hc'_dep]
    exact (full.clfGate_depth gclf hgclf_true).trans
      (Nat.mul_le_mul_right H (hc_dep ▸ hdepth))
  · rw [energy_le_iff]
    intro x
    let a : Fin n → Bool := fun i => x ((splitInputs n).symm (.inl i))
    let b : Fin n → Bool := fun i => x ((splitInputs n).symm (.inr i))
    have hx : WeightedThreshold.inputOfSplit (splitInputs n) a b = x := by
      funext i
      cases hsp : splitInputs n i with
      | inl j =>
        simp only [WeightedThreshold.inputOfSplit, Function.comp_apply, hsp, Sum.elim_inl, a]
        rw [← hsp, Equiv.symm_apply_apply]
      | inr j =>
        simp only [WeightedThreshold.inputOfSplit, Function.comp_apply, hsp, Sum.elim_inr, b]
        rw [← hsp, Equiv.symm_apply_apply]
    have hrx : realInputOfSplit n a b = realInput n x := by
      rw [realInputOfSplit_eq_realInput, hx]
    have he_x : (Finset.univ.filter fun g : Fin c.size =>
        c.program.eval (discretizedInterpretation act) (realInput n x) g ≠ 0).card ≤ e :=
      (Finset.le_sup (f := fun y : Fin (2 * n) → Bool =>
        (Finset.univ.filter fun g : Fin c.size =>
          c.program.eval (discretizedInterpretation act) (realInput n y) g ≠ 0).card)
        (Finset.mem_univ x)).trans henergy
    calc
      BitString.weight (c'.program.eval WeightedThreshold.interpretation x)
          = (Finset.univ.filter fun j : Fin full.total =>
              full.prog.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true).card := by
            rw [← hx]; rfl
      _ ≤ H * (Finset.univ.filter fun g : Fin c.size =>
            c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b) g ≠ 0).card :=
          full.active_le a b
      _ = H * (Finset.univ.filter fun g : Fin c.size =>
            c.program.eval (discretizedInterpretation act) (realInput n x) g ≠ 0).card := by
          rw [hrx]
      _ ≤ H * e := Nat.mul_le_mul_left H he_x
      _ = e * H := mul_comm H e
  · rw [computes_iff]
    intro a b
    rw [evalPair_of_output_eq_gate (rfl : c'.outputs 0 = .gate gclfIdx)]
    have hce : c.eval (discretizedInterpretation act) (realInputOfSplit n a b) 0 =
        c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b) gclf := by
      rw [Circuit.eval_of_output_eq_gate hgclf_out]
    rw [discretizedEvalPair_eq_decide, hce]
    exact full.clfGate_eval gclf hgclf_true a b

end Papers.arxiv_2107_00223
