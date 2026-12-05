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
public import Papers.arxiv_2104_13860.Diam3Primitives
public import Papers.arxiv_2104_13860.Edwards
public import Papers.arxiv_2104_13860.LayerStructure
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Soundness and measure-drop lemmas for Section 4 branching rules (B0–B4)

This module defines the child constructors `childB0`–`childB4` and proves soundness,
diameter/validity preservation, and `|V_{≥3}|`-drop bounds for all five branching rules of
Section 4 (`main.tex:685-741`), valid for any fixed target graph `H : LoopGraph (Fin q)` (`q ≥ 3`)
satisfying `(P1)`, `(P2)`, and `(P3)` (covering both `K₃` and `C₅`).
-/

public section

namespace Papers.arxiv_2104_13860

open FinListGraph

section Diam2Rules

/-! ### Child constructors for B0–B4 -/

/-- Child `idx` (`< q`) for B0/B1/B2 branching on vertex `v`. -/
@[expose] def childFixOne {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (v idx : ℕ) : RawInstance :=
  if rawHasColor q r v idx then rawReduceR1 H (rawFixColor q r v idx) else rawFailInst q

/-- Conditional formula for `childFixOne`. -/
theorem childFixOne_eq {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (v idx : ℕ) :
    childFixOne H r v idx =
      if rawHasColor q r v idx then rawReduceR1 H (rawFixColor q r v idx) else rawFailInst q := rfl

/-- Child `idx` (`< q * q + 1`) for B3 branching on pair `(u, v)`. -/
@[expose] def childB3 {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (u v idx : ℕ) : RawInstance :=
  if decide (idx < q * q) then
    let a := idx / q
    let b := idx % q
    if !(a == b) && rawHasColor q r u a && rawHasColor q r v b then
      rawReduceR1 H (rawFixColor q (rawFixColor q r u a) v b)
    else rawFailInst q
  else
    if rawAdj r u v then rawFailInst q else rawReduceR1 H (rawContractPair q r u v)

/-- Case-split formula for `childB3`. -/
theorem childB3_eq {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (u v idx : ℕ) :
    childB3 H r u v idx =
      if decide (idx < q * q) then
        let a := idx / q
        let b := idx % q
        if !(a == b) && rawHasColor q r u a && rawHasColor q r v b then
          rawReduceR1 H (rawFixColor q (rawFixColor q r u a) v b)
        else rawFailInst q
      else
        if rawAdj r u v then rawFailInst q else rawReduceR1 H (rawContractPair q r u v) := rfl

/-- Child `idx` (`< (q * mu + 2) ^ (2 * b4Cap q mu + 1)`) for B4 domination branching. -/
@[expose] def childB4 {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (mu idx : ℕ) : RawInstance :=
  let B := q * mu + 2
  let k := b4Cap q mu
  let vge3 := rawVge3List q r
  let a := min q ((idx % B) % q)
  let sL := rawB4DecodeS q mu k idx
  let stL := rawB4DecodeStilde q mu k idx
  let rc := rawReduceR1 H (rawFixB4Lists q a r vge3 sL stL)
  if decide (2 * q * rawVge3Count q rc ≤ (2 * q - 1) * mu) then rc else rawFailInst q

/-- Conditional formula for `childB4`. -/
theorem childB4_eq {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (mu idx : ℕ) :
    childB4 H r mu idx =
      let B := q * mu + 2
      let k := b4Cap q mu
      let vge3 := rawVge3List q r
      let a := min q ((idx % B) % q)
      let sL := rawB4DecodeS q mu k idx
      let stL := rawB4DecodeStilde q mu k idx
      let rc := rawReduceR1 H (rawFixB4Lists q a r vge3 sL stL)
      if decide (2 * q * rawVge3Count q rc ≤ (2 * q - 1) * mu) then rc else rawFailInst q := rfl

/-! ### Shared helpers -/

theorem ediam_eq_of_same_graph {q : ℕ} {r r₀ : RawInstance}
    (hr : RawValid q r) (hr₀ : RawValid q r₀) (h1 : r.1 = r₀.1) (h2 : r.2.1 = r₀.2.1) :
    (rawToFinListGraph r hr).toSimpleGraph.ediam =
      (rawToFinListGraph r₀ hr₀).toSimpleGraph.ediam := by
  let iso : (rawToFinListGraph r hr).toSimpleGraph ≃g
      (rawToFinListGraph r₀ hr₀).toSimpleGraph :=
    { toEquiv :=
        { toFun := Fin.cast h1
          invFun := Fin.cast h1.symm
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Fin.ext rfl }
      map_rel_iff' := fun {a b} => by
        change r₀.2.1.getD (a.val * r₀.1 + b.val) false = true ↔
          r.2.1.getD (a.val * r.1 + b.val) false = true
        rw [h1, h2] }
  simp only [SimpleGraph.ediam]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i => iSup_le fun j => ?_
    rw [← iso.edist_eq i j]; exact le_iSup₂_of_le (iso i) (iso j) le_rfl
  · refine iSup_le fun x => iSup_le fun y => ?_
    rw [← iso.symm.edist_eq x y]; exact le_iSup₂_of_le (iso.symm x) (iso.symm y) le_rfl

theorem hasListHomomorphism_of_raw_eq {q : ℕ} {H : LoopGraph (Fin q)}
    {r1 r2 : RawInstance} (heq : r1 = r2) (h1 : RawValid q r1) (h2 : RawValid q r2) :
    HasListHomomorphism (rawToFinListGraph r1 h1).toSimpleGraph H
      (rawToFinListGraph r1 h1).listFinset ↔
    HasListHomomorphism (rawToFinListGraph r2 h2).toSimpleGraph H
      (rawToFinListGraph r2 h2).listFinset := by
  subst heq; rfl

theorem not_hom_failInst {q : ℕ} (H : LoopGraph (Fin q)) :
    ¬ HasListHomomorphism (rawToFinListGraph (rawFailInst q) (rawFailInst_valid q)).toSimpleGraph
        H (rawToFinListGraph (rawFailInst q) (rawFailInst_valid q)).listFinset := by
  intro h
  obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp h
  let z : Fin (rawToFinListGraph (rawFailInst q) (rawFailInst_valid q)).n := ⟨0, Nat.zero_lt_one⟩
  have hmem := (isListHomomorphism_iff.mp hφ).2 z
  have hbit : rawHasColor q (rawFailInst q) 0 (φ z).val = true :=
    (FinListGraph.mem_listFinset _ _ _).mp hmem
  rw [rawHasColor_failInst (φ z).isLt] at hbit
  exact absurd hbit (by decide)

private theorem sub_fixColor_reduce {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (hr : RawValid q r) (v a : ℕ) :
    let rc := rawReduceR1 H (rawFixColor q r v a)
    ∃ hrc : RawValid q rc,
      rc.1 = r.1 ∧ rc.2.1 = r.2.1 ∧
      (∀ u < r.1, ∀ c < q, rawHasColor q rc u c = true → rawHasColor q r u c = true) ∧
      IsR1Closed (rawToFinListGraph rc hrc).toSimpleGraph H
        (rawToFinListGraph rc hrc).listFinset ∧
      (∀ (vf : Fin (rawToFinListGraph rc hrc).n) (ha : a < q), vf.val = v →
        (rawToFinListGraph rc hrc).listFinset vf ⊆ {⟨a, ha⟩}) := by
  intro rc
  have hpre := rawFixColor_valid r hr v a
  obtain ⟨hrc, _, hsub, _, hR1⟩ := rawReduceR1_spec H (rawFixColor q r v a) hpre
  refine ⟨hrc, rfl, rfl, ?_, hR1, ?_⟩
  · intro u hu c hc h
    have h1 := hsub ⟨u, hu⟩
      ((FinListGraph.mem_listFinset (rawToFinListGraph rc hrc) ⟨u, hu⟩ ⟨c, hc⟩).mpr h)
    have h2 := (FinListGraph.mem_listFinset _ _ _).mp h1
    change rawHasColor q (rawFixColor q r v a) u c = true at h2
    rw [rawFixColor_getD r v a hu hc] at h2
    split_ifs at h2
    · exact (Bool.and_eq_true _ _).mp h2 |>.1
    · exact h2
  · intro vf ha hvf c hc
    have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hsub vf hc)
    change rawHasColor q (rawFixColor q r v a) vf.val c.val = true at h1
    rw [rawFixColor_getD r v a vf.isLt c.isLt, hvf] at h1
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq] at h1
    exact Finset.mem_singleton.mpr (Fin.ext h1.2)

private theorem hom_childFixOne_iff {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (hr : RawValid q r) (v : Fin (rawToFinListGraph r hr).n) :
    HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
        (rawToFinListGraph r hr).listFinset ↔
      ∃ idx < q, ∃ hc : RawValid q (childFixOne H r v.val idx),
        HasListHomomorphism (rawToFinListGraph (childFixOne H r v.val idx) hc).toSimpleGraph H
          (rawToFinListGraph (childFixOne H r v.val idx) hc).listFinset := by
  constructor
  · intro hhom
    obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp hhom
    rw [isListHomomorphism_iff] at hφ
    have hmemv : rawHasColor q r v.val (φ v).val = true :=
      (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 v)
    have hpre := rawFixColor_valid r hr v.val (φ v).val
    obtain ⟨hrc, _, _, hhomc, _⟩ := rawReduceR1_spec H (rawFixColor q r v.val (φ v).val) hpre
    have hch : childFixOne H r v.val (φ v).val =
        rawReduceR1 H (rawFixColor q r v.val (φ v).val) := by
      simp [childFixOne, hmemv]
    refine ⟨(φ v).val, (φ v).isLt, hch ▸ hrc, ?_⟩
    rw [hasListHomomorphism_of_raw_eq hch _ hrc, hhomc]
    refine hasListHomomorphism_iff.mpr ⟨φ, isListHomomorphism_iff.mpr ⟨hφ.1, fun u => ?_⟩⟩
    rw [FinListGraph.mem_listFinset]
    change rawHasColor q (rawFixColor q r v.val (φ v).val) u.val (φ u).val = true
    rw [rawFixColor_getD r v.val (φ v).val u.isLt (φ u).isLt]
    by_cases huv : u = v
    · rw [huv]; simp [hmemv]
    · have hmemu : rawHasColor q r u.val (φ u).val = true :=
        (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 u)
      have hval : u.val ≠ v.val := fun h => huv (Fin.ext h)
      simp [hval, hmemu]
  · rintro ⟨idx, hidx, hc, hhom⟩
    by_cases hmem : rawHasColor q r v.val idx = true
    · have hch : childFixOne H r v.val idx = rawReduceR1 H (rawFixColor q r v.val idx) := by
        simp [childFixOne, hmem]
      have hpre := rawFixColor_valid r hr v.val idx
      obtain ⟨hrc, _, _, hhomc, _⟩ := rawReduceR1_spec H (rawFixColor q r v.val idx) hpre
      have hhom' := (hasListHomomorphism_of_raw_eq hch hc hrc).mp hhom
      obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp (hhomc.mp hhom')
      rw [isListHomomorphism_iff] at hφ
      refine hasListHomomorphism_iff.mpr ⟨φ, isListHomomorphism_iff.mpr ⟨hφ.1, fun u => ?_⟩⟩
      have h := (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 u)
      change rawHasColor q (rawFixColor q r v.val idx) u.val (φ u).val = true at h
      rw [rawFixColor_getD r v.val idx u.isLt (φ u).isLt] at h
      rw [FinListGraph.mem_listFinset]
      split_ifs at h
      · exact (Bool.and_eq_true _ _).mp h |>.1
      · exact h
    · have hmemf : rawHasColor q r v.val idx = false := Bool.eq_false_iff.mpr hmem
      have hch : childFixOne H r v.val idx = rawFailInst q := by simp [childFixOne, hmemf]
      exact absurd ((hasListHomomorphism_of_raw_eq hch hc (rawFailInst_valid q)).mp hhom)
        (not_hom_failInst H)

/-- Common-neighbor uniqueness under `(P2)`: any two distinct colors `a ≠ b` have at most one
common neighbor in `H`. -/
theorem card_inter_le_one_of_P2 {q : ℕ} {H : LoopGraph (Fin q)} [DecidableRel H.Adj]
    (hP2 : H.HasPropertyP2) {a b : Fin q} (hab : a ≠ b) :
    (Finset.univ.filter fun c : Fin q => H.Adj a c ∧ H.Adj b c).card ≤ 1 := by
  classical
  have h := LoopGraph.hasPropertyP2_iff.mp hP2 a b hab
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype] at h
  exact_mod_cast h

/-! ### Case B0 (`μ = 1`) -/

theorem caseB0_spec {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (hr : RawValid q r) (hmu1 : rawVge3Count q r = 1) :
    let v0 := ((List.range r.1).find? fun u => decide (3 ≤ rawListSize q r u)).getD 0
    (∀ idx < q,
      ∃ _hc : RawValid q (childFixOne H r v0 idx),
        (childFixOne H r v0 idx).1 ≤ r.1 ∧
        (rawHasEmptyList q (childFixOne H r v0 idx) = true ∨
          rawVge3Count q (childFixOne H r v0 idx) = 0)) ∧
    (HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
        (rawToFinListGraph r hr).listFinset ↔
      ∃ idx < q, ∃ hc : RawValid q (childFixOne H r v0 idx),
        HasListHomomorphism (rawToFinListGraph (childFixOne H r v0 idx) hc).toSimpleGraph H
          (rawToFinListGraph (childFixOne H r v0 idx) hc).listFinset) := by
  intro v0
  have hex : ∃ u ∈ List.range r.1, decide (3 ≤ rawListSize q r u) = true := by
    have hpos : 0 < (List.range r.1).countP (fun u => decide (3 ≤ rawListSize q r u)) := by
      rw [rawVge3Count_eq_countP] at hmu1; omega
    exact List.countP_pos_iff.mp hpos
  have hv0_spec : ∃ hv0 : v0 < r.1, 3 ≤ rawListSize q r v0 := by
    cases hf : (List.range r.1).find? (fun u => decide (3 ≤ rawListSize q r u)) with
    | none =>
      obtain ⟨u, hum, hup⟩ := hex
      exact absurd (List.find?_eq_none.mp hf u hum) (by simp [hup])
    | some w =>
      have heq : v0 = w := by simp [v0, hf]
      rw [heq]
      exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf),
        by simpa only [decide_eq_true_eq] using List.find?_some hf⟩
  obtain ⟨hv0_lt, hv0_3⟩ := hv0_spec
  refine ⟨fun idx hidx => ?_, hom_childFixOne_iff H r hr ⟨v0, hv0_lt⟩⟩
  by_cases hmem : rawHasColor q r v0 idx = true
  · have hch : childFixOne H r v0 idx = rawReduceR1 H (rawFixColor q r v0 idx) := by
      simp [childFixOne, hmem]
    obtain ⟨hrc, hr1, _, hsub, _, hsing⟩ := sub_fixColor_reduce H r hr v0 idx
    rw [hch]
    refine ⟨hrc, by omega, Or.inr ?_⟩
    have hv0_le1 : rawListSize q (rawReduceR1 H (rawFixColor q r v0 idx)) v0 ≤ 1 := by
      rw [rawListSize_eq_card _ hrc ⟨v0, hv0_lt⟩]
      exact (Finset.card_le_card (hsing ⟨v0, hv0_lt⟩ hidx rfl)).trans (by simp)
    have hdrop := rawVge3Count_drop_le r _ hr1 hsub {⟨v0, hv0_lt⟩} fun u hu => by
      rw [Finset.mem_singleton.mp hu]
      exact ⟨hv0_3, by dsimp only; omega⟩
    rw [Finset.card_singleton] at hdrop
    omega
  · have hmemf : rawHasColor q r v0 idx = false := Bool.eq_false_iff.mpr hmem
    have hch : childFixOne H r v0 idx = rawFailInst q := by simp [childFixOne, hmemf]
    rw [hch]
    exact ⟨rawFailInst_valid q, by rw [rawFailInst_fst]; omega, Or.inl (rawHasEmptyList_failInst q)⟩

/-! ### Case B1 (`deg_{V_{≥3}}(v)^3 > μ^2`) -/

theorem caseB1_spec {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (hP1 : H.HasPropertyP1) (r : RawInstance) (hr : RawValid q r)
    {v : ℕ} (hv : rawB1Vertex q r (rawVge3Count q r) = some v) :
    let mu := rawVge3Count q r
    (mu : ℝ) ^ ((2 : ℝ) / 3) < (rawVge3Deg q r v : ℝ) ∧
    (∀ idx < q,
      ∃ hc : RawValid q (childFixOne H r v idx),
        (childFixOne H r v idx).1 ≤ r.1 ∧
        (rawHasEmptyList q (childFixOne H r v idx) = true ∨
          (rawVge3Count q (childFixOne H r v idx) + rawVge3Deg q r v ≤ mu ∧
            (rawToFinListGraph (childFixOne H r v idx) hc).toSimpleGraph.ediam =
              (rawToFinListGraph r hr).toSimpleGraph.ediam ∧
            IsR1Closed (rawToFinListGraph (childFixOne H r v idx) hc).toSimpleGraph H
              (rawToFinListGraph (childFixOne H r v idx) hc).listFinset))) ∧
    (HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
        (rawToFinListGraph r hr).listFinset ↔
      ∃ idx < q, ∃ hc : RawValid q (childFixOne H r v idx),
        HasListHomomorphism (rawToFinListGraph (childFixOne H r v idx) hc).toSimpleGraph H
          (rawToFinListGraph (childFixOne H r v idx) hc).listFinset) := by
  intro mu
  have hvl : v < r.1 := List.mem_range.mp (List.mem_of_find?_eq_some hv)
  have hvp := List.find?_some hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvp
  have hcube : (mu : ℝ) ^ ((2 : ℝ) / 3) < (rawVge3Deg q r v : ℝ) := by
    have hcast : ((mu : ℝ) ^ (2 : ℝ)) < ((rawVge3Deg q r v : ℝ) ^ (3 : ℝ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, sq]
      exact_mod_cast hvp.2
    calc (mu : ℝ) ^ ((2 : ℝ) / 3)
        = ((mu : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ < ((rawVge3Deg q r v : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_lt_rpow (by positivity) hcast (by norm_num)
      _ = (rawVge3Deg q r v : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨hcube, fun idx hidx => ?_, hom_childFixOne_iff H r hr ⟨v, hvl⟩⟩
  by_cases hmem : rawHasColor q r v idx = true
  · have hch : childFixOne H r v idx = rawReduceR1 H (rawFixColor q r v idx) := by
      simp [childFixOne, hmem]
    obtain ⟨hrc, hr1, hr2, hsub, hR1, hsing⟩ := sub_fixColor_reduce H r hr v idx
    rw [hch]
    refine ⟨hrc, by omega, ?_⟩
    by_cases hemp : rawHasEmptyList q (rawReduceR1 H (rawFixColor q r v idx)) = true
    · exact Or.inl hemp
    · right
      refine ⟨?_, ediam_eq_of_same_graph hrc hr hr1 hr2, hR1⟩
      let S : Finset (Fin r.1) :=
        Finset.univ.filter fun u => rawAdj r v u.val = true ∧ 3 ≤ rawListSize q r u.val
      have hScard : S.card = rawVge3Deg q r v := by
        rw [rawVge3Deg_eq_countP, List.countP_eq_length_filter]
        have hnd : ((List.range r.1).filter
            (fun u => rawAdj r v u && decide (3 ≤ rawListSize q r u))).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun u _ => u.val) (fun u hu => ?_)
          (fun _ _ _ _ h => Fin.ext h) (fun w hw => ?_)
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨u.isLt, hu.1, hu.2⟩
        · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq] at hw
          refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
          simp [S, hw.2.1, hw.2.2]
      have hdrop := rawVge3Count_drop_le r _ hr1 hsub S fun u hu => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨hu.2, ?_⟩
        let vf : Fin (rawToFinListGraph (rawReduceR1 H (rawFixColor q r v idx)) hrc).n := ⟨v, hvl⟩
        let uf : Fin (rawToFinListGraph (rawReduceR1 H (rawFixColor q r v idx)) hrc).n :=
          ⟨u.val, u.isLt⟩
        have hv_le1 : ((rawToFinListGraph _ hrc).listFinset vf).card ≤ 1 :=
          (Finset.card_le_card (hsing vf hidx rfl)).trans (by simp)
        have hv_ne0 : ((rawToFinListGraph _ hrc).listFinset vf).card ≠ 0 := by
          intro h0; apply hemp
          exact (rawHasEmptyList_eq_true_iff _ hrc).mpr ⟨vf, h0⟩
        have hv_l1 : vf ∈ layerOne (rawToFinListGraph _ hrc).listFinset := by
          rw [mem_layerOne]; omega
        have hadj : (rawToFinListGraph _ hrc).toSimpleGraph.Adj vf uf := hu.1
        have hle2 := card_list_le_two_of_adj_layerOne hP1 hR1 hv_l1 hadj
        rw [rawListSize_eq_card _ hrc u]
        exact hle2
      rwa [hScard] at hdrop
  · have hmemf : rawHasColor q r v idx = false := Bool.eq_false_iff.mpr hmem
    have hch : childFixOne H r v idx = rawFailInst q := by simp [childFixOne, hmemf]
    rw [hch]
    exact ⟨rawFailInst_valid q, by rw [rawFailInst_fst]; omega, Or.inl (rawHasEmptyList_failInst q)⟩

/-! ### Case B2 (`(4 q² · missing(v))^3 > μ^2`) -/

theorem caseB2_spec {q : ℕ} (hq : 1 ≤ q) (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (hP1 : H.HasPropertyP1) (hP2 : H.HasPropertyP2)
    (r : RawInstance) (hr : RawValid q r)
    (hR1 : IsR1Closed (rawToFinListGraph r hr).toSimpleGraph H (rawToFinListGraph r hr).listFinset)
    (hno_emp : rawHasEmptyList q r = false)
    (hdiam : (rawToFinListGraph r hr).toSimpleGraph.ediam ≤ 2)
    {v : ℕ} (hv : rawB2Vertex q r (rawVge3Count q r) = some v) :
    let mu := rawVge3Count q r
    ∃ aBad : Fin q,
      (∀ idx < q,
        ∃ hc : RawValid q (childFixOne H r v idx),
          (childFixOne H r v idx).1 ≤ r.1 ∧
          (rawHasEmptyList q (childFixOne H r v idx) = true ∨
            (rawVge3Count q (childFixOne H r v idx) + 1 ≤ mu ∧
              (rawToFinListGraph (childFixOne H r v idx) hc).toSimpleGraph.ediam =
                (rawToFinListGraph r hr).toSimpleGraph.ediam ∧
              IsR1Closed (rawToFinListGraph (childFixOne H r v idx) hc).toSimpleGraph H
                (rawToFinListGraph (childFixOne H r v idx) hc).listFinset ∧
              (idx ≠ aBad.val →
                (mu : ℝ) ^ ((2 : ℝ) / 3) / (8 * (q : ℝ) ^ 2) ≤
                  (mu : ℝ) - (rawVge3Count q (childFixOne H r v idx) : ℝ))))) ∧
      (HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
          (rawToFinListGraph r hr).listFinset ↔
        ∃ idx < q, ∃ hc : RawValid q (childFixOne H r v idx),
          HasListHomomorphism (rawToFinListGraph (childFixOne H r v idx) hc).toSimpleGraph H
            (rawToFinListGraph (childFixOne H r v idx) hc).listFinset) := by
  classical
  intro mu
  have hvl : v < r.1 := List.mem_range.mp (List.mem_of_find?_eq_some hv)
  have hvp := List.find?_some hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvp
  set M := rawVge3Ball2Missing q r v
  have hM_lb : (mu : ℝ) ^ ((2 : ℝ) / 3) / (4 * (q : ℝ) ^ 2) < (M : ℝ) := by
    have hcast : ((mu : ℝ) ^ (2 : ℝ)) < ((4 * (q : ℝ) ^ 2 * (M : ℝ)) ^ (3 : ℝ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, sq]
      have hnat : mu * mu < (4 * q * q * M) ^ 3 := hvp.2
      have hc : ((mu * mu : ℕ) : ℝ) < (((4 * q * q * M) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hc
      linarith [show (4 * (q : ℝ) * (q : ℝ) * (M : ℝ)) ^ 3 =
        (4 * (q : ℝ) ^ 2 * (M : ℝ)) ^ 3 by ring]
    have h1 : (mu : ℝ) ^ ((2 : ℝ) / 3) < 4 * (q : ℝ) ^ 2 * (M : ℝ) := by
      calc (mu : ℝ) ^ ((2 : ℝ) / 3)
          = ((mu : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ < ((4 * (q : ℝ) ^ 2 * (M : ℝ)) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_lt_rpow (by positivity) hcast (by norm_num)
        _ = 4 * (q : ℝ) ^ 2 * (M : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let G := (rawToFinListGraph r hr).toSimpleGraph
  let L := (rawToFinListGraph r hr).listFinset
  let vf : Fin (rawToFinListGraph r hr).n := ⟨v, hvl⟩
  let Miss : Finset (Fin (rawToFinListGraph r hr).n) :=
    Finset.univ.filter fun u =>
      3 ≤ rawListSize q r u.val ∧
        !((u.val == v) || rawAdj r v u.val ||
          (List.range r.1).any fun w =>
            decide (3 ≤ rawListSize q r w) && rawAdj r v w && rawAdj r w u.val) = true
  have hMiss_card : Miss.card = M := by
    dsimp only [M]
    rw [rawVge3Ball2Missing_eq_countP, List.countP_eq_length_filter]
    have hnd : ((List.range r.1).filter (fun u =>
      decide (3 ≤ rawListSize q r u) &&
        !((u == v) || rawAdj r v u ||
          (List.range r.1).any fun w =>
            decide (3 ≤ rawListSize q r w) && rawAdj r v w && rawAdj r w u))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun u _ => u.val) (fun u hu => ?_)
      (fun _ _ _ _ h => Fin.ext h) (fun w hw => ?_)
    · simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨u.isLt, hu.1, hu.2⟩
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hw
      refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
      simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hw.2.1, hw.2.2⟩
  -- Every `u ∈ Miss` has a common neighbor `w ∈ layerTwo L` with `vf`.
  have hMiss_V2 : ∀ u ∈ Miss,
      ∃ w : Fin (rawToFinListGraph r hr).n,
        G.Adj vf w ∧ G.Adj w u ∧ (L w).card = 2 := by
    intro u hu
    simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hdisj : ((u.val == v) || rawAdj r v u.val ||
        (List.range r.1).any fun w =>
          decide (3 ≤ rawListSize q r w) && rawAdj r v w && rawAdj r w u.val) = false := by
      simpa using hu.2
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hdisj
    obtain ⟨⟨hne, hnadj⟩, hno3⟩ := hdisj
    have hed : G.edist vf u ≤ 2 := G.edist_le_ediam.trans hdiam
    obtain ⟨wk, hwk⟩ := G.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hed)
    have hlen : wk.length ≤ 2 := by exact_mod_cast (hwk ▸ hed : (wk.length : ℕ∞) ≤ 2)
    cases wk with
    | nil => exact absurd rfl hne
    | @cons _ w _ h1 rest =>
      cases rest with
      | nil => exact absurd h1 (by change rawAdj r v u.val ≠ true; simp [hnadj])
      | @cons _ _ _ h2 rest2 =>
        cases rest2 with
        | nil =>
          have hw_ne0 : (L w).card ≠ 0 := by
            intro h0
            have := (rawHasEmptyList_eq_true_iff r hr).mpr ⟨w, h0⟩
            rw [hno_emp] at this; exact absurd this (by decide)
          have hw_ne1 : (L w).card ≠ 1 := by
            intro h1c
            have hvH : vf ∈ layerHigh L := by
              rw [mem_layerHigh]; dsimp only [L, vf]
              exact le_of_le_of_eq hvp.1 (rawListSize_eq_card r hr ⟨v, hvl⟩)
            exact no_adj_layerOne_layerHigh hP1 hR1 (mem_layerOne.mpr h1c) hvH h1.symm
          have hw_lt3 : (L w).card < 3 := by
            by_contra hge3
            push Not at hge3
            have hw3 : 3 ≤ rawListSize q r w.val := by
              rw [rawListSize_eq_card r hr ⟨w.val, w.isLt⟩]; exact hge3
            have hfalse := List.any_eq_false.mp hno3 w.val (List.mem_range.mpr w.isLt)
            have h1' : rawAdj r v w.val = true := h1
            have h2' : rawAdj r w.val u.val = true := h2
            simp [hw3, h1', h2'] at hfalse
          exact ⟨w, h1, h2, by omega⟩
        | cons _ _ => simp at hlen
  -- For each color `a : Fin q`, `Good a` is the set of `u ∈ Miss` having a `w ∈ V₂` neighbor
  -- whose list loses a color when `v` gets color `a`.
  let Good (a : Fin q) : Finset (Fin (rawToFinListGraph r hr).n) :=
    Miss.filter fun u =>
      ∃ w : Fin (rawToFinListGraph r hr).n,
        G.Adj vf w ∧ G.Adj w u ∧ (L w).card = 2 ∧ ∃ c ∈ L w, ¬ H.Adj a c
  have hGood_cover : ∀ a1 a2 : Fin q, a1 ≠ a2 → M ≤ (Good a1).card + (Good a2).card := by
    intro a1 a2 hne
    rw [← hMiss_card]
    have hsub : Miss ⊆ Good a1 ∪ Good a2 := by
      intro u hu
      obtain ⟨w, hvw, hwu, hw2⟩ := hMiss_V2 u hu
      obtain ⟨c1, hc1, c2, hc2, hcne⟩ := Finset.one_lt_card.mp (by omega : 1 < (L w).card)
      rw [Finset.mem_union]
      by_cases h1 : ∃ c ∈ L w, ¬ H.Adj a1 c
      · exact Or.inl (Finset.mem_filter.mpr ⟨hu, w, hvw, hwu, hw2, h1⟩)
      · right
        push Not at h1
        refine Finset.mem_filter.mpr ⟨hu, w, hvw, hwu, hw2, ?_⟩
        by_contra h2
        push Not at h2
        have hsub_I : ({c1, c2} : Finset (Fin q)) ⊆
            Finset.univ.filter fun c : Fin q => H.Adj a1 c ∧ H.Adj a2 c := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hc with rfl | rfl
          · exact ⟨h1 c hc1, h2 c hc1⟩
          · exact ⟨h1 c hc2, h2 c hc2⟩
        have hle1 := card_inter_le_one_of_P2 hP2 hne
        have hge2 : 2 ≤ ({c1, c2} : Finset (Fin q)).card := by rw [Finset.card_pair hcne]
        have := hge2.trans (Finset.card_le_card hsub_I)
        omega
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- At most one color `aBad : Fin q` satisfies `2 * (Good aBad).card < M`.
  have haBad_ex : ∃ aBad : Fin q, ∀ a : Fin q, a ≠ aBad → M ≤ 2 * (Good a).card := by
    by_cases hbad : ∃ a : Fin q, 2 * (Good a).card < M
    · obtain ⟨aBad, haBad⟩ := hbad
      refine ⟨aBad, fun a hne => ?_⟩
      have hcov := hGood_cover a aBad hne
      omega
    · push Not at hbad
      exact ⟨⟨0, hq⟩, fun a _ => hbad a⟩
  obtain ⟨aBad, haBad⟩ := haBad_ex
  refine ⟨aBad, fun idx hidx => ?_, hom_childFixOne_iff H r hr vf⟩
  by_cases hmem : rawHasColor q r v idx = true
  · have hch : childFixOne H r v idx = rawReduceR1 H (rawFixColor q r v idx) := by
      simp [childFixOne, hmem]
    obtain ⟨hrc, hr1, hr2, hsub, hR1c, hsing⟩ := sub_fixColor_reduce H r hr v idx
    rw [hch]
    refine ⟨hrc, by omega, ?_⟩
    by_cases hemp : rawHasEmptyList q (rawReduceR1 H (rawFixColor q r v idx)) = true
    · exact Or.inl hemp
    · right
      have hv_drop : rawListSize q (rawReduceR1 H (rawFixColor q r v idx)) v ≤ 1 := by
        rw [rawListSize_eq_card _ hrc ⟨v, hvl⟩]
        exact (Finset.card_le_card (hsing ⟨v, hvl⟩ hidx rfl)).trans (by simp)
      have hdrop1 : rawVge3Count q (rawReduceR1 H (rawFixColor q r v idx)) + 1 ≤ mu := by
        have hd := rawVge3Count_drop_le r _ hr1 hsub {⟨v, hvl⟩} fun u hu => by
          rw [Finset.mem_singleton.mp hu]; exact ⟨hvp.1, by dsimp only; omega⟩
        simpa using hd
      refine ⟨hdrop1, ediam_eq_of_same_graph hrc hr hr1 hr2, hR1c, fun hne_bad => ?_⟩
      let a : Fin q := ⟨idx, hidx⟩
      have hGood_lb : M ≤ 2 * (Good a).card := haBad a (fun h => hne_bad (congrArg Fin.val h))
      let S : Finset (Fin r.1) := (Good a).map ⟨fun u => ⟨u.val, u.isLt⟩, fun _ _ h =>
        Fin.ext (congrArg Fin.val h)⟩
      have hScard : S.card = (Good a).card := Finset.card_map _
      have hdropG := rawVge3Count_drop_le r _ hr1 hsub S fun u hu => by
        obtain ⟨uf, hufG, huf_eq⟩ := Finset.mem_map.mp hu
        have huval : u.val = uf.val := congrArg Fin.val huf_eq.symm
        obtain ⟨hufM, w, hvw, hwu, hw2, c0, hc0L, hnc0⟩ := Finset.mem_filter.mp hufG
        have huf3 : 3 ≤ rawListSize q r u.val := by
          rw [huval]; exact (Finset.mem_filter.mp hufM).2.1
        refine ⟨huf3, ?_⟩
        -- In `rc`, `v` has singleton `{a}`, so `w` loses `c0`, `|L'(w)| = 1`, hence `|L'(u)| ≤ 2`.
        let vfc : Fin (rawToFinListGraph _ hrc).n := ⟨v, hvl⟩
        let wfc : Fin (rawToFinListGraph _ hrc).n := ⟨w.val, w.isLt⟩
        let ufc : Fin (rawToFinListGraph _ hrc).n := ⟨u.val, u.isLt⟩
        have hv_ne0 : ((rawToFinListGraph _ hrc).listFinset vfc).card ≠ 0 := by
          intro h0; apply hemp
          exact (rawHasEmptyList_eq_true_iff _ hrc).mpr ⟨vfc, h0⟩
        have hv_eq : (rawToFinListGraph _ hrc).listFinset vfc = {a} := by
          have hsub_s := hsing vfc hidx rfl
          have hcard1 : ((rawToFinListGraph _ hrc).listFinset vfc).card = 1 := by
            have := (Finset.card_le_card hsub_s).trans (by simp : ({a} : Finset (Fin q)).card ≤ 1)
            omega
          exact Finset.eq_of_subset_of_card_le hsub_s (by simp [hcard1])
        have hc0_not : c0 ∉ (rawToFinListGraph _ hrc).listFinset wfc := by
          intro hc0_in
          have hvw_c : (rawToFinListGraph _ hrc).toSimpleGraph.Adj vfc wfc := hvw
          exact hnc0 (isR1Closed_iff.mp hR1c vfc a hv_eq wfc hvw_c c0 hc0_in)
        have hw_sub : (rawToFinListGraph _ hrc).listFinset wfc ⊆ (L w).erase c0 := by
          intro c hc
          rw [Finset.mem_erase]
          refine ⟨fun heq => hc0_not (heq ▸ hc), ?_⟩
          dsimp only [L]
          rw [FinListGraph.mem_listFinset]
          exact hsub w.val w.isLt c.val c.isLt ((FinListGraph.mem_listFinset _ _ _).mp hc)
        have hw_le1 : ((rawToFinListGraph _ hrc).listFinset wfc).card ≤ 1 := by
          have := (Finset.card_le_card hw_sub).trans (by rw [Finset.card_erase_of_mem hc0L, hw2])
          omega
        have hw_ne0 : ((rawToFinListGraph _ hrc).listFinset wfc).card ≠ 0 := by
          intro h0; apply hemp
          exact (rawHasEmptyList_eq_true_iff _ hrc).mpr ⟨wfc, h0⟩
        have hw_l1 : wfc ∈ layerOne (rawToFinListGraph _ hrc).listFinset := by
          rw [mem_layerOne]; omega
        have hwu_c : (rawToFinListGraph _ hrc).toSimpleGraph.Adj wfc ufc := by
          change rawAdj r w.val u.val = true
          rw [huval]; exact hwu
        have hle2 := card_list_le_two_of_adj_layerOne hP1 hR1c hw_l1 hwu_c
        rw [rawListSize_eq_card _ hrc u]
        exact hle2
      rw [hScard] at hdropG
      have hcastG : ((rawVge3Count q (rawReduceR1 H (rawFixColor q r v idx)) : ℝ)) +
          ((Good a).card : ℝ) ≤ (mu : ℝ) := by exact_mod_cast hdropG
      have hcastM : (M : ℝ) ≤ 2 * ((Good a).card : ℝ) := by exact_mod_cast hGood_lb
      have hdiv : (mu : ℝ) ^ ((2 : ℝ) / 3) / (8 * (q : ℝ) ^ 2) =
          ((mu : ℝ) ^ ((2 : ℝ) / 3) / (4 * (q : ℝ) ^ 2)) / 2 := by ring
      linarith
  · have hmemf : rawHasColor q r v idx = false := Bool.eq_false_iff.mpr hmem
    have hch : childFixOne H r v idx = rawFailInst q := by simp [childFixOne, hmemf]
    rw [hch]
    exact ⟨rawFailInst_valid q, by rw [rawFailInst_fst]; omega, Or.inl (rawHasEmptyList_failInst q)⟩

/-! ### Case B3 (`common3(u, v)^3 > μ^2`) -/

theorem caseB3_spec {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (hP1 : H.HasPropertyP1) (hP2 : H.HasPropertyP2) (hP3 : H.HasPropertyP3)
    (r : RawInstance) (hr : RawValid q r)
    (hdiam : (rawToFinListGraph r hr).toSimpleGraph.ediam ≤ 2)
    {u v : ℕ} (hu : rawB3First q r (rawVge3Count q r) = some u)
    (hv : rawB3Second q r (rawVge3Count q r) u = some v) :
    let mu := rawVge3Count q r
    (mu : ℝ) ^ ((2 : ℝ) / 3) < (rawCommon3Count q r u v : ℝ) ∧
    (∀ idx < q * q + 1,
      ∃ hc : RawValid q (childB3 H r u v idx),
        (childB3 H r u v idx).1 ≤ r.1 ∧
        (rawHasEmptyList q (childB3 H r u v idx) = true ∨
          (rawVge3Count q (childB3 H r u v idx) + 1 ≤ mu ∧
            (rawToFinListGraph (childB3 H r u v idx) hc).toSimpleGraph.ediam ≤ 2 ∧
            IsR1Closed (rawToFinListGraph (childB3 H r u v idx) hc).toSimpleGraph H
              (rawToFinListGraph (childB3 H r u v idx) hc).listFinset ∧
            (idx < q * q →
              rawVge3Count q (childB3 H r u v idx) + rawCommon3Count q r u v ≤ mu)))) ∧
    (HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
        (rawToFinListGraph r hr).listFinset ↔
      ∃ idx < q * q + 1, ∃ hc : RawValid q (childB3 H r u v idx),
        HasListHomomorphism (rawToFinListGraph (childB3 H r u v idx) hc).toSimpleGraph H
          (rawToFinListGraph (childB3 H r u v idx) hc).listFinset) := by
  classical
  intro mu
  have hul : u < r.1 := List.mem_range.mp (List.mem_of_find?_eq_some hu)
  have hvl : v < r.1 := List.mem_range.mp (List.mem_of_find?_eq_some hv)
  have hup := List.find?_some hu
  have hvp := List.find?_some hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hup hvp
  have huv_ne : u ≠ v := hvp.1.2
  have hv3 : 3 ≤ rawListSize q r v := hvp.1.1
  have hcomm_pos : 1 ≤ rawCommon3Count q r u v := by
    by_contra h0
    have : rawCommon3Count q r u v = 0 := by omega
    rw [this] at hvp; simp at hvp
  have hcube : (mu : ℝ) ^ ((2 : ℝ) / 3) < (rawCommon3Count q r u v : ℝ) := by
    have hcast : ((mu : ℝ) ^ (2 : ℝ)) < ((rawCommon3Count q r u v : ℝ) ^ (3 : ℝ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, sq]
      exact_mod_cast hvp.2
    calc (mu : ℝ) ^ ((2 : ℝ) / 3)
        = ((mu : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ < ((rawCommon3Count q r u v : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_lt_rpow (by positivity) hcast (by norm_num)
      _ = (rawCommon3Count q r u v : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0; rw [rawListSize_eq_countP] at hv3; simp at hv3
  refine ⟨hcube, fun idx hidx => ?_, ?_⟩
  · by_cases hlt : idx < q * q
    · set a := idx / q
      set b := idx % q
      have ha_lt : a < q := Nat.div_lt_of_lt_mul hlt
      have hb_lt : b < q := Nat.mod_lt _ hq_pos
      by_cases hcond : (!(a == b) && rawHasColor q r u a && rawHasColor q r v b) = true
      · have hch : childB3 H r u v idx =
            rawReduceR1 H (rawFixColor q (rawFixColor q r u a) v b) := by
          simp [childB3, hlt, a, b, hcond]
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hcond
        obtain ⟨⟨hab, hua⟩, hvb⟩ := hcond
        have hr_u := rawFixColor_valid r hr u a
        have hr_uv := rawFixColor_valid (rawFixColor q r u a) hr_u v b
        obtain ⟨hrc, _, hsub_uv, _, hR1c⟩ :=
          rawReduceR1_spec H (rawFixColor q (rawFixColor q r u a) v b) hr_uv
        have hsub_r : ∀ x < r.1, ∀ c < q,
            rawHasColor q (rawReduceR1 H (rawFixColor q (rawFixColor q r u a) v b)) x c = true →
            rawHasColor q r x c = true := by
          intro x hx c hc h
          have h1 := hsub_uv ⟨x, hx⟩
            ((FinListGraph.mem_listFinset (rawToFinListGraph _ hrc) ⟨x, hx⟩ ⟨c, hc⟩).mpr h)
          have h2 := (FinListGraph.mem_listFinset _ _ _).mp h1
          change rawHasColor q (rawFixColor q (rawFixColor q r u a) v b) x c = true at h2
          rw [rawFixColor_getD (rawFixColor q r u a) v b hx hc] at h2
          have h3 : rawHasColor q (rawFixColor q r u a) x c = true := by
            split_ifs at h2
            · exact (Bool.and_eq_true _ _).mp h2 |>.1
            · exact h2
          rw [rawFixColor_getD r u a hx hc] at h3
          split_ifs at h3
          · exact (Bool.and_eq_true _ _).mp h3 |>.1
          · exact h3
        rw [hch]
        refine ⟨hrc, le_rfl, ?_⟩
        by_cases hemp :
            rawHasEmptyList q (rawReduceR1 H (rawFixColor q (rawFixColor q r u a) v b)) = true
        · exact Or.inl hemp
        · right
          let S : Finset (Fin r.1) := Finset.univ.filter fun w =>
            3 ≤ rawListSize q r w.val ∧
              ((List.range r.1).any fun z =>
                decide (3 ≤ rawListSize q r z) && rawAdj r u z && rawAdj r v z &&
                  rawAdj r w.val z) = true
          have hScard : S.card = rawCommon3Count q r u v := by
            rw [rawCommon3Count_eq_countP, List.countP_eq_length_filter]
            have hnd : ((List.range r.1).filter (fun w =>
              decide (3 ≤ rawListSize q r w) &&
                (List.range r.1).any fun z =>
                  decide (3 ≤ rawListSize q r z) && rawAdj r u z && rawAdj r v z &&
                    rawAdj r w z)).Nodup := List.nodup_range.filter _
            rw [← List.toFinset_card_of_nodup hnd]
            refine Finset.card_bij (fun w _ => w.val) (fun w hw => ?_)
              (fun _ _ _ _ h => Fin.ext h) (fun w hw => ?_)
            · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
                decide_eq_true_eq]
              exact ⟨w.isLt, hw.1, hw.2⟩
            · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
                decide_eq_true_eq] at hw
              refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hw.2.1, hw.2.2⟩
          have hdropS := rawVge3Count_drop_le r
            (rawReduceR1 H (rawFixColor q (rawFixColor q r u a) v b)) rfl hsub_r S fun w hw => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
              List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hw
            obtain ⟨hw3, z, hzl, ⟨⟨_, huz⟩, hvz⟩, hwz⟩ := hw
            refine ⟨hw3, ?_⟩
            let rc := rawReduceR1 H (rawFixColor q (rawFixColor q r u a) v b)
            let ufc : Fin (rawToFinListGraph rc hrc).n := ⟨u, hul⟩
            let vfc : Fin (rawToFinListGraph rc hrc).n := ⟨v, hvl⟩
            let zfc : Fin (rawToFinListGraph rc hrc).n := ⟨z, hzl⟩
            let wfc : Fin (rawToFinListGraph rc hrc).n := ⟨w.val, w.isLt⟩
            have hu_eq : (rawToFinListGraph rc hrc).listFinset ufc = {⟨a, ha_lt⟩} := by
              have hsub_u : (rawToFinListGraph rc hrc).listFinset ufc ⊆ {⟨a, ha_lt⟩} := by
                intro c hc
                have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hsub_uv ufc hc)
                change rawHasColor q (rawFixColor q (rawFixColor q r u a) v b) u c.val = true at h1
                rw [rawFixColor_getD (rawFixColor q r u a) v b hul c.isLt] at h1
                simp only [beq_eq_false_iff_ne.mpr huv_ne, Bool.false_eq_true, ite_false,
                  rawFixColor_getD r u a hul c.isLt, beq_self_eq_true, ite_true,
                  Bool.and_eq_true, beq_iff_eq] at h1
                exact Finset.mem_singleton.mpr (Fin.ext h1.2)
              have hne0 : ((rawToFinListGraph rc hrc).listFinset ufc).card ≠ 0 := by
                intro h0; apply hemp
                exact (rawHasEmptyList_eq_true_iff rc hrc).mpr ⟨ufc, h0⟩
              exact Finset.eq_of_subset_of_card_le hsub_u (by rw [Finset.card_singleton]; omega)
            have hv_eq : (rawToFinListGraph rc hrc).listFinset vfc = {⟨b, hb_lt⟩} := by
              have hsub_v : (rawToFinListGraph rc hrc).listFinset vfc ⊆ {⟨b, hb_lt⟩} := by
                intro c hc
                have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hsub_uv vfc hc)
                change rawHasColor q (rawFixColor q (rawFixColor q r u a) v b) v c.val = true at h1
                simp only [rawFixColor_getD (rawFixColor q r u a) v b hvl c.isLt, beq_self_eq_true,
                  ite_true, Bool.and_eq_true, beq_iff_eq] at h1
                exact Finset.mem_singleton.mpr (Fin.ext h1.2)
              have hne0 : ((rawToFinListGraph rc hrc).listFinset vfc).card ≠ 0 := by
                intro h0; apply hemp
                exact (rawHasEmptyList_eq_true_iff rc hrc).mpr ⟨vfc, h0⟩
              exact Finset.eq_of_subset_of_card_le hsub_v (by rw [Finset.card_singleton]; omega)
            have hz_sub : (rawToFinListGraph rc hrc).listFinset zfc ⊆
                Finset.univ.filter fun c : Fin q => H.Adj ⟨a, ha_lt⟩ c ∧ H.Adj ⟨b, hb_lt⟩ c := by
              intro c hc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨isR1Closed_iff.mp hR1c ufc ⟨a, ha_lt⟩ hu_eq zfc huz c hc,
                isR1Closed_iff.mp hR1c vfc ⟨b, hb_lt⟩ hv_eq zfc hvz c hc⟩
            have hz_le1 : ((rawToFinListGraph rc hrc).listFinset zfc).card ≤ 1 :=
              (Finset.card_le_card hz_sub).trans
                (card_inter_le_one_of_P2 hP2 (fun h => hab (congrArg Fin.val h)))
            have hz_ne0 : ((rawToFinListGraph rc hrc).listFinset zfc).card ≠ 0 := by
              intro h0; apply hemp
              exact (rawHasEmptyList_eq_true_iff rc hrc).mpr ⟨zfc, h0⟩
            have hz_l1 : zfc ∈ layerOne (rawToFinListGraph rc hrc).listFinset := by
              rw [mem_layerOne]; omega
            have hwz' : (rawToFinListGraph rc hrc).toSimpleGraph.Adj wfc zfc := hwz
            have hle2 := card_list_le_two_of_adj_layerOne hP1 hR1c hz_l1 hwz'.symm
            rw [rawListSize_eq_card rc hrc w]
            exact hle2
          rw [hScard] at hdropS
          have hed : (rawToFinListGraph _ hrc).toSimpleGraph.ediam ≤ 2 := by
            rw [ediam_eq_of_same_graph hrc hr rfl rfl]; exact hdiam
          exact ⟨by omega, hed, hR1c, fun _ => hdropS⟩
      · have hcondf : (!(a == b) && rawHasColor q r u a && rawHasColor q r v b) = false :=
          Bool.eq_false_iff.mpr hcond
        have hch : childB3 H r u v idx = rawFailInst q := by simp [childB3, hlt, a, b, hcondf]
        rw [hch]
        exact ⟨rawFailInst_valid q, by rw [rawFailInst_fst]; omega,
          Or.inl (rawHasEmptyList_failInst q)⟩
    · have hidx_eq : idx = q * q := by omega
      by_cases hadj : rawAdj r u v = true
      · have hch : childB3 H r u v idx = rawFailInst q := by simp [childB3, hidx_eq, hadj]
        rw [hch]
        exact ⟨rawFailInst_valid q, by rw [rawFailInst_fst]; omega,
          Or.inl (rawHasEmptyList_failInst q)⟩
      · have hadjf : rawAdj r u v = false := Bool.eq_false_iff.mpr hadj
        have hch : childB3 H r u v idx = rawReduceR1 H (rawContractPair q r u v) := by
          simp [childB3, hidx_eq, hadjf]
        have hnadj : ¬ (rawToFinListGraph r hr).toSimpleGraph.Adj ⟨u, hul⟩ ⟨v, hvl⟩ := by
          change rawAdj r u v ≠ true; simp [hadjf]
        obtain ⟨hcp, hdiam_cp, _, hdrop_cp⟩ :=
          rawContractPair_spec H r hr (u := ⟨u, hul⟩) (v := ⟨v, hvl⟩)
            (fun h => huv_ne (congrArg Fin.val h)) hnadj
        obtain ⟨hrc, hGrc, hsub_rc, _, hR1c⟩ := rawReduceR1_spec H (rawContractPair q r u v) hcp
        rw [hch]
        refine ⟨hrc, by change r.1 - 1 ≤ r.1; omega, Or.inr ?_⟩
        have hdrop_red : rawVge3Count q (rawReduceR1 H (rawContractPair q r u v)) ≤
            rawVge3Count q (rawContractPair q r u v) := by
          have hsub' : ∀ x < (rawContractPair q r u v).1, ∀ c < q,
              rawHasColor q (rawReduceR1 H (rawContractPair q r u v)) x c = true →
              rawHasColor q (rawContractPair q r u v) x c = true := by
            intro x hx c hc h
            exact (FinListGraph.mem_listFinset _ _ _).mp (hsub_rc ⟨x, hx⟩
              ((FinListGraph.mem_listFinset (rawToFinListGraph _ hrc) ⟨x, hx⟩ ⟨c, hc⟩).mpr h))
          have h0 := rawVge3Count_drop_le (rawContractPair q r u v)
            (rawReduceR1 H (rawContractPair q r u v)) rfl hsub' ∅ (by simp)
          simpa using h0
        have hed : (rawToFinListGraph _ hrc).toSimpleGraph.ediam ≤ 2 := by
          rw [hGrc]; exact hdiam_cp.trans hdiam
        have hcp_drop : rawVge3Count q (rawContractPair q r u v) + 1 ≤ mu := hdrop_cp hv3
        exact ⟨by omega, hed, hR1c, fun hlt => by omega⟩
  · -- Soundness of B3: either `φ u ≠ φ v` (`idx < q * q`) or `φ u = φ v` (`idx = q * q`).
    constructor
    · intro hhom
      obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp hhom
      rw [isListHomomorphism_iff] at hφ
      let uf : Fin (rawToFinListGraph r hr).n := ⟨u, hul⟩
      let vf : Fin (rawToFinListGraph r hr).n := ⟨v, hvl⟩
      by_cases heq : φ uf = φ vf
      · have hnadj : ¬ (rawToFinListGraph r hr).toSimpleGraph.Adj uf vf := by
          intro hadj
          exact LoopGraph.hasPropertyP3_iff.mp hP3 (φ uf) (heq ▸ hφ.1 uf vf hadj)
        have hadjf : rawAdj r u v = false := by
          cases h : rawAdj r u v
          · rfl
          · exact absurd h hnadj
        have hch : childB3 H r u v (q * q) = rawReduceR1 H (rawContractPair q r u v) := by
          simp [childB3, hadjf]
        obtain ⟨hcp, _, hhom_cp, _⟩ :=
          rawContractPair_spec H r hr (u := uf) (v := vf)
            (fun h => huv_ne (congrArg Fin.val h)) hnadj
        obtain ⟨hrc, _, _, hhom_rc, _⟩ := rawReduceR1_spec H (rawContractPair q r u v) hcp
        refine ⟨q * q, Nat.lt_succ_self _, hch ▸ hrc, ?_⟩
        rw [hasListHomomorphism_of_raw_eq hch _ hrc, hhom_rc, hhom_cp]
        exact ⟨φ, isListHomomorphism_iff.mpr hφ, heq⟩
      · set a := (φ uf).val
        set b := (φ vf).val
        have hab : a ≠ b := fun h => heq (Fin.ext h)
        have hidx_lt : a * q + b < q * q := by
          have ha := (φ uf).isLt; have hb := (φ vf).isLt; nlinarith
        have hdiv : (a * q + b) / q = a := by
          rw [Nat.mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (φ vf).isLt, add_zero]
        have hmod : (a * q + b) % q = b := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (φ vf).isLt]
        have hua : rawHasColor q r u a = true := (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 uf)
        have hvb : rawHasColor q r v b = true := (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 vf)
        have hch : childB3 H r u v (a * q + b) =
            rawReduceR1 H (rawFixColor q (rawFixColor q r u a) v b) := by
          simp [childB3, hidx_lt, hdiv, hmod, hab, hua, hvb]
        have hr_u := rawFixColor_valid r hr u a
        have hr_uv := rawFixColor_valid (rawFixColor q r u a) hr_u v b
        obtain ⟨hrc, _, _, hhom_rc, _⟩ :=
          rawReduceR1_spec H (rawFixColor q (rawFixColor q r u a) v b) hr_uv
        refine ⟨a * q + b, by omega, hch ▸ hrc, ?_⟩
        rw [hasListHomomorphism_of_raw_eq hch _ hrc, hhom_rc]
        refine hasListHomomorphism_iff.mpr ⟨φ, isListHomomorphism_iff.mpr ⟨hφ.1, fun x => ?_⟩⟩
        rw [FinListGraph.mem_listFinset]
        change rawHasColor q (rawFixColor q (rawFixColor q r u a) v b) x.val (φ x).val = true
        rw [rawFixColor_getD (rawFixColor q r u a) v b x.isLt (φ x).isLt]
        have hmemx : rawHasColor q (rawFixColor q r u a) x.val (φ x).val = true := by
          rw [rawFixColor_getD r u a x.isLt (φ x).isLt]
          by_cases hxu : x = uf
          · rw [hxu]; dsimp only [uf]
            simp only [beq_self_eq_true, ite_true]
            exact (Bool.and_eq_true _ _).mpr ⟨hua, beq_self_eq_true _⟩
          · have hmx : rawHasColor q r x.val (φ x).val = true :=
              (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 x)
            have hxv : x.val ≠ u := fun h => hxu (Fin.ext h)
            simp [hxv, hmx]
        by_cases hxv : x = vf
        · have hmv_u : rawHasColor q (rawFixColor q r u a) v b = true := by
            rw [rawFixColor_getD r u a hvl (φ vf).isLt]
            simp only [beq_eq_false_iff_ne.mpr huv_ne.symm, Bool.false_eq_true, ite_false]
            exact hvb
          rw [hxv]; dsimp only [vf]
          simp only [beq_self_eq_true, ite_true]
          exact (Bool.and_eq_true _ _).mpr ⟨hmv_u, beq_self_eq_true _⟩
        · have hxvn : x.val ≠ v := fun h => hxv (Fin.ext h)
          simp [hxvn, hmemx]
    · rintro ⟨idx, hidx, hc, hhom⟩
      by_cases hlt : idx < q * q
      · set a := idx / q
        set b := idx % q
        by_cases hcond : (!(a == b) && rawHasColor q r u a && rawHasColor q r v b) = true
        · have hch : childB3 H r u v idx =
              rawReduceR1 H (rawFixColor q (rawFixColor q r u a) v b) := by
            simp [childB3, hlt, a, b, hcond]
          have hr_u := rawFixColor_valid r hr u a
          have hr_uv := rawFixColor_valid (rawFixColor q r u a) hr_u v b
          obtain ⟨hrc, _, _, hhom_rc, _⟩ :=
            rawReduceR1_spec H (rawFixColor q (rawFixColor q r u a) v b) hr_uv
          have hhom' := (hasListHomomorphism_of_raw_eq hch hc hrc).mp hhom
          obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp (hhom_rc.mp hhom')
          rw [isListHomomorphism_iff] at hφ
          refine hasListHomomorphism_iff.mpr ⟨φ, isListHomomorphism_iff.mpr ⟨hφ.1, fun x => ?_⟩⟩
          have h1 := (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 x)
          change rawHasColor q (rawFixColor q (rawFixColor q r u a) v b) x.val (φ x).val =
            true at h1
          rw [rawFixColor_getD (rawFixColor q r u a) v b x.isLt (φ x).isLt] at h1
          have h2 : rawHasColor q (rawFixColor q r u a) x.val (φ x).val = true := by
            split_ifs at h1
            · exact (Bool.and_eq_true _ _).mp h1 |>.1
            · exact h1
          rw [rawFixColor_getD r u a x.isLt (φ x).isLt] at h2
          rw [FinListGraph.mem_listFinset]
          split_ifs at h2
          · exact (Bool.and_eq_true _ _).mp h2 |>.1
          · exact h2
        · have hcondf : (!(a == b) && rawHasColor q r u a && rawHasColor q r v b) = false :=
            Bool.eq_false_iff.mpr hcond
          have hch : childB3 H r u v idx = rawFailInst q := by simp [childB3, hlt, a, b, hcondf]
          exact absurd ((hasListHomomorphism_of_raw_eq hch hc (rawFailInst_valid q)).mp hhom)
            (not_hom_failInst H)
      · have hidx_eq : idx = q * q := by omega
        by_cases hadj : rawAdj r u v = true
        · have hch : childB3 H r u v idx = rawFailInst q := by simp [childB3, hidx_eq, hadj]
          exact absurd ((hasListHomomorphism_of_raw_eq hch hc (rawFailInst_valid q)).mp hhom)
            (not_hom_failInst H)
        · have hadjf : rawAdj r u v = false := Bool.eq_false_iff.mpr hadj
          have hch : childB3 H r u v idx = rawReduceR1 H (rawContractPair q r u v) := by
            simp [childB3, hidx_eq, hadjf]
          have hnadj : ¬ (rawToFinListGraph r hr).toSimpleGraph.Adj ⟨u, hul⟩ ⟨v, hvl⟩ := by
            change rawAdj r u v ≠ true; simp [hadjf]
          obtain ⟨hcp, _, hhom_cp, _⟩ :=
            rawContractPair_spec H r hr (u := ⟨u, hul⟩) (v := ⟨v, hvl⟩)
              (fun h => huv_ne (congrArg Fin.val h)) hnadj
          obtain ⟨hrc, _, _, hhom_rc, _⟩ := rawReduceR1_spec H (rawContractPair q r u v) hcp
          have hhom' := (hasListHomomorphism_of_raw_eq hch hc hrc).mp hhom
          obtain ⟨φ, hφ, _⟩ := hhom_cp.mp (hhom_rc.mp hhom')
          exact hasListHomomorphism_iff.mpr ⟨φ, hφ⟩

end Diam2Rules

end Papers.arxiv_2104_13860
