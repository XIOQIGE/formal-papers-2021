/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, Binghui Peng,
   "Public Goods Games in Directed Networks", arXiv:2106.00718,
   https://arxiv.org/abs/2106.00718. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00718.GeneralizedCircuitCompiler

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Soundness and PPAD-Hardness Reductions for Mixed Equilibria (`arXiv:2106.00718`, Section 4)

This file proves soundness of `gcircuitToThresholdGraph` across all 9 generalized-circuit gate
types (`isApproxGCircuitSol_of_thresholdEq`), proves totality of `thresholdEqSearch (1/2) ε`,
establishes **Theorem 4.7 / A.2** as a polynomial-time
`SearchReducible` reduction from `(6 * ε)`-`GCIRCUIT` to `ε`-approximate threshold equilibria,
and composes it with **Lemma 4.4(1)** to obtain **Theorem 4.1** as a
polynomial-time `SearchReducible` reduction from constant-accuracy `GCIRCUIT` to constant-accuracy
WSNE of indivisible max public goods games.

## Main results

* `Papers.arxiv_2106_00718.isApproxGCircuitSol_of_thresholdEq`: soundness of the compiled
  threshold-game digraph for all 9 gate types (`0 ≤ ε ≤ 1/100`).
* `Papers.arxiv_2106_00718.thresholdEqSearch_isTotalSearch`: totality of rational `ε`-approximate
  threshold equilibrium search (`t = 1/2`, `ε > 0`).
* `Papers.arxiv_2106_00718.gcircuitSearch_searchReducible_thresholdEqSearch`:
  **Theorem 4.7 / A.2**.
* `Papers.arxiv_2106_00718.gcircuitSearch_searchReducible_maxPublicGoodsWSNESearch`:
  **Theorem 4.1**.

## References

* Christos Papadimitriou and Binghui Peng, *Public Goods Games in Directed Networks*,
  arXiv:2106.00718 (EC '21), Section 4 and Appendix A.2.
-/

public section

namespace Papers.arxiv_2106_00718

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM

private local instance instDecidableRelGraphToDigraphGC (G : Graph) :
    DecidableRel G.toDigraph.Adj :=
  graphDigraphDec G

/-! ### Exact `inNeighbors` Helpers -/

private theorem inNeighbors_eq_singleton {G : Graph} {w u : ℕ}
    (hw : w ∈ G.vertices) (hu : u ∈ G.vertices) (hne : u ≠ w)
    (h : ∀ a, (a, w) ∈ G.edges ↔ a = u) :
    inNeighbors G.toDigraph ⟨w, hw⟩ = {⟨u, hu⟩} := by
  ext ⟨a, ha⟩
  rw [mem_inNeighbors]
  simp only [Finset.mem_singleton, Subtype.mk.injEq, Graph.toDigraph, h]
  constructor
  · exact fun h1 ↦ h1.2
  · rintro rfl; exact ⟨fun h0 ↦ hne (Subtype.mk.inj h0), rfl⟩

private theorem inNeighbors_eq_pair {G : Graph} {w u₁ u₂ : ℕ}
    (hw : w ∈ G.vertices) (hu₁ : u₁ ∈ G.vertices) (hu₂ : u₂ ∈ G.vertices)
    (hne₁ : u₁ ≠ w) (hne₂ : u₂ ≠ w)
    (h : ∀ a, (a, w) ∈ G.edges ↔ a = u₁ ∨ a = u₂) :
    inNeighbors G.toDigraph ⟨w, hw⟩ = {⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩} := by
  ext ⟨a, ha⟩
  rw [mem_inNeighbors]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Graph.toDigraph, h]
  constructor
  · exact fun h1 ↦ h1.2
  · rintro (rfl | rfl)
    · exact ⟨fun h0 ↦ hne₁ (Subtype.mk.inj h0), Or.inl rfl⟩
    · exact ⟨fun h0 ↦ hne₂ (Subtype.mk.inj h0), Or.inr rfl⟩

private theorem inNeighbors_eq_triple {G : Graph} {w u₁ u₂ u₃ : ℕ}
    (hw : w ∈ G.vertices) (hu₁ : u₁ ∈ G.vertices) (hu₂ : u₂ ∈ G.vertices) (hu₃ : u₃ ∈ G.vertices)
    (hne₁ : u₁ ≠ w) (hne₂ : u₂ ≠ w) (hne₃ : u₃ ≠ w)
    (h : ∀ a, (a, w) ∈ G.edges ↔ a = u₁ ∨ a = u₂ ∨ a = u₃) :
    inNeighbors G.toDigraph ⟨w, hw⟩ = {⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩} := by
  ext ⟨a, ha⟩
  rw [mem_inNeighbors]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Graph.toDigraph, h]
  constructor
  · exact fun h1 ↦ h1.2
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun h0 ↦ hne₁ (Subtype.mk.inj h0), Or.inl rfl⟩
    · exact ⟨fun h0 ↦ hne₂ (Subtype.mk.inj h0), Or.inr (Or.inl rfl)⟩
    · exact ⟨fun h0 ↦ hne₃ (Subtype.mk.inj h0), Or.inr (Or.inr rfl)⟩

private theorem threshold_of_inNeighbors_singleton {G : Graph} {ε : ℝ}
    {x : {u // u ∈ G.vertices} → ℝ} (hx : IsApproxThresholdEq G.toDigraph (1 / 2) ε x)
    {w u : ℕ} (hw : w ∈ G.vertices) (hu : u ∈ G.vertices) (hne : u ≠ w)
    (h : ∀ a, (a, w) ∈ G.edges ↔ a = u) :
    (1 / 2 + ε < x ⟨u, hu⟩ → x ⟨w, hw⟩ ≤ ε) ∧
    (x ⟨u, hu⟩ < 1 / 2 - ε → 1 - ε ≤ x ⟨w, hw⟩) := by
  have hin := inNeighbors_eq_singleton hw hu hne h
  have hsum : inNeighborSum G.toDigraph x ⟨w, hw⟩ = x ⟨u, hu⟩ := by
    rw [inNeighborSum_eq_sum, hin, Finset.sum_singleton]
  simpa [hsum] using hx.2 ⟨w, hw⟩

private theorem threshold_of_inNeighbors_pair {G : Graph} {ε : ℝ}
    {x : {u // u ∈ G.vertices} → ℝ} (hx : IsApproxThresholdEq G.toDigraph (1 / 2) ε x)
    {w u₁ u₂ : ℕ} (hw : w ∈ G.vertices) (hu₁ : u₁ ∈ G.vertices) (hu₂ : u₂ ∈ G.vertices)
    (h12 : u₁ ≠ u₂) (hne₁ : u₁ ≠ w) (hne₂ : u₂ ≠ w)
    (h : ∀ a, (a, w) ∈ G.edges ↔ a = u₁ ∨ a = u₂) :
    (1 / 2 + ε < x ⟨u₁, hu₁⟩ + x ⟨u₂, hu₂⟩ → x ⟨w, hw⟩ ≤ ε) ∧
    (x ⟨u₁, hu₁⟩ + x ⟨u₂, hu₂⟩ < 1 / 2 - ε → 1 - ε ≤ x ⟨w, hw⟩) := by
  have hin := inNeighbors_eq_pair hw hu₁ hu₂ hne₁ hne₂ h
  have hsum : inNeighborSum G.toDigraph x ⟨w, hw⟩ = x ⟨u₁, hu₁⟩ + x ⟨u₂, hu₂⟩ := by
    rw [inNeighborSum_eq_sum, hin, Finset.sum_pair (fun heq ↦ h12 (congrArg Subtype.val heq))]
  simpa [hsum] using hx.2 ⟨w, hw⟩

private theorem elem0_raw {G : Graph} {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4)
    {x : {u // u ∈ G.vertices} → ℝ} (hx : IsApproxThresholdEq G.toDigraph (1 / 2) ε x)
    {a b o : ℕ} (ha : a ∈ G.vertices) (hb : b ∈ G.vertices) (ho : o ∈ G.vertices)
    (hoa : o ≠ a) (hab : a ≠ b) (hbo : b ≠ o)
    (hEa : ∀ z, (z, a) ∈ G.edges ↔ z = o)
    (hEb : ∀ z, (z, b) ∈ G.edges ↔ z = a)
    (hEo : ∀ z, (z, o) ∈ G.edges ↔ z = b) :
    |x ⟨o, ho⟩ - 1 / 2| ≤ ε :=
  constHalfGadget_sound G.toDigraph hε0 hε4 hx
    (inNeighbors_eq_singleton ha ho hoa hEa)
    (inNeighbors_eq_singleton hb ha hab hEb)
    (inNeighbors_eq_singleton ho hb hbo hEo)

private theorem elem1_raw {G : Graph} {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4)
    {x : {u // u ∈ G.vertices} → ℝ} (hx : IsApproxThresholdEq G.toDigraph (1 / 2) ε x)
    {u a b o : ℕ} (hu : u ∈ G.vertices) (ha : a ∈ G.vertices)
    (hb : b ∈ G.vertices) (ho : o ∈ G.vertices)
    (hou : o ≠ u) (hoa : o ≠ a) (hua : u ≠ a) (hab : a ≠ b) (hbo : b ≠ o)
    (hEa : ∀ z, (z, a) ∈ G.edges ↔ z = o ∨ z = u)
    (hEb : ∀ z, (z, b) ∈ G.edges ↔ z = a)
    (hEo : ∀ z, (z, o) ∈ G.edges ↔ z = b) :
    |x ⟨o, ho⟩ - max (1 / 2 - x ⟨u, hu⟩) 0| ≤ ε :=
  elementaryGadget1_sound G.toDigraph hε0 hε4 hx (fun h ↦ hou (congrArg Subtype.val h))
    (inNeighbors_eq_pair ha ho hu hoa hua hEa)
    (inNeighbors_eq_singleton hb ha hab hEb)
    (inNeighbors_eq_singleton ho hb hbo hEo)

private theorem elem2_raw {G : Graph} {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4)
    {x : {u // u ∈ G.vertices} → ℝ} (hx : IsApproxThresholdEq G.toDigraph (1 / 2) ε x)
    {u₁ u₂ a b o : ℕ} (hu₁ : u₁ ∈ G.vertices) (hu₂ : u₂ ∈ G.vertices)
    (ha : a ∈ G.vertices) (hb : b ∈ G.vertices) (ho : o ∈ G.vertices)
    (h12 : u₁ ≠ u₂) (ho1 : o ≠ u₁) (ho2 : o ≠ u₂)
    (hoa : o ≠ a) (h1a : u₁ ≠ a) (h2a : u₂ ≠ a) (hab : a ≠ b) (hbo : b ≠ o)
    (hEa : ∀ z, (z, a) ∈ G.edges ↔ z = o ∨ z = u₁ ∨ z = u₂)
    (hEb : ∀ z, (z, b) ∈ G.edges ↔ z = a)
    (hEo : ∀ z, (z, o) ∈ G.edges ↔ z = b) :
    |x ⟨o, ho⟩ - max (1 / 2 - x ⟨u₁, hu₁⟩ - x ⟨u₂, hu₂⟩) 0| ≤ ε :=
  elementaryGadget2_sound G.toDigraph hε0 hε4 hx
    (fun h ↦ h12 (congrArg Subtype.val h))
    (fun h ↦ ho1 (congrArg Subtype.val h))
    (fun h ↦ ho2 (congrArg Subtype.val h))
    (inNeighbors_eq_triple ha ho hu₁ hu₂ hoa h1a h2a hEa)
    (inNeighbors_eq_singleton hb ha hab hEb)
    (inNeighbors_eq_singleton ho hb hbo hEo)

/-! ### Constant-`1/4` Gadget and Node-Range Soundness -/

private theorem const14_sound {C : GCircuitInstance} {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4)
    {x : {u // u ∈ (gcircuitToThresholdGraphRaw C).vertices} → ℝ}
    (hx : IsApproxThresholdEq (gcircuitToThresholdGraphRaw C).toDigraph (1 / 2) ε x) :
    |x ⟨gcConst 14, mem_raw_gcConst (by omega)⟩ - 1 / 4| ≤ 5 * ε := by
  have hc : ∀ s < 15, gcConst s ∈ (gcircuitToThresholdGraphRaw C).vertices :=
    fun s hs ↦ mem_raw_gcConst hs
  have hne : ∀ a b : ℕ, a ≠ b → gcConst a ≠ gcConst b := fun a b h he ↦ h (gcConst_inj he)
  have h2 : |x ⟨gcConst 2, hc 2 (by omega)⟩ - 1 / 2| ≤ ε :=
    elem0_raw hε0 hε4 hx (hc 0 (by omega)) (hc 1 (by omega)) (hc 2 (by omega))
      (hne 2 0 (by omega)) (hne 0 1 (by omega)) (hne 1 2 (by omega))
      (fun z ↦ (mem_edges_const C z 0).trans (gcConstEdges_in0 z).1)
      (fun z ↦ (mem_edges_const C z 1).trans (gcConstEdges_in0 z).2.1)
      (fun z ↦ (mem_edges_const C z 2).trans (gcConstEdges_in0 z).2.2)
  have h5 : |x ⟨gcConst 5, hc 5 (by omega)⟩ -
      max (1 / 2 - x ⟨gcConst 2, hc 2 (by omega)⟩) 0| ≤ ε :=
    elem1_raw hε0 hε4 hx (hc 2 (by omega)) (hc 3 (by omega)) (hc 4 (by omega)) (hc 5 (by omega))
      (hne 5 2 (by omega)) (hne 5 3 (by omega)) (hne 2 3 (by omega))
      (hne 3 4 (by omega)) (hne 4 5 (by omega))
      (fun z ↦ (mem_edges_const C z 3).trans (gcConstEdges_in1 z).1)
      (fun z ↦ (mem_edges_const C z 4).trans (gcConstEdges_in1 z).2.1)
      (fun z ↦ (mem_edges_const C z 5).trans (gcConstEdges_in1 z).2.2)
  have h8 : |x ⟨gcConst 8, hc 8 (by omega)⟩ -
      max (1 / 2 - x ⟨gcConst 5, hc 5 (by omega)⟩ - x ⟨gcConst 14, hc 14 (by omega)⟩) 0| ≤ ε :=
    elem2_raw hε0 hε4 hx (hc 5 (by omega)) (hc 14 (by omega)) (hc 6 (by omega))
      (hc 7 (by omega)) (hc 8 (by omega))
      (hne 5 14 (by omega)) (hne 8 5 (by omega)) (hne 8 14 (by omega))
      (hne 8 6 (by omega)) (hne 5 6 (by omega)) (hne 14 6 (by omega))
      (hne 6 7 (by omega)) (hne 7 8 (by omega))
      (fun z ↦ (mem_edges_const C z 6).trans (gcConstEdges_in2 z).1)
      (fun z ↦ (mem_edges_const C z 7).trans (gcConstEdges_in2 z).2.1)
      (fun z ↦ (mem_edges_const C z 8).trans (gcConstEdges_in2 z).2.2)
  have h11 : |x ⟨gcConst 11, hc 11 (by omega)⟩ -
      max (1 / 2 - x ⟨gcConst 8, hc 8 (by omega)⟩) 0| ≤ ε :=
    elem1_raw hε0 hε4 hx (hc 8 (by omega)) (hc 9 (by omega)) (hc 10 (by omega)) (hc 11 (by omega))
      (hne 11 8 (by omega)) (hne 11 9 (by omega)) (hne 8 9 (by omega))
      (hne 9 10 (by omega)) (hne 10 11 (by omega))
      (fun z ↦ (mem_edges_const C z 9).trans (gcConstEdges_in3 z).1)
      (fun z ↦ (mem_edges_const C z 10).trans (gcConstEdges_in3 z).2.1)
      (fun z ↦ (mem_edges_const C z 11).trans (gcConstEdges_in3 z).2.2)
  have h14 : |x ⟨gcConst 14, hc 14 (by omega)⟩ -
      max (1 / 2 - x ⟨gcConst 11, hc 11 (by omega)⟩) 0| ≤ ε :=
    elem1_raw hε0 hε4 hx (hc 11 (by omega)) (hc 12 (by omega)) (hc 13 (by omega)) (hc 14 (by omega))
      (hne 14 11 (by omega)) (hne 14 12 (by omega)) (hne 11 12 (by omega))
      (hne 12 13 (by omega)) (hne 13 14 (by omega))
      (fun z ↦ (mem_edges_const C z 12).trans (gcConstEdges_in4 z).1)
      (fun z ↦ (mem_edges_const C z 13).trans (gcConstEdges_in4 z).2.1)
      (fun z ↦ (mem_edges_const C z 14).trans (gcConstEdges_in4 z).2.2)
  have hhalf := halfGadget_sound (hx.1 ⟨gcConst 2, hc 2 (by omega)⟩).1
    (hx.1 ⟨gcConst 14, hc 14 (by omega)⟩).1 h5 h8 h11 h14
  have hm : |min (x ⟨gcConst 2, hc 2 (by omega)⟩) (1 / 2) - 1 / 2| ≤ ε := by
    rcases le_total (x ⟨gcConst 2, hc 2 (by omega)⟩) (1 / 2) with h | h
    · rw [min_eq_left h]; exact h2
    · rw [min_eq_right h, sub_self, abs_zero]; exact hε0
  have hhalf2 : |(1 / 2) * min (x ⟨gcConst 2, hc 2 (by omega)⟩) (1 / 2) - 1 / 4| ≤ (1 / 2) * ε := by
    have heq : (1 / 2 : ℝ) * min (x ⟨gcConst 2, hc 2 (by omega)⟩) (1 / 2) - 1 / 4 =
        (1 / 2) * (min (x ⟨gcConst 2, hc 2 (by omega)⟩) (1 / 2) - 1 / 2) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have htri := abs_sub_le (x ⟨gcConst 14, hc 14 (by omega)⟩)
    ((1 / 2) * min (x ⟨gcConst 2, hc 2 (by omega)⟩) (1 / 2)) (1 / 4)
  linarith

private theorem gate_out_le_of_elem1 {C : GCircuitInstance} (hwf : C.WellFormed)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4)
    {x : {u // u ∈ (gcircuitToThresholdGraphRaw C).vertices} → ℝ}
    (hx : IsApproxThresholdEq (gcircuitToThresholdGraphRaw C).toDigraph (1 / 2) ε x)
    {g : GCircuitGate} {idx : ℕ} (hp : (g, idx) ∈ C.gates.zipIdx) (ho : g.out < C.numNodes)
    {u_s a_s b_s : ℕ} (hu_s : u_s < 16) (ha_s : a_s < 16) (hb_s : b_s < 16)
    (hua : u_s ≠ a_s) (hab : a_s ≠ b_s)
    (hSpec : ∀ z,
      ((z, gcGate idx a_s) ∈ gcGateEdges g idx ↔ z = gcNode g.out ∨ z = gcGate idx u_s) ∧
      ((z, gcGate idx b_s) ∈ gcGateEdges g idx ↔ z = gcGate idx a_s) ∧
      ((z, gcNode g.out) ∈ gcGateEdges g idx ↔ z = gcGate idx b_s)) :
    x ⟨gcNode g.out, mem_raw_gcNode ho⟩ ≤ 1 / 2 + ε := by
  have he := elem1_raw hε0 hε4 hx (mem_raw_gcGate hp hu_s) (mem_raw_gcGate hp ha_s)
    (mem_raw_gcGate hp hb_s) (mem_raw_gcNode ho)
    (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
    (gcGate_ne_of_ne hu_s ha_s hua) (gcGate_ne_of_ne ha_s hb_s hab) (gcNode_ne_gcGate _ _ _).symm
    (fun z ↦ (mem_edges_gate_slot hp ha_s z).trans (hSpec z).1)
    (fun z ↦ (mem_edges_gate_slot hp hb_s z).trans (hSpec z).2.1)
    (fun z ↦ (mem_edges_gate_out hwf hp z).trans (hSpec z).2.2)
  have hm : max (1 / 2 - x ⟨gcGate idx u_s, mem_raw_gcGate hp hu_s⟩) 0 ≤ 1 / 2 :=
    max_le (by linarith [(hx.1 ⟨gcGate idx u_s, mem_raw_gcGate hp hu_s⟩).1]) (by norm_num)
  linarith [(abs_le.mp he).2]

private theorem node_val_le_half_add_eps {C : GCircuitInstance} (hwf : C.WellFormed)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4)
    {x : {u // u ∈ (gcircuitToThresholdGraphRaw C).vertices} → ℝ}
    (hx : IsApproxThresholdEq (gcircuitToThresholdGraphRaw C).toDigraph (1 / 2) ε x)
    {u : ℕ} (hu : u < C.numNodes) :
    x ⟨gcNode u, mem_raw_gcNode hu⟩ ≤ 1 / 2 + ε := by
  by_cases hfree : u ∈ gcFreeNodes C
  · have h := elem0_raw hε0 hε4 hx (mem_raw_gcFree hfree (s := 0) (by omega))
      (mem_raw_gcFree hfree (s := 1) (by omega)) (mem_raw_gcNode hu)
      (gcNode_ne_gcFree _ _ _) (gcFree_ne_of_ne (by omega) (by omega) (by omega))
      (gcNode_ne_gcFree _ _ _).symm
      (fun z ↦ (mem_edges_free_aux hfree (by omega) z).trans (gcFreeEdges_in u z).1)
      (fun z ↦ (mem_edges_free_aux hfree (by omega) z).trans (gcFreeEdges_in u z).2.1)
      (fun z ↦ (mem_edges_free_node hfree z).trans (gcFreeEdges_in u z).2.2)
    linarith [(abs_le.mp h).2]
  · have hex : ∃ g ∈ C.gates, g.out = u := by
      rw [mem_gcFreeNodes_iff] at hfree
      push Not at hfree
      exact hfree hu
    rcases hex with ⟨g, hg, rfl⟩
    obtain ⟨idx, hi, hget⟩ := List.getElem_of_mem hg
    have hp : (g, idx) ∈ C.gates.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi, hget])
    rcases g with ⟨k, i1, i2, o⟩
    cases k
    · have he := elem0_raw hε0 hε4 hx (mem_raw_gcGate hp (by omega))
        (mem_raw_gcGate hp (by omega)) (mem_raw_gcNode hu)
        (gcNode_ne_gcGate _ _ _) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
        (gcNode_ne_gcGate _ _ _).symm
        (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
          (gcGateEdges_constHalf_in i1 i2 o idx z).1)
        (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
          (gcGateEdges_constHalf_in i1 i2 o idx z).2.1)
        (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_constHalf_in i1 i2 o idx z).2.2)
      linarith [(abs_le.mp he).2]
    · exact gate_out_le_of_elem1 hwf hε0 hε4 hx hp hu (by omega) (by omega) (by omega)
        (by omega) (by omega) (gcGateEdges_mulHalf_d i1 i2 o idx)
    · exact gate_out_le_of_elem1 hwf hε0 hε4 hx hp hu (by omega) (by omega) (by omega)
        (by omega) (by omega) (gcGateEdges_copy_b i1 i2 o idx)
    · exact gate_out_le_of_elem1 hwf hε0 hε4 hx hp hu (by omega) (by omega) (by omega)
        (by omega) (by omega) (gcGateEdges_add_d i1 i2 o idx)
    · have he := elem2_raw hε0 hε4 hx (mem_raw_gcGate hp (by omega))
        (mem_raw_gcGate hp (by omega)) (mem_raw_gcGate hp (by omega))
        (mem_raw_gcGate hp (by omega)) (mem_raw_gcNode hu)
        (gcGate_ne_of_ne (by omega) (by omega) (by omega))
        (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
        (gcGate_ne_of_ne (by omega) (by omega) (by omega))
        (gcGate_ne_of_ne (by omega) (by omega) (by omega))
        (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _).symm
        (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_d i1 i2 o idx z).1)
        (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_d i1 i2 o idx z).2.1)
        (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_sub_d i1 i2 o idx z).2.2)
      have hm : max (1 / 2 - x ⟨gcGate idx 5, mem_raw_gcGate hp (by omega)⟩ -
          x ⟨gcGate idx 8, mem_raw_gcGate hp (by omega)⟩) 0 ≤ 1 / 2 :=
        max_le (by linarith [(hx.1 ⟨gcGate idx 5, mem_raw_gcGate hp (by omega)⟩).1,
          (hx.1 ⟨gcGate idx 8, mem_raw_gcGate hp (by omega)⟩).1]) (by norm_num)
      linarith [(abs_le.mp he).2]
    · exact gate_out_le_of_elem1 hwf hε0 hε4 hx hp hu (by omega) (by omega) (by omega)
        (by omega) (by omega) (gcGateEdges_cmp_c i1 i2 o idx)
    · exact gate_out_le_of_elem1 hwf hε0 hε4 hx hp hu (by omega) (by omega) (by omega)
        (by omega) (by omega) (gcGateEdges_andGate_d i1 i2 o idx)
    · exact gate_out_le_of_elem1 hwf hε0 hε4 hx hp hu (by omega) (by omega) (by omega)
        (by omega) (by omega) (gcGateEdges_orGate_d i1 i2 o idx)
    · exact gate_out_le_of_elem1 hwf hε0 hε4 hx hp hu (by omega) (by omega) (by omega)
        (by omega) (by omega) (gcGateEdges_notGate_c i1 i2 o idx)

/-! ### Full 9-Gate Soundness (`isApproxGCircuitSol_of_thresholdEq`) -/

private theorem gate_logic_sound {C : GCircuitInstance} (hwf : C.WellFormed)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε100 : ε ≤ 1 / 100)
    {x : {u // u ∈ (gcircuitToThresholdGraphRaw C).vertices} → ℝ}
    (hx : IsApproxThresholdEq (gcircuitToThresholdGraphRaw C).toDigraph (1 / 2) ε x)
    (hc14 : |x ⟨gcConst 14, mem_raw_gcConst (by omega)⟩ - 1 / 4| ≤ 5 * ε)
    {g : GCircuitGate} {idx : ℕ} (hg : g ∈ C.gates) (hp : (g, idx) ∈ C.gates.zipIdx)
    (hkind : g.kind = .cmp ∨ g.kind = .andGate ∨ g.kind = .orGate ∨ g.kind = .notGate) :
    GateSatisfied (6 * ε)
      (fun u ↦ if hu : u < C.numNodes then x ⟨gcNode u, mem_raw_gcNode hu⟩ else 0) g := by
  have hε4 : ε < 1 / 4 := by linarith
  obtain ⟨ho, h1_in, h2_in⟩ := hwf.1 g hg
  have hs : ∀ slot < 16, gcGate idx slot ∈ (gcircuitToThresholdGraphRaw C).vertices :=
    fun slot hslot ↦ mem_raw_gcGate hp hslot
  have hq : gcConst 14 ∈ (gcircuitToThresholdGraphRaw C).vertices := mem_raw_gcConst (by omega)
  rcases g with ⟨k, i1, i2, o⟩
  rcases hkind with rfl | rfl | rfl | rfl
  · -- cmp
    rw [gateSatisfied_cmp]
    have hi1 : i1 < C.numNodes := h1_in rfl
    have hi2 : i2 < C.numNodes := h2_in rfl
    simp only [ho, hi1, hi2, ↓reduceDIte]
    have ha := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi2) (hs 0 (by omega)) (hs 1 (by omega))
      (hs 2 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_cmp_a i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_cmp_a i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_cmp_a i1 i2 o idx z).2.2.1)
    have hb := threshold_of_inNeighbors_pair hx (hs 3 (by omega)) (mem_raw_gcNode hi1)
      (hs 2 (by omega)) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_cmp_a i1 i2 o idx z).2.2.2)
    have hc := elem1_raw hε0 hε4 hx (hs 3 (by omega)) (hs 4 (by omega)) (hs 5 (by omega))
      (hs 6 (by omega)) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_cmp_b i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_cmp_b i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_cmp_b i1 i2 o idx z).2.2)
    have hv := elem1_raw hε0 hε4 hx (hs 6 (by omega)) (hs 7 (by omega)) (hs 8 (by omega))
      (mem_raw_gcNode ho) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_cmp_c i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_cmp_c i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_cmp_c i1 i2 o idx z).2.2)
    exact compareGadget_sound hε0 hε4 (node_val_le_half_add_eps hwf hε0 hε4 hx hi2)
      (hx.1 ⟨gcGate idx 3, hs 3 (by omega)⟩).1 ha hb hc hv
  · -- andGate
    rw [gateSatisfied_andGate]
    have hi1 : i1 < C.numNodes := h1_in rfl
    have hi2 : i2 < C.numNodes := h2_in rfl
    simp only [ho, hi1, hi2, ↓reduceDIte]
    have ha1 := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi1) (hs 0 (by omega)) (hs 1 (by omega))
      (hs 2 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_andGate_a i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_andGate_a i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_andGate_a i1 i2 o idx z).2.2.1)
    have ha := transformHalfToOne_sound hε0 hε100
      (node_val_le_half_add_eps hwf hε0 hε4 hx hi1) hc14 ha1
      (threshold_of_inNeighbors_pair hx (hs 3 (by omega)) hq (hs 2 (by omega))
        (gcConst_ne_gcGate _ _ _) (gcConst_ne_gcGate _ _ _)
        (gcGate_ne_of_ne (by omega) (by omega) (by omega))
        (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
          (gcGateEdges_andGate_a i1 i2 o idx z).2.2.2))
    have hb1 := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi2) (hs 4 (by omega)) (hs 5 (by omega))
      (hs 6 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_andGate_b i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_andGate_b i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_andGate_b i1 i2 o idx z).2.2.1)
    have hb := transformHalfToOne_sound hε0 hε100
      (node_val_le_half_add_eps hwf hε0 hε4 hx hi2) hc14 hb1
      (threshold_of_inNeighbors_pair hx (hs 7 (by omega)) hq (hs 6 (by omega))
        (gcConst_ne_gcGate _ _ _) (gcConst_ne_gcGate _ _ _)
        (gcGate_ne_of_ne (by omega) (by omega) (by omega))
        (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
          (gcGateEdges_andGate_b i1 i2 o idx z).2.2.2))
    have hc := threshold_of_inNeighbors_singleton hx (hs 8 (by omega)) (hs 3 (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_andGate_mid i1 i2 o idx z).1)
    have hd := threshold_of_inNeighbors_singleton hx (hs 9 (by omega)) (hs 7 (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_andGate_mid i1 i2 o idx z).2.1)
    have he := threshold_of_inNeighbors_pair hx (hs 10 (by omega)) (hs 8 (by omega))
      (hs 9 (by omega)) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_andGate_mid i1 i2 o idx z).2.2)
    have hf := elem1_raw hε0 hε4 hx (hs 10 (by omega)) (hs 11 (by omega)) (hs 12 (by omega))
      (hs 13 (by omega)) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_andGate_c i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_andGate_c i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_andGate_c i1 i2 o idx z).2.2)
    have hv := elem1_raw hε0 hε4 hx (hs 13 (by omega)) (hs 14 (by omega)) (hs 15 (by omega))
      (mem_raw_gcNode ho) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_andGate_d i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_andGate_d i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_andGate_d i1 i2 o idx z).2.2)
    exact andGadget_sound hε0 hε100 (hx.1 ⟨gcGate idx 8, hs 8 (by omega)⟩).1
      (hx.1 ⟨gcGate idx 9, hs 9 (by omega)⟩).1 (hx.1 ⟨gcGate idx 10, hs 10 (by omega)⟩).1
      ha hb hc hd he hf hv
  · -- orGate
    rw [gateSatisfied_orGate]
    have hi1 : i1 < C.numNodes := h1_in rfl
    have hi2 : i2 < C.numNodes := h2_in rfl
    simp only [ho, hi1, hi2, ↓reduceDIte]
    have ha1 := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi1) (hs 0 (by omega)) (hs 1 (by omega))
      (hs 2 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_orGate_a i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_orGate_a i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_orGate_a i1 i2 o idx z).2.2.1)
    have ha := transformHalfToOne_sound hε0 hε100
      (node_val_le_half_add_eps hwf hε0 hε4 hx hi1) hc14 ha1
      (threshold_of_inNeighbors_pair hx (hs 3 (by omega)) hq (hs 2 (by omega))
        (gcConst_ne_gcGate _ _ _) (gcConst_ne_gcGate _ _ _)
        (gcGate_ne_of_ne (by omega) (by omega) (by omega))
        (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
          (gcGateEdges_orGate_a i1 i2 o idx z).2.2.2))
    have hb1 := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi2) (hs 4 (by omega)) (hs 5 (by omega))
      (hs 6 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_orGate_b i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_orGate_b i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_orGate_b i1 i2 o idx z).2.2.1)
    have hb := transformHalfToOne_sound hε0 hε100
      (node_val_le_half_add_eps hwf hε0 hε4 hx hi2) hc14 hb1
      (threshold_of_inNeighbors_pair hx (hs 7 (by omega)) hq (hs 6 (by omega))
        (gcConst_ne_gcGate _ _ _) (gcConst_ne_gcGate _ _ _)
        (gcGate_ne_of_ne (by omega) (by omega) (by omega))
        (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
          (gcGateEdges_orGate_b i1 i2 o idx z).2.2.2))
    have hc := threshold_of_inNeighbors_pair hx (hs 8 (by omega)) (hs 3 (by omega))
      (hs 7 (by omega)) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_orGate_mid i1 i2 o idx z).1)
    have hd := threshold_of_inNeighbors_singleton hx (hs 9 (by omega)) (hs 8 (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_orGate_mid i1 i2 o idx z).2)
    have he := elem1_raw hε0 hε4 hx (hs 9 (by omega)) (hs 10 (by omega)) (hs 11 (by omega))
      (hs 12 (by omega)) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_orGate_c i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_orGate_c i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_orGate_c i1 i2 o idx z).2.2)
    have hv := elem1_raw hε0 hε4 hx (hs 12 (by omega)) (hs 13 (by omega)) (hs 14 (by omega))
      (mem_raw_gcNode ho) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_orGate_d i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_orGate_d i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_orGate_d i1 i2 o idx z).2.2)
    exact orGadget_sound hε0 hε100 (hx.1 ⟨gcGate idx 3, hs 3 (by omega)⟩).1
      (hx.1 ⟨gcGate idx 7, hs 7 (by omega)⟩).1 (hx.1 ⟨gcGate idx 9, hs 9 (by omega)⟩).1
      ha hb hc hd he hv
  · -- notGate
    rw [gateSatisfied_notGate]
    have hi1 : i1 < C.numNodes := h1_in rfl
    simp only [ho, hi1, ↓reduceDIte]
    have ha1 := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi1) (hs 0 (by omega)) (hs 1 (by omega))
      (hs 2 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_notGate_a i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_notGate_a i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_notGate_a i1 i2 o idx z).2.2.1)
    have ha := transformHalfToOne_sound hε0 hε100
      (node_val_le_half_add_eps hwf hε0 hε4 hx hi1) hc14 ha1
      (threshold_of_inNeighbors_pair hx (hs 3 (by omega)) hq (hs 2 (by omega))
        (gcConst_ne_gcGate _ _ _) (gcConst_ne_gcGate _ _ _)
        (gcGate_ne_of_ne (by omega) (by omega) (by omega))
        (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
          (gcGateEdges_notGate_a i1 i2 o idx z).2.2.2.1))
    have hb := threshold_of_inNeighbors_singleton hx (hs 4 (by omega)) (hs 3 (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_notGate_a i1 i2 o idx z).2.2.2.2)
    have hc := elem1_raw hε0 hε4 hx (hs 4 (by omega)) (hs 5 (by omega)) (hs 6 (by omega))
      (hs 7 (by omega)) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_notGate_b i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_notGate_b i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_notGate_b i1 i2 o idx z).2.2)
    have hv := elem1_raw hε0 hε4 hx (hs 7 (by omega)) (hs 8 (by omega)) (hs 9 (by omega))
      (mem_raw_gcNode ho) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_notGate_c i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_notGate_c i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_notGate_c i1 i2 o idx z).2.2)
    exact notGadget_sound hε0 hε100 (hx.1 ⟨gcGate idx 4, hs 4 (by omega)⟩).1 ha hb hc hv

/-- Soundness of `gcircuitToThresholdGraphRaw`: any `ε`-approximate threshold equilibrium
(`t = 1/2`, `0 ≤ ε ≤ 1/100`) induces a `(6 * ε)`-approximate solution of `C`. -/
theorem isApproxGCircuitSol_of_thresholdEq {C : GCircuitInstance} (hwf : C.WellFormed)
    [DecidableRel (gcircuitToThresholdGraphRaw C).toDigraph.Adj]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε100 : ε ≤ 1 / 100)
    {x : {u // u ∈ (gcircuitToThresholdGraphRaw C).vertices} → ℝ}
    (hx : IsApproxThresholdEq (gcircuitToThresholdGraphRaw C).toDigraph (1 / 2) ε x) :
    IsApproxGCircuitSol C (6 * ε)
      (fun u ↦ if hu : u < C.numNodes then x ⟨gcNode u, mem_raw_gcNode hu⟩ else 0) := by
  have hx' : @IsApproxThresholdEq _ _ _ (gcircuitToThresholdGraphRaw C).toDigraph
      (graphDigraphDec (gcircuitToThresholdGraphRaw C)) (1 / 2) ε x := by
    convert hx
  clear hx; rename' hx' => hx
  have hε4 : ε < 1 / 4 := by linarith
  have hc14 := const14_sound hε0 hε4 hx
  refine ⟨fun v hv ↦ by simp only [hv, ↓reduceDIte]; exact hx.1 ⟨gcNode v, mem_raw_gcNode hv⟩,
    fun g hg ↦ ?_⟩
  obtain ⟨ho, h1_in, h2_in⟩ := hwf.1 g hg
  obtain ⟨idx, hi, hget⟩ := List.getElem_of_mem hg
  have hp : (g, idx) ∈ C.gates.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi, hget])
  have hs : ∀ slot < 16, gcGate idx slot ∈ (gcircuitToThresholdGraphRaw C).vertices :=
    fun slot hslot ↦ mem_raw_gcGate hp hslot
  rcases g with ⟨k, i1, i2, o⟩
  cases k
  · -- constHalf
    rw [gateSatisfied_constHalf]
    simp only [ho, ↓reduceDIte]
    have h0 := elem0_raw hε0 hε4 hx (hs 0 (by omega)) (hs 1 (by omega)) (mem_raw_gcNode ho)
      (gcNode_ne_gcGate _ _ _) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcNode_ne_gcGate _ _ _).symm
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_constHalf_in i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_constHalf_in i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_constHalf_in i1 i2 o idx z).2.2)
    linarith
  · -- mulHalf
    rw [gateSatisfied_mulHalf]
    have hi1 : i1 < C.numNodes := h1_in rfl
    simp only [ho, hi1, ↓reduceDIte]
    have ha := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi1) (hs 0 (by omega)) (hs 1 (by omega))
      (hs 2 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_mulHalf_a i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_mulHalf_a i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_mulHalf_a i1 i2 o idx z).2.2)
    have hb := elem2_raw hε0 hε4 hx (hs 2 (by omega)) (mem_raw_gcNode ho) (hs 3 (by omega))
      (hs 4 (by omega)) (hs 5 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_mulHalf_b i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_mulHalf_b i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_mulHalf_b i1 i2 o idx z).2.2)
    have hc := elem1_raw hε0 hε4 hx (hs 5 (by omega)) (hs 6 (by omega)) (hs 7 (by omega))
      (hs 8 (by omega)) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_mulHalf_c i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_mulHalf_c i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_mulHalf_c i1 i2 o idx z).2.2)
    have hv := elem1_raw hε0 hε4 hx (hs 8 (by omega)) (hs 9 (by omega)) (hs 10 (by omega))
      (mem_raw_gcNode ho) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_mulHalf_d i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans
        (gcGateEdges_mulHalf_d i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_mulHalf_d i1 i2 o idx z).2.2)
    have hbd := halfGadget_sound_of_le hε0 (hx.1 ⟨gcNode i1, mem_raw_gcNode hi1⟩).1
      (node_val_le_half_add_eps hwf hε0 hε4 hx hi1)
      (hx.1 ⟨gcNode o, mem_raw_gcNode ho⟩).1 ha hb hc hv
    linarith
  · -- copy
    rw [gateSatisfied_copy]
    have hi1 : i1 < C.numNodes := h1_in rfl
    simp only [ho, hi1, ↓reduceDIte]
    have hw := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi1) (hs 0 (by omega)) (hs 1 (by omega))
      (hs 2 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_copy_a i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_copy_a i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_copy_a i1 i2 o idx z).2.2)
    have hv := elem1_raw hε0 hε4 hx (hs 2 (by omega)) (hs 3 (by omega)) (hs 4 (by omega))
      (mem_raw_gcNode ho) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_copy_b i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_copy_b i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_copy_b i1 i2 o idx z).2.2)
    have hbd := copyGadget_sound_of_le (hx.1 ⟨gcNode i1, mem_raw_gcNode hi1⟩).1
      (node_val_le_half_add_eps hwf hε0 hε4 hx hi1) hw hv
    linarith
  · -- add
    rw [gateSatisfied_add]
    have hi1 : i1 < C.numNodes := h1_in rfl
    have hi2 : i2 < C.numNodes := h2_in rfl
    simp only [ho, hi1, hi2, ↓reduceDIte]
    have hw1 := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi2) (hs 0 (by omega)) (hs 1 (by omega))
      (hs 2 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_a i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_a i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_a i1 i2 o idx z).2.2)
    have hw2 := elem1_raw hε0 hε4 hx (hs 2 (by omega)) (hs 3 (by omega)) (hs 4 (by omega))
      (hs 5 (by omega)) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_b i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_b i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_b i1 i2 o idx z).2.2)
    have hcopy := copyGadget_sound (hx.1 ⟨gcNode i2, mem_raw_gcNode hi2⟩).1 hw1 hw2
    have hw3 := elem2_raw hε0 hε4 hx (mem_raw_gcNode hi1) (hs 5 (by omega)) (hs 6 (by omega))
      (hs 7 (by omega)) (hs 8 (by omega)) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_c i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_c i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_c i1 i2 o idx z).2.2)
    have hv := elem1_raw hε0 hε4 hx (hs 8 (by omega)) (hs 9 (by omega)) (hs 10 (by omega))
      (mem_raw_gcNode ho) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_d i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_add_d i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_add_d i1 i2 o idx z).2.2)
    have hbd := addGadget_sound (hx.1 ⟨gcNode i1, mem_raw_gcNode hi1⟩).1
      (hx.1 ⟨gcGate idx 5, hs 5 (by omega)⟩).1 hcopy hw3 hv
    linarith
  · -- sub
    rw [gateSatisfied_sub]
    have hi1 : i1 < C.numNodes := h1_in rfl
    have hi2 : i2 < C.numNodes := h2_in rfl
    simp only [ho, hi1, hi2, ↓reduceDIte]
    have hw1 := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi2) (hs 0 (by omega)) (hs 1 (by omega))
      (hs 2 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_a i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_a i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_a i1 i2 o idx z).2.2)
    have hw2 := elem1_raw hε0 hε4 hx (hs 2 (by omega)) (hs 3 (by omega)) (hs 4 (by omega))
      (hs 5 (by omega)) (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_b i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_b i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_b i1 i2 o idx z).2.2)
    have hcopy := copyGadget_sound (hx.1 ⟨gcNode i2, mem_raw_gcNode hi2⟩).1 hw1 hw2
    have hw3 := elem1_raw hε0 hε4 hx (mem_raw_gcNode hi1) (hs 6 (by omega)) (hs 7 (by omega))
      (hs 8 (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_c i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_c i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_c i1 i2 o idx z).2.2)
    have hv := elem2_raw hε0 hε4 hx (hs 5 (by omega)) (hs 8 (by omega)) (hs 9 (by omega))
      (hs 10 (by omega)) (mem_raw_gcNode ho)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _) (gcNode_ne_gcGate _ _ _)
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega))
      (gcGate_ne_of_ne (by omega) (by omega) (by omega)) (gcNode_ne_gcGate _ _ _).symm
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_d i1 i2 o idx z).1)
      (fun z ↦ (mem_edges_gate_slot hp (by omega) z).trans (gcGateEdges_sub_d i1 i2 o idx z).2.1)
      (fun z ↦ (mem_edges_gate_out hwf hp z).trans (gcGateEdges_sub_d i1 i2 o idx z).2.2)
    exact subGadget_sound hε0 (node_val_le_half_add_eps hwf hε0 hε4 hx hi1)
      (node_val_le_half_add_eps hwf hε0 hε4 hx hi2) hcopy hw3 hv
  · exact gate_logic_sound hwf hε0 hε100 hx hc14 hg hp (Or.inl rfl)
  · exact gate_logic_sound hwf hε0 hε100 hx hc14 hg hp (Or.inr (Or.inl rfl))
  · exact gate_logic_sound hwf hε0 hε100 hx hc14 hg hp (Or.inr (Or.inr (Or.inl rfl)))
  · exact gate_logic_sound hwf hε0 hε100 hx hc14 hg hp (Or.inr (Or.inr (Or.inr rfl)))

/-! ### Theorems 4.7 / A.2 and 4.1 (`SearchReducible` Formulations) -/

/-- `thresholdEqSearch (1/2) ε` is total for every `ε > 0` (by Brouwer existence + rational
rounding). -/
theorem thresholdEqSearch_isTotalSearch {ε : ℝ} (hε0 : 0 < ε) :
    IsTotalSearch (thresholdEqSearch (1 / 2) ε) := by
  intro G
  obtain ⟨x, hx⟩ := exists_isThresholdEq G.toDigraph (1 / 2)
  let δ : ℝ := ε / ((Fintype.card {v // v ∈ G.vertices} : ℝ) + 1)
  have hδ0 : 0 < δ := div_pos hε0 (by positivity)
  have hpick : ∀ v : {u // u ∈ G.vertices}, ∃ qv : ℚ,
      0 ≤ (qv : ℝ) ∧ (qv : ℝ) ≤ 1 ∧ |(qv : ℝ) - x v| ≤ δ := by
    intro v
    rcases hx.1 v with ⟨hx0, hx1⟩
    let lo : ℝ := max 0 (x v - δ)
    let hi : ℝ := min 1 (x v + δ)
    have hlt : lo < hi := by
      dsimp only [lo, hi]
      exact max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
    obtain ⟨qv, hlo, hhi⟩ := exists_rat_btwn hlt
    exact ⟨qv, le_trans (le_max_left _ _) hlo.le, le_trans hhi.le (min_le_left _ _),
      abs_le.mpr ⟨by linarith [le_max_right (0 : ℝ) (x v - δ)],
        by linarith [min_le_right (1 : ℝ) (x v + δ)]⟩⟩
  choose q hq0 hq1 hqdist using hpick
  let xs : List ℚ := G.distinctVertices.map fun v ↦
    if hv : v ∈ G.vertices then q ⟨v, hv⟩ else 0
  refine ⟨encList encRat xs, xs, rfl, by simp [xs], ?_⟩
  have hprof : profileOfRatList G xs = fun v ↦ (q v : ℝ) :=
    profileOfRatList_map_distinctVertices G q
  rw [hprof]
  refine ⟨fun v ↦ ⟨hq0 v, hq1 v⟩, fun v ↦ ?_⟩
  have hsum_diff : |inNeighborSum G.toDigraph (fun u ↦ (q u : ℝ)) v -
      inNeighborSum G.toDigraph x v| ≤ ε := by
    rw [inNeighborSum_sub]
    calc |∑ u ∈ inNeighbors G.toDigraph v, ((q u : ℝ) - x u)|
        ≤ ∑ u ∈ inNeighbors G.toDigraph v, |(q u : ℝ) - x u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ inNeighbors G.toDigraph v, δ := Finset.sum_le_sum fun u _ ↦ hqdist u
      _ = ((inNeighbors G.toDigraph v).card : ℝ) * δ := by simp
      _ ≤ (Fintype.card {u // u ∈ G.vertices} : ℝ) * δ := by
          have hcard : ((inNeighbors G.toDigraph v).card : ℝ) ≤
              (Fintype.card {u // u ∈ G.vertices} : ℝ) := by
            exact_mod_cast Finset.card_le_univ (inNeighbors G.toDigraph v)
          exact mul_le_mul_of_nonneg_right hcard hδ0.le
      _ ≤ ε := by
          dsimp only [δ]
          have hden : 0 < (Fintype.card {u // u ∈ G.vertices} : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith
  have hsd := abs_le.mp hsum_diff
  have hqd := abs_le.mp (hqdist v)
  have hδ_le : δ ≤ ε := by
    dsimp only [δ]
    have hnn : (0 : ℝ) ≤ (Fintype.card {u // u ∈ G.vertices} : ℝ) := Nat.cast_nonneg _
    exact div_le_self hε0.le (by linarith)
  constructor
  · intro hgt
    have hx0 := (hx.2 v).1 (by linarith)
    linarith
  · intro hlt
    have hx1 := (hx.2 v).2 (by linarith)
    linarith

/-- **Theorem 4.7 / A.2 (`\label{thm:threshold-hard}`, `main.tex:736-746, 1227-1499`)**:
For every `0 < ε ≤ 1/100`, `(6 * ε)`-`GCIRCUIT` reduces in polynomial time (`SearchReducible`)
to finding an `ε`-approximate threshold equilibrium (`t = 1/2`) on graphs of max in-degree `≤ 3`. -/
theorem gcircuitSearch_searchReducible_thresholdEqSearch_deg3 {ε : ℝ}
    (hε0 : 0 < ε) (hε100 : ε ≤ 1 / 100) :
    SearchReducible encGCircuit encGraph (gcircuitSearch (6 * ε))
      (fun G w ↦ (∀ v : {u // u ∈ G.vertices},
        (@inNeighbors _ _ _ G.toDigraph (graphDigraphDec G) v).card ≤ 3) →
        thresholdEqSearch (1 / 2) ε G w) := by
  let g : GCircuitInstance × List Bool → List Bool := fun x ↦
    encList encRat ((List.range x.1.numNodes).map fun u ↦
      (decodeRatList x.2).getD ((gcircuitToThresholdGraph x.1).distinctVertices.idxOf (gcNode u)) 0)
  have hg : ComputableInPolyTime g (encPair encGCircuit encBits) encBits := by
    let encX := encPair encGCircuit encBits
    have hrange : ComputableInPolyTime (fun x : GCircuitInstance × List Bool ↦
        List.range x.1.numNodes) encX (encList encNat) :=
      poly_rangeNodes_export.comp (ComputableInPolyTime.fst _ _)
    have hdv : ComputableInPolyTime
        (fun p : (GCircuitInstance × List Bool) × ℕ ↦
          (gcircuitToThresholdGraph p.1.1).distinctVertices)
        (encPair encX encNat) (encList encNat) :=
      Graph.computableInPolyTime_distinctVertices.comp
        (computableInPolyTime_gcircuitToThresholdGraph.comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hnode : ComputableInPolyTime
        (fun p : (GCircuitInstance × List Bool) × ℕ ↦ gcNode p.2)
        (encPair encX encNat) encNat :=
      poly_gcNode_export.comp (ComputableInPolyTime.snd _ _)
    have hidx : ComputableInPolyTime
        (fun p : (GCircuitInstance × List Bool) × ℕ ↦
          (gcircuitToThresholdGraph p.1.1).distinctVertices.idxOf (gcNode p.2))
        (encPair encX encNat) encUnary :=
      ComputableInPolyTime.idxOfWithInput hdv hnode
    have hxs : ComputableInPolyTime
        (fun p : (GCircuitInstance × List Bool) × ℕ ↦ decodeRatList p.1.2)
        (encPair encX encNat) (encList encRat) :=
      computableInPolyTime_decodeRatList.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hbody : ComputableInPolyTime
        (fun p : (GCircuitInstance × List Bool) × ℕ ↦
          (decodeRatList p.1.2).getD
            ((gcircuitToThresholdGraph p.1.1).distinctVertices.idxOf (gcNode p.2)) 0)
        (encPair encX encNat) encRat :=
      ComputableInPolyTime.listGetDWithInput hxs hidx (0 : ℚ)
    have hmap : ComputableInPolyTime
        (fun x : GCircuitInstance × List Bool ↦ (List.range x.1.numNodes).map fun u ↦
          (decodeRatList x.2).getD
            ((gcircuitToThresholdGraph x.1).distinctVertices.idxOf (gcNode u)) 0)
        encX (encList encRat) :=
      ComputableInPolyTime.mapWithInput hrange hbody
    exact hmap.of_enc_eq fun x ↦ by simp [g, encBits_apply]
  have htot : IsTotalSearch (fun G w ↦
      (∀ v : {u // u ∈ G.vertices}, (inNeighbors G.toDigraph v).card ≤ 3) →
        thresholdEqSearch (1 / 2) ε G w) := fun G ↦ by
    obtain ⟨w, hw⟩ := thresholdEqSearch_isTotalSearch hε0 G
    exact ⟨w, fun _ ↦ hw⟩
  refine SearchReducible.of_isTotalSearch htot computableInPolyTime_gcircuitToThresholdGraph hg ?_
  intro C w hw hwf
  have hwfB : C.wellFormedB = true := (GCircuitInstance.wellFormedB_eq_true_iff C).mpr hwf
  have hth := hw (gcircuitToThresholdGraph_inDeg_le_three C)
  have hG : gcircuitToThresholdGraph C = gcircuitToThresholdGraphRaw C :=
    gcircuitToThresholdGraph_of_wellFormedB hwfB
  rcases hth with ⟨xs, rfl, hlen, hx⟩
  let outList : List ℚ := (List.range C.numNodes).map fun u ↦
    xs.getD ((gcircuitToThresholdGraphRaw C).distinctVertices.idxOf (gcNode u)) 0
  refine ⟨outList, ?_, by simp [outList], ?_⟩
  · simp [g, outList, hG, decodeRatList_encList]
  · rw [hG] at hx
    have hsol := isApproxGCircuitSol_of_thresholdEq hwf hε0.le hε100 hx
    have hmatch : ∀ (v : ℕ) (hv : v < C.numNodes),
        (outList.getD v 0 : ℝ) =
          profileOfRatList (gcircuitToThresholdGraphRaw C) xs
            ⟨gcNode v, mem_raw_gcNode hv⟩ := by
      intro v hv
      rw [profileOfRatList_eq_getD]
      dsimp only [outList]
      have hget : ((List.range C.numNodes).map fun u ↦
          xs.getD ((gcircuitToThresholdGraphRaw C).distinctVertices.idxOf (gcNode u)) 0).getD v 0 =
          xs.getD ((gcircuitToThresholdGraphRaw C).distinctVertices.idxOf (gcNode v)) 0 := by
        simp [List.getD_eq_getElem?_getD, hv]
      rw [hget]
    have hfun : (fun v ↦ (outList.getD v 0 : ℝ)) =
        (fun u ↦ if hu : u < C.numNodes then
          profileOfRatList (gcircuitToThresholdGraphRaw C) xs ⟨gcNode u, mem_raw_gcNode hu⟩
          else 0) := by
      funext v
      by_cases hv : v < C.numNodes
      · simp only [hv, ↓reduceDIte]; exact hmatch v hv
      · simp only [hv, ↓reduceDIte]
        have hge : outList.length ≤ v := by simp [outList]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rw [hfun]
    exact hsol

/-- Direct corollary of **Theorem 4.7 / A.2** for unrestricted `thresholdEqSearch (1/2) ε`. -/
theorem gcircuitSearch_searchReducible_thresholdEqSearch {ε : ℝ}
    (hε0 : 0 < ε) (hε100 : ε ≤ 1 / 100) :
    SearchReducible encGCircuit encGraph (gcircuitSearch (6 * ε))
      (thresholdEqSearch (1 / 2) ε) :=
  (gcircuitSearch_searchReducible_thresholdEqSearch_deg3 hε0 hε100).trans
    (SearchReducible.of_isTotalSearch (thresholdEqSearch_isTotalSearch hε0)
      ComputableInPolyTime.id' (ComputableInPolyTime.snd _ _)
      fun _ _ hw _ ↦ hw)

private theorem abs_rational_sub_exp_neg_half :
    |(6065 / 10000 : ℝ) - Real.exp (-(1 / 2 : ℝ))| ≤ 1 / 10000 := by
  have he1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hsq : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = (Real.exp 1)⁻¹ := by
    rw [sq, ← Real.exp_add, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.exp_neg]
  have hpos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have hlo : (6064 / 10000 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have hsq_le : (6064 / 10000 : ℝ) ^ 2 ≤ (Real.exp 1)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (Real.exp_pos 1)]
      linarith [he1_lt, show (2.7182818286 : ℝ) ≤ ((6064 / 10000 : ℝ) ^ 2)⁻¹ by norm_num]
    nlinarith
  have hhi : Real.exp (-(1 / 2 : ℝ)) ≤ 6066 / 10000 := by
    have hsq_ge : (Real.exp 1)⁻¹ ≤ (6066 / 10000 : ℝ) ^ 2 := by
      rw [inv_le_comm₀ (Real.exp_pos 1) (by positivity)]
      linarith [he1_gt, show ((6066 / 10000 : ℝ) ^ 2)⁻¹ ≤ (2.7182818283 : ℝ) by norm_num]
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit constant accuracy `ε_gc = 6 * (8 * (1/100000 + 1/10000) + 4 * (2/3)^20) ≈ 0.0125`
used in **Theorem 4.1**. -/
@[expose] noncomputable def thm41GCircuitEps : ℝ :=
  6 * (8 * (1 / 100000 + 1 / 10000 : ℝ) + (3 + 1 : ℝ) * (2 / 3 : ℝ) ^ 20)

theorem thm41GCircuitEps_pos : 0 < thm41GCircuitEps := by
  unfold thm41GCircuitEps; positivity

theorem thm41GCircuitEps_lt : thm41GCircuitEps < 1 / 50 := by
  unfold thm41GCircuitEps; norm_num

/-- **Theorem 4.1 (`\label{thm:ppad-mix}`, `main.tex:623-626, 748`)**:
Constant-accuracy generalized circuits (`thm41GCircuitEps ≈ 0.0125`) reduce in polynomial time
(`SearchReducible`) to finding a `(1/100000)`-WSNE of the indivisible max public goods game with
price `p = 6065/10000 ∈ (0, 1)`. -/
theorem gcircuitSearch_searchReducible_maxPublicGoodsWSNESearch :
    SearchReducible encGCircuit encGraph (gcircuitSearch thm41GCircuitEps)
      (maxPublicGoodsWSNESearch (6065 / 10000) (1 / 100000)) := by
  let ε_th : ℝ := 8 * (1 / 100000 + 1 / 10000 : ℝ) + (3 + 1 : ℝ) * (2 / 3 : ℝ) ^ 20
  have hε0 : 0 < ε_th := by dsimp only [ε_th]; positivity
  have hε100 : ε_th ≤ 1 / 100 := by dsimp only [ε_th]; norm_num
  have h1 := gcircuitSearch_searchReducible_thresholdEqSearch_deg3 hε0 hε100
  have h2 := thresholdEqSearch_searchReducible_maxPublicGoodsWSNESearch
    (t := 1 / 2) (p := 6065 / 10000) (ε := 1 / 100000) (δ := 1 / 10000) (D := 3) (M := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    abs_rational_sub_exp_neg_half (by norm_num) (by norm_num) (by norm_num) (by omega)
  exact h1.trans h2

end Papers.arxiv_2106_00718
