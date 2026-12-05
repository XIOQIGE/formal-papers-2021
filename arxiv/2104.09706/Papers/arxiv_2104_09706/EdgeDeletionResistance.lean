module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky, José Palacios, "Several
   consequences of adding or removing an edge from an electric network", arXiv:2104.09706,
   https://arxiv.org/abs/2104.09706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.KirchhoffIndex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import PaperLib.Combinatorics.ElectricalNetwork.Kemeny

/-!
# Edge-Deletion Effective Resistance and Extremal Bounds

Formalizes the resistance theorems of Section 3 of Markowsky–Palacios (`arXiv:2104.09706`):
- Theorem 3 (``): removing a non-cut-edge `ab` of unit conductance transforms the
  effective resistance `R_{ab}` to `R'_{ab} = R_{ab} / (1 - R_{ab})`, proved via the parallel
  resistor decomposition `C_eff(N) = C_eff(N') + c_{ab}` on Dirichlet energies.
- Corollary 1: the resistance increment is `R'_{ab} - R_{ab} = R_{ab}^2 / (1 - R_{ab})`.
- Corollary 2 (``): over all connected graphs on `n` vertices and non-cut-edges `ab`
  (which automatically forces `n ≥ 3`), `R'_{ab} - R_{ab}` is bounded below by `4 / (n * (n - 2))`
  (attained on `K_n`) and above by `(n - 1)^2 / n` (attained on `C_n`), using a cycle subgraph
  containing `ab` and Rayleigh monotonicity.

## Main declarations

- `resistorNetworkDeleteEdge`: removal of a single undirected edge conductance from
  `ResistorNetwork V`.
- `effectiveConductance_eq_deleteEdge_add_conductance`: parallel conductance splitting.
- `resistorNetworkDeleteEdge_effectiveResistance_eq`,
  `resistorNetworkDeleteEdge_effectiveResistance_sub_eq`: weighted Theorem 3 and Corollary 1.
- `effectiveResistance_lt_one_of_adj_of_not_isBridge`: `0 < R_{ab} < 1` for non-bridges.
- `effectiveResistance_deleteEdges_eq` (``): `R'_{ab} = R_{ab} / (1 - R_{ab})`.
- `effectiveResistance_deleteEdges_sub_eq`: `R'_{ab} - R_{ab} = R_{ab}^2 / (1 - R_{ab})`.
- `kirchhoffIndex_eq_sum_lt`, `kirchhoffIndex_le_kirchhoffIndex_deleteEdges`: ordered-pair
  expansion of `SimpleGraph.kirchhoffIndex` and Rayleigh monotonicity under single-edge deletion.
- `isEdgeTransitive_cycleGraph`, `effectiveResistance_cycleGraph_of_adj`,
  `effectiveResistance_deleteEdges_sub_cycleGraph`, `effectiveResistance_deleteEdges_sub_top`.
- `three_le_card_of_adj_of_not_isBridge`: any simple graph with a non-bridge edge has `3 ≤ |V|`.
- `effectiveResistance_deleteEdges_sub_bounds` (``):
  `4 / (n * (n - 2)) ≤ R'_{ab} - R_{ab} ≤ (n - 1)^2 / n`.
- `exists_nonuniform_resistorNetworkDeleteEdge_witness`: non-uniform three-vertex witness for
  weighted Theorem 3 and Corollary 1.

## Source correspondence

- `main.tex`:
  - Section 3, Kirchhoff index and Rayleigh monotonicity (L361--L363): `SimpleGraph.kirchhoffIndex`,
    `kirchhoffIndex_eq_sum_lt`, `effectiveResistance_le_effectiveResistance_deleteEdges`,
    `kirchhoffIndex_le_kirchhoffIndex_deleteEdges`.
  - Section 3, `` (L364--L372): `effectiveResistance_deleteEdges_eq`,
    `resistorNetworkDeleteEdge_effectiveResistance_eq`.
  - Section 3, Corollary 1 (L377--L380, L391): `effectiveResistance_deleteEdges_sub_eq`,
    `resistorNetworkDeleteEdge_effectiveResistance_sub_eq`.
  - Section 3, Corollary 2 `` (L382--L389):
    `effectiveResistance_deleteEdges_sub_bounds`, `effectiveResistance_deleteEdges_sub_cycleGraph`,
    `effectiveResistance_deleteEdges_sub_top`, `three_le_card_of_adj_of_not_isBridge`.

## Formalization notes

- In the proof of Corollary 2 (`main.tex:388`), the inequality for `R_{ab}` is written as a lower
  bound by `(n' - 1) / n'`, whereas Rayleigh monotonicity for the cycle subgraph `C_{n'}` of `G`
  gives the upper bound `R_{ab} ≤ (n' - 1) / n' ≤ (n - 1) / n`, yielding the stated upper bound
  `(n - 1)^2 / n` in Corollary 2.
-/

public section

namespace Papers.arxiv_2104_09706

open ElectricalNetwork SimpleGraph

/-! ### 1. Parallel Edge-Conductance Splitting and Theorem 3 (``) -/

section ParallelSplitting

variable {V : Type*}

/-- Deleting a single unordered pair `s(a, b)` from a `ResistorNetwork V` sets its conductance to
`0` and keeps all other edge conductances unchanged. -/
noncomputable def resistorNetworkDeleteEdge (N : ResistorNetwork V) (a b : V) :
    ResistorNetwork V where
  conductance x y :=
    @ite ℝ (s(x, y) = s(a, b)) (Classical.propDecidable _) 0 (N.conductance x y)
  conductance_nonneg x y := by
    classical
    split_ifs
    · exact le_rfl
    · exact N.conductance_nonneg x y
  conductance_symm x y := by
    classical
    rw [Sym2.eq_swap]
    split_ifs
    · rfl
    · exact N.conductance_symm x y
  conductance_self x := by
    classical
    split_ifs
    · rfl
    · exact N.conductance_self x

theorem resistorNetworkDeleteEdge_conductance (N : ResistorNetwork V) (a b x y : V) :
    (resistorNetworkDeleteEdge N a b).conductance x y =
      @ite ℝ (s(x, y) = s(a, b)) (Classical.propDecidable _) 0 (N.conductance x y) := by rfl

@[simp]
theorem resistorNetworkDeleteEdge_conductance_self (N : ResistorNetwork V) (a b : V) :
    (resistorNetworkDeleteEdge N a b).conductance a b = 0 := by
  classical simp [resistorNetworkDeleteEdge_conductance]

@[simp]
theorem resistorNetworkDeleteEdge_conductance_symm (N : ResistorNetwork V) (a b : V) :
    (resistorNetworkDeleteEdge N a b).conductance b a = 0 := by
  classical simp [resistorNetworkDeleteEdge_conductance, Sym2.eq_swap]

theorem resistorNetworkDeleteEdge_conductance_of_ne (N : ResistorNetwork V) {a b x y : V}
    (h : s(x, y) ≠ s(a, b)) :
    (resistorNetworkDeleteEdge N a b).conductance x y = N.conductance x y := by
  classical simp [resistorNetworkDeleteEdge_conductance, h]

/-- Removing `{s(a, b)}` from `G` agrees with `resistorNetworkDeleteEdge` on
`G.resistorNetwork 1`. -/
theorem resistorNetworkDeleteEdge_resistorNetwork_one (G : SimpleGraph V) (a b : V) :
    resistorNetworkDeleteEdge (G.resistorNetwork 1) a b =
      (G.deleteEdges {s(a, b)}).resistorNetwork 1 := by
  classical
  ext x y
  rw [resistorNetworkDeleteEdge_conductance]
  by_cases h : s(x, y) = s(a, b)
  · by_cases hG : G.Adj x y <;> simp [h, hG, deleteEdges_adj]
  · by_cases hG : G.Adj x y <;> simp [h, hG, deleteEdges_adj]

variable [Fintype V]

/-- **Parallel Dirichlet energy decomposition:** removing edge `s(a, b)` reduces the Dirichlet
energy of any unit-drop potential `(f a = 1, f b = 0)` by `N.conductance a b`. -/
theorem dirichletEnergy_eq_deleteEdge_add_conductance (N : ResistorNetwork V) {a b : V}
    (hab : a ≠ b) {f : V → ℝ} (hfa : f a = 1) (hfb : f b = 0) :
    N.dirichletEnergy f =
      (resistorNetworkDeleteEdge N a b).dirichletEnergy f + N.conductance a b := by
  classical
  let N' := resistorNetworkDeleteEdge N a b
  have hdiff : N.dirichletEnergy f - N'.dirichletEnergy f =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        (if s(x, y) = s(a, b) then N.conductance x y * (f x - f y) ^ 2 else 0) := by
    rw [ResistorNetwork.dirichletEnergy_eq_half_sum_sq,
      ResistorNetwork.dirichletEnergy_eq_half_sum_sq, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : s(x, y) = s(a, b)
    · have h0 : N'.conductance x y = 0 := by
        simp [N', resistorNetworkDeleteEdge_conductance, hxy]
      simp [hxy, h0]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy,
        resistorNetworkDeleteEdge_conductance_of_ne N hxy, sub_self]
  have hpair : ∀ x y : V,
      (if s(x, y) = s(a, b) then N.conductance x y * (f x - f y) ^ 2 else 0) =
        (if x = a ∧ y = b then N.conductance a b else 0) +
        (if x = b ∧ y = a then N.conductance a b else 0) := fun x y ↦ by
    by_cases h1 : x = a ∧ y = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hab, hfa, hfb]
    · by_cases h2 : x = b ∧ y = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hab.symm, hfa, hfb, N.conductance_symm, Sym2.eq_swap]
      · have hxy : s(x, y) ≠ s(a, b) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with h | h
          · exact h1 h
          · exact h2 h
        simp [hxy, h1, h2]
  simp_rw [hpair] at hdiff
  have hsum1 : ∑ x : V, ∑ y : V,
      ((if x = a ∧ y = b then N.conductance a b else 0) +
        (if x = b ∧ y = a then N.conductance a b else 0)) =
      2 * N.conductance a b := by
    have hsep : ∑ x : V, ∑ y : V,
        ((if x = a ∧ y = b then N.conductance a b else 0) +
          (if x = b ∧ y = a then N.conductance a b else 0)) =
        (∑ x : V, ∑ y : V, if x = a ∧ y = b then N.conductance a b else 0) +
        (∑ x : V, ∑ y : V, if x = b ∧ y = a then N.conductance a b else 0) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsep]
    have ha_sum : ∑ x : V, ∑ y : V, (if x = a ∧ y = b then N.conductance a b else 0) =
        N.conductance a b := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [hx]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hb_sum : ∑ x : V, ∑ y : V, (if x = b ∧ y = a then N.conductance a b else 0) =
        N.conductance a b := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hx; simp [hx]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [ha_sum, hb_sum]; ring
  rw [hsum1] at hdiff
  linarith

/-- **Parallel effective conductance identity:**
`N.effectiveConductance a b = (resistorNetworkDeleteEdge N a b).effectiveConductance a b +
N.conductance a b` for `a ≠ b`. -/
theorem effectiveConductance_eq_deleteEdge_add_conductance (N : ResistorNetwork V) {a b : V}
    (hab : a ≠ b) :
    N.effectiveConductance a b =
      (resistorNetworkDeleteEdge N a b).effectiveConductance a b + N.conductance a b := by
  classical
  let N' := resistorNetworkDeleteEdge N a b
  let S : Set (V → ℝ) := {f : V → ℝ | f a = 1 ∧ f b = 0}
  have hS_ne : S.Nonempty := ⟨fun x ↦ if x = a then 1 else 0, by simp [S, hab.symm]⟩
  have hbdd_N : BddBelow (N.dirichletEnergy '' S) :=
    ⟨0, by rintro _ ⟨f, -, rfl⟩; exact N.dirichletEnergy_nonneg f⟩
  have hbdd_N' : BddBelow (N'.dirichletEnergy '' S) :=
    ⟨0, by rintro _ ⟨f, -, rfl⟩; exact N'.dirichletEnergy_nonneg f⟩
  rw [ResistorNetwork.effectiveConductance_def, ResistorNetwork.effectiveConductance_def]
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hS_ne.image N'.dirichletEnergy) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hE := dirichletEnergy_eq_deleteEdge_add_conductance N hab hf.1 hf.2
    have hle : sInf (N.dirichletEnergy '' S) ≤ N.dirichletEnergy f := csInf_le hbdd_N ⟨f, hf, rfl⟩
    linarith
  · refine le_csInf (hS_ne.image N.dirichletEnergy) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hE := dirichletEnergy_eq_deleteEdge_add_conductance N hab hf.1 hf.2
    have hle : sInf (N'.dirichletEnergy '' S) ≤ N'.dirichletEnergy f :=
      csInf_le hbdd_N' ⟨f, hf, rfl⟩
    linarith

/-- Weighted **Theorem 3 (``)** for a resistor network `N` whose deleted edge
`s(a, b)` has conductance `1` and leaves `a, b` connected in `N'`. -/
theorem resistorNetworkDeleteEdge_effectiveResistance_eq {N : ResistorNetwork V} {a b : V}
    (hab : a ≠ b) (hc : N.conductance a b = 1)
    (hreach' : (resistorNetworkDeleteEdge N a b).supportGraph.Reachable a b) :
    N.effectiveResistance a b < 1 ∧
      (resistorNetworkDeleteEdge N a b).effectiveResistance a b =
        N.effectiveResistance a b / (1 - N.effectiveResistance a b) := by
  classical
  let N' := resistorNetworkDeleteEdge N a b
  have hreach : N.supportGraph.Reachable a b := by
    refine hreach'.mono fun x y hxy ↦ ?_
    change 0 < N.conductance x y
    change 0 < N'.conductance x y at hxy
    by_cases hpair : s(x, y) = s(a, b)
    · simp [N', resistorNetworkDeleteEdge_conductance, hpair] at hxy
    · rwa [resistorNetworkDeleteEdge_conductance_of_ne N hpair] at hxy
  have hR_pos : 0 < N.effectiveResistance a b :=
    ResistorNetwork.effectiveResistance_pos_of_ne_of_reachable hab hreach
  have hR'_pos : 0 < N'.effectiveResistance a b :=
    ResistorNetwork.effectiveResistance_pos_of_ne_of_reachable hab hreach'
  have hdu : N.effectiveResistance a b * N.effectiveConductance a b = 1 :=
    ResistorNetwork.effectiveResistance_mul_effectiveConductance hab hreach
  have hdu' : N'.effectiveResistance a b * N'.effectiveConductance a b = 1 :=
    ResistorNetwork.effectiveResistance_mul_effectiveConductance hab hreach'
  have hC'_pos : 0 < N'.effectiveConductance a b := by
    by_contra hle
    have h0 : N'.effectiveConductance a b ≤ 0 := not_lt.mp hle
    nlinarith
  have hsplit : N.effectiveConductance a b = N'.effectiveConductance a b + 1 := by
    rw [effectiveConductance_eq_deleteEdge_add_conductance N hab, hc]
  have hC_gt_one : 1 < N.effectiveConductance a b := by linarith
  have hR_lt_one : N.effectiveResistance a b < 1 := by
    nlinarith
  refine ⟨hR_lt_one, ?_⟩
  have hC_eq : N.effectiveConductance a b = (N.effectiveResistance a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right hdu
  have hC'_eq : N'.effectiveConductance a b = (N'.effectiveResistance a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right hdu'
  have h1mR : 1 - N.effectiveResistance a b ≠ 0 := by linarith
  have hR_ne : N.effectiveResistance a b ≠ 0 := hR_pos.ne'
  have hinv : (N'.effectiveResistance a b)⁻¹ = (1 - N.effectiveResistance a b) /
      N.effectiveResistance a b := by
    rw [← hC'_eq, show N'.effectiveConductance a b = N.effectiveConductance a b - 1 by linarith,
      hC_eq]
    field_simp [hR_ne]
  have hR' : N'.effectiveResistance a b =
      N.effectiveResistance a b / (1 - N.effectiveResistance a b) := by
    rw [← inv_inv (N'.effectiveResistance a b), hinv, inv_div]
  exact hR'

/-- Weighted **Corollary 1 (`main.tex:377--380, 391`)** for a resistor network `N` whose deleted
edge `s(a, b)` has conductance `1` and leaves `a, b` connected in `N'`. -/
theorem resistorNetworkDeleteEdge_effectiveResistance_sub_eq {N : ResistorNetwork V} {a b : V}
    (hab : a ≠ b) (hc : N.conductance a b = 1)
    (hreach' : (resistorNetworkDeleteEdge N a b).supportGraph.Reachable a b) :
    (resistorNetworkDeleteEdge N a b).effectiveResistance a b - N.effectiveResistance a b =
      (N.effectiveResistance a b) ^ 2 / (1 - N.effectiveResistance a b) := by
  obtain ⟨hR_lt_one, hR'⟩ := resistorNetworkDeleteEdge_effectiveResistance_eq hab hc hreach'
  have hne : 1 - N.effectiveResistance a b ≠ 0 := by linarith
  rw [hR']
  field_simp [hne]
  ring

/-- If `ab` is a non-bridge edge of `G`, then `0 < R_{ab} < 1` for unit edge resistances. -/
theorem effectiveResistance_lt_one_of_adj_of_not_isBridge {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    0 < G.effectiveResistance 1 a b ∧ G.effectiveResistance 1 a b < 1 := by
  have hreach' : ((G.deleteEdges {s(a, b)}).resistorNetwork 1).supportGraph.Reachable a b := by
    rw [resistorNetwork_supportGraph_of_pos _ one_pos]
    exact (isBridge_iff (G := G)).not_left.mp hnb
  rw [← resistorNetworkDeleteEdge_resistorNetwork_one G a b] at hreach'
  have hc : (G.resistorNetwork 1).conductance a b = 1 := by
    simp [resistorNetwork_conductance_of_adj one_pos hab]
  have hres := resistorNetworkDeleteEdge_effectiveResistance_eq hab.ne hc hreach'
  have hreachG : (G.resistorNetwork 1).supportGraph.Reachable a b := by
    rw [resistorNetwork_supportGraph_of_pos G one_pos]
    exact hab.reachable
  exact ⟨ResistorNetwork.effectiveResistance_pos_of_ne_of_reachable hab.ne hreachG, hres.1⟩

/-- **Theorem 3 (``, `main.tex:364--369`):**
If `ab` is a non-cut-edge of `G` and `G' = G.deleteEdges {s(a, b)}`, then
`R'_{ab} = R_{ab} / (1 - R_{ab})`. -/
theorem effectiveResistance_deleteEdges_eq {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    (G.deleteEdges {s(a, b)}).effectiveResistance 1 a b =
      G.effectiveResistance 1 a b / (1 - G.effectiveResistance 1 a b) := by
  have hreach' : ((G.deleteEdges {s(a, b)}).resistorNetwork 1).supportGraph.Reachable a b := by
    rw [resistorNetwork_supportGraph_of_pos _ one_pos]
    exact (isBridge_iff (G := G)).not_left.mp hnb
  rw [← resistorNetworkDeleteEdge_resistorNetwork_one G a b] at hreach'
  rw [SimpleGraph.effectiveResistance_def, SimpleGraph.effectiveResistance_def,
    ← resistorNetworkDeleteEdge_resistorNetwork_one G a b]
  have hc : (G.resistorNetwork 1).conductance a b = 1 := by
    simp [resistorNetwork_conductance_of_adj one_pos hab]
  exact (resistorNetworkDeleteEdge_effectiveResistance_eq hab.ne hc hreach').2

/-- **Corollary 1 (`main.tex:377--380`):**
If `ab` is a non-cut-edge of `G` and `G' = G.deleteEdges {s(a, b)}`, then
`R'_{ab} - R_{ab} = R_{ab}^2 / (1 - R_{ab})`. -/
theorem effectiveResistance_deleteEdges_sub_eq {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    (G.deleteEdges {s(a, b)}).effectiveResistance 1 a b - G.effectiveResistance 1 a b =
      (G.effectiveResistance 1 a b) ^ 2 / (1 - G.effectiveResistance 1 a b) := by
  have hlt := (effectiveResistance_lt_one_of_adj_of_not_isBridge hab hnb).2
  have hne : 1 - G.effectiveResistance 1 a b ≠ 0 := by linarith
  rw [effectiveResistance_deleteEdges_eq hab hnb]
  field_simp [hne]
  ring

/-- **Kirchhoff index as an ordered-pair sum:**
For a finite simple graph `G` on an ordered vertex type `V`, the canonical Kirchhoff index
`G.kirchhoffIndex` equals the sum of effective resistances over unordered vertex pairs:
`G.kirchhoffIndex = ∑_{a < b} R_{ab}`. -/
theorem kirchhoffIndex_eq_sum_lt [LinearOrder V] (G : SimpleGraph V) :
    G.kirchhoffIndex =
      ∑ a : V, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b), G.effectiveResistance 1 a b := by
  classical
  rw [SimpleGraph.kirchhoffIndex_eq_half_sum_sum]
  have hsplit : ∀ a b : V, G.effectiveResistance 1 a b =
      (if a < b then G.effectiveResistance 1 a b else 0) +
      (if b < a then G.effectiveResistance 1 a b else 0) := fun a b ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.not_gt]
    · simp [SimpleGraph.effectiveResistance_def, ResistorNetwork.effectiveResistance_self]
    · simp [h, h.not_gt]
  have hsum : ∑ a : V, ∑ b : V, G.effectiveResistance 1 a b =
      (∑ a : V, ∑ b : V, if a < b then G.effectiveResistance 1 a b else 0) +
      (∑ a : V, ∑ b : V, if b < a then G.effectiveResistance 1 a b else 0) := by
    simp_rw [← Finset.sum_add_distrib, ← hsplit]
  have hswap : (∑ a : V, ∑ b : V, if b < a then G.effectiveResistance 1 a b else 0) =
      ∑ a : V, ∑ b : V, if a < b then G.effectiveResistance 1 a b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [SimpleGraph.effectiveResistance_def, ResistorNetwork.effectiveResistance_symm]
  rw [hsum, hswap]
  have hfilt : (∑ a : V, ∑ b : V, if a < b then G.effectiveResistance 1 a b else 0) =
      ∑ a : V, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b), G.effectiveResistance 1 a b := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hfilt]
  ring

/-- **Rayleigh's monotonicity law under single-edge deletion:**
Removing an edge `s(a, b)` from `G` does not decrease the effective resistance between any two
vertices `x, y` that remain connected in `G' = G.deleteEdges {s(a, b)}`: `R'_{xy} ≥ R_{xy}`. -/
theorem effectiveResistance_le_effectiveResistance_deleteEdges (G : SimpleGraph V) (a b x y : V)
    (hreach' : (G.deleteEdges {s(a, b)}).Reachable x y) :
    G.effectiveResistance 1 x y ≤ (G.deleteEdges {s(a, b)}).effectiveResistance 1 x y :=
  (G.deleteEdges {s(a, b)}).effectiveResistance_anti_of_le
    (G.deleteEdges_le {s(a, b)}) one_pos hreach'

/-- **Rayleigh monotonicity for the Kirchhoff index:**
If `G` is connected and `ab` is not a cut-edge, then `G.kirchhoffIndex ≤ G'.kirchhoffIndex` for
`G' = G.deleteEdges {s(a, b)}`. -/
theorem kirchhoffIndex_le_kirchhoffIndex_deleteEdges {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} (hnb : ¬ G.IsBridge s(a, b)) :
    G.kirchhoffIndex ≤ (G.deleteEdges {s(a, b)}).kirchhoffIndex := by
  have hconn' : (G.deleteEdges {s(a, b)}).Connected :=
    hconn.preconnected.connected_deleteEdges_of_not_isBridge hnb
  rw [SimpleGraph.kirchhoffIndex_eq_half_sum_sum, SimpleGraph.kirchhoffIndex_eq_half_sum_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  exact effectiveResistance_le_effectiveResistance_deleteEdges G a b x y (hconn' x y)

end ParallelSplitting

/-! ### 2. Cycle Graph and Complete Graph Resistances -/

section CycleAndComplete

/-- Every cycle graph `cycleGraph n` (`n : ℕ`) is edge-transitive. -/
theorem isEdgeTransitive_cycleGraph (n : ℕ) : (cycleGraph n).IsEdgeTransitive := by
  intro u₁ v₁ u₂ v₂ h₁ h₂
  match n with
  | 0 | 1 =>
    exfalso
    rw [Subsingleton.elim u₁ v₁] at h₁
    exact (cycleGraph _).loopless.irrefl _ h₁
  | m + 2 =>
    have hshift : ∀ a b : Fin (m + 2), (cycleGraph (m + 2)).Adj a b →
        ∃ σ : cycleGraph (m + 2) ≃g cycleGraph (m + 2),
          s(σ a, σ b) = s((0 : Fin (m + 2)), (1 : Fin (m + 2))) := by
      intro a b hab
      rw [cycleGraph_adj] at hab
      rcases hab with h | h
      · refine ⟨⟨Equiv.addRight (-b), ?_⟩, ?_⟩
        · intro x y
          rw [cycleGraph_adj, cycleGraph_adj]
          change (x + -b) - (y + -b) = 1 ∨ (y + -b) - (x + -b) = 1 ↔ _
          rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
        · have ha : a + -b = 1 := by rw [← sub_eq_add_neg]; exact h
          have hb : b + -b = 0 := add_neg_cancel b
          change s(a + -b, b + -b) = s(0, 1)
          rw [ha, hb, Sym2.eq_swap]
      · refine ⟨⟨Equiv.addRight (-a), ?_⟩, ?_⟩
        · intro x y
          rw [cycleGraph_adj, cycleGraph_adj]
          change (x + -a) - (y + -a) = 1 ∨ (y + -a) - (x + -a) = 1 ↔ _
          rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
        · have ha : a + -a = 0 := add_neg_cancel a
          have hb : b + -a = 1 := by rw [← sub_eq_add_neg]; exact h
          change s(a + -a, b + -a) = s(0, 1)
          rw [ha, hb]
    obtain ⟨σ₁, hσ₁⟩ := hshift u₁ v₁ h₁
    obtain ⟨σ₂, hσ₂⟩ := hshift u₂ v₂ h₂
    refine ⟨σ₁.trans σ₂.symm, ?_⟩
    have heq : s(σ₁ u₁, σ₁ v₁) = s(σ₂ u₂, σ₂ v₂) := hσ₁.trans hσ₂.symm
    have hmap : Sym2.map σ₂.symm s(σ₁ u₁, σ₁ v₁) = Sym2.map σ₂.symm s(σ₂ u₂, σ₂ v₂) :=
      congrArg (Sym2.map σ₂.symm) heq
    simpa [Sym2.map_mk] using hmap

/-- For `3 ≤ n`, `cycleGraph n` has `n` edges. -/
theorem card_edgeSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeSet.ncard = n := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 :=
    fun v ↦ cycleGraph_degree_three_le
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hcard : (cycleGraph (m + 3)).edgeFinset.card = (cycleGraph (m + 3)).edgeSet.ncard := by
    rw [← (cycleGraph (m + 3)).card_edgeSet, Set.fintypeCard_eq_ncard]
  omega

/-- For `3 ≤ n`, every edge of `cycleGraph n` is a non-bridge. -/
theorem not_isBridge_cycleGraph_of_adj {n : ℕ} (hn : 3 ≤ n) {a b : Fin n}
    (hab : (cycleGraph n).Adj a b) : ¬ (cycleGraph n).IsBridge s(a, b) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let G := cycleGraph (m + 3)
  let G01 := G.deleteEdges {s((0 : Fin (m + 3)), 1)}
  have hwalk_k : ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ m + 2,
      G01.Walk ⟨k, by omega⟩ 1 := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkm
      exact if h0 : k = 0 then by
        subst h0
        exact Walk.nil
      else
        have hk1' : 1 ≤ k := Nat.pos_of_ne_zero h0
        have hkm' : k ≤ m + 2 := by omega
        have hadj : G.Adj ⟨k + 1, by omega⟩ ⟨k, by omega⟩ := by
          rw [cycleGraph_adj]
          left
          apply sub_eq_of_eq_add
          ext
          simp only [Fin.val_add, Fin.val_one]
          rw [add_comm 1 k, Nat.mod_eq_of_lt (by omega : k + 1 < m + 3)]
        have hne : s((⟨k + 1, by omega⟩ : Fin (m + 3)), ⟨k, by omega⟩) ≠
            s((0 : Fin (m + 3)), 1) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h0', _⟩ | ⟨h1, _⟩
          · have : k + 1 = 0 := congrArg Fin.val h0'
            omega
          · have : k + 1 = 1 := by
              simpa [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < m + 3)] using
                congrArg Fin.val h1
            omega
        have hadj01 : G01.Adj ⟨k + 1, by omega⟩ ⟨k, by omega⟩ :=
          deleteEdges_adj.mpr ⟨hadj, hne⟩
        Walk.cons hadj01 (ih hk1' hkm')
  have hadj0m : G.Adj (0 : Fin (m + 3)) ⟨m + 2, by omega⟩ := by
    rw [cycleGraph_adj]
    left
    apply sub_eq_of_eq_add
    ext
    simp only [Fin.val_add, Fin.val_one, Fin.val_zero]
    rw [show 1 + (m + 2) = m + 3 by omega, Nat.mod_self]
  have hne0m : s((0 : Fin (m + 3)), ⟨m + 2, by omega⟩) ≠ s((0 : Fin (m + 3)), 1) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, h1⟩ | ⟨_, h2⟩
    · have : m + 2 = 1 := by
        simpa [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < m + 3)] using congrArg Fin.val h1
      omega
    · have : m + 2 = 0 := congrArg Fin.val h2
      omega
  have w01 : G01.Walk 0 1 :=
    Walk.cons (deleteEdges_adj.mpr ⟨hadj0m, hne0m⟩) (hwalk_k (m + 2) (by omega) le_rfl)
  have h01 : G.Adj 0 1 := by
    rw [cycleGraph_adj]
    right
    simp
  obtain ⟨σ, hσ⟩ := isEdgeTransitive_cycleGraph (m + 3) h01 hab
  let f : G01 →g G.deleteEdges {s(a, b)} :=
    { toFun := σ
      map_rel' := fun {x y} hxy ↦ by
        rw [deleteEdges_adj] at hxy ⊢
        refine ⟨(σ.map_rel_iff).mpr hxy.1, fun hmem ↦ ?_⟩
        rw [Set.mem_singleton_iff, ← hσ] at hmem
        apply hxy.2
        rw [Set.mem_singleton_iff]
        have hmap : Sym2.map σ s(x, y) = Sym2.map σ s(0, 1) := by simpa [Sym2.map_mk] using hmem
        exact Sym2.map.injective σ.injective hmap }
  have hreach_σ : (G.deleteEdges {s(a, b)}).Reachable (σ 0) (σ 1) :=
    (w01.map f).reachable
  rw [isBridge_iff, not_not]
  rcases Sym2.eq_iff.mp hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hreach_σ
  · exact hreach_σ.symm

/-- For `3 ≤ n` and any edge `ab` of `cycleGraph n`, `R_{ab} = (n - 1) / n`. -/
theorem effectiveResistance_cycleGraph_of_adj {n : ℕ} (hn : 3 ≤ n) {a b : Fin n}
    (hab : (cycleGraph n).Adj a b) :
    (cycleGraph n).effectiveResistance 1 a b = ((n : ℝ) - 1) / (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [(isEdgeTransitive_cycleGraph (m + 3)).effectiveResistance_eq
      connected_cycleGraph_add_one one_pos hab,
    card_edgeSet_cycleGraph (by omega), Fintype.card_fin, mul_one]

/-- For `3 ≤ n` and any edge `ab` of `cycleGraph n`,
`R'_{ab} - R_{ab} = (n - 1)^2 / n`. -/
theorem effectiveResistance_deleteEdges_sub_cycleGraph {n : ℕ} (hn : 3 ≤ n) {a b : Fin n}
    (hab : (cycleGraph n).Adj a b) :
    ((cycleGraph n).deleteEdges {s(a, b)}).effectiveResistance 1 a b -
        (cycleGraph n).effectiveResistance 1 a b =
      ((n : ℝ) - 1) ^ 2 / (n : ℝ) := by
  have hnb := not_isBridge_cycleGraph_of_adj hn hab
  rw [effectiveResistance_deleteEdges_sub_eq hab hnb, effectiveResistance_cycleGraph_of_adj hn hab]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]
  ring

/-- For `3 ≤ n`, every edge of `⊤ : SimpleGraph (Fin n)` is a non-bridge. -/
theorem not_isBridge_top_of_ne {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsBridge s(a, b) := by
  rw [isBridge_iff, not_not]
  have hex : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := fun c _ ↦ by
      by_cases hca : c = a
      · simp [hca]
      · simp [hnot c hca]
    have hcard := Finset.card_le_card hsub
    have hle : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨c, hca, hcb⟩ := hex
  have hac : ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(a, b)}).Adj a c := by
    refine deleteEdges_adj.mpr ⟨hca.symm, fun hmem ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
  have hcb_adj : ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(a, b)}).Adj c b := by
    refine deleteEdges_adj.mpr ⟨hcb, fun hmem ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
  exact (Walk.cons hac (Walk.cons hcb_adj Walk.nil)).reachable

/-- For `3 ≤ n` and any distinct vertices `a ≠ b` of `K_n = ⊤ : SimpleGraph (Fin n)`,
`R'_{ab} - R_{ab} = 4 / (n * (n - 2))`. -/
theorem effectiveResistance_deleteEdges_sub_top {n : ℕ} (hn : 3 ≤ n) {a b : Fin n}
    (hab : a ≠ b) :
    ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(a, b)}).effectiveResistance 1 a b -
        (⊤ : SimpleGraph (Fin n)).effectiveResistance 1 a b =
      4 / ((n : ℝ) * ((n : ℝ) - 2)) := by
  have hadj : (⊤ : SimpleGraph (Fin n)).Adj a b := hab
  have hnb := not_isBridge_top_of_ne hn hab
  rw [effectiveResistance_deleteEdges_sub_eq hadj hnb, effectiveResistance_top hab]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn2]
  norm_num

end CycleAndComplete

/-! ### 3. Corollary 2 (``): Extremal Bounds for `R'_{ab} - R_{ab}` -/

section ExtremalBounds

variable {V : Type*} [Fintype V]

private lemma resistance_sub_mono_on_unit {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    x ^ 2 / (1 - x) ≤ y ^ 2 / (1 - y) := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1' : 0 < 1 - y := by linarith
  rw [div_le_div_iff₀ hx1 hy1']
  nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg (sub_nonneg.mpr hxy) hx0]

/-- Lower bound `2 / |V| ≤ R_{ab}` for distinct vertices in any finite simple graph via Rayleigh
monotonicity (`G ≤ ⊤`). -/
theorem two_div_card_le_effectiveResistance {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    (2 : ℝ) / (Fintype.card V : ℝ) ≤ G.effectiveResistance 1 a b := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let gIso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := e
      map_rel_iff' := by simp [e.injective.ne_iff] }
  have htop_eq : (⊤ : SimpleGraph V).effectiveResistance 1 a b =
      (2 : ℝ) / (Fintype.card V : ℝ) := by
    rw [← effectiveResistance_map_iso gIso 1 a b]
    exact effectiveResistance_top (e.injective.ne hab.ne)
  rw [← htop_eq]
  exact G.effectiveResistance_anti_of_le le_top one_pos hab.reachable

/-- Any simple graph containing a non-bridge edge has at least `3` vertices. -/
theorem three_le_card_of_adj_of_not_isBridge {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    3 ≤ Fintype.card V := by
  have hlt : G.effectiveResistance 1 a b < 1 :=
    (effectiveResistance_lt_one_of_adj_of_not_isBridge hab hnb).2
  have hlo : (2 : ℝ) / (Fintype.card V : ℝ) ≤ G.effectiveResistance 1 a b :=
    two_div_card_le_effectiveResistance hab
  have hpos : (0 : ℝ) < Fintype.card V := by
    have : Nonempty V := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  have h2 : (2 : ℝ) < Fintype.card V :=
    (div_lt_one hpos).mp (lt_of_le_of_lt hlo hlt)
  have hnat : 2 < Fintype.card V := by exact_mod_cast h2
  omega

private lemma effectiveResistance_le_card_sub_one_div_card_of_cycle_embed {G : SimpleGraph V}
    {a b : V} {m : ℕ} [NeZero m] (hm3 : 3 ≤ m) (hmn : m ≤ Fintype.card V) (ι : Fin m → V)
    (hι_inj : Function.Injective ι) (hι0 : ι 0 = a) (hι1 : ι 1 = b)
    (hι_adj : ∀ {i j : Fin m}, (cycleGraph m).Adj i j → G.Adj (ι i) (ι j)) :
    G.effectiveResistance 1 a b ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  classical
  let C : SimpleGraph V := SimpleGraph.fromEdgeSet
    (Set.range fun e : {e : Sym2 (Fin m) // e ∈ (cycleGraph m).edgeSet} ↦ Sym2.map ι e.1)
  have hC_adj : ∀ x y : V, C.Adj x y ↔
      ∃ i j : Fin m, (cycleGraph m).Adj i j ∧ ι i = x ∧ ι j = y := by
    intro x y
    rw [fromEdgeSet_adj]
    constructor
    · rintro ⟨⟨⟨e, he⟩, he_eq⟩, hxy⟩
      induction e using Sym2.ind with
      | _ i j =>
        dsimp only at he_eq
        rw [Sym2.map_mk] at he_eq
        change (cycleGraph m).Adj i j at he
        rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨i, j, he, rfl, rfl⟩
        · exact ⟨j, i, he.symm, rfl, rfl⟩
    · rintro ⟨i, j, hij, rfl, rfl⟩
      refine ⟨⟨⟨s(i, j), hij⟩, by simp [Sym2.map_mk]⟩, hι_inj.ne hij.ne⟩
  have hCG : C ≤ G := fun x y hxy ↦ by
    obtain ⟨i, j, hij, rfl, rfl⟩ := (hC_adj x y).mp hxy
    exact hι_adj hij
  have hC01 : (cycleGraph m).Adj 0 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm3
    rw [cycleGraph_adj']
    right
    rw [sub_zero]
    change 1 % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hC_ab : C.Adj a b := (hC_adj a b).mpr ⟨0, 1, hC01, hι0, hι1⟩
  obtain ⟨φ₀, hφ₀⟩ :=
    (((cycleGraph m).resistorNetwork 1).exists_isUnitPotential_iff_reachable 0 1).mpr (by
      rw [resistorNetwork_supportGraph_of_pos _ one_pos]
      exact hC01.reachable)
  let φ : V → ℝ := fun x ↦ if hx : ∃ i : Fin m, ι i = x then φ₀ hx.choose else 0
  have hφ_ι : ∀ i : Fin m, φ (ι i) = φ₀ i := fun i ↦ by
    have hx : ∃ j : Fin m, ι j = ι i := ⟨i, rfl⟩
    dsimp only [φ]
    split_ifs
    exact congrArg φ₀ (hι_inj ‹∃ i_1 : Fin m, ι i_1 = ι i›.choose_spec)
  have hφ_pot : (C.resistorNetwork 1).IsUnitPotential a b φ := fun x ↦ by
    rw [ResistorNetwork.netCurrent_apply]
    by_cases hx : ∃ i : Fin m, ι i = x
    · obtain ⟨i, rfl⟩ := hx
      have hsum_eq : ∑ y : V, (C.resistorNetwork 1).conductance (ι i) y * (φ (ι i) - φ y) =
          ∑ j : Fin m, ((cycleGraph m).resistorNetwork 1).conductance i j * (φ₀ i - φ₀ j) := by
        have hdrop : ∑ y : V, (C.resistorNetwork 1).conductance (ι i) y * (φ (ι i) - φ y) =
            ∑ y ∈ Finset.univ.image ι,
              (C.resistorNetwork 1).conductance (ι i) y * (φ (ι i) - φ y) := by
          rw [← Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_]
          have hnot : ¬ C.Adj (ι i) y := fun hadj ↦ by
            obtain ⟨i', j', _, _, hj'⟩ := (hC_adj _ _).mp hadj
            exact hy (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', hj'⟩)
          simp [resistorNetwork_conductance_of_not_adj 1 hnot]
        rw [hdrop, Finset.sum_image (fun x₁ _ x₂ _ h ↦ hι_inj h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hφ_ι i, hφ_ι j]
        have hiff : C.Adj (ι i) (ι j) ↔ (cycleGraph m).Adj i j := by
          rw [hC_adj]
          exact ⟨fun ⟨i', j', hij', hi', hj'⟩ ↦ hι_inj hi' ▸ hι_inj hj' ▸ hij',
            fun hij ↦ ⟨i, j, hij, rfl, rfl⟩⟩
        by_cases hij : (cycleGraph m).Adj i j
        · rw [resistorNetwork_conductance_of_adj one_pos (hiff.mpr hij),
            resistorNetwork_conductance_of_adj one_pos hij]
        · rw [resistorNetwork_conductance_of_not_adj 1 (mt hiff.mp hij),
            resistorNetwork_conductance_of_not_adj 1 hij]
      rw [hsum_eq]
      change ((cycleGraph m).resistorNetwork 1).netCurrent φ₀ i = unitDemand a b (ι i)
      rw [hφ₀ i, ← hι0, ← hι1, unitDemand_def, unitDemand_def]
      simp_rw [hι_inj.eq_iff]
      split_ifs <;> rfl
    · have h0 : ∑ y : V, (C.resistorNetwork 1).conductance x y * (φ x - φ y) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hnot : ¬ C.Adj x y := fun hadj ↦ by
          obtain ⟨i, _, _, hi, _⟩ := (hC_adj x y).mp hadj
          exact hx ⟨i, hi⟩
        simp [resistorNetwork_conductance_of_not_adj 1 hnot]
      have hxa : x ≠ a := fun h ↦ hx ⟨0, hι0.trans h.symm⟩
      have hxb : x ≠ b := fun h ↦ hx ⟨1, hι1.trans h.symm⟩
      rw [h0, unitDemand_apply_of_ne hxa hxb]
  have hRC : C.effectiveResistance 1 a b = ((m : ℝ) - 1) / (m : ℝ) := by
    rw [effectiveResistance_def, ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ_pot,
      ← hι0, ← hι1, hφ_ι 0, hφ_ι 1, ← ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ₀,
      ← effectiveResistance_def, effectiveResistance_cycleGraph_of_adj hm3 hC01]
  have hle_C : G.effectiveResistance 1 a b ≤ C.effectiveResistance 1 a b :=
    C.effectiveResistance_anti_of_le hCG one_pos hC_ab.reachable
  rw [hRC] at hle_C
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hmn_real : (m : ℝ) ≤ Fintype.card V := by exact_mod_cast hmn
  have hmono : ((m : ℝ) - 1) / (m : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hn_pos]
    nlinarith
  exact hle_C.trans hmono

/-- Upper bound `R_{ab} ≤ (|V| - 1) / |V|` for any non-cut-edge `ab` in a finite simple graph
(`3 ≤ |V|`), proved via a cycle containing `ab` and Rayleigh monotonicity (`main.tex:388`). -/
theorem effectiveResistance_le_card_sub_one_div_card {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    G.effectiveResistance 1 a b ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  classical
  have hreach' : (G.deleteEdges {s(a, b)}).Reachable b a :=
    ((isBridge_iff (G := G)).not_left.mp hnb).symm
  obtain ⟨q₀⟩ := hreach'
  let q := q₀.toPath
  let incHom := Hom.ofLE (G.deleteEdges_le {s(a, b)})
  have hq_not_mem : s(a, b) ∉ (q.1.map incHom).edges := by
    intro hmem
    rw [Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e, he_q, he_eq⟩ := hmem
    have he_del : e ∈ (G.deleteEdges {s(a, b)}).edgeSet := q.1.edges_subset_edgeSet he_q
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he_del
    have hid : Sym2.map incHom e = e := by
      cases e using Sym2.ind with
      | _ x y => rfl
    rw [hid] at he_eq
    exact he_del.2 he_eq
  let qG : G.Walk b a := q.1.map incHom
  have hqG_path : qG.IsPath := q.2.map (f := incHom) Function.injective_id
  let c : G.Walk a a := Walk.cons hab qG
  have hc_cyc : c.IsCycle := Path.cons_isCycle ⟨qG, hqG_path⟩ hab hq_not_mem
  let m : ℕ := c.length
  have hm3 : 3 ≤ m := hc_cyc.three_le_length
  let _ : NeZero m := ⟨by omega⟩
  have hmn : m ≤ Fintype.card V := by
    have hlt := hqG_path.length_lt
    change qG.length + 1 ≤ Fintype.card V
    omega
  let ι : Fin m → V := fun i ↦ c.getVert i.val
  have hι_inj : Function.Injective ι := by
    intro i j hij
    have := hc_cyc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
    exact Fin.ext this
  have hι0 : ι 0 = a := by simp [ι, c]
  have hι1 : ι 1 = b := by
    dsimp only [ι]
    rw [show (1 : Fin m).val = 1 from Nat.mod_eq_of_lt (by omega : 1 < m)]
    simp [c]
  have hι_adj : ∀ {i j : Fin m}, (cycleGraph m).Adj i j → G.Adj (ι i) (ι j) := by
    intro i j hij
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm3
    have key : ∀ {u v : Fin m}, (v - u).val = 1 → G.Adj (ι u) (ι v) := fun {u v} huv ↦ by
      rcases Nat.lt_or_ge v.val u.val with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at huv
        have hu : u.val = m - 1 := by omega
        have hv : v.val = 0 := by omega
        rw [show ι u = c.getVert (m - 1) from congrArg c.getVert hu,
          show ι v = c.getVert 0 from congrArg c.getVert hv, Walk.getVert_zero]
        exact c.adj_penultimate hc_cyc.not_nil
      · have hdiff : v.val - u.val = 1 := by
          rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at huv; exact huv
        rw [show ι v = c.getVert (u.val + 1) from congrArg c.getVert (by omega)]
        exact c.adj_getVert_succ (by omega : u.val < c.length)
    rcases (cycleGraph_adj' (n := m)).mp hij with h | h
    · exact (key h).symm
    · exact key h
  exact effectiveResistance_le_card_sub_one_div_card_of_cycle_embed hm3 hmn ι hι_inj hι0 hι1 hι_adj

/-- **Corollary 2 (``, `main.tex:382--389`):**
For any finite simple graph `G` on `n = |V|` vertices and any non-cut-edge `ab` of `G` (which
automatically satisfies `n ≥ 3` by `three_le_card_of_adj_of_not_isBridge`),
`4 / (n * (n - 2)) ≤ R'_{ab} - R_{ab} ≤ (n - 1)^2 / n` (with equality on `K_n` and `C_n`
established in `effectiveResistance_deleteEdges_sub_top` and
`effectiveResistance_deleteEdges_sub_cycleGraph`). -/
theorem effectiveResistance_deleteEdges_sub_bounds {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    4 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 2)) ≤
        (G.deleteEdges {s(a, b)}).effectiveResistance 1 a b - G.effectiveResistance 1 a b ∧
      (G.deleteEdges {s(a, b)}).effectiveResistance 1 a b - G.effectiveResistance 1 a b ≤
        ((Fintype.card V : ℝ) - 1) ^ 2 / (Fintype.card V : ℝ) := by
  have hn : 3 ≤ Fintype.card V := three_le_card_of_adj_of_not_isBridge hab hnb
  have hn_real : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hn2 : (Fintype.card V : ℝ) - 2 ≠ 0 := by linarith
  obtain ⟨hR_pos, hR_lt1⟩ := effectiveResistance_lt_one_of_adj_of_not_isBridge hab hnb
  have hR_lo : (2 : ℝ) / (Fintype.card V : ℝ) ≤ G.effectiveResistance 1 a b :=
    two_div_card_le_effectiveResistance hab
  have hR_hi : G.effectiveResistance 1 a b ≤
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) :=
    effectiveResistance_le_card_sub_one_div_card hab hnb
  have hlo_nonneg : (0 : ℝ) ≤ 2 / (Fintype.card V : ℝ) := by positivity
  have hhi_lt1 : ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hmono_lo := resistance_sub_mono_on_unit hlo_nonneg hR_lo hR_lt1
  have hmono_hi := resistance_sub_mono_on_unit hR_pos.le hR_hi hhi_lt1
  rw [effectiveResistance_deleteEdges_sub_eq hab hnb]
  refine ⟨le_trans ?_ hmono_lo, le_trans hmono_hi ?_⟩
  · field_simp [hn0, hn2]
    norm_num
  · field_simp [hn0]
    linarith

end ExtremalBounds

/-! ### 4. Concrete Non-Vacuity Witness for Weighted Edge Deletion -/

section NonVacuityWitness

/-- Concrete non-vacuity witness for the weighted edge-deletion resistance formulas
`resistorNetworkDeleteEdge_effectiveResistance_eq` and
`resistorNetworkDeleteEdge_effectiveResistance_sub_eq`: on a non-uniform three-vertex resistor
network with `c(0, 1) = 1` and `c(0, 2) = c(1, 2) = 2`, deleting `s(0, 1)` leaves `0` and `1`
connected in series through `2`, with `R_{01} = 1 / 2`, `R'_{01} = 1`, and
`R'_{01} - R_{01} = 1 / 2`. -/
theorem exists_nonuniform_resistorNetworkDeleteEdge_witness :
    ∃ (N : ResistorNetwork (Fin 3)) (a b : Fin 3),
      a ≠ b ∧
      N.conductance a b = 1 ∧
      (∃ x y : Fin 3, N.conductance x y = 2) ∧
      (resistorNetworkDeleteEdge N a b).supportGraph.Reachable a b ∧
      N.effectiveResistance a b = 1 / 2 ∧
      (resistorNetworkDeleteEdge N a b).effectiveResistance a b = 1 ∧
      (resistorNetworkDeleteEdge N a b).effectiveResistance a b - N.effectiveResistance a b =
        1 / 2 := by
  let N : ResistorNetwork (Fin 3) :=
    { conductance := fun x y ↦ if x = y then 0 else if s(x, y) = s((0 : Fin 3), 1) then 1 else 2
      conductance_nonneg := fun x y ↦ by split_ifs <;> norm_num
      conductance_symm := fun x y ↦ by simp [eq_comm, Sym2.eq_swap]
      conductance_self := fun x ↦ by simp }
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hc01 : N.conductance 0 1 = 1 := by
    change (if (0 : Fin 3) = 1 then 0 else if s((0 : Fin 3), 1) = s(0, 1) then 1 else 2) = 1
    simp
  have hc02 : N.conductance 0 2 = 2 := by
    change (if (0 : Fin 3) = 2 then 0 else if s((0 : Fin 3), 2) = s(0, 1) then 1 else 2) = 2
    have hne : s((0 : Fin 3), 2) ≠ s(0, 1) := by decide
    simp [hne]
  have hreach' : (resistorNetworkDeleteEdge N 0 1).supportGraph.Reachable 0 1 := by
    have h02_ne : s((0 : Fin 3), 2) ≠ s(0, 1) := by decide
    have h21_ne : s((2 : Fin 3), 1) ≠ s(0, 1) := by decide
    have hadj02 : (resistorNetworkDeleteEdge N 0 1).supportGraph.Adj 0 2 := by
      change 0 < (resistorNetworkDeleteEdge N 0 1).conductance 0 2
      rw [resistorNetworkDeleteEdge_conductance_of_ne N h02_ne, hc02]
      norm_num
    have hadj21 : (resistorNetworkDeleteEdge N 0 1).supportGraph.Adj 2 1 := by
      change 0 < (resistorNetworkDeleteEdge N 0 1).conductance 2 1
      rw [resistorNetworkDeleteEdge_conductance_of_ne N h21_ne]
      change (0 : ℝ) < if (2 : Fin 3) = 1 then 0 else if s((2 : Fin 3), 1) = s(0, 1) then 1 else 2
      simp [h21_ne]
    exact (Walk.cons hadj02 (Walk.cons hadj21 Walk.nil)).reachable
  let φ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else if i = 1 then 0 else 1 / 4
  have hφ : N.IsUnitPotential 0 1 φ := by
    intro x
    rw [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three]
    fin_cases x
    · simp only [Fin.zero_eta, Fin.isValue, unitDemand_apply_left h01]
      norm_num [N, φ, Sym2.eq_iff]
    · simp only [Fin.mk_one, Fin.isValue, unitDemand_apply_right h01]
      norm_num [N, φ, Sym2.eq_iff]
    · have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [Fin.reduceFinMk, Fin.isValue, unitDemand_apply_of_ne h20 h21]
      norm_num [N, φ, Sym2.eq_iff]
  have hR : N.effectiveResistance 0 1 = 1 / 2 := by
    rw [ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
    norm_num [φ]
  have hR' : (resistorNetworkDeleteEdge N 0 1).effectiveResistance 0 1 = 1 := by
    rw [(resistorNetworkDeleteEdge_effectiveResistance_eq h01 hc01 hreach').2, hR]
    norm_num
  have hsub : (resistorNetworkDeleteEdge N 0 1).effectiveResistance 0 1 -
      N.effectiveResistance 0 1 = 1 / 2 := by
    rw [resistorNetworkDeleteEdge_effectiveResistance_sub_eq h01 hc01 hreach', hR]
    norm_num
  exact ⟨N, 0, 1, h01, hc01, ⟨0, 2, hc02⟩, hreach', hR, hR', hsub⟩

end NonVacuityWitness

end Papers.arxiv_2104_09706

end
