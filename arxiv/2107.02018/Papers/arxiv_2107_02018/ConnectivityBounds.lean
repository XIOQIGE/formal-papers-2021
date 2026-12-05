module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Finn Stutzenstein, "Spanner
   Approximations in Practice", arXiv:2107.02018, https://arxiv.org/abs/2107.02018. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_02018.Defs

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.SimpleGraph.Spanner.Multiplicative

/-!
# Connectivity Preservation, Edge Lower Bounds, and Size Approximation Ratio

This module formalizes the structural lower bounds and approximation-ratio observations from
Section 2 (`main.tex:147`) and Section 3 (`main.tex:205`) of Chimani and Stutzenstein,
*"Spanner Approximations in Practice"* (`arXiv:2107.02018`):

## Main results

* `reachable_eq_of_isWeightedMultSpanner`, `connected_of_isWeightedMultSpanner`,
  `card_connectedComponent_eq_of_isWeightedMultSpanner`: every multiplicative `α`-spanner
  preserves reachability, connectivity, and the number of connected components.
* `card_sub_card_connectedComponent_le_card_edgeFinset`: any finite simple graph `H` on `n`
  vertices with `c` connected components satisfies `|E(H)| ≥ n - c`.
* `card_sub_components_le_spannerSize_of_isWeightedMultSpanner` (`main.tex:205`): every
  multiplicative `α`-spanner of a graph `G` with `n` vertices and `c` components has at least
  `n - c` edges, justifying the corrected Elkin–Neiman feasibility check.
* `card_sub_one_le_spannerSize_of_connected` (`main.tex:147`): every multiplicative `α`-spanner
  of a connected graph on `n` vertices has at least `n - 1` edges.
* `exists_disconnected_spanner_size_lt_card_sub_one` (`main.tex:205`): explicit disconnected
  graph witness on `Fin 4` with `c = 2` components whose valid spanner has `2 = n - c < n - 1`
  edges, showing Elkin–Neiman's `|E'| ≥ n - 1` check fails for disconnected graphs.
* `exists_isMultSpanner_approx_ratio` (`main.tex:147`): combining Althöfer et al.'s
  `n · (n^{1/k} + 1)` edge upper bound (`PaperLib.Combinatorics.SimpleGraph.Spanner.Multiplicative`)
  with the `n - 1` lower bound yields an `O(n^{1/k})` size-approximation ratio on connected graphs.
* `one_le_spannerLightness_of_connected` (`main.tex:106`): every spanner of a connected
  positive-weighted graph has lightness at least `1`.
-/

public section

namespace Papers.arxiv_2107_02018

open SimpleGraph

/-! ### Component preservation -/

section ComponentPreservation

variable {V : Type*}

/-- Every weighted multiplicative `α`-spanner has the exact same reachability relation as `G`. -/
theorem reachable_eq_of_isWeightedMultSpanner {G H : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ}
    (h : IsWeightedMultSpanner G w α H) : H.Reachable = G.Reachable := by
  ext u v
  exact ⟨fun hr ↦ hr.mono h.le, fun hr ↦ h.reachable hr⟩

/-- Every unweighted multiplicative `α`-spanner has the exact same reachability relation as `G`. -/
theorem reachable_eq_of_isUnweightedMultSpanner {G H : SimpleGraph V} {α : ℝ}
    (h : IsUnweightedMultSpanner G α H) : H.Reachable = G.Reachable := by
  ext u v
  exact ⟨fun hr ↦ hr.mono h.1, fun hr ↦ (h.2 u v hr).1⟩

/-- Every weighted multiplicative `α`-spanner of a connected graph is connected (`main.tex:147`). -/
theorem connected_of_isWeightedMultSpanner {G H : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ}
    (hG : G.Connected) (h : IsWeightedMultSpanner G w α H) : H.Connected :=
  have : Nonempty V := hG.nonempty
  ⟨fun u v ↦ h.reachable (hG u v)⟩

/-- Every unweighted multiplicative `α`-spanner of a connected graph is connected
(`main.tex:147`). -/
theorem connected_of_isUnweightedMultSpanner {G H : SimpleGraph V} {α : ℝ}
    (hG : G.Connected) (h : IsUnweightedMultSpanner G α H) : H.Connected :=
  have : Nonempty V := hG.nonempty
  ⟨fun u v ↦ (h.2 u v (hG u v)).1⟩

/-- Graphs with the same reachability relation have equivalent types of connected components. -/
def connectedComponentEquivOfReachableEq {G H : SimpleGraph V}
    (hr : H.Reachable = G.Reachable) :
    H.ConnectedComponent ≃ G.ConnectedComponent where
  toFun := Quot.lift G.connectedComponentMk fun _ _ hab ↦
    Quot.sound (hr ▸ hab)
  invFun := Quot.lift H.connectedComponentMk fun _ _ hab ↦
    Quot.sound (hr.symm ▸ hab)
  left_inv c := by
    induction c using Quot.ind with
    | _ v => rfl
  right_inv c := by
    induction c using Quot.ind with
    | _ v => rfl

/-- Any weighted multiplicative `α`-spanner preserves the number of connected components. -/
theorem card_connectedComponent_eq_of_isWeightedMultSpanner
    {G H : SimpleGraph V} [Fintype G.ConnectedComponent] [Fintype H.ConnectedComponent]
    {w : Sym2 V → ℝ} {α : ℝ} (h : IsWeightedMultSpanner G w α H) :
    Fintype.card H.ConnectedComponent = Fintype.card G.ConnectedComponent :=
  Fintype.card_congr (connectedComponentEquivOfReachableEq
    (reachable_eq_of_isWeightedMultSpanner h))

/-- Any unweighted multiplicative `α`-spanner preserves the number of connected components. -/
theorem card_connectedComponent_eq_of_isUnweightedMultSpanner
    {G H : SimpleGraph V} [Fintype G.ConnectedComponent] [Fintype H.ConnectedComponent]
    {α : ℝ} (h : IsUnweightedMultSpanner G α H) :
    Fintype.card H.ConnectedComponent = Fintype.card G.ConnectedComponent :=
  Fintype.card_congr (connectedComponentEquivOfReachableEq
    (reachable_eq_of_isUnweightedMultSpanner h))

end ComponentPreservation

/-! ### General edge-component lower bound (`|E(H)| ≥ n - c`) -/

section EdgeComponentLowerBound

variable {V : Type*}

private lemma walk_reachable_deleteEdge_or_endpoints {H : SimpleGraph V} {u v : V} :
    ∀ {x y : V}, H.Walk x y →
      (H.deleteEdges {s(u, v)}).Reachable x y ∨
        ((H.deleteEdges {s(u, v)}).Reachable x u ∨ (H.deleteEdges {s(u, v)}).Reachable x v)
  | _, _, .nil => Or.inl .rfl
  | x, _, .cons (v := z) hxz q => by
    by_cases hmem : s(x, z) = s(u, v)
    · rcases Sym2.eq_iff.mp hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inr (Or.inl .rfl)
      · exact Or.inr (Or.inr .rfl)
    · have hadj' : (H.deleteEdges {s(u, v)}).Adj x z := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hxz, by simpa using hmem⟩
      rcases walk_reachable_deleteEdge_or_endpoints q with hq | hqu | hqv
      · exact Or.inl (hadj'.reachable.trans hq)
      · exact Or.inr (Or.inl (hadj'.reachable.trans hqu))
      · exact Or.inr (Or.inr (hadj'.reachable.trans hqv))

private lemma card_connectedComponent_deleteEdge_le
    (H : SimpleGraph V) {u v : V}
    [Fintype H.ConnectedComponent] [Fintype (H.deleteEdges {s(u, v)}).ConnectedComponent] :
    Fintype.card (H.deleteEdges {s(u, v)}).ConnectedComponent ≤
      Fintype.card H.ConnectedComponent + 1 := by
  classical
  let φ : (H.deleteEdges {s(u, v)}).ConnectedComponent → H.ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE (H.deleteEdges_le {s(u, v)}))
  let cu : (H.deleteEdges {s(u, v)}).ConnectedComponent :=
    (H.deleteEdges {s(u, v)}).connectedComponentMk u
  let cv : (H.deleteEdges {s(u, v)}).ConnectedComponent :=
    (H.deleteEdges {s(u, v)}).connectedComponentMk v
  have hinj : Set.InjOn φ
      ((Finset.univ.erase cu : Finset (H.deleteEdges {s(u, v)}).ConnectedComponent) : Set _) := by
    intro a ha b hb hφ
    have ha_ne : a ≠ cu := (Finset.mem_erase.mp ha).1
    have hb_ne : b ≠ cu := (Finset.mem_erase.mp hb).1
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        have hxy : H.Reachable x y := ConnectedComponent.exact hφ
        obtain ⟨p⟩ := hxy
        rcases walk_reachable_deleteEdge_or_endpoints (u := u) (v := v) p with
          hxy' | hxu' | hxv'
        · exact ConnectedComponent.sound hxy'
        · exact absurd (ConnectedComponent.sound hxu') ha_ne
        · have hyx : H.Reachable y x := (ConnectedComponent.exact hφ).symm
          obtain ⟨q⟩ := hyx
          rcases walk_reachable_deleteEdge_or_endpoints (u := u) (v := v) q with
            hyx' | hyu' | hyv'
          · exact ConnectedComponent.sound hyx'.symm
          · exact absurd (ConnectedComponent.sound hyu') hb_ne
          · exact (ConnectedComponent.sound hxv').trans (ConnectedComponent.sound hyv').symm
  have hcard_le : (Finset.univ.erase cu).card ≤ Fintype.card H.ConnectedComponent := by
    calc (Finset.univ.erase cu).card
        = ((Finset.univ.erase cu).image φ).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset H.ConnectedComponent).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card H.ConnectedComponent := Finset.card_univ
  have herase : (Finset.univ.erase cu).card + 1 =
      Fintype.card (H.deleteEdges {s(u, v)}).ConnectedComponent := by
    rw [Finset.card_erase_add_one (Finset.mem_univ cu), Finset.card_univ]
  omega

private lemma finite_connectedComponent [Finite V] (K : SimpleGraph V) :
    Finite K.ConnectedComponent :=
  Finite.of_surjective K.connectedComponentMk Quot.exists_rep

/-- Every finite simple graph `H` on `n` vertices with `c` connected components satisfies
`n ≤ |E(H)| + c` (equivalently `|E(H)| ≥ n - c`). -/
theorem card_sub_card_connectedComponent_le_card_edgeFinset [Fintype V]
    (H : SimpleGraph V) [Fintype H.edgeSet] [Fintype H.ConnectedComponent] :
    Fintype.card V - Fintype.card H.ConnectedComponent ≤ H.edgeFinset.card := by
  classical
  suffices h : ∀ k : ℕ, ∀ (K : SimpleGraph V) [Fintype K.edgeSet] [Fintype K.ConnectedComponent],
      K.edgeFinset.card = k → Fintype.card V ≤ k + Fintype.card K.ConnectedComponent by
    have := h H.edgeFinset.card H rfl
    omega
  intro k
  induction k with
  | zero =>
    intro K _ _ hcard
    have hbot : K = ⊥ := by
      ext x y
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hpos : 0 < K.edgeFinset.card :=
        Finset.card_pos.mpr ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hadj⟩
      omega
    have heq : Fintype.card K.ConnectedComponent = Fintype.card V := by
      refine Fintype.card_congr ?_
      exact
        { toFun := Quot.lift id fun a b hab ↦ by
            rw [hbot] at hab
            obtain ⟨p⟩ := hab
            cases p with
            | nil => rfl
            | cons h _ => exact h.elim
          invFun := K.connectedComponentMk
          left_inv := fun c ↦ by
            induction c using Quot.ind with
            | _ v => rfl
          right_inv := fun v ↦ rfl }
    omega
  | succ k ih =>
    intro K _ _ hcard
    have hne : K.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      let : Fintype (K.deleteEdges {s(u, v)}).ConnectedComponent :=
        @Fintype.ofFinite _ (finite_connectedComponent (K.deleteEdges {s(u, v)}))
      have hK'_edges : (K.deleteEdges {s(u, v)}).edgeFinset = K.edgeFinset.erase s(u, v) := by
        ext f
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
      have hK'_card : (K.deleteEdges {s(u, v)}).edgeFinset.card = k := by
        rw [hK'_edges, Finset.card_erase_of_mem he, hcard]
        omega
      have hIH := ih (K.deleteEdges {s(u, v)}) hK'_card
      have hstep := card_connectedComponent_deleteEdge_le K (u := u) (v := v)
      omega

/-- **Corrected component lower bound (`main.tex:205`)**: every weighted multiplicative `α`-spanner
`H` of a finite graph `G` with `n` vertices and `c` connected components satisfies
`|E(H)| ≥ n - c`. -/
theorem card_sub_components_le_spannerSize_of_isWeightedMultSpanner [Fintype V]
    {G H : SimpleGraph V} [Fintype G.ConnectedComponent] {w : Sym2 V → ℝ} {α : ℝ}
    (h : IsWeightedMultSpanner G w α H) :
    Fintype.card V - Fintype.card G.ConnectedComponent ≤ spannerSize H := by
  classical
  let : Fintype H.ConnectedComponent := @Fintype.ofFinite _ (finite_connectedComponent H)
  rw [spannerSize_eq_card_edgeFinset, ← card_connectedComponent_eq_of_isWeightedMultSpanner h]
  exact card_sub_card_connectedComponent_le_card_edgeFinset H

/-- **Corrected component lower bound (`main.tex:205`)** for unweighted multiplicative `α`-spanners:
every unweighted `α`-spanner `H` of `G` satisfies `|E(H)| ≥ n - c`. -/
theorem card_sub_components_le_spannerSize_of_isUnweightedMultSpanner [Fintype V]
    {G H : SimpleGraph V} [Fintype G.ConnectedComponent] {α : ℝ}
    (h : IsUnweightedMultSpanner G α H) :
    Fintype.card V - Fintype.card G.ConnectedComponent ≤ spannerSize H := by
  classical
  let : Fintype H.ConnectedComponent := @Fintype.ofFinite _ (finite_connectedComponent H)
  rw [spannerSize_eq_card_edgeFinset, ← card_connectedComponent_eq_of_isUnweightedMultSpanner h]
  exact card_sub_card_connectedComponent_le_card_edgeFinset H

/-- For a connected graph `G`, `Fintype.card G.ConnectedComponent = 1`. -/
theorem card_connectedComponent_eq_one_of_connected {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] (hG : G.Connected) :
    Fintype.card G.ConnectedComponent = 1 := by
  let : Unique G.ConnectedComponent :=
    { default := G.connectedComponentMk hG.nonempty.some
      uniq := fun c ↦ by
        induction c using Quot.ind with
        | _ v => exact ConnectedComponent.sound (hG v _) }
  exact Fintype.card_unique

/-- **Connected spanner edge lower bound (`main.tex:147`)**: every weighted multiplicative
`α`-spanner `H` of a connected finite graph `G` on `n` vertices has at least `n - 1` edges. -/
theorem card_sub_one_le_spannerSize_of_connected [Fintype V]
    {G H : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ}
    (hG : G.Connected) (h : IsWeightedMultSpanner G w α H) :
    Fintype.card V - 1 ≤ spannerSize H := by
  classical
  let : Fintype G.ConnectedComponent := @Fintype.ofFinite _ (finite_connectedComponent G)
  have hc := card_connectedComponent_eq_one_of_connected hG
  simpa only [hc] using card_sub_components_le_spannerSize_of_isWeightedMultSpanner h

/-- **Connected spanner edge lower bound (`main.tex:147`)** for unweighted multiplicative
`α`-spanners: every unweighted `α`-spanner `H` of connected `G` has at least `n - 1` edges. -/
theorem card_sub_one_le_spannerSize_of_connected_unweighted [Fintype V]
    {G H : SimpleGraph V} {α : ℝ}
    (hG : G.Connected) (h : IsUnweightedMultSpanner G α H) :
    Fintype.card V - 1 ≤ spannerSize H := by
  classical
  let : Fintype G.ConnectedComponent := @Fintype.ofFinite _ (finite_connectedComponent G)
  have hc := card_connectedComponent_eq_one_of_connected hG
  simpa only [hc] using card_sub_components_le_spannerSize_of_isUnweightedMultSpanner h

/-- **Disconnected-graph witness refuting Elkin–Neiman's `|E'| ≥ n - 1` check (`main.tex:205`)**:
on `Fin 4`, the graph `G` consisting of two disjoint edges `s(0, 1)` and `s(2, 3)` has `n = 4`
vertices and `c = 2` connected components, and admits an `α`-spanner `H = G` (for every `α ≥ 1`)
with `|E(H)| = 2 = n - c < n - 1 = 3`. -/
theorem exists_disconnected_spanner_size_lt_card_sub_one :
    ∃ (G H : SimpleGraph (Fin 4)),
      G ≠ ⊥ ∧
      (∀ [Fintype G.ConnectedComponent], Fintype.card G.ConnectedComponent = 2) ∧
      (∀ α : ℝ, 1 ≤ α → IsUnweightedMultSpanner G α H) ∧
      spannerSize H = 2 ∧
      spannerSize H < Fintype.card (Fin 4) - 1 := by
  classical
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3)}
  have hG_edges : G.edgeFinset = {s(0, 1), s(2, 3)} := by
    ext e
    simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl) <;> refine ⟨by simp, by decide⟩
  refine ⟨G, G, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbot
    have h01 : G.Adj 0 1 := by simp [G]
    rw [hbot] at h01
    exact h01
  · intro instF
    have hreach : ∀ a b : Fin 4, G.Reachable a b ↔
        ((a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1)) ∨ ((a = 2 ∨ a = 3) ∧ (b = 2 ∨ b = 3)) := by
      have h01 : G.Adj 0 1 := by simp [G]
      have h23 : G.Adj 2 3 := by simp [G]
      have hpart : ∀ x y : Fin 4, G.Adj x y →
          ((x = 0 ∨ x = 1) ↔ (y = 0 ∨ y = 1)) := by
        intro x y hxy
        simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff, Sym2.eq_iff] at hxy
        rcases hxy.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
      have hwalk_part : ∀ {x y : Fin 4}, G.Walk x y →
          ((x = 0 ∨ x = 1) ↔ (y = 0 ∨ y = 1)) := by
        intro x y p
        induction p with
        | nil => rfl
        | cons hadj _ ih => exact (hpart _ _ hadj).trans ih
      intro a b
      constructor
      · rintro ⟨p⟩
        have hp := hwalk_part p
        fin_cases a <;> fin_cases b <;> simp_all
      · intro h
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact .rfl
          · exact h01.reachable
          · exact h01.symm.reachable
          · exact .rfl
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact .rfl
          · exact h23.reachable
          · exact h23.symm.reachable
          · exact .rfl
    have heq : G.ConnectedComponent ≃ Bool :=
      { toFun := Quot.lift (fun v : Fin 4 ↦ decide (v = 0 ∨ v = 1)) fun a b hab ↦ by
          have hr := (hreach a b).mp hab
          fin_cases a <;> fin_cases b <;> simp_all
        invFun := fun b ↦ if b then G.connectedComponentMk 0 else G.connectedComponentMk 2
        left_inv := fun c ↦ by
          induction c using Quot.ind with
          | _ v =>
            fin_cases v <;>
              exact (ConnectedComponent.sound ((hreach _ _).mpr (by decide))).symm
        right_inv := fun b ↦ by cases b <;> rfl }
    rw [Fintype.card_congr heq]
    rfl
  · intro α hα
    rw [← isWeightedMultSpanner_const_one_iff]
    exact isWeightedMultSpanner_self G (fun _ _ _ ↦ zero_le_one) hα
  · rw [spannerSize_eq_card_edgeFinset, hG_edges]
    decide
  · rw [spannerSize_eq_card_edgeFinset, hG_edges]
    decide

end EdgeComponentLowerBound

/-! ### Approximation ratio (`main.tex:147`) and lightness lower bound (`main.tex:106`) -/

section ApproxRatioAndLightness

variable {V : Type*}

/-- **Greedy `O(n^{1/k})` size-approximation ratio on connected graphs (`main.tex:147`)**:
combining Althöfer et al.'s `n · (n^{1/k} + 1)` edge upper bound with the connected-spanner
lower bound `|E(H*)| ≥ n - 1` yields a `(2k - 1)`-spanner `H` with
`|E(H)| / |E(H*)| ≤ 4 · n^{1/k}` relative to every `(2k - 1)`-spanner `H*` of `G` for `n ≥ 2`. -/
theorem exists_isMultSpanner_approx_ratio [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ H : SimpleGraph V,
      IsUnweightedMultSpanner G (2 * (k : ℝ) - 1) H ∧
      ∀ H' : SimpleGraph V, IsUnweightedMultSpanner G (2 * (k : ℝ) - 1) H' →
        (spannerSize H : ℝ) / (spannerSize H' : ℝ) ≤
          4 * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  classical
  obtain ⟨H, hHspan, _, hHcard⟩ := G.exists_isMultSpanner_card_le hk
  refine ⟨H, hHspan, fun H' hH' ↦ ?_⟩
  have hn_ge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
  have hH'lb_nat : Fintype.card V - 1 ≤ spannerSize H' :=
    card_sub_one_le_spannerSize_of_connected_unweighted hG hH'
  have hH'lb : (Fintype.card V : ℝ) - 1 ≤ (spannerSize H' : ℝ) := by
    have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    rw [← hsub]
    exact_mod_cast hH'lb_nat
  have hH'pos : (0 : ℝ) < (spannerSize H' : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  have hHsize : (spannerSize H : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) + 1) := by
    rw [spannerSize_eq_card_edgeFinset]
    exact hHcard
  rw [div_le_iff₀ hH'pos]
  have h2n : (Fintype.card V : ℝ) ≤ 2 * (spannerSize H' : ℝ) := by linarith
  calc (spannerSize H : ℝ)
      ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) + 1) := hHsize
    _ ≤ (Fintype.card V : ℝ) * (2 * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
        nlinarith
    _ ≤ (2 * (spannerSize H' : ℝ)) * (2 * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
        have hpos2 : 0 ≤ 2 * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by positivity
        exact mul_le_mul_of_nonneg_right h2n hpos2
    _ = 4 * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (spannerSize H' : ℝ) := by ring

/-- Every weighted multiplicative `α`-spanner of a finite connected positive-weighted graph
has total weight at least `W(MST(G))` and lightness `ℓ(H) ≥ 1` (`main.tex:106`). -/
theorem one_le_spannerLightness_of_connected [Fintype V] {G H : SimpleGraph V}
    {w : Sym2 V → ℝ} {α : ℝ} (hG : G.Connected)
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) (hV : 2 ≤ Fintype.card V)
    (h : IsWeightedMultSpanner G w α H) :
    mstWeight G w ≤ H.edgeWeightSum w ∧ 1 ≤ spannerLightness G H w := by
  classical
  have hHconn : H.Connected := connected_of_isWeightedMultSpanner hG h
  obtain ⟨T, hT⟩ := H.exists_isMST hHconn w
  have hTG : G.IsSpanningTree T := ⟨hT.1.1.trans h.le, hT.1.2⟩
  obtain ⟨T₀, hT₀, hT₀eq⟩ := exists_isMST_edgeWeightSum_eq hG w
  have hmst_le_T : mstWeight G w ≤ T.edgeWeightSum w := by
    rw [← hT₀eq]
    exact hT₀.2 T hTG
  have hT_le_H : T.edgeWeightSum w ≤ H.edgeWeightSum w := by
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e he _ ↦ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hT.1.1 he
    · rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b => exact (hw (h.le he)).le
  have hmst_le_H : mstWeight G w ≤ H.edgeWeightSum w := hmst_le_T.trans hT_le_H
  refine ⟨hmst_le_H, (one_le_spannerLightness_iff (mstWeight_pos hG hw hV)).mpr hmst_le_H⟩

end ApproxRatioAndLightness

end Papers.arxiv_2107_02018
