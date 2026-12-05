module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci and Jean Paul Zerafa,
   "On two graph isomorphism problems", arXiv:2111.05725 (arXiv:2111.05725v1),
   https://arxiv.org/abs/2111.05725. Original paper copyright (c) 2021 John Baptist Gauci and
   Jean Paul Zerafa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2111_05725.Defs
public import Papers.arxiv_2111_05725.FourCyclesBase
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Spanning Two-Factors and Four-Cycle Counts on Accordion and Quartic Circulant Graphs

Spanning factor decompositions, connected-component counts, and exact edge and vertex 4-cycle
multiplicities (`c4OnEdge`, `c4AtVert`) for accordion graphs $A[n, k]$ and quartic circulant
graphs $\mathrm{Ci}[m, \{a, b\}]$ following Gauci and Zerafa (`arXiv:2111.05725v1`).

## Main declarations

- `singleJumpCirculant`, `accordionCycleSubgraph`, `accordionSpokeSubgraph`, and their
  `IsEdgeFactorDecomp`, `HasAlternatingSquares`, and `ConnectedComponent` cardinality theorems.
- Exact `c4OnEdge` and `c4AtVert` formulas for `accordionGraph n k` and `quarticCirculant m a b`.

## Source correspondence

- ``, ``, ``,
  ``, ``.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_05725

open SimpleGraph

section CombinatorialHelpers
variable {V : Type*}

private lemma c4OnEdge_of_three_by_three [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w₁ w₂ w₃ z₁ z₂ z₃ : V}
    (hw_dist : w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃) (hz_dist : z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃)
    (hW : ∀ w, (G.Adj v w ∧ w ≠ u) ↔ w = w₁ ∨ w = w₂ ∨ w = w₃)
    (hZ : ∀ z, (G.Adj u z ∧ z ≠ v) ↔ z = z₁ ∨ z = z₂ ∨ z = z₃) :
    c4OnEdge G u v =
      (if G.Adj w₁ z₁ then 1 else 0) + (if G.Adj w₁ z₂ then 1 else 0) +
      (if G.Adj w₁ z₃ then 1 else 0) + (if G.Adj w₂ z₁ then 1 else 0) +
      (if G.Adj w₂ z₂ then 1 else 0) + (if G.Adj w₂ z₃ then 1 else 0) +
      (if G.Adj w₃ z₁ then 1 else 0) + (if G.Adj w₃ z₂ then 1 else 0) +
      (if G.Adj w₃ z₃ then 1 else 0) := by
  let W : Finset V := {w₁, w₂, w₃}; let Z : Finset V := {z₁, z₂, z₃}
  have hPairs : c4Pairs G u v = (W ×ˢ Z).filter (fun p ↦ G.Adj p.1 p.2) := by
    ext ⟨w, z⟩; simp only [mem_c4Pairs, Finset.mem_filter, Finset.mem_product, W, Z,
      Finset.mem_insert, Finset.mem_singleton, ← hW, ← hZ]
    exact ⟨fun ⟨h1, h2, h3, h4, _, h6⟩ ↦ ⟨⟨⟨h1, h2⟩, ⟨h6.symm, h4⟩⟩, h3⟩,
      fun ⟨⟨⟨h1, h2⟩, ⟨h6, h4⟩⟩, h3⟩ ↦ ⟨h1, h2, h3, h4, (G.ne_of_adj h6).symm, h6.symm⟩⟩
  have hw1 : w₁ ∉ ({w₂, w₃} : Finset V) := by simp [hw_dist.1, hw_dist.2.1]
  have hw2 : w₂ ∉ ({w₃} : Finset V) := Finset.notMem_singleton.mpr hw_dist.2.2
  have hz1 : z₁ ∉ ({z₂, z₃} : Finset V) := by simp [hz_dist.1, hz_dist.2.1]
  have hz2 : z₂ ∉ ({z₃} : Finset V) := Finset.notMem_singleton.mpr hz_dist.2.2
  rw [c4OnEdge_def, hPairs, Finset.card_filter, Finset.sum_product]
  simp only [W, Z, Finset.sum_insert hw1, Finset.sum_insert hw2, Finset.sum_insert hz1,
    Finset.sum_insert hz2, Finset.sum_singleton]; ac_rfl

private lemma c4AtVert_of_isRegularOfDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d c : ℕ} (hreg : G.IsRegularOfDegree d) (u : V)
    (hc : ∀ v, G.Adj u v → c4OnEdge G u v = c) : c4AtVert G u = d * c := by
  rw [c4AtVert_def, Finset.sum_congr rfl (fun v hv ↦ hc v ((mem_neighborFinset G u v).mp hv)),
    Finset.sum_const, card_neighborFinset_eq_degree, hreg u, smul_eq_mul]

private lemma c4AtVert_of_hasAlternatingSquares_four [Fintype V] [DecidableEq V]
    {G G₁ G₂ : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hAlt : HasAlternatingSquares G G₁ G₂) (u : V) {c₁ c₂ : ℕ}
    (hc₁ : ∀ v, G₁.Adj u v → c4OnEdge G u v = c₁)
    (hc₂ : ∀ v, G₂.Adj u v → c4OnEdge G u v = c₂) : c4AtVert G u = 2 * c₁ + 2 * c₂ := by
  classical
  obtain ⟨hD, hdeg₁, hdeg₂, _⟩ := hasAlternatingSquares_iff.mp hAlt
  obtain ⟨hsup, hdisj⟩ := isEdgeFactorDecomp_iff.mp hD
  have hunion : G.neighborFinset u = G₁.neighborFinset u ∪ G₂.neighborFinset u := by
    ext v; simp only [mem_neighborFinset, Finset.mem_union, hsup u v]
  have hdisj_fin : Disjoint (G₁.neighborFinset u) (G₂.neighborFinset u) :=
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hdisj u v ⟨(mem_neighborFinset G₁ u v).mp hv₁, (mem_neighborFinset G₂ u v).mp hv₂⟩
  have hge {H : SimpleGraph V} [DecidableRel H.Adj]
      (hex : ∃ x₁ x₂, x₁ ≠ x₂ ∧ H.Adj u x₁ ∧ H.Adj u x₂) : 2 ≤ (H.neighborFinset u).card := by
    obtain ⟨x₁, x₂, hne, hx₁, hx₂⟩ := hex
    have hsub : ({x₁, x₂} : Finset V) ⊆ H.neighborFinset u := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h ↦ (mem_neighborFinset H u x).mpr (h ▸ hx₁))
        (fun h ↦ (mem_neighborFinset H u x).mpr (h ▸ hx₂))
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  have hle1 := hge (hdeg₁ u); have hle2 := hge (hdeg₂ u)
  have htot : (G.neighborFinset u).card = 4 := by rw [card_neighborFinset_eq_degree, hreg u]
  rw [hunion, Finset.card_union_of_disjoint hdisj_fin] at htot
  rw [c4AtVert_def, hunion, Finset.sum_union hdisj_fin,
    Finset.sum_congr rfl (fun v hv ↦ hc₁ v ((mem_neighborFinset G₁ u v).mp hv)),
    Finset.sum_congr rfl (fun v hv ↦ hc₂ v ((mem_neighborFinset G₂ u v).mp hv)),
    Finset.sum_const, Finset.sum_const, show (G₁.neighborFinset u).card = 2 by omega,
    show (G₂.neighborFinset u).card = 2 by omega, smul_eq_mul, smul_eq_mul]
end CombinatorialHelpers

/-! ### Single-jump circulant factors and component counts -/

private lemma zmod_natCast_ne_zero {m a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < m) : (a : ZMod m) ≠ 0 :=
  fun h0 ↦ absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a m).mp h0)) (by omega)
private lemma jumps_distinct_zmod {m a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ham : 2 * a < m) (hbm : 2 * b < m) :
    (a : ZMod m) ≠ 0 ∧ (b : ZMod m) ≠ 0 ∧ (a : ZMod m) ≠ -(a : ZMod m) ∧
      (b : ZMod m) ≠ -(b : ZMod m) ∧ (a : ZMod m) ≠ (b : ZMod m) ∧
      (a : ZMod m) ≠ -(b : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨zmod_natCast_ne_zero ha (by omega), zmod_natCast_ne_zero hb (by omega),
    fun h ↦ zmod_natCast_ne_zero (m := m) (a := 2 * a) (by omega) ham
      (by push_cast; linear_combination h),
    fun h ↦ zmod_natCast_ne_zero (m := m) (a := 2 * b) (by omega) hbm
      (by push_cast; linear_combination h),
    fun h ↦ hab (by rw [← ZMod.val_natCast_of_lt (n := m) (by omega : a < m),
      ← ZMod.val_natCast_of_lt (n := m) (by omega : b < m), h]),
    fun h ↦ zmod_natCast_ne_zero (m := m) (a := a + b) (by omega) (by omega)
      (by push_cast; linear_combination h)⟩

/-- The circulant graph on `ZMod m` generated by the single jump `{(a : ZMod m)}`. -/
def singleJumpCirculant (m a : ℕ) : SimpleGraph (ZMod m) :=
  SimpleGraph.circulantGraph {(a : ZMod m)}
/-- Explicit unfolding equation for `singleJumpCirculant`. -/
theorem singleJumpCirculant_def (m a : ℕ) :
    singleJumpCirculant m a = SimpleGraph.circulantGraph {(a : ZMod m)} := by rfl
@[simp, grind =] theorem singleJumpCirculant_adj {m a : ℕ} {x y : ZMod m} :
    (singleJumpCirculant m a).Adj x y ↔
      x ≠ y ∧ (x - y = (a : ZMod m) ∨ y - x = (a : ZMod m)) := by
  simp only [singleJumpCirculant, circulantGraph_adj, Set.mem_singleton_iff]
/-- Adjacency in `singleJumpCirculant m a` is decidable for all `m a : ℕ`. -/
instance instDecidableRelSingleJumpCirculantAdj (m a : ℕ) :
    DecidableRel (singleJumpCirculant m a).Adj :=
  fun _ _ ↦ decidable_of_iff' _ singleJumpCirculant_adj

private lemma singleJumpCirculant_adj_add {m a : ℕ} (ha0 : (a : ZMod m) ≠ 0) (u : ZMod m) :
    (singleJumpCirculant m a).Adj u (u + (a : ZMod m)) ∧
      (singleJumpCirculant m a).Adj u (u - (a : ZMod m)) :=
  ⟨singleJumpCirculant_adj.mpr ⟨fun h ↦ ha0 (by linear_combination -h),
    Or.inr (add_sub_cancel_left u _)⟩,
   singleJumpCirculant_adj.mpr ⟨fun h ↦ ha0 (by linear_combination h),
    Or.inl (sub_sub_cancel u _)⟩⟩

/-- Edge-disjoint decomposition of `quarticCirculant m a b` into its two single-jump factors. -/
theorem isEdgeFactorDecomp_quarticCirculant {m a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ham : 2 * a < m) (hbm : 2 * b < m) :
    IsEdgeFactorDecomp (quarticCirculant m a b)
      (singleJumpCirculant m a) (singleJumpCirculant m b) := by
  obtain ⟨_, _, _, _, hab_z, hanb_z⟩ := jumps_distinct_zmod ha hb hab ham hbm
  rw [isEdgeFactorDecomp_iff]
  refine ⟨fun u v ↦ by simp only [quarticCirculant_adj, singleJumpCirculant_adj]; tauto,
    fun u v ⟨h1, h2⟩ ↦ ?_⟩
  rcases (singleJumpCirculant_adj.mp h1).2 with h1' | h1' <;>
    rcases (singleJumpCirculant_adj.mp h2).2 with h2' | h2'
  · exact hab_z (h1'.symm.trans h2')
  · exact hanb_z (by linear_combination -h1' - h2')
  · exact hanb_z (by linear_combination -h1' - h2')
  · exact hab_z (h1'.symm.trans h2')

/-- Alternating-square two-factor structure on `quarticCirculant m a b`. -/
theorem hasAlternatingSquares_quarticCirculant {m a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ham : 2 * a < m) (hbm : 2 * b < m) :
    HasAlternatingSquares (quarticCirculant m a b)
      (singleJumpCirculant m a) (singleJumpCirculant m b) := by
  obtain ⟨ha0, hb0, ha2, hb2, _, _⟩ := jumps_distinct_zmod ha hb hab ham hbm
  rw [hasAlternatingSquares_iff]; refine ⟨isEdgeFactorDecomp_quarticCirculant ha hb hab ham hbm,
    fun u ↦ ⟨u + (a : ZMod m), u - (a : ZMod m), fun h ↦ ha2 (by linear_combination h),
      (singleJumpCirculant_adj_add ha0 u).1, (singleJumpCirculant_adj_add ha0 u).2⟩,
    fun u ↦ ⟨u + (b : ZMod m), u - (b : ZMod m), fun h ↦ hb2 (by linear_combination h),
      (singleJumpCirculant_adj_add hb0 u).1, (singleJumpCirculant_adj_add hb0 u).2⟩,
    fun u v w huv huw ↦ ⟨v + w - u, ?_, ?_⟩⟩ <;> rw [singleJumpCirculant_adj] at huv huw ⊢
  · refine ⟨fun h ↦ huw.1 (by linear_combination h), ?_⟩
    rw [show v - (v + w - u) = u - w by abel, show v + w - u - v = w - u by abel]; exact huw.2
  · refine ⟨fun h ↦ huv.1 (by linear_combination h), ?_⟩
    rw [show w - (v + w - u) = u - v by abel, show v + w - u - w = v - u by abel]; exact huv.2

private lemma reachable_zsmul_singleJumpCirculant {m a : ℕ} (ha0 : (a : ZMod m) ≠ 0)
    (z : ℤ) (u : ZMod m) : (singleJumpCirculant m a).Reachable u (u + z • (a : ZMod m)) := by
  have hnat {s : ZMod m} (hs : ∀ v, (singleJumpCirculant m a).Adj v (v + s))
      (t : ℕ) (v : ZMod m) : (singleJumpCirculant m a).Reachable v (v + t • s) := by
    induction t with
    | zero => simp
    | succ t ih => rw [succ_nsmul, ← add_assoc]; exact ih.trans (hs _).reachable
  rcases z with t | t
  · simpa using hnat (fun v ↦ (singleJumpCirculant_adj_add ha0 v).1) t u
  · rw [negSucc_zsmul, ← smul_neg]
    exact hnat (fun v ↦ by simpa [sub_eq_add_neg] using (singleJumpCirculant_adj_add ha0 v).2)
      (t + 1) u

/-- For `1 ≤ m`, `singleJumpCirculant m a` has `Nat.gcd m a` connected components. -/
theorem card_connectedComponent_singleJumpCirculant {m a : ℕ} (hm : 1 ≤ m) :
    Nat.card (singleJumpCirculant m a).ConnectedComponent = Nat.gcd m a := by
  set d := Nat.gcd m a; have : NeZero m := ⟨by omega⟩
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a hm; have : NeZero d := ⟨ne_of_gt hd_pos⟩
  let φ : ZMod m →+* ZMod d := ZMod.castHom (Nat.gcd_dvd_left m a) (ZMod d)
  have hφ_val (z : ZMod m) : (φ z).val = z.val % d := by
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.val_natCast, ZMod.natCast_zmod_val]
  have hφ_a : φ (a : ZMod m) = 0 := by
    rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff a d).mpr (Nat.gcd_dvd_right m a)
  have hwalk {x y : ZMod m} (w : (singleJumpCirculant m a).Walk x y) : x.val % d = y.val % d := by
    rw [← hφ_val x, ← hφ_val y]; refine congrArg ZMod.val ?_
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      rw [← ih]; rcases (singleJumpCirculant_adj.mp hadj).2 with h | h <;>
        (have hm1 := congrArg φ h; simp only [map_sub, hφ_a, sub_eq_zero] at hm1;
         first | exact hm1 | exact hm1.symm)
  have hreach (x : ZMod m) :
      (singleJumpCirculant m a).Reachable ((x.val % d : ℕ) : ZMod m) x := by
    by_cases ha0 : (a : ZMod m) = 0
    · rw [show d = m from Nat.gcd_eq_left ((ZMod.natCast_eq_zero_iff a m).mp ha0),
        Nat.mod_eq_of_lt (ZMod.val_lt x), ZMod.natCast_zmod_val]
    · have hbez : (d : ZMod m) = Nat.gcdB m a • (a : ZMod m) := by
        have h := congrArg (Int.cast : ℤ → ZMod m) (Nat.gcd_eq_gcd_ab m a)
        push_cast at h; rw [ZMod.natCast_self, zero_mul, zero_add] at h
        simpa [zsmul_eq_mul, mul_comm] using h
      set q := x.val / d
      have hr := reachable_zsmul_singleJumpCirculant ha0 ((q : ℤ) * Nat.gcdB m a)
        ((x.val % d : ℕ) : ZMod m)
      rwa [mul_zsmul, ← hbez, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, mul_comm q d,
        ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val] at hr
  let e : (singleJumpCirculant m a).ConnectedComponent ≃ Fin d :=
    { toFun := ConnectedComponent.lift (fun x ↦ ⟨x.val % d, Nat.mod_lt _ hd_pos⟩)
        fun _ _ p _ ↦ Fin.ext (hwalk p)
      invFun := fun r ↦ (singleJumpCirculant m a).connectedComponentMk (r.val : ZMod m)
      left_inv := ConnectedComponent.ind fun x ↦ by
        simp only [ConnectedComponent.lift_mk, ConnectedComponent.eq]; exact hreach x
      right_inv := fun r ↦ by
        have hlt : r.val < m := lt_of_lt_of_le r.isLt (Nat.le_of_dvd hm (Nat.gcd_dvd_left m a))
        ext; simp [ZMod.val_natCast_of_lt hlt, Nat.mod_eq_of_lt r.isLt] }
  rw [Nat.card_congr e, Nat.card_fin]

/-! ### Accordion cycle and spoke spanning subgraphs and component counts -/

/-- Spanning subgraph of `accordionGraph n k` retaining outer and inner `cycleGraph n` edges. -/
def accordionCycleSubgraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj | .inl i, .inl j | .inr i, .inr j => (SimpleGraph.cycleGraph n).Adj i j
      | .inl _, .inr _ | .inr _, .inl _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | j <;> rcases v with i' | j' <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun v ↦ by
    rcases v with i | i <;> exact (SimpleGraph.cycleGraph n).loopless.irrefl i⟩

/-- Explicit characterization of adjacency in `accordionCycleSubgraph n` by vertex cases. -/
theorem accordionCycleSubgraph_def (n : ℕ) (u v : Fin n ⊕ Fin n) :
    (accordionCycleSubgraph n).Adj u v ↔ match u, v with
      | .inl i, .inl j | .inr i, .inr j => (SimpleGraph.cycleGraph n).Adj i j
      | .inl _, .inr _ | .inr _, .inl _ => False := by cases u <;> cases v <;> rfl
@[simp, grind =] theorem accordionCycleSubgraph_adj_inl_inl {n : ℕ} (i j : Fin n) :
    (accordionCycleSubgraph n).Adj (.inl i) (.inl j) ↔
      (SimpleGraph.cycleGraph n).Adj i j := by rfl
@[simp, grind =] theorem accordionCycleSubgraph_adj_inr_inr {n : ℕ} (i j : Fin n) :
    (accordionCycleSubgraph n).Adj (.inr i) (.inr j) ↔
      (SimpleGraph.cycleGraph n).Adj i j := by rfl
@[simp, grind .] theorem accordionCycleSubgraph_adj_inl_inr {n : ℕ} (i j : Fin n) :
    ¬ (accordionCycleSubgraph n).Adj (.inl i) (.inr j) := id
@[simp, grind .] theorem accordionCycleSubgraph_adj_inr_inl {n : ℕ} (j i : Fin n) :
    ¬ (accordionCycleSubgraph n).Adj (.inr j) (.inl i) := id
/-- Adjacency in `accordionCycleSubgraph n` is decidable for all `n : ℕ`. -/
instance instDecidableRelAccordionCycleSubgraphAdj (n : ℕ) :
    DecidableRel (accordionCycleSubgraph n).Adj
  | .inl i, .inl j => decidable_of_iff' _ (accordionCycleSubgraph_adj_inl_inl i j)
  | .inr i, .inr j => decidable_of_iff' _ (accordionCycleSubgraph_adj_inr_inr i j)
  | .inl i, .inr j => isFalse (accordionCycleSubgraph_adj_inl_inr i j)
  | .inr j, .inl i => isFalse (accordionCycleSubgraph_adj_inr_inl j i)

/-- Spanning subgraph of `accordionGraph n k` retaining the vertical and diagonal spokes. -/
def accordionSpokeSubgraph (n k : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj | .inl _, .inl _ | .inr _, .inr _ => False
      | .inl i, .inr j | .inr j, .inl i => j.val = i.val ∨ j.val = (i.val + k) % n
  symm := ⟨fun u v h ↦ by rcases u with i | j <;> rcases v with i' | j' <;> exact h⟩
  loopless := ⟨fun v ↦ by rcases v with i | i <;> exact id⟩

/-- Explicit characterization of adjacency in `accordionSpokeSubgraph n k` by vertex cases. -/
theorem accordionSpokeSubgraph_def (n k : ℕ) (u v : Fin n ⊕ Fin n) :
    (accordionSpokeSubgraph n k).Adj u v ↔ match u, v with
      | .inl _, .inl _ | .inr _, .inr _ => False
      | .inl i, .inr j | .inr j, .inl i => j.val = i.val ∨ j.val = (i.val + k) % n := by
  cases u <;> cases v <;> rfl
@[simp, grind .] theorem accordionSpokeSubgraph_adj_inl_inl {n k : ℕ} (i j : Fin n) :
    ¬ (accordionSpokeSubgraph n k).Adj (.inl i) (.inl j) := id
@[simp, grind .] theorem accordionSpokeSubgraph_adj_inr_inr {n k : ℕ} (i j : Fin n) :
    ¬ (accordionSpokeSubgraph n k).Adj (.inr i) (.inr j) := id
@[simp, grind =] theorem accordionSpokeSubgraph_adj_inl_inr {n k : ℕ} (i j : Fin n) :
    (accordionSpokeSubgraph n k).Adj (.inl i) (.inr j) ↔
      j.val = i.val ∨ j.val = (i.val + k) % n := by rfl
@[simp, grind =] theorem accordionSpokeSubgraph_adj_inr_inl {n k : ℕ} (j i : Fin n) :
    (accordionSpokeSubgraph n k).Adj (.inr j) (.inl i) ↔
      j.val = i.val ∨ j.val = (i.val + k) % n := by rfl
/-- Adjacency in `accordionSpokeSubgraph n k` is decidable for all `n k : ℕ`. -/
instance instDecidableRelAccordionSpokeSubgraphAdj (n k : ℕ) :
    DecidableRel (accordionSpokeSubgraph n k).Adj
  | .inl i, .inl j => isFalse (accordionSpokeSubgraph_adj_inl_inl i j)
  | .inr i, .inr j => isFalse (accordionSpokeSubgraph_adj_inr_inr i j)
  | .inl i, .inr j => decidable_of_iff' _ (accordionSpokeSubgraph_adj_inl_inr i j)
  | .inr j, .inl i => decidable_of_iff' _ (accordionSpokeSubgraph_adj_inr_inl j i)
/-- `accordionGraph n k` is the edge-disjoint union of its cycle and spoke subgraphs. -/
theorem isEdgeFactorDecomp_accordionGraph (n k : ℕ) :
    IsEdgeFactorDecomp (accordionGraph n k)
      (accordionCycleSubgraph n) (accordionSpokeSubgraph n k) := by
  rw [isEdgeFactorDecomp_iff]
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩ <;> (rcases u with i | i <;> rcases v with j | j <;> simp)

/-- Alternating-square two-factor structure on `accordionGraph n k` (`3 ≤ n`, `1 ≤ k ≤ n / 2`). -/
theorem hasAlternatingSquares_accordionGraph {n k : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    HasAlternatingSquares (accordionGraph n k)
      (accordionCycleSubgraph n) (accordionSpokeSubgraph n k) := by
  have hshift (r : ℕ) {i j : Fin n} (h : (SimpleGraph.cycleGraph n).Adj i j) :
      (SimpleGraph.cycleGraph n).Adj ⟨(i.val + r) % n, Nat.mod_lt _ (by omega)⟩
        ⟨(j.val + r) % n, Nat.mod_lt _ (by omega)⟩ := by
    simpa using (accordionRotIso n 0 r).map_rel_iff.mpr ((accordionGraph_adj_inl_inl i j).mpr h)
  have htwo (i : Fin n) : ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧
      (SimpleGraph.cycleGraph n).Adj i j₁ ∧ (SimpleGraph.cycleGraph n).Adj i j₂ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hadj := TauCeti.cycleGraph_adj_add_one (m := m + 3) (by omega) (i - 1)
    rw [sub_add_cancel] at hadj
    refine ⟨i - 1, i + 1, ?_, hadj.symm, TauCeti.cycleGraph_adj_add_one (by omega) i⟩
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]; exact ne_of_beq_false rfl
  have hne {r x : ℕ} (hx : x < n) (hr1 : 1 ≤ r) (hr2 : r < n) : (x + r) % n ≠ x := by
    intro h; by_cases hlt : x + r < n
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  have hsub {x : ℕ} (hx : x < n) : ((x + (n - k)) % n + k) % n = x := by
    rw [Nat.mod_add_mod, show x + (n - k) + k = x + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hx]
  rw [hasAlternatingSquares_iff]
  refine ⟨isEdgeFactorDecomp_accordionGraph n k, ?_, ?_, ?_⟩
  · rintro (i | i) <;> obtain ⟨j₁, j₂, hij, hj₁, hj₂⟩ := htwo i
    · exact ⟨.inl j₁, .inl j₂, Sum.inl_injective.ne hij, hj₁, hj₂⟩
    · exact ⟨.inr j₁, .inr j₂, Sum.inr_injective.ne hij, hj₁, hj₂⟩
  · rintro (i | j)
    · exact ⟨.inr i, .inr ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩,
        Sum.inr_injective.ne (Fin.ne_of_val_ne (hne i.isLt hk1 (by omega)).symm),
        Or.inl rfl, Or.inr rfl⟩
    · exact ⟨.inl j, .inl ⟨(j.val + (n - k)) % n, Nat.mod_lt _ (by omega)⟩,
        Sum.inl_injective.ne (Fin.ne_of_val_ne (hne j.isLt (by omega) (by omega)).symm),
        Or.inl rfl, Or.inr (hsub j.isLt).symm⟩
  · rintro (i | j) (i' | j') (w | w) huv huw <;> try (simp_all; done)
    · rcases huw with hw | hw
      · exact ⟨.inr i', Or.inl rfl, Fin.ext hw ▸ huv⟩
      · have hw_eq : w = ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hw
        exact ⟨.inr ⟨(i'.val + k) % n, Nat.mod_lt _ (by omega)⟩, Or.inr rfl,
          (accordionCycleSubgraph_adj_inr_inr w _).mpr (hw_eq ▸ hshift k huv)⟩
    · rcases huw with hw | hw
      · exact ⟨.inl j', Or.inl rfl, Fin.ext hw.symm ▸ huv⟩
      · have hw_eq : w = ⟨(j.val + (n - k)) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          dsimp; rw [hw, Nat.mod_add_mod, show w.val + k + (n - k) = w.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt])
        exact ⟨.inl ⟨(j'.val + (n - k)) % n, Nat.mod_lt _ (by omega)⟩,
          Or.inr (hsub j'.isLt).symm,
          (accordionCycleSubgraph_adj_inl_inl w _).mpr (hw_eq ▸ hshift (n - k) huv)⟩

/-- For `1 ≤ n`, `accordionCycleSubgraph n` has `2` connected components. -/
theorem card_connectedComponent_accordionCycleSubgraph {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (accordionCycleSubgraph n).ConnectedComponent = 2 := by
  have hwalk {u v : Fin n ⊕ Fin n} (w : (accordionCycleSubgraph n).Walk u v) :
      u.isRight = v.isRight := by
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih => rw [← ih]; rcases a with i | i <;> rcases b with j | j <;> simp_all
  let e : (accordionCycleSubgraph n).ConnectedComponent ≃ Bool :=
    { toFun := ConnectedComponent.lift Sum.isRight fun _ _ p _ ↦ hwalk p
      invFun := fun b ↦ if b then (accordionCycleSubgraph n).connectedComponentMk (.inr ⟨0, hn⟩)
        else (accordionCycleSubgraph n).connectedComponentMk (.inl ⟨0, hn⟩)
      left_inv := ConnectedComponent.ind fun u ↦ by
        rcases u with i | i <;> simp only [ConnectedComponent.lift_mk, Sum.isRight_inl,
          Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte, ConnectedComponent.eq]
        · exact (SimpleGraph.preconnected_cycleGraph ⟨0, hn⟩ i).map ⟨Sum.inl, id⟩
        · exact (SimpleGraph.preconnected_cycleGraph ⟨0, hn⟩ i).map ⟨Sum.inr, id⟩
      right_inv := fun b ↦ by cases b <;> rfl }
  rw [Nat.card_congr e]; simp

/-- For `1 ≤ n`, `accordionSpokeSubgraph n k` has `Nat.gcd n k` connected components. -/
theorem card_connectedComponent_accordionSpokeSubgraph {n k : ℕ} (hn : 1 ≤ n) :
    Nat.card (accordionSpokeSubgraph n k).ConnectedComponent = Nat.gcd n k := by
  have : NeZero n := ⟨by omega⟩
  let π : Fin n ⊕ Fin n → ZMod n := Sum.elim (fun i ↦ (i.val : ZMod n)) (fun j ↦ (j.val : ZMod n))
  let ι : ZMod n → Fin n ⊕ Fin n := fun x ↦ .inl ⟨x.val, ZMod.val_lt x⟩
  have hπ_step {i j : Fin n} (h : j.val = i.val ∨ j.val = (i.val + k) % n) :
      (singleJumpCirculant n k).Reachable (i.val : ZMod n) (j.val : ZMod n) := by
    rcases h with hj | hj
    · rw [hj]
    · rw [hj, ZMod.natCast_mod, Nat.cast_add]
      by_cases hk0 : (k : ZMod n) = 0
      · rw [hk0, add_zero]
      · exact (singleJumpCirculant_adj_add hk0 _).1.reachable
  have hπ_walk {u v : Fin n ⊕ Fin n} (w : (accordionSpokeSubgraph n k).Walk u v) :
      (singleJumpCirculant n k).Reachable (π u) (π v) := by
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      refine Reachable.trans ?_ ih
      rcases a with i | j <;> rcases b with i' | j' <;> try (simp_all; done)
      · exact hπ_step hadj
      · exact (hπ_step hadj).symm
  have hι_add (z : ZMod n) :
      (accordionSpokeSubgraph n k).Reachable (ι z) (ι (z + (k : ZMod n))) := by
    let iz : Fin n := ⟨z.val, ZMod.val_lt z⟩
    let j : Fin n := ⟨(z + (k : ZMod n)).val, ZMod.val_lt _⟩
    have hj : j.val = (iz.val + k) % n := by
      have hz : ((z.val : ZMod n) + (k : ZMod n)).val = (z.val + k) % n := by
        rw [← Nat.cast_add, ZMod.val_natCast]
      rwa [ZMod.natCast_zmod_val] at hz
    exact ((accordionSpokeSubgraph_adj_inl_inr iz j).mpr (Or.inr hj)).reachable.trans
      ((accordionSpokeSubgraph_adj_inr_inl j j).mpr (Or.inl rfl)).reachable
  have hι_walk {x y : ZMod n} (w : (singleJumpCirculant n k).Walk x y) :
      (accordionSpokeSubgraph n k).Reachable (ι x) (ι y) := by
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      refine Reachable.trans ?_ ih; rcases (singleJumpCirculant_adj.mp hadj).2 with h | h
      · rw [show a = b + (k : ZMod n) by linear_combination h]; exact (hι_add b).symm
      · rw [show b = a + (k : ZMod n) by linear_combination h]; exact hι_add a
  let e : (accordionSpokeSubgraph n k).ConnectedComponent ≃
      (singleJumpCirculant n k).ConnectedComponent :=
    { toFun := ConnectedComponent.lift
        (fun u ↦ (singleJumpCirculant n k).connectedComponentMk (π u))
        fun _ _ p _ ↦ ConnectedComponent.eq.mpr (hπ_walk p)
      invFun := ConnectedComponent.lift
        (fun x ↦ (accordionSpokeSubgraph n k).connectedComponentMk (ι x))
        fun _ _ p _ ↦ ConnectedComponent.eq.mpr (hι_walk p)
      left_inv := ConnectedComponent.ind fun u ↦ by
        simp only [ConnectedComponent.lift_mk, ConnectedComponent.eq]
        rcases u with i | j <;> simp only [π, ι, Sum.elim_inl, Sum.elim_inr,
          ZMod.val_natCast_of_lt (Fin.is_lt _)]
        · rfl
        · exact ((accordionSpokeSubgraph_adj_inl_inr j j).mpr (Or.inl rfl)).reachable
      right_inv := ConnectedComponent.ind fun x ↦ by simp [π, ι] }
  rw [Nat.card_congr e, card_connectedComponent_singleJumpCirculant hn]

/-! ### Exact `c4OnEdge` and `c4AtVert` on `accordionGraph n k` -/

private lemma cycleGraph_adj_val_iff {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} :
    (SimpleGraph.cycleGraph n).Adj i j ↔ j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hstep (x y : Fin (m + 3)) : y = x + 1 ↔ y.val = (x.val + 1) % (m + 3) := by
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one]
  refine ⟨fun h ↦ (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h).imp
    (hstep i j).mp (hstep j i).mp, fun h ↦ ?_⟩; rcases h with h1 | h2
  · rw [(hstep i j).mpr h1]; exact TauCeti.cycleGraph_adj_add_one (by omega) i
  · rw [(hstep j i).mpr h2]; exact (TauCeti.cycleGraph_adj_add_one (by omega) j).symm
private lemma cyc_adj_nat {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} :
    (SimpleGraph.cycleGraph n).Adj i j ↔ j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
      (i.val + 1 = n ∧ j.val = 0) ∨ (j.val + 1 = n ∧ i.val = 0) := by
  have hstep (x y : Fin n) : y.val = (x.val + 1) % n ↔
      y.val = x.val + 1 ∨ (x.val + 1 = n ∧ y.val = 0) := by
    have hx := x.isLt; have hy := y.isLt; by_cases hlt : x.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [show x.val + 1 = n by omega, Nat.mod_self]; omega
  rw [cycleGraph_adj_val_iff hn, hstep, hstep]; tauto
private lemma cyc_zero_iff {n : ℕ} (hn : 5 ≤ n) (j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj ⟨0, by omega⟩ j ↔ j = ⟨1, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
  rw [cyc_adj_nat (by omega), Fin.ext_iff, Fin.ext_iff]; have := j.isLt; dsimp; omega
private lemma cyc_one_iff {n : ℕ} (hn : 5 ≤ n) (j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj ⟨1, by omega⟩ j ↔ j = ⟨2, by omega⟩ ∨ j = ⟨0, by omega⟩ := by
  rw [cyc_adj_nat (by omega), Fin.ext_iff, Fin.ext_iff]; have := j.isLt; dsimp; omega
private lemma acc_cyc_inl {n k : ℕ} (hn : 3 ≤ n) {i j : Fin n} :
    (accordionGraph n k).Adj (.inl i) (.inl j) ↔ j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
      (i.val + 1 = n ∧ j.val = 0) ∨ (j.val + 1 = n ∧ i.val = 0) :=
  (accordionGraph_adj_inl_inl i j).trans (cyc_adj_nat hn)
private lemma acc_cyc_inr {n k : ℕ} (hn : 3 ≤ n) {i j : Fin n} :
    (accordionGraph n k).Adj (.inr i) (.inr j) ↔ j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
      (i.val + 1 = n ∧ j.val = 0) ∨ (j.val + 1 = n ∧ i.val = 0) :=
  (accordionGraph_adj_inr_inr i j).trans (cyc_adj_nat hn)
private lemma acc_spk_inl_inr {n k : ℕ} (hk : k < n) {i j : Fin n} :
    (accordionGraph n k).Adj (.inl i) (.inr j) ↔
      j.val = i.val ∨ j.val = i.val + k ∨ j.val + n = i.val + k := by
  have hi := i.isLt; have hj := j.isLt
  rw [accordionGraph_adj_inl_inr]; refine or_congr Iff.rfl ?_
  by_cases hlt : i.val + k < n
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
private lemma acc_spk_inr_inl {n k : ℕ} (hk : k < n) {j i : Fin n} :
    (accordionGraph n k).Adj (.inr j) (.inl i) ↔
      j.val = i.val ∨ j.val = i.val + k ∨ j.val + n = i.val + k :=
  (adj_comm _ _ _).trans (acc_spk_inl_inr hk)

private def spokeFlipL (n : ℕ) (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then 0 else n - i.val, by have := i.isLt; split_ifs <;> omega⟩
private def spokeFlipR (n k : ℕ) (j : Fin n) : Fin n :=
  ⟨if j.val ≤ k % n then k % n - j.val else n + k % n - j.val,
    by have := j.isLt; have := Nat.mod_lt k j.pos; split_ifs <;> omega⟩
private def accordionSpokeFlipIso (n k : ℕ) : accordionGraph n k ≃g accordionGraph n k := by
  have hL (i : Fin n) : spokeFlipL n (spokeFlipL n i) = i := by
    ext; have := i.isLt; dsimp [spokeFlipL]; split_ifs <;> omega
  have hR (j : Fin n) : spokeFlipR n k (spokeFlipR n k j) = j := by
    ext; have := j.isLt; have := Nat.mod_lt k j.pos; dsimp [spokeFlipR]; split_ifs <;> omega
  have hL_mod (i : Fin n) : spokeFlipL n i = ⟨(n - i.val) % n, Nat.mod_lt _ i.pos⟩ := by
    ext; dsimp [spokeFlipL]; split_ifs with hi
    · simp [hi]
    · exact (Nat.mod_eq_of_lt (by omega)).symm
  have hmod {x r : ℕ} (hx : x < n) (hr : r < n) :
      (x + r) % n = if x + r < n then x + r else x + r - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR_eq (j : Fin n) :
      spokeFlipR n k j = ⟨((n - j.val) % n + k) % n, Nat.mod_lt _ j.pos⟩ := by
    ext; dsimp only
    rw [show (n - j.val) % n = (spokeFlipL n j).val from (congrArg Fin.val (hL_mod j)).symm,
      ← Nat.add_mod_mod, hmod (spokeFlipL n j).isLt (Nat.mod_lt k j.pos)]
    have := j.isLt; have := Nat.mod_lt k j.pos; dsimp [spokeFlipL, spokeFlipR]; split_ifs <;> omega
  refine restrictIsoOfAdjIff
    (Equiv.sumCongr ⟨spokeFlipL n, spokeFlipL n, hL, hL⟩
      ⟨spokeFlipR n k, spokeFlipR n k, hR, hR⟩) fun u v ↦ ?_
  have hspoke (i j : Fin n) : (j.val = i.val ∨ j.val = (i.val + k) % n) ↔
      ((spokeFlipR n k j).val = (spokeFlipL n i).val ∨
        (spokeFlipR n k j).val = ((spokeFlipL n i).val + k) % n) := by
    have hk' := Nat.mod_lt k i.pos; have := i.isLt; have := j.isLt
    rw [← Nat.add_mod_mod i.val, ← Nat.add_mod_mod (spokeFlipL n i).val,
      hmod i.isLt hk', hmod (spokeFlipL n i).isLt hk']
    dsimp [spokeFlipL, spokeFlipR]; split_ifs <;> omega
  rcases u with i | j <;> rcases v with i' | j'
  · change (accordionGraph n k).Adj (.inl i) (.inl i') ↔
      (accordionGraph n k).Adj (.inl (spokeFlipL n i)) (.inl (spokeFlipL n i'))
    rw [hL_mod i, hL_mod i']
    simpa using ((accordionSwapIso n 0).map_rel_iff (a := .inr i) (b := .inr i')).symm
  · exact (accordionGraph_adj_inl_inr i j').trans
      ((hspoke i j').trans (accordionGraph_adj_inl_inr _ _).symm)
  · exact (accordionGraph_adj_inr_inl j i').trans
      ((hspoke i' j).trans (accordionGraph_adj_inr_inl _ _).symm)
  · change (accordionGraph n k).Adj (.inr j) (.inr j') ↔
      (accordionGraph n k).Adj (.inr (spokeFlipR n k j)) (.inr (spokeFlipR n k j'))
    rw [hR_eq j, hR_eq j']
    simpa using (((accordionSwapIso n 0).trans (accordionRotIso n 0 k)).map_rel_iff
      (a := .inl j) (b := .inl j')).symm
private lemma c4OnEdge_accordionGraph_eq_base_cycle {n k : ℕ} (hn : 3 ≤ n)
    {u v : Fin n ⊕ Fin n} (huv : (accordionCycleSubgraph n).Adj u v) :
    c4OnEdge (accordionGraph n k) u v =
      c4OnEdge (accordionGraph n k) (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩) := by
  have hinl (i j : Fin n) (hij : (SimpleGraph.cycleGraph n).Adj i j) :
      c4OnEdge (accordionGraph n k) (.inl i) (.inl j) =
        c4OnEdge (accordionGraph n k) (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩) := by
    have hstep (x : Fin n) :
        c4OnEdge (accordionGraph n k) (.inl x) (.inl ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩) =
          c4OnEdge (accordionGraph n k) (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩) := by
      have h0 : accordionRotIso n k x.val (.inl ⟨0, by omega⟩) = .inl x := by
        simp [Nat.mod_eq_of_lt x.isLt]
      have h1 : accordionRotIso n k x.val (.inl ⟨1, by omega⟩) =
          .inl ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by simp [Nat.add_comm 1 x.val]
      rw [← h0, ← h1, c4OnEdge_map]
    rcases (cycleGraph_adj_val_iff hn).mp hij with h | h
    · rw [show j = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext h]; exact hstep i
    · rw [c4OnEdge_symm, show i = ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext h]
      exact hstep j
  rcases u with i | i <;> rcases v with j | j <;> try (simp_all; done)
  have hadj : (SimpleGraph.cycleGraph n).Adj
      ⟨(n - i.val) % n, Nat.mod_lt _ (by omega)⟩ ⟨(n - j.val) % n, Nat.mod_lt _ (by omega)⟩ := by
    simpa using (accordionSwapIso n 0).map_rel_iff.mpr
      ((accordionGraph_adj_inr_inr i j).mpr ((accordionCycleSubgraph_adj_inr_inr i j).mp huv))
  rw [← c4OnEdge_map (accordionSwapIso n k) (.inr i) (.inr j),
    accordionSwapIso_apply_inr, accordionSwapIso_apply_inr]; exact hinl _ _ hadj
private lemma c4OnEdge_accordionGraph_eq_base_spoke {n k : ℕ} (hn : 1 ≤ n)
    {u v : Fin n ⊕ Fin n} (huv : (accordionSpokeSubgraph n k).Adj u v) :
    c4OnEdge (accordionGraph n k) u v =
      c4OnEdge (accordionGraph n k) (.inl ⟨0, hn⟩) (.inr ⟨0, hn⟩) := by
  have hinl_inr (i j : Fin n) (hij : j.val = i.val ∨ j.val = (i.val + k) % n) :
      c4OnEdge (accordionGraph n k) (.inl i) (.inr j) =
        c4OnEdge (accordionGraph n k) (.inl ⟨0, hn⟩) (.inr ⟨0, hn⟩) := by
    have h0 : accordionRotIso n k i.val (.inl ⟨0, hn⟩) = .inl i := by simp [Nat.mod_eq_of_lt i.isLt]
    rcases hij with hj | hj
    · rw [show j = i from Fin.ext hj, ← h0,
        ← show accordionRotIso n k i.val (.inr ⟨0, hn⟩) = .inr i by simp [Nat.mod_eq_of_lt i.isLt],
        c4OnEdge_map]
    · have h1 : accordionRotIso n k i.val (.inr ⟨k % n, Nat.mod_lt _ hn⟩) = .inr j := by
        rw [accordionRotIso_apply_inr]; congr 1; ext; dsimp
        rw [Nat.mod_add_mod, Nat.add_comm k i.val, hj]
      rw [← h0, ← h1, c4OnEdge_map, ← c4OnEdge_map (accordionSpokeFlipIso n k),
        show accordionSpokeFlipIso n k (.inl ⟨0, hn⟩) = .inl ⟨0, hn⟩ by
          simp [accordionSpokeFlipIso, spokeFlipL],
        show accordionSpokeFlipIso n k (.inr ⟨k % n, Nat.mod_lt _ hn⟩) = .inr ⟨0, hn⟩ by
          simp [accordionSpokeFlipIso, spokeFlipR]]
  rcases u with i | j <;> rcases v with i' | j' <;> try (simp_all; done)
  rw [c4OnEdge_symm]; exact hinl_inr i' j ((accordionSpokeSubgraph_adj_inr_inl j i').mp huv)

/-- On any cycle edge of `accordionGraph n k` (`5 ≤ n`, `1 ≤ k`, `2 * k ≤ n`), `c4OnEdge` equals
`5` when `k = 2` and `2` otherwise. -/
theorem c4OnEdge_accordionGraph_of_cycle {n k : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n)
    {u v : Fin n ⊕ Fin n} (huv : (accordionCycleSubgraph n).Adj u v) :
    c4OnEdge (accordionGraph n k) u v = if k = 2 then 5 else 2 := by
  rw [c4OnEdge_accordionGraph_eq_base_cycle (by omega) huv]
  have ⟨hkn, hn3⟩ : k < n ∧ 3 ≤ n := ⟨by omega, by omega⟩; let G := accordionGraph n k
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩; let ik : Fin n := ⟨k, by omega⟩
  let i1k : Fin n := ⟨1 + k, by omega⟩; let in1 : Fin n := ⟨n - 1, by omega⟩
  have hW (w : Fin n ⊕ Fin n) :
      (G.Adj (.inl i1) w ∧ w ≠ .inl i0) ↔ w = .inl i2 ∨ w = .inr i1 ∨ w = .inr i1k := by
    rcases w with j | j <;> have hj := j.isLt
    · dsimp only [G, i0, i1, i2]; rw [accordionGraph_adj_inl_inl, cyc_one_iff hn]
      simp only [ne_eq, Sum.inl.injEq, reduceCtorEq, or_false]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne,
        fun h ↦ ⟨Or.inl h, h ▸ Fin.ne_of_val_ne (by dsimp; omega)⟩⟩
    · rw [acc_spk_inl_inr hkn]; simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true,
        Sum.inr.injEq, false_or, Fin.ext_iff]; dsimp [i1, i1k]; omega
  have hZ (z : Fin n ⊕ Fin n) :
      (G.Adj (.inl i0) z ∧ z ≠ .inl i1) ↔ z = .inl in1 ∨ z = .inr i0 ∨ z = .inr ik := by
    rcases z with j | j <;> have hj := j.isLt
    · dsimp only [G, i0, i1, in1]; rw [accordionGraph_adj_inl_inl, cyc_zero_iff hn]
      simp only [ne_eq, Sum.inl.injEq, reduceCtorEq, or_false]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne,
        fun h ↦ ⟨Or.inr h, h ▸ Fin.ne_of_val_ne (by dsimp; omega)⟩⟩
    · rw [acc_spk_inl_inr hkn]; simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true,
        Sum.inr.injEq, false_or, Fin.ext_iff]; dsimp [i0, ik]; omega
  rw [c4OnEdge_of_three_by_three G (hW := hW) (hZ := hZ)
    ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, mt Sum.inr.inj (Fin.ne_of_val_ne (by dsimp [i1, i1k]; omega))⟩
    ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, mt Sum.inr.inj (Fin.ne_of_val_ne (by dsimp [i0, ik]; omega))⟩]
  have h11 : ¬ G.Adj (.inl i2) (.inl in1) := by rw [acc_cyc_inl hn3]; dsimp [i2, in1]; omega
  have h12 : ¬ G.Adj (.inl i2) (.inr i0) := by rw [acc_spk_inl_inr hkn]; dsimp [i2, i0]; omega
  have h13 : G.Adj (.inl i2) (.inr ik) ↔ k = 2 := by rw [acc_spk_inl_inr hkn]; dsimp [i2, ik]; omega
  have h21 : G.Adj (.inr i1) (.inl in1) ↔ k = 2 := by
    rw [acc_spk_inr_inl hkn]; dsimp [i1, in1]; omega
  have h22 : G.Adj (.inr i1) (.inr i0) := by rw [acc_cyc_inr hn3]; dsimp [i1, i0]; omega
  have h23 : G.Adj (.inr i1) (.inr ik) ↔ k = 2 := by rw [acc_cyc_inr hn3]; dsimp [i1, ik]; omega
  have h31 : ¬ G.Adj (.inr i1k) (.inl in1) := by rw [acc_spk_inr_inl hkn]; dsimp [i1k, in1]; omega
  have h32 : ¬ G.Adj (.inr i1k) (.inr i0) := by rw [acc_cyc_inr hn3]; dsimp [i1k, i0]; omega
  have h33 : G.Adj (.inr i1k) (.inr ik) := by rw [acc_cyc_inr hn3]; dsimp [i1k, ik]; omega
  simp only [G, h11, h12, h13, h21, h22, h23, h31, h32, h33, ↓reduceIte]; split_ifs <;> rfl

/-- On any spoke edge of `accordionGraph n k` (`5 ≤ n`, `1 ≤ k`, `2 * k ≤ n`), `c4OnEdge` equals
`5` when `k = 2`, `3` when `2 * k = n`, and `2` otherwise. -/
theorem c4OnEdge_accordionGraph_of_spoke {n k : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n)
    {u v : Fin n ⊕ Fin n} (huv : (accordionSpokeSubgraph n k).Adj u v) :
    c4OnEdge (accordionGraph n k) u v = if k = 2 then 5 else if 2 * k = n then 3 else 2 := by
  rw [c4OnEdge_accordionGraph_eq_base_spoke (by omega) huv]
  have ⟨hkn, hn3⟩ : k < n ∧ 3 ≤ n := ⟨by omega, by omega⟩; let G := accordionGraph n k
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩; let ik : Fin n := ⟨k, by omega⟩
  let in1 : Fin n := ⟨n - 1, by omega⟩; let ink : Fin n := ⟨n - k, by omega⟩
  have hW (w : Fin n ⊕ Fin n) :
      (G.Adj (.inr i0) w ∧ w ≠ .inl i0) ↔ w = .inr i1 ∨ w = .inr in1 ∨ w = .inl ink := by
    rcases w with j | j <;> have hj := j.isLt
    · rw [acc_spk_inr_inl hkn]; simp only [ne_eq, Sum.inl.injEq, reduceCtorEq, false_or,
        Fin.ext_iff]; dsimp [i0, ink]; omega
    · dsimp only [G, i0, i1, in1]; rw [accordionGraph_adj_inr_inr, cyc_zero_iff hn]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true, Sum.inr.injEq, or_false]
  have hZ (z : Fin n ⊕ Fin n) :
      (G.Adj (.inl i0) z ∧ z ≠ .inr i0) ↔ z = .inl i1 ∨ z = .inl in1 ∨ z = .inr ik := by
    rcases z with j | j <;> have hj := j.isLt
    · dsimp only [G, i0, i1, in1]; rw [accordionGraph_adj_inl_inl, cyc_zero_iff hn]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true, Sum.inl.injEq, or_false]
    · rw [acc_spk_inl_inr hkn]
      simp only [ne_eq, Sum.inr.injEq, reduceCtorEq, false_or, Fin.ext_iff]; dsimp [i0, ik]; omega
  rw [c4OnEdge_of_three_by_three G (hW := hW) (hZ := hZ)
    ⟨mt Sum.inr.inj (Fin.ne_of_val_ne (by dsimp [i1, in1]; omega)), Sum.inr_ne_inl, Sum.inr_ne_inl⟩
    ⟨mt Sum.inl.inj (Fin.ne_of_val_ne (by dsimp [i1, in1]; omega)), Sum.inl_ne_inr, Sum.inl_ne_inr⟩]
  have h11 : G.Adj (.inr i1) (.inl i1) := by rw [acc_spk_inr_inl hkn]; dsimp [i1]; omega
  have h12 : G.Adj (.inr i1) (.inl in1) ↔ k = 2 := by
    rw [acc_spk_inr_inl hkn]; dsimp [i1, in1]; omega
  have h13 : G.Adj (.inr i1) (.inr ik) ↔ k = 2 := by rw [acc_cyc_inr hn3]; dsimp [i1, ik]; omega
  have h21 : ¬ G.Adj (.inr in1) (.inl i1) := by rw [acc_spk_inr_inl hkn]; dsimp [in1, i1]; omega
  have h22 : G.Adj (.inr in1) (.inl in1) := by rw [acc_spk_inr_inl hkn]; dsimp [in1]; omega
  have h23 : ¬ G.Adj (.inr in1) (.inr ik) := by rw [acc_cyc_inr hn3]; dsimp [in1, ik]; omega
  have h31 : ¬ G.Adj (.inl ink) (.inl i1) := by rw [acc_cyc_inl hn3]; dsimp [ink, i1]; omega
  have h32 : G.Adj (.inl ink) (.inl in1) ↔ k = 2 := by rw [acc_cyc_inl hn3]; dsimp [ink, in1]; omega
  have h33 : G.Adj (.inl ink) (.inr ik) ↔ 2 * k = n := by
    rw [acc_spk_inl_inr hkn]; dsimp [ink, ik]; omega
  simp only [G, h11, h12, h13, h21, h22, h23, h31, h32, h33, ↓reduceIte]
  by_cases hk_two : k = 2
  · subst hk_two; simp [show ¬ (2 * 2 = n) by omega]
  · simp only [hk_two, ↓reduceIte]; split_ifs <;> rfl

/-- Generic `c4OnEdge = 2` on `accordionGraph n k` (`5 ≤ n`, `1 ≤ k`, `2 * k < n`, `k ≠ 2`). -/
theorem c4OnEdge_accordionGraph_eq_two {n k : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k < n)
    (hk_ne : k ≠ 2) {u v : Fin n ⊕ Fin n} (huv : (accordionGraph n k).Adj u v) :
    c4OnEdge (accordionGraph n k) u v = 2 := by
  have hD := isEdgeFactorDecomp_iff.mp (isEdgeFactorDecomp_accordionGraph n k)
  rcases (hD.1 u v).mp huv with hc | hs
  · rw [c4OnEdge_accordionGraph_of_cycle hn hk1 (le_of_lt hk2) hc]; simp [hk_ne]
  · rw [c4OnEdge_accordionGraph_of_spoke hn hk1 (le_of_lt hk2) hs]; simp [hk_ne, ne_of_lt hk2]
/-- Generic `c4AtVert = 8` on `accordionGraph n k` (`5 ≤ n`, `1 ≤ k`, `2 * k < n`, `k ≠ 2`). -/
theorem c4AtVert_accordionGraph_eq_eight {n k : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k < n)
    (hk_ne : k ≠ 2) (u : Fin n ⊕ Fin n) : c4AtVert (accordionGraph n k) u = 8 :=
  c4AtVert_of_isRegularOfDegree (isRegularOfDegree_accordionGraph (by omega) hk1 (by omega)) u
    fun _ hv ↦ c4OnEdge_accordionGraph_eq_two hn hk1 hk2 hk_ne hv
/-- Every edge of `accordionGraph n 2` (`5 ≤ n`) lies in `5` 4-cycles. -/
theorem c4OnEdge_accordionGraph_two {n : ℕ} (hn : 5 ≤ n) {u v : Fin n ⊕ Fin n}
    (huv : (accordionGraph n 2).Adj u v) : c4OnEdge (accordionGraph n 2) u v = 5 := by
  have hD := isEdgeFactorDecomp_iff.mp (isEdgeFactorDecomp_accordionGraph n 2)
  rcases (hD.1 u v).mp huv with hc | hs
  · rw [c4OnEdge_accordionGraph_of_cycle hn (by omega) (by omega) hc]; simp
  · rw [c4OnEdge_accordionGraph_of_spoke hn (by omega) (by omega) hs]; simp
/-- Every vertex of `accordionGraph n 2` (`5 ≤ n`) has `c4AtVert = 20`. -/
theorem c4AtVert_accordionGraph_two {n : ℕ} (hn : 5 ≤ n) (u : Fin n ⊕ Fin n) :
    c4AtVert (accordionGraph n 2) u = 20 :=
  c4AtVert_of_isRegularOfDegree (isRegularOfDegree_accordionGraph (by omega) (by omega) (by omega))
    u fun _ hv ↦ c4OnEdge_accordionGraph_two hn hv
/-- Cycle edges of `accordionGraph n k` (`6 ≤ n`, `2 * k = n`) lie in `2` 4-cycles. -/
theorem c4OnEdge_accordionGraph_half_cycle {n k : ℕ} (hn : 6 ≤ n) (hk : 2 * k = n)
    {u v : Fin n ⊕ Fin n} (huv : (accordionCycleSubgraph n).Adj u v) :
    c4OnEdge (accordionGraph n k) u v = 2 := by
  rw [c4OnEdge_accordionGraph_of_cycle (by omega) (by omega) (by omega) huv]
  simp [show k ≠ 2 by omega]
/-- Spoke edges of `accordionGraph n k` (`6 ≤ n`, `2 * k = n`) lie in `3` 4-cycles. -/
theorem c4OnEdge_accordionGraph_half_spoke {n k : ℕ} (hn : 6 ≤ n) (hk : 2 * k = n)
    {u v : Fin n ⊕ Fin n} (huv : (accordionSpokeSubgraph n k).Adj u v) :
    c4OnEdge (accordionGraph n k) u v = 3 := by
  rw [c4OnEdge_accordionGraph_of_spoke (by omega) (by omega) (by omega) huv]
  simp [show k ≠ 2 by omega, hk]
/-- Every vertex of `accordionGraph n k` (`6 ≤ n`, `2 * k = n`) has `c4AtVert = 10`. -/
theorem c4AtVert_accordionGraph_half {n k : ℕ} (hn : 6 ≤ n) (hk : 2 * k = n)
    (u : Fin n ⊕ Fin n) : c4AtVert (accordionGraph n k) u = 10 :=
  c4AtVert_of_hasAlternatingSquares_four
    (isRegularOfDegree_accordionGraph (by omega) (by omega) (by omega))
    (hasAlternatingSquares_accordionGraph (by omega) (by omega) (by omega)) u
    (fun _ hv ↦ c4OnEdge_accordionGraph_half_cycle hn hk hv)
    (fun _ hv ↦ c4OnEdge_accordionGraph_half_spoke hn hk hv)

/-! ### Exact `c4OnEdge` and `c4AtVert` on `quarticCirculant` -/

/-- Every `a`-jump edge of `quarticCirculant m a b` has the same `c4OnEdge` as `(0, a)`. -/
theorem c4OnEdge_quarticCirculant_of_singleJump_a {m a b : ℕ} [NeZero m] {u v : ZMod m}
    (huv : (singleJumpCirculant m a).Adj u v) :
    c4OnEdge (quarticCirculant m a b) u v = c4OnEdge (quarticCirculant m a b) 0 (a : ZMod m) := by
  rcases (singleJumpCirculant_adj.mp huv).2 with h | h
  · rw [c4OnEdge_symm, show u = (a : ZMod m) + v by linear_combination h,
      ← c4OnEdge_map (quarticCirculantTranslate (a := a) (b := b) v) 0 (a : ZMod m)]; simp
  · rw [show v = (a : ZMod m) + u by linear_combination h,
      ← c4OnEdge_map (quarticCirculantTranslate (a := a) (b := b) u) 0 (a : ZMod m)]; simp
/-- Every `b`-jump edge of `quarticCirculant m a b` has the same `c4OnEdge` as `(0, b)`. -/
theorem c4OnEdge_quarticCirculant_of_singleJump_b {m a b : ℕ} [NeZero m] {u v : ZMod m}
    (huv : (singleJumpCirculant m b).Adj u v) :
    c4OnEdge (quarticCirculant m a b) u v = c4OnEdge (quarticCirculant m a b) 0 (b : ZMod m) := by
  rw [← c4OnEdge_map (quarticCirculantComm m a b) u v,
    ← c4OnEdge_map (quarticCirculantComm m a b) 0 (b : ZMod m)]
  simpa using c4OnEdge_quarticCirculant_of_singleJump_a (b := a) huv
/-- For a non-degenerate `quarticCirculant m a b`, `c4AtVert` equals `2 * (ca + cb)`. -/
theorem c4AtVert_quarticCirculant {m a b : ℕ} [NeZero m]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ham : 2 * a < m) (hbm : 2 * b < m) (u : ZMod m) :
    c4AtVert (quarticCirculant m a b) u = 2 * (c4OnEdge (quarticCirculant m a b) 0 (a : ZMod m) +
      c4OnEdge (quarticCirculant m a b) 0 (b : ZMod m)) := by
  rw [mul_add]; exact c4AtVert_of_hasAlternatingSquares_four
    (isRegularOfDegree_quarticCirculant ha hb hab ham hbm)
    (hasAlternatingSquares_quarticCirculant ha hb hab ham hbm) u
    (fun _ hv ↦ c4OnEdge_quarticCirculant_of_singleJump_a hv)
    (fun _ hv ↦ c4OnEdge_quarticCirculant_of_singleJump_b hv)

private lemma quarticCirculant_adj_sub_iff {m a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ham : 2 * a < m) (hbm : 2 * b < m) {x y : ZMod m} :
    (quarticCirculant m a b).Adj x y ↔
      x - y = (a : ZMod m) ∨ x - y = -(a : ZMod m) ∨
        x - y = (b : ZMod m) ∨ x - y = -(b : ZMod m) := by
  have ha0 := zmod_natCast_ne_zero ha (by omega : a < m)
  have hb0 := zmod_natCast_ne_zero hb (by omega : b < m)
  have hneg (z : ZMod m) : y - x = z ↔ x - y = -z :=
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  rw [quarticCirculant_adj, hneg, hneg]
  refine ⟨fun ⟨_, h⟩ ↦ by tauto, fun h ↦ ⟨fun hxy ↦ ?_, by tauto⟩⟩
  rw [hxy, sub_self] at h
  exact h.elim (fun h1 ↦ ha0 h1.symm) fun h ↦ h.elim (fun h2 ↦ ha0 (neg_eq_zero.mp h2.symm))
    fun h ↦ h.elim (fun h3 ↦ hb0 h3.symm) (fun h4 ↦ hb0 (neg_eq_zero.mp h4.symm))
private lemma c4OnEdge_quarticCirculant_base_expand {m a b : ℕ} [NeZero m]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ham : 2 * a < m) (hbm : 2 * b < m) :
    let G := quarticCirculant m a b; let α : ZMod m := a; let β : ZMod m := b
    c4OnEdge G 0 α = 2 +
      (if G.Adj (α + α) (-α) then 1 else 0) + (if G.Adj (α + α) β then 1 else 0) +
      (if G.Adj (α + α) (-β) then 1 else 0) + (if G.Adj (α + β) (-α) then 1 else 0) +
      (if G.Adj (α + β) (-β) then 1 else 0) + (if G.Adj (α - β) (-α) then 1 else 0) +
      (if G.Adj (α - β) β then 1 else 0) := by
  obtain ⟨_, _, ha2, hb2, hab_z, hanb_z⟩ := jumps_distinct_zmod ha hb hab ham hbm
  set α : ZMod m := (a : ZMod m); set β : ZMod m := (b : ZMod m)
  have hsub {x y : ZMod m} := quarticCirculant_adj_sub_iff ha hb ham hbm (x := x) (y := y)
  have hw_dist : α + α ≠ α + β ∧ α + α ≠ α - β ∧ α + β ≠ α - β :=
    ⟨fun h ↦ hab_z (by linear_combination h), fun h ↦ hanb_z (by linear_combination h),
     fun h ↦ hb2 (by linear_combination h)⟩
  have hz_dist : -α ≠ β ∧ -α ≠ -β ∧ β ≠ -β :=
    ⟨fun h ↦ hanb_z (by linear_combination -h), fun h ↦ hab_z (by linear_combination -h), hb2⟩
  have hW (w : ZMod m) :
      ((quarticCirculant m a b).Adj α w ∧ w ≠ 0) ↔ w = α + α ∨ w = α + β ∨ w = α - β := by
    rw [adj_comm, hsub]
    refine ⟨fun ⟨h, hne⟩ ↦ h.elim (fun h1 ↦ Or.inl (by linear_combination h1)) fun h ↦
      h.elim (fun h2 ↦ absurd (by linear_combination h2 : w = 0) hne) fun h ↦
        h.elim (fun h3 ↦ Or.inr (Or.inl (by linear_combination h3)))
          (fun h4 ↦ Or.inr (Or.inr (by linear_combination h4))), ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨Or.inl (add_sub_cancel_left α α), fun h ↦ ha2 (by linear_combination h)⟩
    · exact ⟨Or.inr (Or.inr (Or.inl (add_sub_cancel_left α β))),
        fun h ↦ hanb_z (by linear_combination h)⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (by abel))), fun h ↦ hab_z (by linear_combination h)⟩
  have hZ (z : ZMod m) :
      ((quarticCirculant m a b).Adj 0 z ∧ z ≠ α) ↔ z = -α ∨ z = β ∨ z = -β := by
    rw [adj_comm, hsub, sub_zero]; refine ⟨fun ⟨h, hne⟩ ↦ ?_, ?_⟩
    · rcases h with rfl | rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), ha2.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hab_z.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h ↦ hanb_z (by linear_combination -h)⟩
  dsimp only
  rw [c4OnEdge_of_three_by_three (quarticCirculant m a b) hw_dist hz_dist hW hZ]
  have h22 : (quarticCirculant m a b).Adj (α + β) β :=
    hsub.mpr (Or.inl (add_sub_cancel_right α β))
  have h33 : (quarticCirculant m a b).Adj (α - β) (-β) := hsub.mpr (Or.inl (by abel))
  simp only [h22, h33, ↓reduceIte]; omega

/-- Lower bound `2 ≤ c4OnEdge` on `a`-edges of a non-degenerate `quarticCirculant m a b`. -/
theorem two_le_c4OnEdge_quarticCirculant_a {m a b : ℕ} [NeZero m]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ham : 2 * a < m) (hbm : 2 * b < m) :
    2 ≤ c4OnEdge (quarticCirculant m a b) 0 (a : ZMod m) := by
  have h := c4OnEdge_quarticCirculant_base_expand ha hb hab ham hbm; dsimp only at h; omega
/-- Lower bound `2 ≤ c4OnEdge` on `b`-edges of a non-degenerate `quarticCirculant m a b`. -/
theorem two_le_c4OnEdge_quarticCirculant_b {m a b : ℕ} [NeZero m]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ham : 2 * a < m) (hbm : 2 * b < m) :
    2 ≤ c4OnEdge (quarticCirculant m a b) 0 (b : ZMod m) := by
  rw [← c4OnEdge_map (quarticCirculantComm m a b) 0 (b : ZMod m)]
  simpa using two_le_c4OnEdge_quarticCirculant_a hb ha hab.symm hbm ham
/-- In a non-degenerate `quarticCirculant m a b`, `c4AtVert 0 = 8` forces `c4OnEdge = 2`. -/
theorem c4OnEdge_quarticCirculant_eq_two_of_c4AtVert_eq_eight {m a b : ℕ} [NeZero m]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ham : 2 * a < m) (hbm : 2 * b < m)
    (hc4 : c4AtVert (quarticCirculant m a b) 0 = 8)
    {u v : ZMod m} (huv : (quarticCirculant m a b).Adj u v) :
    c4OnEdge (quarticCirculant m a b) u v = 2 := by
  have hsum := c4AtVert_quarticCirculant ha hb hab ham hbm 0
  have ha_ge := two_le_c4OnEdge_quarticCirculant_a ha hb hab ham hbm
  have hb_ge := two_le_c4OnEdge_quarticCirculant_b ha hb hab ham hbm
  have hD := isEdgeFactorDecomp_iff.mp (isEdgeFactorDecomp_quarticCirculant ha hb hab ham hbm)
  rcases (hD.1 u v).mp huv with ha_j | hb_j
  · rw [c4OnEdge_quarticCirculant_of_singleJump_a ha_j]; omega
  · rw [c4OnEdge_quarticCirculant_of_singleJump_b hb_j]; omega

private lemma seven_sum_eq {P1 P2 Q1 Q2 R1 R2 : Prop}
    [Decidable P1] [Decidable P2] [Decidable Q1] [Decidable Q2] [Decidable R1] [Decidable R2]
    (h1 : ¬ (P1 ∧ (Q1 ∨ Q2))) (h2 : ¬ (Q1 ∧ Q2)) (h3 : ¬ (Q2 ∧ P2))
    (h4 : ¬ (P2 ∧ R2)) (h5 : ¬ (R1 ∧ R2)) :
    2 + (if P1 ∨ Q1 ∨ Q2 then 1 else 0) + (if Q1 then 1 else 0) +
      (if Q2 ∨ P2 then 1 else 0) + (if Q2 ∨ P2 then 1 else 0) +
      (if P2 ∨ R2 then 1 else 0) + (if Q1 then 1 else 0) + (if R1 then 1 else 0) =
    2 + (if P1 then 1 else 0) + (if P2 then 3 else 0) +
      (if Q1 ∨ Q2 then 3 else 0) + (if R1 ∨ R2 then 1 else 0) := by
  by_cases hp1 : P1 <;> by_cases hp2 : P2 <;> by_cases hq1 : Q1 <;> by_cases hq2 : Q2 <;>
    by_cases hr1 : R1 <;> by_cases hr2 : R2 <;> simp_all
private lemma two_mul_zmod_eq_zero_iff {n x : ℕ} (hx1 : 1 ≤ x) (hx2 : x < 2 * n) :
    ((2 * x : ℕ) : ZMod (2 * n)) = 0 ↔ x = n := by
  rw [ZMod.natCast_eq_zero_iff]; refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ⟨1, by omega⟩⟩
  rcases q with _ | _ | q <;> try omega
  have := Nat.mul_le_mul_left (2 * n) (by omega : 2 ≤ q + 1 + 1); omega
/-- Exact `c4OnEdge` count on `(0, a)` in `quarticCirculant (2 * n) a b` (`1 ≤ a, b < n`,
`a ≠ b`). -/
theorem c4OnEdge_quarticCirculant_two_mul_a {n a b : ℕ} [NeZero (2 * n)]
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n) (hab : a ≠ b) :
    c4OnEdge (quarticCirculant (2 * n) a b) 0 (a : ZMod (2 * n)) =
      2 + (if 2 * a = n then 1 else 0) + (if a + b = n then 3 else 0) +
        (if 3 * (a : ZMod (2 * n)) = (b : ZMod (2 * n)) ∨
            3 * (a : ZMod (2 * n)) = -(b : ZMod (2 * n)) then 3 else 0) +
        (if (a : ZMod (2 * n)) = 3 * (b : ZMod (2 * n)) ∨
            (a : ZMod (2 * n)) = -(3 * (b : ZMod (2 * n))) then 1 else 0) := by
  have ham : 2 * a < 2 * n := by omega
  have hbm : 2 * b < 2 * n := by omega
  obtain ⟨_, _, ha2_z, hb2_z, hab_z, hanb_z⟩ := jumps_distinct_zmod ha1 hb1 hab ham hbm
  have h4a : 4 * (a : ZMod (2 * n)) = 0 ↔ 2 * a = n := by
    rw [show 4 * (a : ZMod (2 * n)) = ((2 * (2 * a) : ℕ) : ZMod (2 * n)) by push_cast; ring]
    exact two_mul_zmod_eq_zero_iff (by omega) ham
  have h2ab : 2 * (a : ZMod (2 * n)) + 2 * (b : ZMod (2 * n)) = 0 ↔ a + b = n := by
    rw [show 2 * (a : ZMod (2 * n)) + 2 * (b : ZMod (2 * n)) =
      ((2 * (a + b) : ℕ) : ZMod (2 * n)) by push_cast; ring]
    exact two_mul_zmod_eq_zero_iff (by omega) (by omega)
  have h2ne : 2 * (a : ZMod (2 * n)) ≠ 2 * (b : ZMod (2 * n)) := fun h ↦ hab (by
    have hv : (((2 * a : ℕ) : ZMod (2 * n))).val = (((2 * b : ℕ) : ZMod (2 * n))).val := by
      simpa [Nat.cast_mul] using congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ham, ZMod.val_natCast_of_lt hbm] at hv; omega)
  have hexp := c4OnEdge_quarticCirculant_base_expand ha1 hb1 hab ham hbm; dsimp only at hexp
  let G := quarticCirculant (2 * n) a b
  set α : ZMod (2 * n) := (a : ZMod (2 * n)); set β : ZMod (2 * n) := (b : ZMod (2 * n)); rw [hexp]
  have hsub {x y : ZMod (2 * n)} := quarticCirculant_adj_sub_iff ha1 hb1 ham hbm (x := x) (y := y)
  have hor4 {A B C D Q : Prop} (f : A → Q) (g : B → Q) (p : C → Q) (q : D → Q)
      (r : Q → A ∨ B ∨ C ∨ D) : (A ∨ B ∨ C ∨ D) ↔ Q :=
    ⟨fun h ↦ h.elim f fun h ↦ h.elim g fun h ↦ h.elim p q, r⟩
  have h11 : G.Adj (α + α) (-α) ↔ 2 * a = n ∨ 3 * α = β ∨ 3 * α = -β := by
    rw [hsub, ← h4a]; exact hor4 (fun h ↦ absurd (by linear_combination h) ha2_z)
      (fun h ↦ Or.inl (by linear_combination h)) (fun h ↦ Or.inr (Or.inl (by linear_combination h)))
      (fun h ↦ Or.inr (Or.inr (by linear_combination h))) fun h ↦
        h.elim (fun h1 ↦ Or.inr (Or.inl (by linear_combination h1))) fun h ↦
          h.elim (fun h2 ↦ Or.inr (Or.inr (Or.inl (by linear_combination h2))))
            (fun h3 ↦ Or.inr (Or.inr (Or.inr (by linear_combination h3))))
  have hd_2ab {x y : ZMod (2 * n)} (hxy : x - y = 2 * α - β) : G.Adj x y ↔ 3 * α = β := by
    rw [hsub, hxy]; exact hor4 (fun h ↦ absurd (by linear_combination h) hab_z)
      (fun h ↦ by linear_combination h) (fun h ↦ absurd (by linear_combination h) h2ne)
      (fun h ↦ absurd (by linear_combination h) ha2_z)
      (fun h ↦ Or.inr (Or.inl (by linear_combination h)))
  have hd_2apb {x y : ZMod (2 * n)} (hxy : x - y = 2 * α + β) :
      G.Adj x y ↔ 3 * α = -β ∨ a + b = n := by
    rw [hsub, hxy, ← h2ab]; exact hor4 (fun h ↦ absurd (by linear_combination h) hanb_z)
      (fun h ↦ Or.inl (by linear_combination h)) (fun h ↦ absurd (by linear_combination h) ha2_z)
      (fun h ↦ Or.inr (by linear_combination h)) fun h ↦
        h.elim (fun h1 ↦ Or.inr (Or.inl (by linear_combination h1)))
          (fun h2 ↦ Or.inr (Or.inr (Or.inr (by linear_combination h2))))
  have h23 : G.Adj (α + β) (-β) ↔ a + b = n ∨ α = -(3 * β) := by
    rw [hsub, ← h2ab]; exact hor4 (fun h ↦ absurd (by linear_combination h) hb2_z)
      (fun h ↦ Or.inl (by linear_combination h)) (fun h ↦ absurd (by linear_combination h) hanb_z)
      (fun h ↦ Or.inr (by linear_combination h)) fun h ↦
        h.elim (fun h1 ↦ Or.inr (Or.inl (by linear_combination h1)))
          (fun h2 ↦ Or.inr (Or.inr (Or.inr (by linear_combination h2))))
  have h32 : G.Adj (α - β) β ↔ α = 3 * β := by
    rw [hsub]; exact hor4 (fun h ↦ absurd (by linear_combination -h) hb2_z)
      (fun h ↦ absurd (by linear_combination h) h2ne) (fun h ↦ by linear_combination h)
      (fun h ↦ absurd (by linear_combination h) hab_z)
      (fun h ↦ Or.inr (Or.inr (Or.inl (by linear_combination h))))
  simp only [G, h11, hd_2ab (by ring : α + α - β = 2 * α - β),
    hd_2apb (by ring : α + α - -β = 2 * α + β), hd_2apb (by ring : α + β - -α = 2 * α + β),
    h23, hd_2ab (by ring : α - β - -α = 2 * α - β), h32]
  refine seven_sum_eq ?_ (fun ⟨h1, h2⟩ ↦ hb2_z (h1.symm.trans h2)) ?_ ?_
    (fun ⟨h1, h2⟩ ↦ ha2_z (by linear_combination h1 + h2))
  · rintro ⟨h1, h2 | h2⟩
    · exact hanb_z (by linear_combination h4a.mpr h1 - h2)
    · exact hab_z (by linear_combination h4a.mpr h1 - h2)
  · intro ⟨h1, h2⟩; exact hab_z (by linear_combination (2 * h1 - h2ab.mpr h2) - h1)
  · intro ⟨h1, h2⟩; exact hab_z (by linear_combination h2 - (2 * h2 - h2ab.mpr h1))

/-- Exact `c4AtVert` count on `quarticCirculant (2 * n) a b` for `1 ≤ a, b < n` with `a ≠ b`. -/
theorem c4AtVert_quarticCirculant_two_mul {n a b : ℕ} [NeZero (2 * n)]
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n) (hab : a ≠ b) (u : ZMod (2 * n)) :
    c4AtVert (quarticCirculant (2 * n) a b) u =
      8 + 2 * (if 2 * a = n then 1 else 0) + 2 * (if 2 * b = n then 1 else 0) +
        12 * (if a + b = n then 1 else 0) +
        8 * (if 3 * (a : ZMod (2 * n)) = (b : ZMod (2 * n)) ∨
            3 * (a : ZMod (2 * n)) = -(b : ZMod (2 * n)) then 1 else 0) +
        8 * (if (a : ZMod (2 * n)) = 3 * (b : ZMod (2 * n)) ∨
            (a : ZMod (2 * n)) = -(3 * (b : ZMod (2 * n))) then 1 else 0) := by
  have hb_eq : c4OnEdge (quarticCirculant (2 * n) a b) 0 (b : ZMod (2 * n)) =
      c4OnEdge (quarticCirculant (2 * n) b a) 0 (b : ZMod (2 * n)) := by
    rw [← c4OnEdge_map (quarticCirculantComm (2 * n) a b) 0 (b : ZMod (2 * n))]; simp
  rw [c4AtVert_quarticCirculant ha1 hb1 hab (by omega) (by omega) u, hb_eq,
    c4OnEdge_quarticCirculant_two_mul_a ha1 ha2 hb1 hb2 hab,
    c4OnEdge_quarticCirculant_two_mul_a hb1 hb2 ha1 ha2 hab.symm, Nat.add_comm b a]
  have hsym (x y : ZMod (2 * n)) : (3 * x = y ∨ 3 * x = -y) ↔ (y = 3 * x ∨ y = -(3 * x)) :=
    or_congr eq_comm ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  simp only [hsym (b : ZMod (2 * n)) (a : ZMod (2 * n)),
    ← hsym (a : ZMod (2 * n)) (b : ZMod (2 * n))]; split_ifs <;> omega

private lemma not_three_mul_eq_pm_of_odd_even {n a b : ℕ} (ha : Odd a) (hb : Even b) :
    ¬ (3 * (a : ZMod (2 * n)) = (b : ZMod (2 * n)) ∨ 3 * (a : ZMod (2 * n)) = -(b : ZMod (2 * n))) ∧
      ¬ ((a : ZMod (2 * n)) = 3 * (b : ZMod (2 * n)) ∨
        (a : ZMod (2 * n)) = -(3 * (b : ZMod (2 * n)))) := by
  let φ : ZMod (2 * n) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)
  have hφa : φ (a : ZMod (2 * n)) = 1 := by
    obtain ⟨k, rfl⟩ := ha; rw [map_natCast]; push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, zero_mul, zero_add]
  have hφb : φ (b : ZMod (2 * n)) = 0 := by
    rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff b 2).mpr (even_iff_two_dvd.mp hb)
  have h3 : φ 3 = 1 := by change φ ((3 : ℕ) : ZMod (2 * n)) = 1; rw [map_natCast]; rfl
  have bad {x y : ZMod (2 * n)} (hx : φ x = 1) (hy : φ y = 0) (h : x = y ∨ x = -y) : False := by
    rcases h with h | h <;> (have hm := congrArg φ h; simp [hx, hy] at hm)
  exact ⟨bad (by rw [map_mul, h3, hφa, mul_one]) hφb, bad hφa (by rw [map_mul, h3, hφb, mul_zero])⟩
/-- `c4OnEdge` on `(0, a)` in `quarticCirculant (2 * n) a b` for odd `a` and even `b`. -/
theorem c4OnEdge_quarticCirculant_odd_even_a {n a b : ℕ} [NeZero (2 * n)]
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n) (ha : Odd a) (hb : Even b) :
    c4OnEdge (quarticCirculant (2 * n) a b) 0 (a : ZMod (2 * n)) =
      2 + (if 2 * a = n then 1 else 0) + (if a + b = n then 3 else 0) := by
  have hab : a ≠ b := fun h ↦ Nat.not_even_iff_odd.mpr ha (h ▸ hb)
  obtain ⟨hn1, hn2⟩ := not_three_mul_eq_pm_of_odd_even (n := n) ha hb
  rw [c4OnEdge_quarticCirculant_two_mul_a ha1 ha2 hb1 hb2 hab]; simp [hn1, hn2]
/-- `c4OnEdge` on `(0, b)` in `quarticCirculant (2 * n) a b` for odd `a` and even `b`. -/
theorem c4OnEdge_quarticCirculant_odd_even_b {n a b : ℕ} [NeZero (2 * n)]
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n) (ha : Odd a) (hb : Even b) :
    c4OnEdge (quarticCirculant (2 * n) a b) 0 (b : ZMod (2 * n)) =
      2 + (if 2 * b = n then 1 else 0) + (if a + b = n then 3 else 0) := by
  have hab : a ≠ b := fun h ↦ Nat.not_even_iff_odd.mpr ha (h ▸ hb)
  obtain ⟨hn1, hn2⟩ := not_three_mul_eq_pm_of_odd_even (n := n) ha hb
  have hv := c4AtVert_quarticCirculant (m := 2 * n) ha1 hb1 hab (by omega) (by omega) 0
  rw [c4AtVert_quarticCirculant_two_mul ha1 ha2 hb1 hb2 hab 0,
    c4OnEdge_quarticCirculant_odd_even_a ha1 ha2 hb1 hb2 ha hb] at hv
  simp only [hn1, hn2, ↓reduceIte] at hv; split_ifs at hv ⊢ <;> omega
/-- `c4AtVert (quarticCirculant (2 * n) a b) 0 = 20` (`1 ≤ a, b < n`, `a ≠ b`) gives `a + b = n`. -/
theorem add_eq_of_c4AtVert_eq_twenty {n a b : ℕ} [NeZero (2 * n)]
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n) (hab : a ≠ b)
    (hc4 : c4AtVert (quarticCirculant (2 * n) a b) 0 = 20) : a + b = n := by
  rw [c4AtVert_quarticCirculant_two_mul ha1 ha2 hb1 hb2 hab 0] at hc4
  by_contra hne; simp only [hne, ↓reduceIte] at hc4
  by_cases h2a : 2 * a = n <;> by_cases h2b : 2 * b = n <;> try exact hab (by omega)
  all_goals simp only [h2a, h2b, ↓reduceIte] at hc4; split_ifs at hc4 <;> omega
/-- When `4 ∣ n`, `1 ≤ a, b < n`, `a ≠ b`, and both `a` and `b` are odd, `c4AtVert 0 ≠ 10`. -/
theorem c4AtVert_ne_ten_of_four_dvd_of_odd_odd {n a b : ℕ} [NeZero (2 * n)]
    (hdvd : 4 ∣ n) (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n) (hab : a ≠ b)
    (ha : Odd a) (hb : Odd b) : c4AtVert (quarticCirculant (2 * n) a b) 0 ≠ 10 := by
  obtain ⟨q, rfl⟩ := hdvd
  have h2a : 2 * a ≠ 4 * q := fun h ↦ Nat.not_even_iff_odd.mpr ha ⟨q, by omega⟩
  have h2b : 2 * b ≠ 4 * q := fun h ↦ Nat.not_even_iff_odd.mpr hb ⟨q, by omega⟩
  rw [c4AtVert_quarticCirculant_two_mul ha1 ha2 hb1 hb2 hab 0]
  simp only [h2a, h2b, ↓reduceIte]; split_ifs <;> omega
end Papers.arxiv_2111_05725
