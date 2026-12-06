module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashley Armbruster, Jieqi Di,
   Nicholas Hanson, Nathan Shank, "On proportional network connectivity", arXiv:2106.16242 (v2),
   https://arxiv.org/abs/2106.16242. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2106_16242.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Proportional Network Connectivity in General Graph Classes

Formalizes Section 3 of Ashley Armbruster, Jieqi Di, Nicholas Hanson, and Nathan Shank,
*On proportional network connectivity* (`arXiv:2106.16242v2`), determining component order
proportion vertex and edge connectivities (`cov` and `coe`) for path, cycle, complete, and
complete bipartite graphs, together with two source discrepancies and their repairs.

## Main declarations

- **Path graphs**: `Papers.arxiv_2106_16242.cov_pathGraph`,
  `Papers.arxiv_2106_16242.card_le_card_edgeSet_add_card_connectedComponent`,
  `Papers.arxiv_2106_16242.coe_pathGraph`.
- **Cycle graphs (with discrepancy repair)**:
  `Papers.arxiv_2106_16242.cycleGraph_four_cov_counterexample`,
  `Papers.arxiv_2106_16242.cov_cycleGraph`,
  `Papers.arxiv_2106_16242.coe_cycleGraph`.
- **Complete graphs**: `Papers.arxiv_2106_16242.cov_completeGraph`,
  `Papers.arxiv_2106_16242.sum_choose_two_le_of_sum_eq_of_le_finset`,
  `Papers.arxiv_2106_16242.sum_choose_two_le_of_sum_eq_of_le`,
  `Papers.arxiv_2106_16242.coe_completeGraph`.
- **Complete bipartite graphs (with discrepancy repair)**:
  `Papers.arxiv_2106_16242.completeBipartiteGraph_cov_counterexample`,
  `Papers.arxiv_2106_16242.cov_completeBipartiteGraph`,
  `Papers.arxiv_2106_16242.cov_completeBipartiteGraph_all`.

## Source correspondence

- `NetworkConnectivity.tex` (`arXiv:2106.16242v2`), Section 3
  (lines 142–268).

## Formalization Notes

- In Section 3.1 (Cycle COPVC, Corollary 3.2, lines 178–180), the paper states
  $CO_v^r(C_n) = \lfloor (n - 1) / (\lfloor r(n - 1) \rfloor + 1) \rfloor + 1$, replacing $rn$ by
  $r(n - 1)$ inside the inner floor; `cycleGraph_four_cov_counterexample` refutes this on $C_4$
  at $r = 3 / 4$, and `cov_cycleGraph` proves the corrected formula with $\lfloor rn \rfloor$.
- In Section 3.1 (Complete Bipartite COPVC, Theorem 3.4, lines 196–198), the paper states
  $CO_v^r(K_{a,b}) = \min\{a, a + b - \lfloor r(a + b) \rfloor\}$ for all $r \in (0, 1)$,
  overlooking the regime $r(a + b) < 1$ where isolated surviving vertices still violate the
  failure-state bound; `completeBipartiteGraph_cov_counterexample` refutes the unrestricted formula
  on $K_{1,2}$ at $r = 1 / 4$, `cov_completeBipartiteGraph` proves it under $1 \le r(a + b)$, and
  `cov_completeBipartiteGraph_all` gives the complete piecewise formula.
-/

public section

namespace Papers.arxiv_2106_16242

open SimpleGraph

private lemma natCard_compl_finset {V : Type*} [Fintype V] (S : Finset V) :
    Nat.card (Sᶜ : Set V) = Fintype.card V - S.card := by
  change (Sᶜ : Set V).ncard = Fintype.card V - S.card
  rw [Set.ncard_compl (S : Set V), Set.ncard_coe_finset, Nat.card_eq_fintype_card]

/-! ### 1. Path Graphs: Vertex Connectivity -/

private lemma exists_finset_pathGraph_componentOrderBound (n k : ℕ) :
    ∃ S : Finset (Fin n),
      HasComponentOrderBound ((pathGraph n).induce (Sᶜ : Set (Fin n))) k ∧
        S.card = n / (k + 1) := by
  classical
  have hk_pos : 0 < k + 1 := by omega
  let f : Fin (n / (k + 1)) → Fin n := fun t ↦
    ⟨(k + 1) * t.1 + k, by
      have ht : t.1 + 1 ≤ n / (k + 1) := t.2
      have hmul := Nat.mul_le_mul_left (k + 1) ht
      have hdiv := Nat.mul_div_le n (k + 1)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have hval : (k + 1) * t₁.1 + k = (k + 1) * t₂.1 + k := Fin.ext_iff.mp h
    exact Fin.ext (Nat.mul_left_cancel hk_pos (by omega))
  let S : Finset (Fin n) := Finset.univ.image f
  refine ⟨S, ?_, ?_⟩
  · rw [hasComponentOrderBound_nat_iff]
    intro C
    obtain ⟨v, rfl⟩ := C.exists_rep
    let H := (pathGraph n).induce (Sᶜ : Set (Fin n))
    have hadj_div : ∀ x y : (Sᶜ : Set (Fin n)), H.Adj x y → x.1.1 / (k + 1) = y.1.1 / (k + 1) := by
      have hstep : ∀ a b : Fin n, a ∉ S → a.1 + 1 = b.1 → a.1 / (k + 1) = b.1 / (k + 1) := by
        intro a b ha hab
        have hrem_ne : a.1 % (k + 1) ≠ k := by
          intro hrem
          have hdiv_mod := Nat.div_add_mod a.1 (k + 1)
          have hcomm := Nat.mul_comm (a.1 / (k + 1)) (k + 1)
          have hb_lt : b.1 < n := b.2
          have hq : a.1 / (k + 1) < n / (k + 1) := by
            rw [Nat.lt_div_iff_mul_lt hk_pos]
            omega
          have hfa : f ⟨a.1 / (k + 1), hq⟩ = a := Fin.ext (by dsimp [f]; omega)
          exact ha (Finset.mem_image.mpr ⟨⟨a.1 / (k + 1), hq⟩, Finset.mem_univ _, hfa⟩)
        have hrem_lt : a.1 % (k + 1) < k :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Nat.mod_lt a.1 hk_pos)) hrem_ne
        have hdiv_mod := Nat.div_add_mod a.1 (k + 1)
        have hb_eq : b.1 = (a.1 % (k + 1) + 1) + (k + 1) * (a.1 / (k + 1)) := by omega
        rw [hb_eq, Nat.add_mul_div_left _ _ hk_pos,
          Nat.div_eq_of_lt (by omega : a.1 % (k + 1) + 1 < k + 1), zero_add]
      intro x y hxy
      rw [SimpleGraph.induce_adj, pathGraph_adj] at hxy
      rcases hxy with hxy | hyx
      · exact hstep x.1 y.1 x.2 hxy
      · exact (hstep y.1 x.1 y.2 hyx).symm
    have hreach_div : ∀ w : (Sᶜ : Set (Fin n)),
        H.Reachable v w → v.1.1 / (k + 1) = w.1.1 / (k + 1) := by
      rintro w ⟨p⟩
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hadj_div _ _ h).trans ih
    let g : (H.connectedComponentMk v).supp → Fin k := fun w ↦
      ⟨w.1.1.1 % (k + 1), by
        have hw_not_mem : w.1.1 ∉ S := w.1.2
        have hrem_ne : w.1.1.1 % (k + 1) ≠ k := by
          intro hrem
          have hdiv_mod := Nat.div_add_mod w.1.1.1 (k + 1)
          have hcomm := Nat.mul_comm (w.1.1.1 / (k + 1)) (k + 1)
          have hw_lt : w.1.1.1 < n := w.1.1.2
          have hq : w.1.1.1 / (k + 1) < n / (k + 1) := by
            rw [Nat.lt_div_iff_mul_lt hk_pos]
            omega
          have hfw : f ⟨w.1.1.1 / (k + 1), hq⟩ = w.1.1 := Fin.ext (by dsimp [f]; omega)
          exact hw_not_mem
            (Finset.mem_image.mpr ⟨⟨w.1.1.1 / (k + 1), hq⟩, Finset.mem_univ _, hfw⟩)
        exact Nat.lt_of_le_of_ne
          (Nat.lt_succ_iff.mp (Nat.mod_lt w.1.1.1 hk_pos)) hrem_ne⟩
    have hg_inj : Function.Injective g := by
      intro w₁ w₂ hw
      have hmod : w₁.1.1.1 % (k + 1) = w₂.1.1.1 % (k + 1) := Fin.ext_iff.mp hw
      have hdiv₁ : v.1.1 / (k + 1) = w₁.1.1.1 / (k + 1) :=
        hreach_div w₁.1 (SimpleGraph.ConnectedComponent.exact w₁.2.symm)
      have hdiv₂ : v.1.1 / (k + 1) = w₂.1.1.1 / (k + 1) :=
        hreach_div w₂.1 (SimpleGraph.ConnectedComponent.exact w₂.2.symm)
      have h1 := Nat.div_add_mod w₁.1.1.1 (k + 1)
      have h2 := Nat.div_add_mod w₂.1.1.1 (k + 1)
      rw [← hdiv₁] at h1
      rw [← hdiv₂] at h2
      exact Subtype.ext (Subtype.ext (Fin.ext (by omega)))
    exact (Nat.card_le_card_of_injective g hg_inj).trans_eq (Nat.card_fin k)
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma card_connectedComponent_induce_pathGraph_le (n : ℕ) (S : Finset (Fin n)) :
    Nat.card ((pathGraph n).induce (Sᶜ : Set (Fin n))).ConnectedComponent ≤ S.card + 1 := by
  classical
  let H := (pathGraph n).induce (Sᶜ : Set (Fin n))
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let compSet (C : H.ConnectedComponent) : Finset ℕ :=
    (Finset.univ.filter fun x : (Sᶜ : Set (Fin n)) ↦ H.connectedComponentMk x = C).image
      fun x ↦ x.1.1
  have hcompSet_nonempty : ∀ C : H.ConnectedComponent, (compSet C).Nonempty := by
    intro C
    obtain ⟨v, rfl⟩ := C.exists_rep
    exact ⟨v.1.1, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
  let minIdx (C : H.ConnectedComponent) : ℕ := (compSet C).min' (hcompSet_nonempty C)
  have hminIdx_mem : ∀ C : H.ConnectedComponent,
      ∃ v : (Sᶜ : Set (Fin n)), H.connectedComponentMk v = C ∧ v.1.1 = minIdx C := by
    intro C
    obtain ⟨v, hv_mem, hv_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (compSet C)
      (hcompSet_nonempty C))
    exact ⟨v, (Finset.mem_filter.mp hv_mem).2, hv_eq⟩
  have hminIdx_le : ∀ (C : H.ConnectedComponent) (x : (Sᶜ : Set (Fin n))),
      H.connectedComponentMk x = C → minIdx C ≤ x.1.1 := by
    intro C x hx
    exact Finset.min'_le (compSet C) x.1.1
      (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hpred_mem : ∀ (C : H.ConnectedComponent) (hpos : minIdx C ≠ 0),
      ⟨minIdx C - 1, by
        obtain ⟨v, _, hv⟩ := hminIdx_mem C
        have hvn : v.1.1 < n := v.1.2
        omega⟩ ∈ S := by
    intro C hpos
    obtain ⟨v, hvC, hv_eq⟩ := hminIdx_mem C
    have hvn : v.1.1 < n := v.1.2
    let u₀ : Fin n := ⟨minIdx C - 1, by omega⟩
    by_contra hu₀
    let u : (Sᶜ : Set (Fin n)) := ⟨u₀, hu₀⟩
    have hadj : H.Adj u v := by
      rw [SimpleGraph.induce_adj, pathGraph_adj]
      left
      dsimp [u, u₀]
      omega
    have huC : H.connectedComponentMk u = C :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hvC
    have hle := hminIdx_le C u huC
    dsimp [u, u₀] at hle
    omega
  let φ : H.ConnectedComponent → Option S := fun C ↦
    if h0 : minIdx C = 0 then none
    else some ⟨⟨minIdx C - 1, by
      obtain ⟨v, _, hv⟩ := hminIdx_mem C
      have hvn : v.1.1 < n := v.1.2
      omega⟩, hpred_mem C h0⟩
  have hφ_inj : Function.Injective φ := by
    intro C₁ C₂ hφ
    have hmin_eq : minIdx C₁ = minIdx C₂ := by
      by_cases h1 : minIdx C₁ = 0 <;> by_cases h2 : minIdx C₂ = 0
      · exact h1.trans h2.symm
      · simp [φ, h1, h2] at hφ
      · simp [φ, h1, h2] at hφ
      · simp only [φ, h1, ↓reduceDIte, h2, Option.some.injEq, Subtype.mk.injEq,
          Fin.mk.injEq] at hφ
        omega
    obtain ⟨v₁, hv₁C, hv₁_eq⟩ := hminIdx_mem C₁
    obtain ⟨v₂, hv₂C, hv₂_eq⟩ := hminIdx_mem C₂
    have hv_eq : v₁ = v₂ := Subtype.ext (Fin.ext (hv₁_eq.trans (hmin_eq.trans hv₂_eq.symm)))
    rw [← hv₁C, ← hv₂C, hv_eq]
  exact (Nat.card_le_card_of_injective φ hφ_inj).trans_eq
    (by rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe])

private lemma card_ge_of_pathGraph_componentOrderBound {n k : ℕ} {S : Finset (Fin n)}
    (hS : HasComponentOrderBound ((pathGraph n).induce (Sᶜ : Set (Fin n))) k) :
    n / (k + 1) ≤ S.card := by
  classical
  rw [hasComponentOrderBound_nat_iff] at hS
  let H := (pathGraph n).induce (Sᶜ : Set (Fin n))
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcompl_card : Nat.card (Sᶜ : Set (Fin n)) ≤ Nat.card H.ConnectedComponent * k := by
    rw [← SimpleGraph.sum_connectedComponent_ncard_supp H, Nat.card_eq_fintype_card]
    calc ∑ C : H.ConnectedComponent, C.supp.ncard
        ≤ ∑ _C : H.ConnectedComponent, k := Finset.sum_le_sum fun C _ ↦ hS C
      _ = Fintype.card H.ConnectedComponent * k := by simp
  have htotal : n = Nat.card (Sᶜ : Set (Fin n)) + S.card := by
    rw [natCard_compl_finset, Fintype.card_fin]
    have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    omega
  have hcomp_le := card_connectedComponent_induce_pathGraph_le n S
  have hlt : n < (S.card + 1) * (k + 1) := by
    have hmul : Nat.card H.ConnectedComponent * k ≤ (S.card + 1) * k :=
      Nat.mul_le_mul_right k hcomp_le
    nlinarith
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr hlt)

/-- Component order proportion vertex connectivity of a path graph `P_n` at proportion `r ≥ 0`
equals `n / (Nat.floor (r * n) + 1)`. -/
theorem cov_pathGraph {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    cov r (SimpleGraph.pathGraph n) = n / (Nat.floor (r * n) + 1) := by
  have hrn : 0 ≤ r * n := mul_nonneg hr0 (Nat.cast_nonneg n)
  rw [cov_eq_iff]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · obtain ⟨S, hbound, hcard⟩ := exists_finset_pathGraph_componentOrderBound n (Nat.floor (r * n))
    refine ⟨S, ?_, hcard⟩
    rw [isVertexDisconnectingSet_iff, Fintype.card_fin, hasComponentOrderBound_floor_iff _ hrn]
    exact hbound
  · rw [isVertexDisconnectingSet_iff, Fintype.card_fin,
      hasComponentOrderBound_floor_iff _ hrn] at hS
    exact card_ge_of_pathGraph_componentOrderBound hS

/-! ### 2. Cycle Graphs: Vertex Connectivity and Discrepancy Repair -/

private lemma fin_add_one_sub_one {m : ℕ} (a : ℕ) (ha : a < m + 2) :
    ((1 : Fin (m + 3)) + ⟨a, by omega⟩ : Fin (m + 3)).1 = 1 + a := by
  rw [Fin.val_add, Fin.val_one',
    Nat.mod_eq_of_lt (by omega : 1 < m + 3),
    Nat.mod_eq_of_lt (by omega : 1 + a < m + 3)]

private def cycleGraphInduceComplIso (m : ℕ) (v : Fin (m + 3)) :
    (cycleGraph (m + 3)).induce ({v}ᶜ : Set (Fin (m + 3))) ≃g pathGraph (m + 2) := by
  let toFin (i : Fin (m + 2)) : Fin (m + 3) := v + (1 + ⟨i.1, by omega⟩)
  have hne : ∀ i : Fin (m + 2), toFin i ≠ v := by
    intro i h
    have h0 : (1 : Fin (m + 3)) + ⟨i.1, by omega⟩ = 0 := by
      have := congrArg (· - v) h
      simpa [toFin, add_sub_cancel_left] using this
    have hval := congrArg Fin.val h0
    rw [fin_add_one_sub_one i.1 i.2, Fin.val_zero] at hval
    omega
  let toFun : ({v}ᶜ : Set (Fin (m + 3))) → Fin (m + 2) := fun x ↦
    ⟨(x.1 - v).1 - 1, by
      have hx : x.1 ≠ v := x.2
      have hpos : 0 < (x.1 - v).1 := Nat.pos_of_ne_zero fun h0 ↦
        hx (sub_eq_zero.mp (Fin.ext h0))
      have hlt : (x.1 - v).1 < m + 3 := (x.1 - v).2
      omega⟩
  have hleft : ∀ x : ({v}ᶜ : Set (Fin (m + 3))), toFin (toFun x) = x.1 := by
    intro x
    have hx : x.1 ≠ v := x.2
    have hpos : 0 < (x.1 - v).1 := Nat.pos_of_ne_zero fun h0 ↦
      hx (sub_eq_zero.mp (Fin.ext h0))
    have h1 : (1 : Fin (m + 3)) + ⟨(toFun x).1, by omega⟩ = x.1 - v := by
      ext
      rw [fin_add_one_sub_one (toFun x).1 (toFun x).2]
      dsimp [toFun]
      omega
    dsimp [toFin]
    rw [h1, add_sub_cancel]
  refine
    { toFun := toFun
      invFun := fun i ↦ ⟨toFin i, hne i⟩
      left_inv := fun x ↦ Subtype.ext (hleft x)
      right_inv := fun i ↦ by
        ext
        have hsub_eq : toFin i - v = (1 : Fin (m + 3)) + ⟨i.1, by omega⟩ :=
          add_sub_cancel_left v _
        dsimp [toFun]
        rw [hsub_eq, fin_add_one_sub_one i.1 i.2]
        omega
      map_rel_iff' := by
        intro x y
        rw [SimpleGraph.induce_adj, cycleGraph_adj, pathGraph_adj]
        have hdiff : ∀ a b : Fin (m + 2),
            (b.1 + 1 = a.1 ↔ (⟨a.1, by omega⟩ : Fin (m + 3)) - ⟨b.1, by omega⟩ = 1) := by
          intro a b
          have ha : a.1 < m + 2 := a.2
          have hb : b.1 < m + 2 := b.2
          rw [sub_eq_iff_eq_add, Fin.ext_iff, fin_add_one_sub_one b.1 hb]
          dsimp only
          omega
        have htx := (toFun x).2
        have hty := (toFun y).2
        have hxy : x.1 - y.1 =
            (⟨(toFun x).1, by omega⟩ : Fin (m + 3)) - ⟨(toFun y).1, by omega⟩ := by
          conv_lhs => rw [← hleft x, ← hleft y]
          dsimp [toFin]
          rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
        have hyx : y.1 - x.1 =
            (⟨(toFun y).1, by omega⟩ : Fin (m + 3)) - ⟨(toFun x).1, by omega⟩ := by
          conv_lhs => rw [← hleft x, ← hleft y]
          dsimp [toFin]
          rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
        rw [hxy, hyx, or_comm]
        exact or_congr (hdiff (toFun x) (toFun y)) (hdiff (toFun y) (toFun x)) }

private lemma exists_insert_induceCompl_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {v : V}
    (φ : G.induce ({v}ᶜ : Set V) ≃g H) (S₀ : Finset W) :
    ∃ S : Finset V, S.card = S₀.card + 1 ∧
      Nonempty (G.induce (Sᶜ : Set V) ≃g H.induce (S₀ᶜ : Set W)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  let f : W ↪ V := ⟨fun w ↦ (φ.symm w).1, fun w₁ w₂ h ↦
    φ.symm.injective (Subtype.ext h)⟩
  let S : Finset V := insert v (S₀.map f)
  have hv_not_mem : v ∉ S₀.map f := by
    simp only [Finset.mem_map, f]
    rintro ⟨w, _, hw⟩
    exact (φ.symm w).2 (Set.mem_singleton_iff.mpr hw)
  have hcard : S.card = S₀.card + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_mem, Finset.card_map]
  have hmem_S : ∀ u : V, u ∈ S ↔ u = v ∨ ∃ w ∈ S₀, (φ.symm w).1 = u := by
    intro u
    simp only [S, Finset.mem_insert, Finset.mem_map, f]
    rfl
  refine ⟨S, hcard, ⟨?_⟩⟩
  refine
    { toFun := fun u ↦ ⟨φ ⟨u.1, fun hu ↦ u.2 ((hmem_S u.1).mpr (Or.inl hu))⟩, by
        intro hmem
        have huS : u.1 ∈ S := by
          rw [hmem_S]
          refine Or.inr ⟨_, hmem, ?_⟩
          simp
        exact u.2 huS⟩
      invFun := fun w ↦ ⟨(φ.symm w.1).1, by
        rw [Set.mem_compl_iff, Finset.mem_coe, hmem_S]
        rintro (heq | ⟨w', hw', heq⟩)
        · exact (φ.symm w.1).2 (Set.mem_singleton_iff.mpr heq)
        · have hw_eq : w' = w.1 := φ.symm.injective (Subtype.ext heq)
          exact w.2 (hw_eq ▸ hw')⟩
      left_inv := fun u ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (by simp)
      map_rel_iff' := fun {u₁ u₂} ↦ φ.map_rel_iff }

private lemma exists_erase_induceCompl_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {v : V}
    (φ : G.induce ({v}ᶜ : Set V) ≃g H) {S : Finset V} (hv : v ∈ S) :
    ∃ S₀ : Finset W, S₀.card + 1 = S.card ∧
      Nonempty (H.induce (S₀ᶜ : Set W) ≃g G.induce (Sᶜ : Set V)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  let S₀ : Finset W := (Finset.univ.filter fun x : ({v}ᶜ : Set V) ↦ x.1 ∈ S).image φ
  have hmem_S₀ : ∀ w : W, w ∈ S₀ ↔ (φ.symm w).1 ∈ S := by
    intro w
    simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      simpa using hxS
    · intro hwS
      exact ⟨φ.symm w, hwS, φ.apply_symm_apply w⟩
  have hcard : S₀.card + 1 = S.card := by
    rw [Finset.card_image_of_injective _ φ.injective]
    have hbij : (Finset.univ.filter fun x : ({v}ᶜ : Set V) ↦ x.1 ∈ S).card =
        (S.erase v).card := by
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_erase.mpr ⟨x.2, hx.2⟩
      · intro x₁ _ x₂ _ h
        exact Subtype.ext h
      · intro u hu
        rw [Finset.mem_erase] at hu
        exact ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
    rw [hbij, Finset.card_erase_add_one hv]
  refine ⟨S₀, hcard, ⟨?_⟩⟩
  refine
    { toFun := fun w ↦ ⟨(φ.symm w.1).1, fun hu ↦ w.2 ((hmem_S₀ w.1).mpr hu)⟩
      invFun := fun u ↦ ⟨φ ⟨u.1, fun heq ↦ u.2 (heq ▸ hv)⟩, by
        rw [Set.mem_compl_iff, Finset.mem_coe, hmem_S₀]
        have hu : u.1 ∉ S := u.2
        simpa using hu⟩
      left_inv := fun w ↦ Subtype.ext (by simp)
      right_inv := fun u ↦ Subtype.ext (by simp)
      map_rel_iff' := fun {w₁ w₂} ↦ φ.symm.map_rel_iff }

/-- Repaired component order proportion vertex connectivity of a cycle graph `C_n` (`n ≥ 3`) at
proportion `r ∈ (0, 1)`, correcting the inner floor argument from `r(n - 1)` to `rn`. -/
theorem cov_cycleGraph {n : ℕ} {r : ℝ} (hn : 3 ≤ n) (hr0 : 0 < r) (hr1 : r < 1) :
    cov r (SimpleGraph.cycleGraph n) = (n - 1) / (Nat.floor (r * n) + 1) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hrn : 0 ≤ r * ((m + 3 : ℕ) : ℝ) := mul_nonneg hr0.le (Nat.cast_nonneg _)
  let k := Nat.floor (r * ((m + 3 : ℕ) : ℝ))
  have hk_eq : Nat.floor (r * ((m + 3 : ℕ) : ℝ)) = k := rfl
  change cov r (cycleGraph (m + 3)) = (m + 2) / (k + 1) + 1
  rw [cov_eq_iff]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · obtain ⟨S₀, hbound₀, hcard₀⟩ := exists_finset_pathGraph_componentOrderBound (m + 2) k
    obtain ⟨S, hcard, ⟨ψ⟩⟩ :=
      exists_insert_induceCompl_iso (cycleGraphInduceComplIso m (0 : Fin (m + 3))) S₀
    refine ⟨S, ?_, by omega⟩
    rw [isVertexDisconnectingSet_iff, Fintype.card_fin, hasComponentOrderBound_floor_iff _ hrn,
      hk_eq, hasComponentOrderBound_iso_iff ψ]
    exact hbound₀
  · have hSne : S.Nonempty := by
      by_contra hsempty
      rw [Finset.not_nonempty_iff_eq_empty] at hsempty
      subst hsempty
      rw [isVertexDisconnectingSet_empty_iff, isFailureState_iff, Fintype.card_fin,
        hasComponentOrderBound_iff] at hS
      have hconn : (cycleGraph (m + 3)).Connected := connected_cycleGraph_add_one
      let C := (cycleGraph (m + 3)).connectedComponentMk (0 : Fin (m + 3))
      have hsupp : C.supp = Set.univ := by
        ext x
        simpa [C] using hconn.preconnected x (0 : Fin (m + 3))
      have hC := hS C
      rw [hsupp, Nat.card_univ, Nat.card_fin] at hC
      have hpos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
      have hlt : r * ((m + 3 : ℕ) : ℝ) < 1 * ((m + 3 : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_right hr1 hpos
      linarith
    obtain ⟨v, hv⟩ := hSne
    obtain ⟨S₀, hcard, ⟨ψ⟩⟩ :=
      exists_erase_induceCompl_iso (cycleGraphInduceComplIso m v) hv
    rw [isVertexDisconnectingSet_iff, Fintype.card_fin, hasComponentOrderBound_floor_iff _ hrn,
      hk_eq, ← hasComponentOrderBound_iso_iff ψ] at hS
    have hge := card_ge_of_pathGraph_componentOrderBound hS
    omega

/-- Counterexample refuting the paper's unadjusted cycle formula on `C_4` at `r = 3 / 4`: the true
connectivity is `1`, whereas substituting `r(n - 1)` into the inner floor yields `2`. -/
theorem cycleGraph_four_cov_counterexample :
    cov (3 / 4 : ℝ) (SimpleGraph.cycleGraph 4) = 1 ∧
      (4 - 1) / (Nat.floor ((3 / 4 : ℝ) * (4 - 1)) + 1) + 1 = 2 := by
  have hfl : Nat.floor ((3 / 4 : ℝ) * (4 - 1)) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [cov_cycleGraph (by omega) (by norm_num) (by norm_num)]
    norm_num
  · rw [hfl]

/-! ### 3. Complete Graphs: Vertex Connectivity -/

private lemma hasComponentOrderBound_top_iff {W : Type*} [Fintype W] (k : ℕ) :
    HasComponentOrderBound (⊤ : SimpleGraph W) k ↔ Fintype.card W ≤ k := by
  rw [hasComponentOrderBound_nat_iff]
  refine ⟨fun h ↦ ?_, fun hle C ↦ ?_⟩
  · by_cases hne : Nonempty W
    · obtain ⟨w⟩ := hne
      have hw := h ((⊤ : SimpleGraph W).connectedComponentMk w)
      rwa [SimpleGraph.ConnectedComponent.top_supp_eq_univ, Nat.card_univ,
        Nat.card_eq_fintype_card] at hw
    · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
      exact Nat.zero_le k
  · calc Nat.card C.supp
        ≤ Nat.card (Set.univ : Set W) := Nat.card_mono (Set.toFinite _) (Set.subset_univ _)
      _ = Fintype.card W := by rw [Nat.card_univ, Nat.card_eq_fintype_card]
      _ ≤ k := hle

/-- Component order proportion vertex connectivity of a complete graph `K_n` at proportion
`r ≥ 0` equals `n - Nat.floor (r * n)`. -/
theorem cov_completeGraph {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    cov r (⊤ : SimpleGraph (Fin n)) = n - Nat.floor (r * n) := by
  have hrn : 0 ≤ r * n := mul_nonneg hr0 (Nat.cast_nonneg n)
  let k := Nat.floor (r * n)
  have hS_iff : ∀ S : Finset (Fin n),
      IsVertexDisconnectingSet r (⊤ : SimpleGraph (Fin n)) S ↔ n - k ≤ S.card := by
    intro S
    rw [isVertexDisconnectingSet_iff, Fintype.card_fin, hasComponentOrderBound_floor_iff _ hrn,
      SimpleGraph.induce_top, hasComponentOrderBound_top_iff]
    have hcompl : Fintype.card (Sᶜ : Set (Fin n)) = n - S.card := by
      rw [← Nat.card_eq_fintype_card, natCard_compl_finset, Fintype.card_fin]
    have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    rw [hcompl]
    omega
  rw [cov_eq_iff]
  refine ⟨?_, fun S hS ↦ (hS_iff S).mp hS⟩
  obtain ⟨S, _, hcard⟩ := (Finset.univ : Finset (Fin n)).exists_subset_card_eq
    (by simp : n - k ≤ (Finset.univ : Finset (Fin n)).card)
  exact ⟨S, (hS_iff S).mpr (by omega), hcard⟩

/-! ### 4. Complete Bipartite Graphs: Vertex Connectivity and Discrepancy Repair -/

private lemma completeBipartiteGraph_induce_preconnected {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)}
    {i₀ : Fin a} {j₀ : Fin b} (hi₀ : Sum.inl i₀ ∉ S) (hj₀ : Sum.inr j₀ ∉ S) :
    ((completeBipartiteGraph (Fin a) (Fin b)).induce (Sᶜ : Set (Fin a ⊕ Fin b))).Preconnected := by
  let G := completeBipartiteGraph (Fin a) (Fin b)
  let H := G.induce (Sᶜ : Set (Fin a ⊕ Fin b))
  let vL : (Sᶜ : Set (Fin a ⊕ Fin b)) := ⟨Sum.inl i₀, hi₀⟩
  let vR : (Sᶜ : Set (Fin a ⊕ Fin b)) := ⟨Sum.inr j₀, hj₀⟩
  have hvLR : H.Adj vL vR := by simp [H, G, vL, vR]
  have htoL : ∀ x : (Sᶜ : Set (Fin a ⊕ Fin b)), H.Reachable x vL := by
    rintro ⟨i | j, hx⟩
    · have h1 : H.Adj ⟨Sum.inl i, hx⟩ vR := by simp [H, G, vR]
      exact h1.reachable.trans hvLR.symm.reachable
    · have h1 : H.Adj ⟨Sum.inr j, hx⟩ vL := by simp [H, G, vL]
      exact h1.reachable
  intro x y
  exact (htoL x).trans (htoL y).symm

private lemma completeBipartiteGraph_induce_eq_bot_left {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)}
    (hL : ∀ i : Fin a, Sum.inl i ∈ S) :
    (completeBipartiteGraph (Fin a) (Fin b)).induce (Sᶜ : Set (Fin a ⊕ Fin b)) = ⊥ := by
  ext ⟨i₁ | j₁, h₁⟩ ⟨i₂ | j₂, h₂⟩
  · exact absurd (hL i₁) h₁
  · exact absurd (hL i₁) h₁
  · exact absurd (hL i₂) h₂
  · simp

private lemma card_left_add_card_right_le {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) :
    (Finset.univ.filter fun i : Fin a ↦ (Sum.inl i : Fin a ⊕ Fin b) ∈ S).card +
      (Finset.univ.filter fun j : Fin b ↦ (Sum.inr j : Fin a ⊕ Fin b) ∈ S).card ≤ S.card := by
  classical
  let SL : Finset (Fin a ⊕ Fin b) :=
    (Finset.univ.filter fun i : Fin a ↦ (Sum.inl i : Fin a ⊕ Fin b) ∈ S).image Sum.inl
  let SR : Finset (Fin a ⊕ Fin b) :=
    (Finset.univ.filter fun j : Fin b ↦ (Sum.inr j : Fin a ⊕ Fin b) ∈ S).image Sum.inr
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    simp [SL, SR]
  have hsub : SL ∪ SR ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxL | hxR
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxL
      exact (Finset.mem_filter.mp hi).2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxR
      exact (Finset.mem_filter.mp hj).2
  have hcardL : SL.card =
      (Finset.univ.filter fun i : Fin a ↦ (Sum.inl i : Fin a ⊕ Fin b) ∈ S).card :=
    Finset.card_image_of_injective _ Sum.inl_injective
  have hcardR : SR.card =
      (Finset.univ.filter fun j : Fin b ↦ (Sum.inr j : Fin a ⊕ Fin b) ∈ S).card :=
    Finset.card_image_of_injective _ Sum.inr_injective
  rw [← hcardL, ← hcardR, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

/-- Repaired component order proportion vertex connectivity of
`completeBipartiteGraph (Fin a) (Fin b)` (`a ≤ b`) at `r > 0` under `1 ≤ r * (a + b)`. -/
theorem cov_completeBipartiteGraph {a b : ℕ} {r : ℝ} (hab : a ≤ b) (hr0 : 0 < r)
    (hrab : 1 ≤ r * (a + b)) :
    cov r (completeBipartiteGraph (Fin a) (Fin b)) =
      min a (a + b - Nat.floor (r * (a + b))) := by
  classical
  let G := completeBipartiteGraph (Fin a) (Fin b)
  have hcardV : (Fintype.card (Fin a ⊕ Fin b) : ℝ) = (a : ℝ) + b := by
    simp [Nat.cast_add]
  have hrn : 0 ≤ r * Fintype.card (Fin a ⊕ Fin b) := by
    rw [hcardV]
    exact mul_nonneg hr0.le (by positivity)
  let k := Nat.floor (r * (a + b))
  have hk_eq : Nat.floor (r * Fintype.card (Fin a ⊕ Fin b)) = k := by
    rw [hcardV]
  have hk_pos : 1 ≤ k := (Nat.one_le_floor_iff _).mpr hrab
  rw [cov_eq_iff]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · by_cases ha_le : a ≤ a + b - k
    · have hmin : min a (a + b - k) = a := Nat.min_eq_left ha_le
      let S : Finset (Fin a ⊕ Fin b) := Finset.univ.image Sum.inl
      have hcard : S.card = a := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
      refine ⟨S, ?_, hcard.trans hmin.symm⟩
      rw [isVertexDisconnectingSet_iff, hasComponentOrderBound_floor_iff _ hrn, hk_eq,
        completeBipartiteGraph_induce_eq_bot_left (fun i ↦
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)]
      exact hasComponentOrderBound_bot (by exact_mod_cast hk_pos)
    · push Not at ha_le
      have hle_a : a + b - k ≤ a := ha_le.le
      have hmin : min a (a + b - k) = a + b - k := Nat.min_eq_right hle_a
      obtain ⟨SL, _, hSL_card⟩ := (Finset.univ : Finset (Fin a)).exists_subset_card_eq
        (n := a + b - k) (by simpa using hle_a)
      let S : Finset (Fin a ⊕ Fin b) := SL.image Sum.inl
      have hcard : S.card = a + b - k := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, hSL_card]
      refine ⟨S, ?_, hcard.trans hmin.symm⟩
      rw [isVertexDisconnectingSet_iff, hasComponentOrderBound_floor_iff _ hrn, hk_eq,
        hasComponentOrderBound_nat_iff]
      intro C
      have hC_le : Nat.card C.supp ≤ Nat.card (Sᶜ : Set (Fin a ⊕ Fin b)) := by
        calc Nat.card C.supp
            ≤ Nat.card (Set.univ : Set (Sᶜ : Set (Fin a ⊕ Fin b))) :=
              Nat.card_mono (Set.toFinite _) (Set.subset_univ _)
          _ = Nat.card (Sᶜ : Set (Fin a ⊕ Fin b)) := Nat.card_univ
      rw [natCard_compl_finset, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hC_le
      omega
  · rw [isVertexDisconnectingSet_iff, hasComponentOrderBound_floor_iff _ hrn, hk_eq,
      hasComponentOrderBound_nat_iff] at hS
    let SL := Finset.univ.filter fun i : Fin a ↦ (Sum.inl i : Fin a ⊕ Fin b) ∈ S
    let SR := Finset.univ.filter fun j : Fin b ↦ (Sum.inr j : Fin a ⊕ Fin b) ∈ S
    have hLR : SL.card + SR.card ≤ S.card := card_left_add_card_right_le S
    by_cases hL : SL.card = a
    · exact (Nat.min_le_left a _).trans (by omega)
    · by_cases hR : SR.card = b
      · exact (Nat.min_le_left a _).trans (by omega)
      · have hL_lt : SL.card < a :=
          lt_of_le_of_ne ((Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans
            (Fintype.card_fin a))) hL
        have hR_lt : SR.card < b :=
          lt_of_le_of_ne ((Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans
            (Fintype.card_fin b))) hR
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin a, Sum.inl i₀ ∉ S := by
          by_contra hall
          push Not at hall
          have hSL_eq : SL = Finset.univ := Finset.filter_eq_self.mpr fun i _ ↦ hall i
          have : SL.card = a := by rw [hSL_eq, Finset.card_univ, Fintype.card_fin]
          exact hL this
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin b, Sum.inr j₀ ∉ S := by
          by_contra hall
          push Not at hall
          have hSR_eq : SR = Finset.univ := Finset.filter_eq_self.mpr fun j _ ↦ hall j
          have : SR.card = b := by rw [hSR_eq, Finset.card_univ, Fintype.card_fin]
          exact hR this
        have hpre := completeBipartiteGraph_induce_preconnected hi₀ hj₀
        let H := G.induce (Sᶜ : Set (Fin a ⊕ Fin b))
        let v₀ : (Sᶜ : Set (Fin a ⊕ Fin b)) := ⟨Sum.inl i₀, hi₀⟩
        let C := H.connectedComponentMk v₀
        have hsupp : C.supp = Set.univ := by
          ext x
          simpa [C] using hpre x v₀
        have hC := hS C
        rw [hsupp, Nat.card_univ, natCard_compl_finset, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin] at hC
        exact (Nat.min_le_right a _).trans (by omega)

/-- Complete piecewise formula for component order proportion vertex connectivity of
`completeBipartiteGraph (Fin a) (Fin b)` (`a ≤ b`) for all `r > 0`. -/
theorem cov_completeBipartiteGraph_all {a b : ℕ} {r : ℝ} (hab : a ≤ b) (hr0 : 0 < r) :
    cov r (completeBipartiteGraph (Fin a) (Fin b)) =
      if r * (a + b) < 1 then a + b else min a (a + b - Nat.floor (r * (a + b))) := by
  split_ifs with hlt
  · refine le_antisymm ?_ ?_
    · exact (cov_le_card_verts r (completeBipartiteGraph (Fin a) (Fin b))).trans_eq
        (by simp [Fintype.card_sum])
    · rw [le_cov_iff]
      intro S hS
      rw [isVertexDisconnectingSet_iff, hasComponentOrderBound_iff] at hS
      have hcardV : (Fintype.card (Fin a ⊕ Fin b) : ℝ) = (a : ℝ) + b := by
        simp [Nat.cast_add]
      have hS_univ : S = Finset.univ := by
        by_contra hne
        obtain ⟨x, hx⟩ : ∃ x : Fin a ⊕ Fin b, x ∉ S := by
          by_contra hall
          push Not at hall
          exact hne (Finset.eq_univ_iff_forall.mpr hall)
        let H := (completeBipartiteGraph (Fin a) (Fin b)).induce (Sᶜ : Set (Fin a ⊕ Fin b))
        let C := H.connectedComponentMk ⟨x, hx⟩
        have hC := hS C
        rw [hcardV] at hC
        have : Fintype C.supp := Fintype.ofFinite _
        have hpos : 1 ≤ Nat.card C.supp := by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_pos_iff.mpr ⟨⟨⟨x, hx⟩, rfl⟩⟩
        have h1 : (1 : ℝ) ≤ (Nat.card C.supp : ℝ) := by exact_mod_cast hpos
        linarith
      rw [hS_univ, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  · exact cov_completeBipartiteGraph hab hr0 (not_lt.mp hlt)

/-- Counterexample refuting the paper's unrestricted complete bipartite formula on `K_{1,2}` at
`r = 1 / 4`: the true connectivity is `3`, whereas the formula evaluates to `1`. -/
theorem completeBipartiteGraph_cov_counterexample :
    cov (1 / 4 : ℝ) (completeBipartiteGraph (Fin 1) (Fin 2)) = 3 ∧
      min 1 (1 + 2 - Nat.floor ((1 / 4 : ℝ) * (1 + 2))) = 1 := by
  have hfl : Nat.floor ((1 / 4 : ℝ) * (1 + 2)) = 0 :=
    Nat.floor_eq_zero.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [cov_completeBipartiteGraph_all (by omega) (by norm_num)]
    norm_num
  · rw [hfl]
    norm_num

/-! ### 5. Path Graphs: Edge Connectivity -/

/-- General forest component-edge inequality: in any finite simple graph `H`, the number of
vertices is at most the number of edges plus the number of connected components. -/
theorem card_le_card_edgeSet_add_card_connectedComponent
    {V : Type*} [Fintype V] (H : SimpleGraph V) :
    Fintype.card V ≤ H.edgeSet.ncard + Nat.card H.ConnectedComponent := by
  classical
  obtain ⟨F, hFH, hF, hreach⟩ := H.exists_isAcyclic_reachable_eq_le
  have heqv : F.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := Quot.lift H.connectedComponentMk (fun _ _ h ↦ Quot.sound (hreach ▸ h))
      invFun := Quot.lift F.connectedComponentMk (fun _ _ h ↦ Quot.sound (hreach.symm ▸ h))
      left_inv := Quot.ind fun _ ↦ rfl
      right_inv := Quot.ind fun _ ↦ rfl }
  have hF_eq := hF.ncard_edgeSet_add_card_connectedComponent
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hC : Nat.card F.ConnectedComponent = Nat.card H.ConnectedComponent := Nat.card_congr heqv
  have hE : F.edgeSet.ncard ≤ H.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFH) (Set.toFinite _)
  omega

private lemma exists_finset_pathGraph_edge_componentOrderBound (n k : ℕ) (hk : 1 ≤ k) :
    ∃ E' : Finset (Sym2 (Fin n)),
      (E' : Set (Sym2 (Fin n))) ⊆ (pathGraph n).edgeSet ∧
        HasComponentOrderBound ((pathGraph n).deleteEdges (E' : Set (Sym2 (Fin n)))) k ∧
          E'.card ≤ (n - 1) / k := by
  classical
  have hbound_t : ∀ t : Fin ((n - 1) / k), k * t.1 + k ≤ n - 1 := fun t ↦ by
    have ht : t.1 + 1 ≤ (n - 1) / k := t.2
    have hmul := Nat.mul_le_mul_left k ht
    have hdiv := Nat.mul_div_le (n - 1) k
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  let f : Fin ((n - 1) / k) → Sym2 (Fin n) := fun t ↦
    s(⟨k * t.1 + (k - 1), by have := hbound_t t; omega⟩,
      ⟨k * t.1 + k, by have := hbound_t t; omega⟩)
  let E' : Finset (Sym2 (Fin n)) := Finset.univ.image f
  have hsub : (E' : Set (Sym2 (Fin n))) ⊆ (pathGraph n).edgeSet := by
    intro e he
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at he
    obtain ⟨t, rfl⟩ := he
    rw [SimpleGraph.mem_edgeSet, pathGraph_adj]
    left
    dsimp [f]
    omega
  refine ⟨E', hsub, ?_, Finset.card_image_le.trans_eq (by simp)⟩
  rw [hasComponentOrderBound_nat_iff]
  intro C
  obtain ⟨v, rfl⟩ := C.exists_rep
  let H := (pathGraph n).deleteEdges (E' : Set (Sym2 (Fin n)))
  have hadj_div : ∀ x y : Fin n, H.Adj x y → x.1 / k = y.1 / k := by
    have hstep : ∀ a b : Fin n, a.1 + 1 = b.1 → s(a, b) ∉ E' → a.1 / k = b.1 / k := by
      intro a b hab hne
      have hrem_ne : a.1 % k ≠ k - 1 := by
        intro hrem
        have hdiv_mod := Nat.div_add_mod a.1 k
        have hb_lt : b.1 < n := b.2
        have hq : a.1 / k < (n - 1) / k := by
          have hle_div : a.1 / k + 1 ≤ (n - 1) / k := by
            rw [Nat.le_div_iff_mul_le hk]
            have hadd : (a.1 / k + 1) * k = k * (a.1 / k) + k := by ring
            omega
          exact hle_div
        have hfa : f ⟨a.1 / k, hq⟩ = s(a, b) := by
          have hu_eq : (⟨k * (a.1 / k) + (k - 1), by
            have := hbound_t ⟨a.1 / k, hq⟩; omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
          have hv_eq : (⟨k * (a.1 / k) + k, by
            have := hbound_t ⟨a.1 / k, hq⟩; omega⟩ : Fin n) = b := Fin.ext (by dsimp only; omega)
          change s(⟨k * (a.1 / k) + (k - 1), _⟩, ⟨k * (a.1 / k) + k, _⟩) = s(a, b)
          rw [hu_eq, hv_eq]
        exact hne (Finset.mem_image.mpr ⟨⟨a.1 / k, hq⟩, Finset.mem_univ _, hfa⟩)
      have hrem_lt : a.1 % k < k - 1 :=
        Nat.lt_of_le_of_ne (by have := Nat.mod_lt a.1 hk; omega) hrem_ne
      have hdiv_mod := Nat.div_add_mod a.1 k
      have hb_eq : b.1 = (a.1 % k + 1) + k * (a.1 / k) := by omega
      rw [hb_eq, Nat.add_mul_div_left _ _ hk,
        Nat.div_eq_of_lt (by omega : a.1 % k + 1 < k), zero_add]
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj, pathGraph_adj] at hxy
    rcases hxy.1 with hxy' | hyx'
    · exact hstep x y hxy' hxy.2
    · exact (hstep y x hyx' (by rw [Sym2.eq_swap]; exact hxy.2)).symm
  have hreach_div : ∀ w : Fin n, H.Reachable v w → v.1 / k = w.1 / k := by
    rintro w ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj_div _ _ h).trans ih
  let g : (H.connectedComponentMk v).supp → Fin k := fun w ↦
    ⟨w.1.1 % k, Nat.mod_lt w.1.1 hk⟩
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ hw
    have hmod : w₁.1.1 % k = w₂.1.1 % k := Fin.ext_iff.mp hw
    have hdiv₁ : v.1 / k = w₁.1.1 / k :=
      hreach_div w₁.1 (SimpleGraph.ConnectedComponent.exact w₁.2.symm)
    have hdiv₂ : v.1 / k = w₂.1.1 / k :=
      hreach_div w₂.1 (SimpleGraph.ConnectedComponent.exact w₂.2.symm)
    have h1 := Nat.div_add_mod w₁.1.1 k
    have h2 := Nat.div_add_mod w₂.1.1 k
    rw [← hdiv₁] at h1
    rw [← hdiv₂] at h2
    exact Subtype.ext (Fin.ext (by omega))
  exact (Nat.card_le_card_of_injective g hg_inj).trans_eq (Nat.card_fin k)

/-- Component order proportion edge connectivity of a path graph `P_n` (`n ≥ 1`) at proportion
`r > 0` with `1 ≤ Nat.floor (r * n)` equals `(n - 1) / Nat.floor (r * n)`. -/
theorem coe_pathGraph {n : ℕ} {r : ℝ} (hn : 0 < n) (hr0 : 0 < r)
    (hk : 1 ≤ Nat.floor (r * n)) :
    coe r (SimpleGraph.pathGraph n) = (n - 1) / Nat.floor (r * n) := by
  classical
  have hrn : 0 ≤ r * n := mul_nonneg hr0.le (Nat.cast_nonneg n)
  let k := Nat.floor (r * n)
  refine le_antisymm ?_ ?_
  · obtain ⟨E', hsub, hbound, hcard⟩ := exists_finset_pathGraph_edge_componentOrderBound n k hk
    refine (coe_le_card ?_).trans hcard
    rw [isEdgeDisconnectingSet_iff, Fintype.card_fin, hasComponentOrderBound_floor_iff _ hrn]
    exact ⟨hsub, hbound⟩
  · have hr1' : 1 ≤ r * Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact (Nat.one_le_floor_iff _).mp hk
    rw [le_coe_iff r (pathGraph n) hr1']
    intro E' hE'
    rw [isEdgeDisconnectingSet_iff, Fintype.card_fin,
      hasComponentOrderBound_floor_iff _ hrn, hasComponentOrderBound_nat_iff] at hE'
    obtain ⟨hsub, hbound⟩ := hE'
    let H := (pathGraph n).deleteEdges (E' : Set (Sym2 (Fin n)))
    have : Fintype H.ConnectedComponent := Fintype.ofFinite _
    have hH_acyc : H.IsAcyclic := (isAcyclic_pathGraph n).anti (deleteEdges_le _)
    have hH_eq : H.edgeSet.ncard + Nat.card H.ConnectedComponent = n :=
      hH_acyc.ncard_edgeSet_add_card_connectedComponent.trans (Nat.card_fin n)
    have hpath_tree : (pathGraph n).IsTree := isTree_pathGraph.mpr hn.ne'
    have hpath_edges : (pathGraph n).edgeFinset.card = n - 1 := by
      have hcard_tree := hpath_tree.card_edgeFinset
      rw [Fintype.card_fin] at hcard_tree
      omega
    have hE'_sub : E' ⊆ (pathGraph n).edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset]
      exact hsub he
    have hH_edges : H.edgeSet.ncard = (n - 1) - E'.card := by
      rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]
      simp only [H, SimpleGraph.edgeFinset_deleteEdges, Finset.card_sdiff_of_subset hE'_sub,
        hpath_edges]
    have hE'_le : E'.card ≤ n - 1 := (Finset.card_le_card hE'_sub).trans_eq hpath_edges
    have hcomp_eq : Nat.card H.ConnectedComponent = E'.card + 1 := by
      rw [hH_edges] at hH_eq
      have hn1 : 1 ≤ n := hn
      omega
    have hn_le : n ≤ Nat.card H.ConnectedComponent * k := by
      calc n = Nat.card (Fin n) := (Nat.card_fin n).symm
        _ = ∑ C : H.ConnectedComponent, C.supp.ncard :=
            (SimpleGraph.sum_connectedComponent_ncard_supp H).symm
        _ ≤ ∑ _C : H.ConnectedComponent, k := Finset.sum_le_sum fun C _ ↦ hbound C
        _ = Fintype.card H.ConnectedComponent * k := by simp
        _ = Nat.card H.ConnectedComponent * k := by rw [Nat.card_eq_fintype_card]
    have hlt : n - 1 < (E'.card + 1) * k := by
      rw [hcomp_eq] at hn_le
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr hlt)

/-! ### 6. Cycle Graphs: Edge Connectivity -/

private lemma cycleGraph_deleteEdges_zero_eq (m : ℕ) :
    (cycleGraph (m + 3)).deleteEdges {s((0 : Fin (m + 3)), Fin.last (m + 2))} =
      pathGraph (m + 3) := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, cycleGraph_adj, pathGraph_adj]
  have hstep : ∀ x y : Fin (m + 3),
      (x - y = 1 ↔ y.1 + 1 = x.1 ∨ x.1 = 0 ∧ y.1 = m + 2) := by
    intro x y
    rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
    have hx : x.1 < m + 3 := x.2
    have hy : y.1 < m + 3 := y.2
    by_cases hy_last : y.1 = m + 2
    · have hmod : (1 + y.1) % (m + 3) = 0 := by
        rw [hy_last, show 1 + (m + 2) = m + 3 by omega, Nat.mod_self]
      rw [hmod]
      omega
    · have hmod : (1 + y.1) % (m + 3) = 1 + y.1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      omega
  rw [hstep u v, hstep v u]
  have hsym : s(u, v) = s((0 : Fin (m + 3)), Fin.last (m + 2)) ↔
      (u.1 = 0 ∧ v.1 = m + 2) ∨ (v.1 = 0 ∧ u.1 = m + 2) := by
    simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    tauto
  rw [hsym]
  omega

private lemma cycleGraph_deleteEdges_iso (m : ℕ) (e : Sym2 (Fin (m + 3)))
    (he : e ∈ (cycleGraph (m + 3)).edgeSet) :
    Nonempty ((cycleGraph (m + 3)).deleteEdges {e} ≃g pathGraph (m + 3)) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, cycleGraph_adj] at he
    obtain ⟨c, hc⟩ : ∃ c : Fin (m + 3), s(u, v) = s(c, c + 1) := by
      rcases he with huv | hvu
      · refine ⟨v, ?_⟩
        rw [Sym2.eq_iff]
        right
        exact ⟨sub_eq_iff_eq_add.mp huv |>.trans (add_comm 1 v), rfl⟩
      · refine ⟨u, ?_⟩
        rw [Sym2.eq_iff]
        left
        exact ⟨rfl, sub_eq_iff_eq_add.mp hvu |>.trans (add_comm 1 u)⟩
    rw [hc]
    let φ : cycleGraph (m + 3) ≃g cycleGraph (m + 3) :=
      { toFun := fun x ↦ x - (c + 1)
        invFun := fun y ↦ y + (c + 1)
        left_inv := fun x ↦ sub_add_cancel x (c + 1)
        right_inv := fun y ↦ add_sub_cancel_right y (c + 1)
        map_rel_iff' := by
          intro x y
          rw [cycleGraph_adj, cycleGraph_adj]
          dsimp
          rw [sub_sub_sub_cancel_right x y (c + 1), sub_sub_sub_cancel_right y x (c + 1)] }
    have hφc : φ c = Fin.last (m + 2) := by
      ext
      dsimp [φ]
      rw [sub_add_cancel_left c 1, Fin.val_neg', Fin.val_one',
        Nat.mod_eq_of_lt (by omega : 1 < m + 3),
        Nat.mod_eq_of_lt (by omega : m + 3 - 1 < m + 3)]
      rfl
    have hφc1 : φ (c + 1) = 0 := sub_self (c + 1)
    let ψ : (cycleGraph (m + 3)).deleteEdges {s(c, c + 1)} ≃g
        (cycleGraph (m + 3)).deleteEdges {s((0 : Fin (m + 3)), Fin.last (m + 2))} :=
      { toEquiv := φ.toEquiv
        map_rel_iff' := by
          intro x y
          rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
            Set.mem_singleton_iff]
          change (cycleGraph (m + 3)).Adj (φ x) (φ y) ∧
            s(φ x, φ y) ≠ s((0 : Fin (m + 3)), Fin.last (m + 2)) ↔
            (cycleGraph (m + 3)).Adj x y ∧ s(x, y) ≠ s(c, c + 1)
          rw [φ.map_rel_iff]
          refine and_congr_right fun _ ↦ not_congr ?_
          have hinj : Function.Injective (Sym2.map φ) := by
            intro e₁ e₂ hmap
            induction e₁ using Sym2.ind with
            | _ a₁ b₁ =>
              induction e₂ using Sym2.ind with
              | _ a₂ b₂ =>
                simp only [Sym2.map_mk, Sym2.eq_iff, φ.injective.eq_iff] at hmap ⊢
                exact hmap
          have hmap_eq : Sym2.map φ s(c, c + 1) = s((0 : Fin (m + 3)), Fin.last (m + 2)) := by
            rw [Sym2.map_mk, hφc, hφc1, Sym2.eq_swap]
          rw [← hmap_eq]
          change Sym2.map φ s(x, y) = Sym2.map φ s(c, c + 1) ↔ s(x, y) = s(c, c + 1)
          exact hinj.eq_iff }
    rw [cycleGraph_deleteEdges_zero_eq m] at ψ
    exact ⟨ψ⟩

/-- Component order proportion edge connectivity of a cycle graph `C_n` (`n ≥ 3`) at proportion
`r ∈ (0, 1)` with `1 ≤ Nat.floor (r * n)` equals `(n - 1) / Nat.floor (r * n) + 1`. -/
theorem coe_cycleGraph {n : ℕ} {r : ℝ} (hn : 3 ≤ n) (hr0 : 0 < r) (hr1 : r < 1)
    (hk : 1 ≤ Nat.floor (r * n)) :
    coe r (SimpleGraph.cycleGraph n) = (n - 1) / Nat.floor (r * n) + 1 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hrn : 0 ≤ r * ((m + 3 : ℕ) : ℝ) := mul_nonneg hr0.le (Nat.cast_nonneg _)
  let k := Nat.floor (r * ((m + 3 : ℕ) : ℝ))
  have hk' : 1 ≤ k := hk
  change coe r (cycleGraph (m + 3)) = (m + 2) / k + 1
  have hr1' : 1 ≤ r * Fintype.card (Fin (m + 3)) := by
    rw [Fintype.card_fin]
    exact (Nat.one_le_floor_iff _).mp hk'
  refine le_antisymm ?_ ?_
  · let e₀ : Sym2 (Fin (m + 3)) := s((0 : Fin (m + 3)), Fin.last (m + 2))
    have he₀ : e₀ ∈ (cycleGraph (m + 3)).edgeSet := by
      rw [SimpleGraph.mem_edgeSet, cycleGraph_adj]
      left
      rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_one', Fin.val_last, Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : 1 < m + 3),
        show 1 + (m + 2) = m + 3 by omega, Nat.mod_self]
    calc coe r (cycleGraph (m + 3))
        ≤ coe r ((cycleGraph (m + 3)).deleteEdges {e₀}) + 1 :=
          coe_deleteEdge_le r (cycleGraph (m + 3)) e₀ hr1' he₀
      _ = coe r (pathGraph (m + 3)) + 1 := by rw [cycleGraph_deleteEdges_zero_eq m]
      _ = (m + 2) / k + 1 := by
          rw [coe_pathGraph (by omega) hr0 hk']
          rfl
  · rw [le_coe_iff r (cycleGraph (m + 3)) hr1']
    intro E' hE'
    have hE'ne : E'.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      rw [isEdgeDisconnectingSet_empty_iff, isFailureState_iff, Fintype.card_fin,
        hasComponentOrderBound_iff] at hE'
      have hconn : (cycleGraph (m + 3)).Connected := connected_cycleGraph_add_one
      let C := (cycleGraph (m + 3)).connectedComponentMk (0 : Fin (m + 3))
      have hsupp : C.supp = Set.univ := by
        ext x
        simpa [C] using hconn.preconnected x (0 : Fin (m + 3))
      have hC := hE' C
      rw [hsupp, Nat.card_univ, Nat.card_fin] at hC
      have hpos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
      have hlt : r * ((m + 3 : ℕ) : ℝ) < 1 * ((m + 3 : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_right hr1 hpos
      linarith
    obtain ⟨e, he⟩ := hE'ne
    have he_edge : e ∈ (cycleGraph (m + 3)).edgeSet := hE'.1 he
    obtain ⟨ψ⟩ := cycleGraph_deleteEdges_iso m e he_edge
    let E'' : Finset (Sym2 (Fin (m + 3))) := E'.erase e
    have hE'' : IsEdgeDisconnectingSet r ((cycleGraph (m + 3)).deleteEdges {e}) E'' := by
      rw [isEdgeDisconnectingSet_iff]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_erase] at hx
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨hE'.1 hx.2, hx.1⟩
      · have hdel : ((cycleGraph (m + 3)).deleteEdges {e}).deleteEdges (E'' : Set _) =
            (cycleGraph (m + 3)).deleteEdges (E' : Set _) := by
          rw [SimpleGraph.deleteEdges_deleteEdges]
          congr 1
          ext x
          by_cases hx : x = e <;> simp [hx, he, E'']
        rw [hdel]
        have hE'2 := hE'.2
        rw [Fintype.card_fin] at hE'2 ⊢
        exact hE'2
    have hle : (m + 2) / k ≤ E''.card := by
      have hpath : (m + 2) / k = coe r (pathGraph (m + 3)) := by
        rw [coe_pathGraph (by omega) hr0 hk']
        rfl
      rw [hpath, ← coe_iso_eq ψ]
      exact coe_le_card hE''
    have hcard_erase := Finset.card_erase_add_one he
    change E''.card + 1 = E'.card at hcard_erase
    omega

/-! ### 7. Complete Graphs: Edge Connectivity and Failure-State Edge Bound -/

private lemma sum_update_two {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s) (hne : i₁ ≠ i₂) (u v : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ s, g (if i = i₁ then u else if i = i₂ then v else a i) + g (a i₁) + g (a i₂) =
      ∑ i ∈ s, g (a i) + g u + g v := by
  let a' : ι → ℕ := fun i ↦ if i = i₁ then u else if i = i₂ then v else a i
  have hi₂' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
  have hrest : ∑ i ∈ (s.erase i₁).erase i₂, g (a' i) =
      ∑ i ∈ (s.erase i₁).erase i₂, g (a i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    simp [a', h1, h2]
  have hs1 := Finset.add_sum_erase s (fun i ↦ g (a i)) hi₁
  have hs2 := Finset.add_sum_erase (s.erase i₁) (fun i ↦ g (a i)) hi₂'
  have hs1' := Finset.add_sum_erase s (fun i ↦ g (a' i)) hi₁
  have hs2' := Finset.add_sum_erase (s.erase i₁) (fun i ↦ g (a' i)) hi₂'
  have ha1' : a' i₁ = u := by simp [a']
  have ha2' : a' i₂ = v := by simp [a', hne.symm]
  rw [ha1'] at hs1'
  rw [ha2'] at hs2'
  rw [hrest] at hs2'
  change ∑ i ∈ s, g (a' i) + g (a i₁) + g (a i₂) = ∑ i ∈ s, g (a i) + g u + g v
  omega

/-- General failure-state edge bound (Finset version): if a finite family `a : ι → ℕ` over `s`
has sum `n = p * k + q` with `1 ≤ k`, `q < k`, and `∀ i ∈ s, a i ≤ k`, then
`∑ i ∈ s, Nat.choose (a i) 2 ≤ p * Nat.choose k 2 + Nat.choose q 2`. -/
theorem sum_choose_two_le_of_sum_eq_of_le_finset {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    {n k p q : ℕ} (hk : 1 ≤ k) (hsum : ∑ i ∈ s, a i = n) (hle : ∀ i ∈ s, a i ≤ k)
    (hpq : n = p * k + q) (hq : q < k) :
    ∑ i ∈ s, Nat.choose (a i) 2 ≤ p * Nat.choose k 2 + Nat.choose q 2 := by
  classical
  have hmain : ∀ m : ℕ, ∀ (a : ι → ℕ),
      ∑ i ∈ s, a i = n → (∀ i ∈ s, a i ≤ k) →
      ∑ i ∈ s, a i * (k - a i) = m →
      ∑ i ∈ s, Nat.choose (a i) 2 ≤ p * Nat.choose k 2 + Nat.choose q 2 := by
    intro m
    exact Nat.strongRecOn m fun m ih ↦ by
      intro a hsum hle hm
      let t := s.filter fun i ↦ 0 < a i ∧ a i < k
      by_cases ht : t.card ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with ht0 | ht1
        · have ht_empty : t = ∅ := Finset.card_eq_zero.mp ht0
          have ha_dich : ∀ i ∈ s, a i = 0 ∨ a i = k := by
            intro i hi
            have hi_not : i ∉ t := ht_empty ▸ Finset.notMem_empty i
            simp only [t, Finset.mem_filter, hi, true_and, not_and, not_lt] at hi_not
            have hle_i := hle i hi
            omega
          let sk := s.filter fun i ↦ a i = k
          have hsum_eq : ∑ i ∈ s, a i = sk.card * k := by
            rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ a i = k)]
            have h1 : ∑ i ∈ sk, a i = sk.card * k := by
              calc ∑ i ∈ sk, a i
                  = ∑ _i ∈ sk, k := Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
                _ = sk.card * k := by simp
            have h2 : ∑ i ∈ s.filter (fun i ↦ ¬a i = k), a i = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              obtain ⟨his, hne⟩ := Finset.mem_filter.mp hi
              exact (ha_dich i his).resolve_right hne
            rw [h1, h2, add_zero]
          have hchoose_eq : ∑ i ∈ s, Nat.choose (a i) 2 = sk.card * Nat.choose k 2 := by
            rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ a i = k)]
            have h1 : ∑ i ∈ sk, Nat.choose (a i) 2 = sk.card * Nat.choose k 2 := by
              calc ∑ i ∈ sk, Nat.choose (a i) 2
                  = ∑ _i ∈ sk, Nat.choose k 2 :=
                      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
                _ = sk.card * Nat.choose k 2 := by simp
            have h2 : ∑ i ∈ s.filter (fun i ↦ ¬a i = k), Nat.choose (a i) 2 = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              obtain ⟨his, hne⟩ := Finset.mem_filter.mp hi
              rw [(ha_dich i his).resolve_right hne]
              rfl
            rw [h1, h2, add_zero]
          have hdiv_eq : sk.card = p ∧ q = 0 := by
            have heq : sk.card * k = p * k + q := by omega
            by_cases hlt_p : sk.card < p
            · have : sk.card * k + k ≤ p * k := by
                have := Nat.mul_le_mul_right k (by omega : sk.card + 1 ≤ p)
                nlinarith
              omega
            · by_cases hgt_p : p < sk.card
              · have : p * k + k ≤ sk.card * k := by
                  have := Nat.mul_le_mul_right k (by omega : p + 1 ≤ sk.card)
                  nlinarith
                omega
              · have hsk_p : sk.card = p := by omega
                rw [hsk_p] at heq
                exact ⟨hsk_p, by omega⟩
          rw [hchoose_eq, hdiv_eq.1, hdiv_eq.2]
          simp
        · obtain ⟨i₀, hi₀t⟩ := Finset.card_eq_one.mp ht1
          have hi₀_mem : i₀ ∈ t := hi₀t ▸ Finset.mem_singleton_self i₀
          obtain ⟨hi₀s, hi₀_pos, hi₀_lt⟩ := Finset.mem_filter.mp hi₀_mem
          have ha_dich : ∀ i ∈ s.erase i₀, a i = 0 ∨ a i = k := by
            intro i hi
            obtain ⟨hine, his⟩ := Finset.mem_erase.mp hi
            have hi_not : i ∉ t := by
              rw [hi₀t, Finset.mem_singleton]
              exact hine
            simp only [t, Finset.mem_filter, his, true_and, not_and, not_lt] at hi_not
            have hle_i := hle i his
            omega
          let sk := (s.erase i₀).filter fun i ↦ a i = k
          have hsum_eq : ∑ i ∈ s, a i = sk.card * k + a i₀ := by
            rw [← Finset.add_sum_erase s a hi₀s,
              ← Finset.sum_filter_add_sum_filter_not (s.erase i₀) (fun i ↦ a i = k)]
            have h1 : ∑ i ∈ sk, a i = sk.card * k := by
              calc ∑ i ∈ sk, a i
                  = ∑ _i ∈ sk, k := Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
                _ = sk.card * k := by simp
            have h2 : ∑ i ∈ (s.erase i₀).filter (fun i ↦ ¬a i = k), a i = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              obtain ⟨his, hne⟩ := Finset.mem_filter.mp hi
              exact (ha_dich i his).resolve_right hne
            rw [h1, h2, add_zero, add_comm]
          have hchoose_eq : ∑ i ∈ s, Nat.choose (a i) 2 =
              sk.card * Nat.choose k 2 + Nat.choose (a i₀) 2 := by
            rw [← Finset.add_sum_erase s (fun i ↦ Nat.choose (a i) 2) hi₀s,
              ← Finset.sum_filter_add_sum_filter_not (s.erase i₀) (fun i ↦ a i = k)]
            have h1 : ∑ i ∈ sk, Nat.choose (a i) 2 = sk.card * Nat.choose k 2 := by
              calc ∑ i ∈ sk, Nat.choose (a i) 2
                  = ∑ _i ∈ sk, Nat.choose k 2 :=
                      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
                _ = sk.card * Nat.choose k 2 := by simp
            have h2 : ∑ i ∈ (s.erase i₀).filter (fun i ↦ ¬a i = k), Nat.choose (a i) 2 = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              obtain ⟨his, hne⟩ := Finset.mem_filter.mp hi
              rw [(ha_dich i his).resolve_right hne]
              rfl
            rw [h1, h2, add_zero, add_comm]
          have hdiv_eq : sk.card = p ∧ a i₀ = q := by
            have heq : sk.card * k + a i₀ = p * k + q := by omega
            by_cases hlt_p : sk.card < p
            · have : sk.card * k + k ≤ p * k := by
                have := Nat.mul_le_mul_right k (by omega : sk.card + 1 ≤ p)
                nlinarith
              omega
            · by_cases hgt_p : p < sk.card
              · have : p * k + k ≤ sk.card * k := by
                  have := Nat.mul_le_mul_right k (by omega : p + 1 ≤ sk.card)
                  nlinarith
                omega
              · have hsk_p : sk.card = p := by omega
                rw [hsk_p] at heq
                exact ⟨hsk_p, by omega⟩
          rw [hchoose_eq, hdiv_eq.1, hdiv_eq.2]
      · have ht_gt : 1 < t.card := by omega
        obtain ⟨j₁, hj₁t, j₂, hj₂t, hjne⟩ := Finset.one_lt_card.mp ht_gt
        obtain ⟨i₁, i₂, hi₁t, hi₂t, hne, hle₁₂⟩ :
            ∃ i₁ i₂, i₁ ∈ t ∧ i₂ ∈ t ∧ i₁ ≠ i₂ ∧ a i₁ ≤ a i₂ := by
          rcases le_total (a j₁) (a j₂) with h | h
          · exact ⟨j₁, j₂, hj₁t, hj₂t, hjne, h⟩
          · exact ⟨j₂, j₁, hj₂t, hj₁t, hjne.symm, h⟩
        obtain ⟨hi₁s, hi₁_pos, hi₁_lt⟩ := Finset.mem_filter.mp hi₁t
        obtain ⟨hi₂s, hi₂_pos, hi₂_lt⟩ := Finset.mem_filter.mp hi₂t
        let a' : ι → ℕ := fun i ↦ if i = i₁ then a i₁ - 1 else if i = i₂ then a i₂ + 1 else a i
        have hsum' : ∑ i ∈ s, a' i = n := by
          have hup := sum_update_two s a hi₁s hi₂s hne (a i₁ - 1) (a i₂ + 1) id
          dsimp only [id, a'] at hup ⊢
          omega
        have hle' : ∀ i ∈ s, a' i ≤ k := by
          intro i hi
          have hle_i := hle i hi
          dsimp only [a']
          split_ifs <;> omega
        have hm_lt : ∑ i ∈ s, a' i * (k - a' i) < m := by
          have hup := sum_update_two s a hi₁s hi₂s hne (a i₁ - 1) (a i₂ + 1) (fun z ↦ z * (k - z))
          have hstrict : (a i₁ - 1) * (k - (a i₁ - 1)) + (a i₂ + 1) * (k - (a i₂ + 1)) <
              a i₁ * (k - a i₁) + a i₂ * (k - a i₂) := by
            zify [show 1 ≤ a i₁ by omega, show a i₁ - 1 ≤ k by omega,
              show a i₁ ≤ k by omega, show a i₂ + 1 ≤ k by omega, show a i₂ ≤ k by omega]
            nlinarith
          dsimp only [a'] at hup ⊢
          omega
        have hih := ih _ hm_lt a' hsum' hle' rfl
        have hchoose_le : ∑ i ∈ s, Nat.choose (a i) 2 ≤ ∑ i ∈ s, Nat.choose (a' i) 2 := by
          have hup := sum_update_two s a hi₁s hi₂s hne (a i₁ - 1) (a i₂ + 1)
            (fun z ↦ Nat.choose z 2)
          have hx_eq : a i₁ = (a i₁ - 1) + 1 := by omega
          have hc1 : Nat.choose (a i₁) 2 = (a i₁ - 1) + Nat.choose (a i₁ - 1) 2 := by
            conv_lhs => rw [hx_eq]
            exact (Nat.choose_succ_succ (a i₁ - 1) 1).trans (by simp)
          have hc2 : Nat.choose (a i₂ + 1) 2 = a i₂ + Nat.choose (a i₂) 2 :=
            (Nat.choose_succ_succ (a i₂) 1).trans (by simp)
          dsimp only [a'] at hup ⊢
          omega
        exact hchoose_le.trans hih
  exact hmain _ a hsum hle rfl

/-- General failure-state edge bound: for any finite family `a : ι → ℕ` with `∑ i, a i = n` and
`∀ i, a i ≤ k` (where `1 ≤ k` and `n = p * k + q` with `q < k`),
`∑ i, Nat.choose (a i) 2 ≤ p * Nat.choose k 2 + Nat.choose q 2`. -/
theorem sum_choose_two_le_of_sum_eq_of_le {ι : Type*} [Fintype ι] (a : ι → ℕ)
    {n k p q : ℕ} (hk : 1 ≤ k) (hsum : ∑ i : ι, a i = n) (hle : ∀ i : ι, a i ≤ k)
    (hpq : n = p * k + q) (hq : q < k) :
    ∑ i : ι, Nat.choose (a i) 2 ≤ p * Nat.choose k 2 + Nat.choose q 2 :=
  sum_choose_two_le_of_sum_eq_of_le_finset Finset.univ a hk hsum (fun i _ ↦ hle i) hpq hq

private lemma exists_finset_top_edge_componentOrderBound (n k p q : ℕ) (hk : 1 ≤ k)
    (hpq : n = p * k + q) (hq : q < k) :
    ∃ E' : Finset (Sym2 (Fin n)),
      (E' : Set (Sym2 (Fin n))) ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet ∧
        HasComponentOrderBound ((⊤ : SimpleGraph (Fin n)).deleteEdges (E' : Set (Sym2 (Fin n))))
          k ∧
        E'.card = Nat.choose n 2 - p * Nat.choose k 2 - Nat.choose q 2 := by
  classical
  let H₁ : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ u ≠ v ∧ u.1 / k = v.1 / k
      symm.symm := fun _ _ ⟨hne, hdiv⟩ ↦ ⟨hne.symm, hdiv.symm⟩
      loopless.irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }
  have hH₁_le : H₁ ≤ (⊤ : SimpleGraph (Fin n)) := fun _ _ ⟨hne, _⟩ ↦ hne
  let E' : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset \ H₁.edgeFinset
  have hsub : (E' : Set (Sym2 (Fin n))) ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet := by
    intro e he
    rw [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
    exact he.1
  have hdel_eq : (⊤ : SimpleGraph (Fin n)).deleteEdges (E' : Set (Sym2 (Fin n))) = H₁ := by
    ext u v
    rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    by_cases huv : (⊤ : SimpleGraph (Fin n)).Adj u v
    · have h1 : H₁.Adj u v → (⊤ : SimpleGraph (Fin n)).Adj u v := @hH₁_le u v
      tauto
    · have h1 : ¬H₁.Adj u v := fun h ↦ huv (hH₁_le h)
      tauto
  have hbound : HasComponentOrderBound H₁ k := by
    rw [hasComponentOrderBound_nat_iff]
    intro C
    obtain ⟨v, rfl⟩ := C.exists_rep
    have hreach_div : ∀ w : Fin n, H₁.Reachable v w → v.1 / k = w.1 / k := by
      rintro w ⟨p'⟩
      induction p' with
      | nil => rfl
      | cons h _ ih => exact h.2.trans ih
    let g : (H₁.connectedComponentMk v).supp → Fin k := fun w ↦
      ⟨w.1.1 % k, Nat.mod_lt w.1.1 hk⟩
    have hg_inj : Function.Injective g := by
      intro w₁ w₂ hw
      have hmod : w₁.1.1 % k = w₂.1.1 % k := Fin.ext_iff.mp hw
      have hdiv₁ : v.1 / k = w₁.1.1 / k :=
        hreach_div w₁.1 (SimpleGraph.ConnectedComponent.exact w₁.2.symm)
      have hdiv₂ : v.1 / k = w₂.1.1 / k :=
        hreach_div w₂.1 (SimpleGraph.ConnectedComponent.exact w₂.2.symm)
      have h1 := Nat.div_add_mod w₁.1.1 k
      have h2 := Nat.div_add_mod w₂.1.1 k
      rw [← hdiv₁] at h1
      rw [← hdiv₂] at h2
      exact Subtype.ext (Fin.ext (by omega))
    exact (Nat.card_le_card_of_injective g hg_inj).trans_eq (Nat.card_fin k)
  have hH₁_sub : H₁.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
    SimpleGraph.edgeFinset_mono hH₁_le
  have hdeg_lt : ∀ v : Fin n, v.1 < p * k → H₁.degree v = k - 1 := by
    intro v hv_lt
    let t := v.1 / k
    have ht_lt : t < p := (Nat.div_lt_iff_lt_mul hk).mpr hv_lt
    let f : Fin k → Fin n := fun j ↦
      ⟨t * k + j.1, by
        have hj : j.1 < k := j.2
        have hmul := Nat.mul_le_mul_right k (by omega : t + 1 ≤ p)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega⟩
    have hfib : (Finset.univ.filter fun w : Fin n ↦ w.1 / k = t).card = k := by
      refine Finset.card_eq_of_bijective (fun i hi ↦ f ⟨i, hi⟩) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw
        have hdiv_mod := Nat.div_add_mod w.1 k
        have ht_eq : t = w.1 / k := hw.2.symm
        rw [← ht_eq, Nat.mul_comm k t] at hdiv_mod
        refine ⟨w.1 % k, Nat.mod_lt w.1 hk, ?_⟩
        dsimp only [f]
        exact Fin.ext (by omega)
      · intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [f]
        rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hi, zero_add]
      · intro i j hi hj h
        have hval := Fin.ext_iff.mp h
        dsimp only [f] at hval
        omega
    have hnf : H₁.neighborFinset v =
        (Finset.univ.filter fun w : Fin n ↦ w.1 / k = t).erase v := by
      ext w
      simp only [H₁, SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and, ne_eq]
      tauto
    have hv_mem : v ∈ Finset.univ.filter (fun w : Fin n ↦ w.1 / k = t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem hv_mem, hfib]
  have hdeg_ge : ∀ v : Fin n, p * k ≤ v.1 → H₁.degree v = q - 1 := by
    intro v hv_ge
    have hv_div : v.1 / k = p := by
      have hvn : v.1 < n := v.2
      rw [Nat.div_eq_of_lt_le hv_ge]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    let f : Fin q → Fin n := fun j ↦ ⟨p * k + j.1, by have := j.2; omega⟩
    have hfib : (Finset.univ.filter fun w : Fin n ↦ w.1 / k = p).card = q := by
      refine Finset.card_eq_of_bijective (fun i hi ↦ f ⟨i, hi⟩) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw
        have hwn : w.1 < n := w.2
        have hdiv_mod := Nat.div_add_mod w.1 k
        have hw_div : w.1 / k = p := hw.2
        rw [hw_div, Nat.mul_comm k p] at hdiv_mod
        refine ⟨w.1 % k, by omega, ?_⟩
        dsimp only [f]
        exact Fin.ext (by omega)
      · intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [f]
        rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega : i < k), zero_add]
      · intro i j hi hj h
        have hval := Fin.ext_iff.mp h
        dsimp only [f] at hval
        omega
    have hnf : H₁.neighborFinset v =
        (Finset.univ.filter fun w : Fin n ↦ w.1 / k = p).erase v := by
      ext w
      simp only [H₁, SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and, ne_eq, hv_div]
      tauto
    have hv_mem : v ∈ Finset.univ.filter (fun w : Fin n ↦ w.1 / k = p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_div⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem hv_mem, hfib]
  have hlow_card : (Finset.univ.filter fun v : Fin n ↦ v.1 < p * k).card = p * k := by
    refine Finset.card_eq_of_bijective (fun i hi ↦ ⟨i, by omega⟩) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact ⟨v.1, hv.2, Fin.ext rfl⟩
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · intro i j _ _ h
      exact Fin.ext_iff.mp h
  have hhigh_card : (Finset.univ.filter fun v : Fin n ↦ ¬v.1 < p * k).card = q := by
    have hadd := Finset.card_filter_add_card_filter_not
      (fun v : Fin n ↦ v.1 < p * k) (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin, hlow_card] at hadd
    omega
  have hsum_deg : ∑ v : Fin n, H₁.degree v = p * k * (k - 1) + q * (q - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin n ↦ v.1 < p * k)]
    have h1 : ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < p * k), H₁.degree v =
        p * k * (k - 1) :=
      (Finset.sum_congr rfl fun v hv ↦ hdeg_lt v (Finset.mem_filter.mp hv).2).trans
        (by rw [Finset.sum_const, hlow_card, smul_eq_mul])
    have h2 : ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ ¬v.1 < p * k), H₁.degree v =
        q * (q - 1) :=
      (Finset.sum_congr rfl fun v hv ↦
        hdeg_ge v (not_lt.mp (Finset.mem_filter.mp hv).2)).trans
        (by rw [Finset.sum_const, hhigh_card, smul_eq_mul])
    rw [h1, h2]
  have hH₁_edges : H₁.edgeFinset.card = p * Nat.choose k 2 + Nat.choose q 2 := by
    have hhand := H₁.sum_degrees_eq_twice_card_edges
    have hc_k : 2 * Nat.choose k 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hc_q : 2 * Nat.choose q 2 = q * (q - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd]
    have h2 : 2 * H₁.edgeFinset.card = 2 * (p * Nat.choose k 2 + Nat.choose q 2) := by
      calc 2 * H₁.edgeFinset.card
          = ∑ v : Fin n, H₁.degree v := hhand.symm
        _ = p * k * (k - 1) + q * (q - 1) := hsum_deg
        _ = p * (2 * Nat.choose k 2) + 2 * Nat.choose q 2 := by rw [hc_k, hc_q, mul_assoc]
        _ = 2 * (p * Nat.choose k 2 + Nat.choose q 2) := by ring
    exact Nat.mul_left_cancel (by norm_num) h2
  have hE'_card : E'.card = Nat.choose n 2 - p * Nat.choose k 2 - Nat.choose q 2 := by
    have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    rw [Finset.card_sdiff_of_subset hH₁_sub, htop, hH₁_edges, Nat.sub_add_eq]
  exact ⟨E', hsub, hdel_eq ▸ hbound, hE'_card⟩

/-- Component order proportion edge connectivity of a complete graph `K_n` at proportion
`r > 0`, where `n = p * Nat.floor (r * n) + q` with `q < Nat.floor (r * n)`,
equals `Nat.choose n 2 - p * Nat.choose (Nat.floor (r * n)) 2 - Nat.choose q 2`. -/
theorem coe_completeGraph {n p q : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n)) :
    coe r (⊤ : SimpleGraph (Fin n)) =
      Nat.choose n 2 - p * Nat.choose (Nat.floor (r * n)) 2 - Nat.choose q 2 := by
  classical
  have hrn : 0 ≤ r * n := mul_nonneg hr0.le (Nat.cast_nonneg n)
  let k := Nat.floor (r * n)
  have hk : 1 ≤ k := by omega
  have hr1' : 1 ≤ r * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Nat.one_le_floor_iff _).mp hk
  change coe r (⊤ : SimpleGraph (Fin n)) = Nat.choose n 2 - p * Nat.choose k 2 - Nat.choose q 2
  refine le_antisymm ?_ ?_
  · obtain ⟨E', hsub, hbound, hcard⟩ :=
      exists_finset_top_edge_componentOrderBound n k p q hk hpq hq
    refine (coe_le_card ?_).trans_eq hcard
    rw [isEdgeDisconnectingSet_iff, Fintype.card_fin, hasComponentOrderBound_floor_iff _ hrn]
    exact ⟨hsub, hbound⟩
  · rw [le_coe_iff r (⊤ : SimpleGraph (Fin n)) hr1']
    intro E' hE'
    rw [isEdgeDisconnectingSet_iff, Fintype.card_fin,
      hasComponentOrderBound_floor_iff _ hrn, hasComponentOrderBound_nat_iff] at hE'
    obtain ⟨hsub, hbound⟩ := hE'
    let H := (⊤ : SimpleGraph (Fin n)).deleteEdges (E' : Set (Sym2 (Fin n)))
    have : Fintype H.ConnectedComponent := Fintype.ofFinite _
    have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    have hE'_sub : E' ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := fun e he ↦
      SimpleGraph.mem_edgeFinset.mpr (hsub he)
    have hH_edges : H.edgeSet.ncard = Nat.choose n 2 - E'.card := by
      rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]
      simp only [H, SimpleGraph.edgeFinset_deleteEdges, Finset.card_sdiff_of_subset hE'_sub, htop]
    have hcomp_edges : ∀ C : H.ConnectedComponent,
        C.toSimpleGraph.edgeSet.ncard ≤ Nat.choose C.supp.ncard 2 := by
      intro C
      have : Fintype C := Fintype.ofFinite _
      rw [← SimpleGraph.coe_edgeFinset C.toSimpleGraph, Set.ncard_coe_finset]
      calc C.toSimpleGraph.edgeFinset.card
          ≤ Nat.choose (Fintype.card C) 2 :=
              SimpleGraph.card_edgeFinset_le_card_choose_two (G := C.toSimpleGraph)
        _ = Nat.choose C.supp.ncard 2 := by rw [← Nat.card_eq_fintype_card, C.ncard_supp]
    have hsum_supp : ∑ C : H.ConnectedComponent, C.supp.ncard = n := by
      rw [SimpleGraph.sum_connectedComponent_ncard_supp H, Nat.card_fin]
    have hconv := sum_choose_two_le_of_sum_eq_of_le (fun C : H.ConnectedComponent ↦ C.supp.ncard)
      hk hsum_supp (fun C ↦ hbound C) hpq hq
    have hH_le : H.edgeSet.ncard ≤ p * Nat.choose k 2 + Nat.choose q 2 := by
      calc H.edgeSet.ncard
          = ∑ C : H.ConnectedComponent, C.toSimpleGraph.edgeSet.ncard :=
              (SimpleGraph.sum_connectedComponent_ncard_edgeSet H).symm
        _ ≤ ∑ C : H.ConnectedComponent, Nat.choose C.supp.ncard 2 :=
              Finset.sum_le_sum fun C _ ↦ hcomp_edges C
        _ ≤ p * Nat.choose k 2 + Nat.choose q 2 := hconv
    have hE'_le : E'.card ≤ Nat.choose n 2 := (Finset.card_le_card hE'_sub).trans_eq htop
    omega

end Papers.arxiv_2106_16242
