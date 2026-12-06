module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devin C. Jean, Suk J. Seo, "Fault-tolerant
   Identifying Codes in Special Classes of Graphs", arXiv:2112.01685,
   https://arxiv.org/abs/2112.01685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01685.Density
public import Papers.arxiv_2112_01685.ExistenceBounds
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forced Detectors, Paths, Cycles, and Trees for RED:IC

Formalizes Section 4 (general observations, paths, cycles) and Section 4.1 (trees) of
Devin C. Jean and Suk J. Seo, *Fault-tolerant Identifying Codes in Special Classes of Graphs*
(`arXiv:2112.01685`) under standard Lean axioms.

## Main results

* `IsRedundantIdentifyingCode.mem_of_adj_deg_three_support` (**Observation 5**, `paper.md:149`):
  every neighbor of a degree-$3$ support vertex belongs to every RED:IC.
* `IsRedundantIdentifyingCode.mem_of_deg_two_path` (**Observation 6**, `paper.md:150`):
  if `v - u - w` is a path with `deg(u) = deg(w) = 2`, then `v` belongs to every RED:IC.
* `not_hasRedIC_pathGraph`, `redIcNum_cycleGraph`, `minRedIcDensity_intPathGraph`
  (`paper.md:151`): finite paths admit no RED:IC; cycles $C_n$ ($n \ge 4$) satisfy
  $\mathrm{RED:IC}(C_n) = n$; the infinite path $P_\infty$ has $\mathrm{RED:IC\%}(P_\infty) = 1$.
* `hasRedIC_iff_of_isTree` (**Corollary 2**, `paper.md:157`): a tree of order $n \ge 4$ admits a
  RED:IC iff every support vertex has degree at least $3$.
* `redIcNum_eq_card_iff_of_isTree` (**Theorem 6**, `paper.md:163`): characterization of finite
  trees of order $n \ge 4$ with $\mathrm{RED:IC}(T) = n$.
* `four_fifths_bound_of_isTree` (**Theorem 7**, `paper.md:171`) and
  `exists_tree_attaining_four_fifths_bound` (`paper.md:187`, Figure 6):
  $\lceil \frac{4}{5}(n + 1) \rceil \le \mathrm{RED:IC}(T) \le n$, sharp for every $n \ge 4$.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2112_01685

variable {V : Type*}

/-! ### 1. Observations 5 & 6: Forced Detectors -/

/-- **Observation 5** (`paper.md:149`): If `S` is a RED:IC and `v` is adjacent to a degree-$3$
support vertex `u`, then `v ∈ S`. -/
theorem IsRedundantIdentifyingCode.mem_of_adj_deg_three_support {G : SimpleGraph V} {S : Set V}
    (h : IsRedundantIdentifyingCode G S) {u v : V} (hsup : IsSupportVertex G u)
    (hdeg : (G.neighborSet u).encard = 3) (huv : G.Adj u v) : v ∈ S := by
  obtain ⟨ℓ, huℓ, w, hℓw⟩ := hsup
  have hw_eq : w = u := by
    have : u ∈ G.neighborSet ℓ := huℓ.symm
    rw [hℓw, Set.mem_singleton_iff] at this
    exact this.symm
  subst w
  by_cases hvℓ : v = ℓ
  · exact hvℓ ▸ (h.leaf_and_support_mem hℓw).1
  · have hsub : identifyingSet G S u ∆ identifyingSet G S ℓ ⊆ (G.neighborSet u \ {ℓ}) ∩ S := by
      intro x hx
      rw [identifyingSet_symmDiff_eq] at hx
      refine ⟨?_, hx.2⟩
      rcases hx.1 with ⟨hxu, hxℓ⟩ | ⟨hxℓ, hxu⟩
      · rcases hxu with rfl | hux
        · exact absurd (Or.inr huℓ.symm) hxℓ
        · exact ⟨hux, fun heq ↦ hxℓ (Or.inl heq)⟩
      · exfalso
        rcases hxℓ with rfl | hℓx
        · exact hxu (Or.inr huℓ)
        · have : x = u := by simpa [hℓw] using hℓx
          exact hxu (Or.inl this)
    have hcard_rem : (G.neighborSet u \ {ℓ}).encard = 2 := by
      have hins : insert ℓ (G.neighborSet u \ {ℓ}) = G.neighborSet u :=
        Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem huℓ)
      rw [← hins, Set.encard_insert_of_notMem (by simp)] at hdeg
      exact WithTop.add_right_cancel (by decide : (1 : ℕ∞) ≠ ⊤) hdeg
    have hfin_rem : (G.neighborSet u \ {ℓ}).Finite :=
      Set.finite_of_encard_eq_coe hcard_rem
    have h2 : (2 : ℕ∞) ≤ ((G.neighborSet u \ {ℓ}) ∩ S).encard :=
      (h.two_distinguished huℓ.ne).trans (Set.encard_le_encard hsub)
    have heq_set : (G.neighborSet u \ {ℓ}) ∩ S = G.neighborSet u \ {ℓ} := by
      have hnc : ((G.neighborSet u \ {ℓ}) ∩ S).ncard = (G.neighborSet u \ {ℓ}).ncard := by
        apply le_antisymm
        · exact Set.ncard_le_ncard Set.inter_subset_left hfin_rem
        · have hle1 : (2 : ℕ∞) ≤ ((G.neighborSet u \ {ℓ}) ∩ S).encard := h2
          rw [← (hfin_rem.subset Set.inter_subset_left).cast_ncard_eq] at hle1
          rw [← hfin_rem.cast_ncard_eq] at hcard_rem
          have hc1 : 2 ≤ ((G.neighborSet u \ {ℓ}) ∩ S).ncard := Nat.cast_le.mp hle1
          have hc2 : (G.neighborSet u \ {ℓ}).ncard = 2 := Nat.cast_injective hcard_rem
          omega
      exact Set.eq_of_subset_of_ncard_le Set.inter_subset_left hnc.ge hfin_rem
    have hv_rem : v ∈ G.neighborSet u \ {ℓ} := ⟨huv, hvℓ⟩
    exact (heq_set.symm ▸ hv_rem).2

/-- **Observation 6** (`paper.md:150`): If `S` is a RED:IC and `v - u - w` is a path in `G` where
`u` and `w` both have degree `2`, then `v ∈ S`. -/
theorem IsRedundantIdentifyingCode.mem_of_deg_two_path {G : SimpleGraph V} {S : Set V}
    (h : IsRedundantIdentifyingCode G S) {v u w : V} (hvu : G.Adj v u) (huw : G.Adj u w)
    (hvw : v ≠ w) (hdu : (G.neighborSet u).encard = 2) (hdw : (G.neighborSet w).encard = 2) :
    v ∈ S := by
  have hnu : G.neighborSet u = {v, w} := by
    have hsub : ({v, w} : Set V) ⊆ G.neighborSet u := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hvu.symm
      · exact huw
    have hfin : (G.neighborSet u).Finite := Set.finite_of_encard_eq_coe hdu
    have hnc_u : (G.neighborSet u).ncard = 2 := by
      rw [← hfin.cast_ncard_eq] at hdu; exact Nat.cast_injective hdu
    have hnc_p : ({v, w} : Set V).ncard = 2 := Set.ncard_pair hvw
    exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hfin).symm
  have hex_z : ∃ z : V, z ≠ u ∧ G.neighborSet w = {u, z} := by
    have hfin : (G.neighborSet w).Finite := Set.finite_of_encard_eq_coe hdw
    have hnc : (G.neighborSet w).ncard = 2 := by
      rw [← hfin.cast_ncard_eq] at hdw; exact Nat.cast_injective hdw
    obtain ⟨a, b, hab, hpair⟩ := Set.ncard_eq_two.mp hnc
    have hu_in : u ∈ ({a, b} : Set V) := hpair ▸ huw.symm
    rcases hu_in with rfl | rfl
    · exact ⟨b, hab.symm, hpair⟩
    · exact ⟨a, hab, by rw [Set.pair_comm]; exact hpair⟩
  obtain ⟨z, hzu, hnw⟩ := hex_z
  have hzw : z ≠ w := fun heq ↦ by
    have : w ∈ G.neighborSet w := by rw [hnw]; exact Or.inr heq.symm
    exact G.loopless.irrefl w this
  have hzv : z ≠ v := fun heq ↦ by
    subst heq
    refine h.isClosedTwinFree u w ⟨huw.ne, Set.ext fun x ↦ ?_⟩
    simp only [closedNeighborSet_eq_insert_neighborSet, Set.mem_insert_iff, hnu, hnw,
      Set.mem_singleton_iff]
    tauto
  have hsd_sub : identifyingSet G S u ∆ identifyingSet G S w ⊆ ({v, z} : Set V) ∩ S := by
    intro x hx
    rw [identifyingSet_symmDiff_eq] at hx
    refine ⟨?_, hx.2⟩
    rcases hx.1 with ⟨hxu, hxw⟩ | ⟨hxw, hxu⟩
    · rcases hxu with rfl | hux
      · exact absurd (Or.inr huw.symm) hxw
      · rw [hnu] at hux
        rcases hux with rfl | rfl
        · exact Or.inl rfl
        · exact absurd (Or.inl rfl) hxw
    · rcases hxw with rfl | hwx
      · exact absurd (Or.inr huw) hxu
      · rw [hnw] at hwx
        rcases hwx with rfl | rfl
        · exact absurd (Or.inl rfl) hxu
        · exact Or.inr rfl
  have h2 : (2 : ℕ∞) ≤ (({v, z} : Set V) ∩ S).encard :=
    (h.two_distinguished huw.ne).trans (Set.encard_le_encard hsd_sub)
  have hfin_vz : ({v, z} : Set V).Finite := Set.toFinite _
  have heq_set : ({v, z} : Set V) ∩ S = {v, z} := by
    have hnc : (({v, z} : Set V) ∩ S).ncard = ({v, z} : Set V).ncard := by
      apply le_antisymm
      · exact Set.ncard_le_ncard Set.inter_subset_left hfin_vz
      · rw [← (hfin_vz.subset Set.inter_subset_left).cast_ncard_eq] at h2
        have hc1 : 2 ≤ (({v, z} : Set V) ∩ S).ncard := Nat.cast_le.mp h2
        have hc2 : ({v, z} : Set V).ncard = 2 := Set.ncard_pair hzv.symm
        omega
    exact Set.eq_of_subset_of_ncard_le Set.inter_subset_left hnc.ge hfin_vz
  have hv_in : v ∈ ({v, z} : Set V) := Or.inl rfl
  exact (heq_set.symm ▸ hv_in).2

/-! ### 2. Finite Paths, Cycles, and the Infinite Path (`paper.md:151`) -/

/-- Finite paths $P_n$ ($n \ge 1$) do not admit a redundant identifying code (`paper.md:151`). -/
theorem not_hasRedIC_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasRedundantIdentifyingCode (SimpleGraph.pathGraph n) := by
  intro h
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h4 : 4 ≤ n := by simpa using four_le_card_of_hasRedIC h
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : (SimpleGraph.pathGraph n).Adj v0 v1 := by
    simp [SimpleGraph.pathGraph_adj, v0, v1]
  have hleaf0 : (SimpleGraph.pathGraph n).neighborSet v0 = {v1} := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj, Set.mem_singleton_iff,
      v0, v1, Fin.ext_iff]
    omega
  have hsup1 : IsSupportVertex (SimpleGraph.pathGraph n) v1 := ⟨v0, h01.symm, ⟨v1, hleaf0⟩⟩
  have hnb1 : (SimpleGraph.pathGraph n).neighborSet v1 = {v0, v2} := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, v0, v1, v2, Fin.ext_iff]
    omega
  have hdeg1 : ((SimpleGraph.pathGraph n).neighborSet v1).encard = 2 := by
    rw [hnb1, Set.encard_pair (by simp [v0, v2, Fin.ext_iff])]
  have h3 := (hasRedIC_imp_closedTwinFree_and_support_deg h).2 v1 hsup1
  rw [hdeg1] at h3
  exact absurd h3 (by decide)

/-- Every cycle $C_n$ with $n \ge 4$ has $\mathrm{RED:IC}(C_n) = n$ (`paper.md:151`). -/
theorem redIcNum_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    redIcNum (SimpleGraph.cycleGraph n) = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hdeg : ∀ v : Fin (m + 4), ((SimpleGraph.cycleGraph (m + 4)).neighborSet v).encard = 2 := by
    intro v
    rw [← (SimpleGraph.cycleGraph (m + 4)).coe_neighborFinset v,
      Set.encard_coe_eq_coe_finsetCard,
      (SimpleGraph.cycleGraph (m + 4)).card_neighborFinset_eq_degree,
      SimpleGraph.cycleGraph_degree_three_le]
    rfl
  -- First show Set.univ is a RED:IC of C_{m+4}
  have huniv : IsRedundantIdentifyingCode (SimpleGraph.cycleGraph (m + 4)) Set.univ := by
    have hconn : (SimpleGraph.cycleGraph (m + 4)).Connected :=
      SimpleGraph.connected_cycleGraph_add_one (n := m + 3)
    have hcard : (4 : ℕ∞) ≤ ENat.card (Fin (m + 4)) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast (by omega : 4 ≤ m + 4)
    rw [← hasRedundantIdentifyingCode_iff_univ, hasRedIC_iff_of_connected hconn hcard]
    have h1val : ((1 : Fin (m + 4)) : ℕ) = 1 := by
      change 1 % (m + 4) = 1; exact Nat.mod_eq_of_lt (by omega)
    have h1ne : (1 : Fin (m + 4)) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; rw [h1val, Fin.val_zero] at this; omega
    have h2ne : (1 : Fin (m + 4)) + 1 ≠ 0 := fun h ↦ by
      have hv : ((1 : Fin (m + 4)) + 1).val = 2 := by
        rw [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt (by omega)
      have := congrArg Fin.val h; rw [hv, Fin.val_zero] at this; omega
    have h3ne : (1 : Fin (m + 4)) + 1 + 1 ≠ 0 := fun h ↦ by
      have hv : ((1 : Fin (m + 4)) + 1 + 1).val = 3 := by
        rw [Fin.val_add, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 4)]
        exact Nat.mod_eq_of_lt (by omega)
      have := congrArg Fin.val h; rw [hv, Fin.val_zero] at this; omega
    refine ⟨?_, fun v hv ↦ ?_, fun a b c hab hbc hac ↦ ?_⟩
    · -- No closed twins in C_{m+4}: if u ~ v with v = u - 1 or u + 1, then the next vertex differs
      intro u v ⟨huv, heq⟩
      have hadj : (SimpleGraph.cycleGraph (m + 4)).Adj u v := by
        have hv_in : v ∈ closedNeighborSet (SimpleGraph.cycleGraph (m + 4)) u :=
          heq ▸ self_mem_closedNeighborSet _ v
        exact hv_in.resolve_left huv.symm
      have hstep : ∀ x y : Fin (m + 4), x = y + 1 →
          closedNeighborSet (SimpleGraph.cycleGraph (m + 4)) x =
            closedNeighborSet (SimpleGraph.cycleGraph (m + 4)) y → False := by
        intro x y hxy heqxy
        subst hxy
        have hmem : y + 1 + 1 ∈ closedNeighborSet (SimpleGraph.cycleGraph (m + 4)) y :=
          heqxy ▸ Or.inr (SimpleGraph.cycleGraph_adj.mpr (Or.inr (by abel)))
        rcases hmem with h0 | hadj'
        · exact h2ne (by
            have : (y + 1 + 1) - y = 0 := sub_eq_zero.mpr h0
            abel_nf at this; exact this)
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_adj] at hadj'
          rcases hadj' with h21 | h22
          · have h3 : (y - (y + 1 + 1)) - 1 = 0 := sub_eq_zero.mpr h21
            have h3' : -((1 : Fin (m + 4)) + 1 + 1) = 0 := by abel_nf at h3 ⊢; exact h3
            exact h3ne (neg_eq_zero.mp h3')
          · have h1 : (y + 1 + 1 - y) - 1 = 0 := sub_eq_zero.mpr h22
            have h1' : (1 : Fin (m + 4)) = 0 := by abel_nf at h1; exact h1
            exact h1ne h1'
      rw [SimpleGraph.cycleGraph_adj] at hadj
      rcases hadj with h1 | h2
      · exact hstep u v (by have := eq_add_of_sub_eq h1; abel_nf at this ⊢; exact this) heq
      · exact hstep v u (by have := eq_add_of_sub_eq h2; abel_nf at this ⊢; exact this) heq.symm
    · -- No leaves (every vertex has degree 2)
      obtain ⟨u, _, w, huw⟩ := hv
      have h1 : ((SimpleGraph.cycleGraph (m + 4)).neighborSet u).encard = 1 := by
        rw [huw, Set.encard_singleton]
      rw [hdeg u] at h1
      exact absurd h1 (by decide)
    · -- Triangle-free for n = m + 4 ≥ 4
      exfalso
      rw [SimpleGraph.cycleGraph_adj] at hab hbc hac
      have hneg : ∀ x y : Fin (m + 4), y - x = 1 → x - y = -(1 : Fin (m + 4)) := fun x y h ↦ by
        rw [← neg_sub, h]
      have hsum : (a - b) + (b - c) + (c - a) = 0 := by abel
      rcases hab with h1 | h1 <;> rcases hbc with h2 | h2 <;> rcases hac with h3 | h3
      · rw [h1, h2, hneg c a h3] at hsum; exact h1ne (by abel_nf at hsum; exact hsum)
      · rw [h1, h2, h3] at hsum; exact h3ne (by abel_nf at hsum ⊢; exact hsum)
      · rw [h1, hneg b c h2, hneg c a h3] at hsum
        exact h1ne (neg_eq_zero.mp (by abel_nf at hsum ⊢; exact hsum))
      · rw [h1, hneg b c h2, h3] at hsum; exact h1ne (by abel_nf at hsum; exact hsum)
      · rw [hneg a b h1, h2, hneg c a h3] at hsum
        exact h1ne (neg_eq_zero.mp (by abel_nf at hsum ⊢; exact hsum))
      · rw [hneg a b h1, h2, h3] at hsum; exact h1ne (by abel_nf at hsum; exact hsum)
      · rw [hneg a b h1, hneg b c h2, hneg c a h3] at hsum
        exact h3ne (neg_eq_zero.mp (by abel_nf at hsum ⊢; exact hsum))
      · rw [hneg a b h1, hneg b c h2, h3] at hsum
        exact h1ne (neg_eq_zero.mp (by abel_nf at hsum ⊢; exact hsum))
  refine le_antisymm ?_ ?_
  · simpa using redIcNum_le_card ⟨Set.univ, huniv⟩
  · refine le_redIcNum_of_forall ⟨Set.univ, huniv⟩ fun S hS ↦ ?_
    have hall : ∀ v : Fin (m + 4), v ∈ S := fun v ↦ by
      have hv1 : (SimpleGraph.cycleGraph (m + 4)).Adj v (v + 1) :=
        SimpleGraph.cycleGraph_adj.mpr (Or.inr (by abel))
      have hv2 : (SimpleGraph.cycleGraph (m + 4)).Adj (v + 1) (v + 1 + 1) :=
        SimpleGraph.cycleGraph_adj.mpr (Or.inr (by abel))
      have hne : v ≠ v + 1 + 1 := fun h ↦ by
        have h1val : ((1 : Fin (m + 4)) : ℕ) = 1 := by
          change 1 % (m + 4) = 1; exact Nat.mod_eq_of_lt (by omega)
        have hv2' : ((1 : Fin (m + 4)) + 1).val = 2 := by
          rw [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt (by omega)
        have h20 : (1 : Fin (m + 4)) + 1 = 0 := by
          have : (v + 1 + 1) - v = 0 := sub_eq_zero.mpr h.symm
          abel_nf at this ⊢; exact this
        have hv0 := congrArg Fin.val h20
        rw [hv2', Fin.val_zero] at hv0; omega
      exact Finset.mem_coe.mp (hS.mem_of_deg_two_path hv1 hv2 hne (hdeg (v + 1)) (hdeg (v + 1 + 1)))
    have htop : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    simp [htop]

/-- The two-way infinite path $P_\infty$ on `ℤ`: `a` and `b` are adjacent iff `|a - b| = 1`. -/
@[expose]
def intPathGraph : SimpleGraph ℤ where
  Adj a b := |a - b| = 1
  symm := ⟨fun _ _ h ↦ by rwa [abs_sub_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Adjacency characterization for `intPathGraph`. -/
theorem intPathGraph_adj {a b : ℤ} : intPathGraph.Adj a b ↔ |a - b| = 1 :=
  Iff.rfl

/-- Every vertex of `intPathGraph` has neighbor set `{a - 1, a + 1}` of `encard = 2`. -/
theorem intPathGraph_neighborSet (a : ℤ) :
    intPathGraph.neighborSet a = {a - 1, a + 1} := by
  ext b
  simp only [SimpleGraph.mem_neighborSet, intPathGraph, Set.mem_insert_iff, Set.mem_singleton_iff,
    abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
  omega

/-- Every vertex of `intPathGraph` has degree `2`. -/
theorem intPathGraph_encard_neighborSet (a : ℤ) :
    (intPathGraph.neighborSet a).encard = 2 := by
  rw [intPathGraph_neighborSet, Set.encard_pair (by omega)]

/-- The full vertex set `Set.univ` is a RED:IC on `intPathGraph`. -/
theorem isRedIC_intPathGraph_univ : IsRedundantIdentifyingCode intPathGraph Set.univ := by
  rw [isRedundantIdentifyingCode_iff_exists_two]
  constructor
  · intro a
    exact ⟨a, by simp, a + 1, ⟨Or.inr (by simp [intPathGraph]), trivial⟩, by omega⟩
  · intro a b hab
    have hcl : ∀ x y : ℤ, y ∈ closedNeighborSet intPathGraph x ↔ |x - y| ≤ 1 := fun x y ↦ by
      simp only [mem_closedNeighborSet, intPathGraph, abs_eq (by norm_num : (0 : ℤ) ≤ 1), abs_le]
      omega
    wlog hlt : a < b generalizing a b
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
      obtain ⟨p, hp, q, hq, hpq⟩ := this hab.symm hgt
      rw [symmDiff_comm] at hp hq
      exact ⟨p, hp, q, hq, hpq⟩
    refine ⟨a - 1, Or.inl ⟨⟨(hcl a (a - 1)).mpr (by rw [abs_le]; omega), trivial⟩, ?_⟩,
      b + 1, Or.inr ⟨⟨(hcl b (b + 1)).mpr (by rw [abs_le]; omega), trivial⟩, ?_⟩, by omega⟩
    · rintro ⟨hmem, _⟩; have := (hcl b (a - 1)).mp hmem; rw [abs_le] at this; omega
    · rintro ⟨hmem, _⟩; have := (hcl a (b + 1)).mp hmem; rw [abs_le] at this; omega

/-- The unique RED:IC on `intPathGraph` is `Set.univ` (`paper.md:151`). -/
theorem eq_univ_of_isRedIC_intPathGraph {S : Set ℤ}
    (hS : IsRedundantIdentifyingCode intPathGraph S) : S = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  exact hS.mem_of_deg_two_path (u := a + 1) (w := a + 2)
    (by simp [intPathGraph]) (by simp [intPathGraph]) (by omega)
    (intPathGraph_encard_neighborSet _) (intPathGraph_encard_neighborSet _)

/-- **Infinite path density** (`paper.md:151`): $\mathrm{RED:IC\%}(P_\infty) = 1$. -/
theorem minRedIcDensity_intPathGraph : minRedIcDensity intPathGraph = 1 := by
  have hball_fin : ∀ w : ℤ, ∀ r : ℕ, (closedBallSet intPathGraph w r).Finite :=
    finite_closedBallSet_of_degree_le (Δ := 2)
      (fun a ↦ by rw [intPathGraph_encard_neighborSet]; rfl)
  have huniv_dens : codeDensity intPathGraph Set.univ = 1 := by
    have hv : ∀ w : ℤ, vertexDensity intPathGraph Set.univ w = 1 := fun w ↦ by
      rw [vertexDensity_eq_limsup]
      refine (tendsto_const_nhds.congr fun r ↦ ?_).limsup_eq
      rw [ballDensityRatio_eq_div, Set.univ_inter]
      have hpos : 0 < (closedBallSet intPathGraph w r).ncard :=
        (Set.ncard_pos (hball_fin w r)).mpr ⟨w, self_mem_closedBallSet _ _ _⟩
      exact (div_self (Nat.cast_ne_zero.mpr hpos.ne')).symm
    rw [codeDensity_eq_sInf]
    have hrange : Set.range (vertexDensity intPathGraph Set.univ) = {1} := by
      ext x; simp [hv, eq_comm]
    rw [hrange, csInf_singleton]
  refine le_antisymm ?_ ?_
  · exact (minRedIcDensity_le_of_isRedIC isRedIC_intPathGraph_univ).trans_eq huniv_dens
  · refine le_minRedIcDensity_of_forall ⟨Set.univ, isRedIC_intPathGraph_univ⟩ fun S hS ↦ ?_
    rw [eq_univ_of_isRedIC_intPathGraph hS, huniv_dens]

/-! ### 3. Section 4.1: Trees (Corollary 2, Theorem 6, Theorem 7) -/

/-- Helper: every tree is triangle-free. -/
private theorem not_triangle_of_isTree {T : SimpleGraph V} (hT : T.IsTree) {a b c : V}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hac : T.Adj a c) : False := by
  refine hT.isAcyclic (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
    (SimpleGraph.Walk.cons hac.symm SimpleGraph.Walk.nil))) ?_
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, ?_⟩
  · simp [hab.ne.symm, hbc.ne, hac.ne.symm]
  · simp [hab.ne, hab.ne.symm, hbc.ne, hac.ne]

/-- Any tree with at least `3` vertices is closed-twin-free. -/
theorem isClosedTwinFree_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : (3 : ℕ∞) ≤ ENat.card V) : IsClosedTwinFree T := by
  intro u v ⟨huv, heq⟩
  have hadj : T.Adj u v :=
    (heq ▸ self_mem_closedNeighborSet T v).resolve_left huv.symm
  -- Since |V| ≥ 3, there exists a third vertex w ∉ {u, v}
  have hex_w : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_contra hall
    push Not at hall
    have hsub : (Set.univ : Set V) ⊆ {u, v} := fun x _ ↦ by
      by_cases hx : x = u
      · exact Or.inl hx
      · exact Or.inr (hall x hx)
    have hle : ENat.card V ≤ 2 := by
      calc ENat.card V = (Set.univ : Set V).encard := (Set.encard_univ V).symm
        _ ≤ ({u, v} : Set V).encard := Set.encard_le_encard hsub
        _ = 2 := Set.encard_pair huv
    exact absurd (hcard.trans hle) (by decide)
  obtain ⟨w, hwu, hwv⟩ := hex_w
  -- Take the unique simple path from w to u; its penultimate vertex z ≠ u is adjacent to u
  obtain ⟨p, hp⟩ := (hT.existsUnique_path w u).exists
  have hp_ne : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hwu
  have hrev_ne : ¬ p.reverse.Nil := by simpa using hp_ne
  let z := p.reverse.snd
  have huz : T.Adj u z := SimpleGraph.Walk.adj_snd hrev_ne
  by_cases hzv : z = v
  · -- Then p.reverse starts u → v → z' → ... with z' ≠ u; by closed twins u ~ z', triangle!
    have hnd := hp.reverse.support_nodup
    cases hq : p.reverse with
    | nil => exact absurd (hq ▸ SimpleGraph.Walk.Nil.nil) hrev_ne
    | cons h1 q1 =>
      rename_i v1
      have hv1 : v1 = v := by
        have hsnd : p.reverse.snd = v1 := by simp [hq]
        exact hsnd.symm.trans hzv
      cases q1 with
      | nil => exact hwv hv1
      | cons h2 q2 =>
        rename_i z'
        subst v1
        have hsupp : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 q2)).support =
            u :: v :: z' :: q2.support.tail := by
          cases q2 <;> simp
        rw [hq, hsupp, List.nodup_cons] at hnd
        have hz'u : z' ≠ u := fun heq ↦ hnd.1 (by simp [heq])
        have hmem : z' ∈ closedNeighborSet T u := by rw [heq]; exact Or.inr h2
        have huz' : T.Adj u z' := hmem.resolve_left hz'u
        exact not_triangle_of_isTree hT hadj h2 huz'
  · -- z ≠ v and T.Adj u z; by closed twins N[u] = N[v], T.Adj v z, forming triangle u - v - z!
    have hvz : T.Adj v z := by
      have hmem : z ∈ closedNeighborSet T v := heq ▸ Or.inr huz
      exact hmem.resolve_left hzv
    exact not_triangle_of_isTree hT hadj hvz huz

/-- **Corollary 2** (`paper.md:157`): Let `T` be a tree of order $n \ge 4$. Then `T` admits a
redundant identifying code if and only if every support vertex has degree at least $3$. -/
theorem hasRedIC_iff_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : (4 : ℕ∞) ≤ ENat.card V) :
    HasRedundantIdentifyingCode T ↔
      ∀ v : V, IsSupportVertex T v → (3 : ℕ∞) ≤ (T.neighborSet v).encard := by
  rw [hasRedIC_iff_of_connected hT.connected hcard]
  have htf : IsClosedTwinFree T :=
    isClosedTwinFree_of_isTree hT (le_trans (by decide) hcard)
  exact ⟨fun h ↦ h.2.1, fun hsup ↦ ⟨htf, hsup, fun _ _ _ hab hbc hac ↦
    (not_triangle_of_isTree hT hab hbc hac).elim⟩⟩

/-- Helper: on any tree, two distinct non-adjacent vertices have at most one common neighbor. -/
private theorem eq_of_adj_of_adj_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    {x y c₁ c₂ : V} (hxy : x ≠ y) (hxc₁ : T.Adj x c₁) (hyc₁ : T.Adj y c₁)
    (hxc₂ : T.Adj x c₂) (hyc₂ : T.Adj y c₂) : c₁ = c₂ := by
  by_contra hne
  have hcyc : (SimpleGraph.Walk.cons hxc₁ (SimpleGraph.Walk.cons hyc₁.symm
      (SimpleGraph.Walk.cons hyc₂
        (SimpleGraph.Walk.cons hxc₂.symm SimpleGraph.Walk.nil)))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, ?_⟩
    · simp [hxy.symm, hne, hxc₁.ne.symm, hyc₁.ne.symm, hxc₂.ne.symm, hyc₂.ne]
    · simp [hxy, hne, hxc₁.ne, hxc₂.ne]
  exact hT.isAcyclic _ hcyc

/-- Helper: on any tree `T`, a detector set `S` is a RED:IC iff every vertex is $2$-dominated and
every adjacent pair `x ~ y` is $2$-distinguished. -/
theorem isRedIC_of_isTree_adj {T : SimpleGraph V} (hT : T.IsTree) {S : Set V}
    (hdom : ∀ v : V, IsAtLeastKDominated T S 2 v)
    (hadj_dist : ∀ ⦃x y : V⦄, T.Adj x y → IsKDistinguished T S 2 x y) :
    IsRedundantIdentifyingCode T S := by
  rw [isRedundantIdentifyingCode_iff_dom_dist]
  refine ⟨hdom, fun x y hxy ↦ ?_⟩
  by_cases hadj : T.Adj x y
  · exact hadj_dist hadj
  · -- Non-adjacent vertices in a tree share at most one element in their closed neighborhoods!
    have hsub_inter : ∀ a ∈ identifyingSet T S x ∩ identifyingSet T S y,
        ∀ b ∈ identifyingSet T S x ∩ identifyingSet T S y, a = b := by
      intro a ⟨hax, hay⟩ b ⟨hbx, hby⟩
      have hax' : T.Adj x a := hax.1.resolve_left fun heq ↦ by
        subst heq; exact hay.1.elim hxy (fun h ↦ hadj h.symm)
      have hay' : T.Adj y a := hay.1.resolve_left fun heq ↦ by
        subst heq; exact hax.1.elim hxy.symm hadj
      have hbx' : T.Adj x b := hbx.1.resolve_left fun heq ↦ by
        subst heq; exact hby.1.elim hxy (fun h ↦ hadj h.symm)
      have hby' : T.Adj y b := hby.1.resolve_left fun heq ↦ by
        subst heq; exact hbx.1.elim hxy.symm hadj
      exact eq_of_adj_of_adj_of_isTree hT hxy hax' hay' hbx' hby'
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := isAtLeastKDominated_two_iff.mp (hdom x)
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := isAtLeastKDominated_two_iff.mp (hdom y)
    -- At least one of a₁, a₂ is not in I(y), and at least one of b₁, b₂ is not in I(x)!
    have hex_a : ∃ a ∈ identifyingSet T S x, a ∉ identifyingSet T S y := by
      by_cases h1 : a₁ ∈ identifyingSet T S y
      · exact ⟨a₂, ha₂, fun h2 ↦ ha12 (hsub_inter a₁ ⟨ha₁, h1⟩ a₂ ⟨ha₂, h2⟩)⟩
      · exact ⟨a₁, ha₁, h1⟩
    have hex_b : ∃ b ∈ identifyingSet T S y, b ∉ identifyingSet T S x := by
      by_cases h1 : b₁ ∈ identifyingSet T S x
      · exact ⟨b₂, hb₂, fun h2 ↦ hb12 (hsub_inter b₁ ⟨h1, hb₁⟩ b₂ ⟨h2, hb₂⟩)⟩
      · exact ⟨b₁, hb₁, h1⟩
    obtain ⟨a, hax, hany⟩ := hex_a
    obtain ⟨b, hby, hbnx⟩ := hex_b
    rw [isKDistinguished_two_iff]
    exact ⟨a, Or.inl ⟨hax, hany⟩, b, Or.inr ⟨hby, hbnx⟩, fun heq ↦ hbnx (heq ▸ hax)⟩

/-- **Theorem 6** (`paper.md:163`): Let `T` be a finite tree of order $n \ge 4$ admitting a RED:IC.
Then $\mathrm{RED:IC}(T) = n$ if and only if every vertex $v \in V(T)$ is a leaf vertex, a support
vertex, adjacent to a degree-$3$ support vertex (Observation 5), or an endpoint of a path
$v - u - w$ with $\deg(u) = \deg(w) = 2$ (Observation 6). -/
theorem redIcNum_eq_card_iff_of_isTree [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 4 ≤ Fintype.card V) (hred : HasRedundantIdentifyingCode T) :
    redIcNum T = Fintype.card V ↔
      ∀ v : V, IsLeafVertex T v ∨ IsSupportVertex T v ∨
        (∃ u : V, T.Adj v u ∧ IsSupportVertex T u ∧ T.degree u = 3) ∨
        (∃ u w : V, T.Adj v u ∧ T.Adj u w ∧ v ≠ w ∧ T.degree u = 2 ∧ T.degree w = 2) := by
  classical
  have hsup_deg3 : ∀ x : V, IsSupportVertex T x → 3 ≤ T.degree x := by
    obtain ⟨S, hS⟩ := hred
    exact fun _ hx ↦ hS.three_le_degree_of_support hx
  have hdeg_pos : ∀ x : V, 1 ≤ T.degree x := fun x ↦ by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hxy⟩ := exists_ne x
    obtain ⟨p⟩ := hT.connected x y
    have hp_ne : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hxy.symm
    have hadj : T.Adj x p.snd := SimpleGraph.Walk.adj_snd hp_ne
    rw [← T.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨p.snd, (T.mem_neighborFinset x _).mpr hadj⟩
  constructor
  · -- (⇒) Contrapositive: if v satisfies none of the 4 conditions, univ \ {v} is a RED:IC!
    intro hred_eq
    by_contra hnot
    push Not at hnot
    obtain ⟨v, hnot_leaf, hnot_sup, hnot_obs5, hnot_obs6⟩ := hnot
    have hdeg_v : 2 ≤ T.degree v := by
      have h1 := hdeg_pos v
      have hne1 : T.degree v ≠ 1 := fun hd1 ↦ hnot_leaf (isLeafVertex_iff_degree_eq_one.mpr hd1)
      omega
    have hdeg_nb_v : ∀ x : V, T.Adj v x → 2 ≤ T.degree x := fun x hvx ↦ by
      have h1 := hdeg_pos x
      have hne1 : T.degree x ≠ 1 := fun hd1 ↦
        hnot_sup ⟨x, hvx, isLeafVertex_iff_degree_eq_one.mpr hd1⟩
      omega
    let S : Finset V := Finset.univ.erase v
    have hS_red : IsRedundantIdentifyingCode T (S : Set V) := by
      refine isRedIC_of_isTree_adj hT (fun x ↦ ?_) (fun x y hxy ↦ ?_)
      · -- 2-domination of every vertex x by S = univ \ {v}
        rw [isAtLeastKDominated_two_iff]
        by_cases hxv : x = v
        · subst hxv
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
            (by rw [T.card_neighborFinset_eq_degree]; omega : 1 < (T.neighborFinset x).card)
          have hxa : T.Adj x a := (T.mem_neighborFinset x a).mp ha
          have hxb : T.Adj x b := (T.mem_neighborFinset x b).mp hb
          exact ⟨a, ⟨Or.inr hxa, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxa.ne.symm,
            Finset.mem_univ _⟩)⟩, b, ⟨Or.inr hxb, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨hxb.ne.symm, Finset.mem_univ _⟩)⟩, hab⟩
        · by_cases hvx : T.Adj v x
          · have h2x := hdeg_nb_v x hvx
            have hex_z : ∃ z ∈ T.neighborFinset x, z ≠ v := by
              have hlt : ({v} : Finset V).card < (T.neighborFinset x).card := by
                rw [Finset.card_singleton, T.card_neighborFinset_eq_degree]; omega
              obtain ⟨z, hz, hzv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              exact ⟨z, hz, by simpa using hzv⟩
            obtain ⟨z, hz, hzv⟩ := hex_z
            have hxz : T.Adj x z := (T.mem_neighborFinset x z).mp hz
            exact ⟨x, ⟨Or.inl rfl, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv,
              Finset.mem_univ _⟩)⟩, z, ⟨Or.inr hxz, Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨hzv, Finset.mem_univ _⟩)⟩, hxz.ne⟩
          · obtain ⟨z, hz⟩ := Finset.card_pos.mp
              (by rw [T.card_neighborFinset_eq_degree]; exact hdeg_pos x)
            have hxz : T.Adj x z := (T.mem_neighborFinset x z).mp hz
            have hzv : z ≠ v := fun heq ↦ hvx (heq ▸ hxz.symm)
            exact ⟨x, ⟨Or.inl rfl, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv,
              Finset.mem_univ _⟩)⟩, z, ⟨Or.inr hxz, Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨hzv, Finset.mem_univ _⟩)⟩, hxz.ne⟩
      · -- 2-distinguishing every adjacent pair x ~ y under S = univ \ {v}
        -- Helper: any vertex a ∈ (N(x) \ {y, v}) ∪ (N(y) \ {x, v}) lies in I(x) ∆ I(y)
        have hmem_x : ∀ a : V, T.Adj x a → a ≠ y → a ≠ v →
            a ∈ identifyingSet T (S : Set V) x ∆ identifyingSet T (S : Set V) y := by
          intro a hxa hay hav
          refine Or.inl ⟨⟨Or.inr hxa, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hav,
            Finset.mem_univ _⟩)⟩, fun hmem ↦ ?_⟩
          rcases hmem.1 with rfl | hya
          · exact hay rfl
          · exact not_triangle_of_isTree hT hxy hya hxa
        have hmem_y : ∀ a : V, T.Adj y a → a ≠ x → a ≠ v →
            a ∈ identifyingSet T (S : Set V) x ∆ identifyingSet T (S : Set V) y := by
          intro a hya hax hav
          refine Or.inr ⟨⟨Or.inr hya, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hav,
            Finset.mem_univ _⟩)⟩, fun hmem ↦ ?_⟩
          rcases hmem.1 with rfl | hxa
          · exact hax rfl
          · exact not_triangle_of_isTree hT hxy hya hxa
        have hdisj_xy : ∀ a b : V, T.Adj x a → T.Adj y b → a ≠ b := fun a b hxa hyb heq ↦ by
          subst heq
          exact not_triangle_of_isTree hT hxy hyb hxa
        rw [isKDistinguished_two_iff]
        -- Case split on whether v ∈ {x, y} or v is adjacent to x or y
        have hcase_eq : ∀ a b : V, T.Adj a b → a = v →
            ∃ p ∈ identifyingSet T (S : Set V) a ∆ identifyingSet T (S : Set V) b,
              ∃ q ∈ identifyingSet T (S : Set V) a ∆ identifyingSet T (S : Set V) b, p ≠ q := by
          intro a b hab rfl
          have hlt_a : ({b} : Finset V).card < (T.neighborFinset a).card := by
            rw [Finset.card_singleton, T.card_neighborFinset_eq_degree]; omega
          obtain ⟨p, hp, hpb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_a
          have hap : T.Adj a p := (T.mem_neighborFinset a p).mp hp
          have hpb' : p ≠ b := by simpa using hpb
          have hlt_b : ({a} : Finset V).card < (T.neighborFinset b).card := by
            rw [Finset.card_singleton, T.card_neighborFinset_eq_degree]
            have := hdeg_nb_v b hab; omega
          obtain ⟨q, hq, hqa⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_b
          have hbq : T.Adj b q := (T.mem_neighborFinset b q).mp hq
          have hqa' : q ≠ a := by simpa using hqa
          have hpq : p ≠ q := fun heq ↦ by
            subst heq
            exact not_triangle_of_isTree hT hab hbq hap
          refine ⟨p, Or.inl ⟨⟨Or.inr hap, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨hap.ne.symm, Finset.mem_univ _⟩)⟩, fun hmem ↦ ?_⟩,
            q, Or.inr ⟨⟨Or.inr hbq, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨hqa', Finset.mem_univ _⟩)⟩, fun hmem ↦ ?_⟩, hpq⟩
          · rcases hmem.1 with rfl | hbp
            · exact hpb' rfl
            · exact not_triangle_of_isTree hT hab hbp hap
          · rcases hmem.1 with rfl | haq
            · exact hqa' rfl
            · exact not_triangle_of_isTree hT hab hbq haq
        by_cases hxv : x = v
        · exact hcase_eq x y hxy hxv
        · by_cases hyv : y = v
          · obtain ⟨p, hp, q, hq, hpq⟩ := hcase_eq y x hxy.symm hyv
            rw [symmDiff_comm] at hp hq
            exact ⟨p, hp, q, hq, hpq⟩
          · -- Neither x nor y equals v; helper for when v is adjacent to a in edge a ~ b
            have hcase_adj : ∀ a b : V, T.Adj a b → a ≠ v → b ≠ v → T.Adj v a →
                ∃ p ∈ identifyingSet T (S : Set V) a ∆ identifyingSet T (S : Set V) b,
                  ∃ q ∈ identifyingSet T (S : Set V) a ∆ identifyingSet T (S : Set V) b,
                    p ≠ q := by
              intro a b hab hav hbv hva
              have hnot_vb : ¬ T.Adj v b := fun hvb ↦ not_triangle_of_isTree hT hva hab hvb
              have hma : ∀ p : V, T.Adj a p → p ≠ b → p ≠ v →
                  p ∈ identifyingSet T (S : Set V) a ∆ identifyingSet T (S : Set V) b := by
                intro p hap hpb hpv
                refine Or.inl ⟨⟨Or.inr hap, Finset.mem_coe.mpr (Finset.mem_erase.mpr
                  ⟨hpv, Finset.mem_univ _⟩)⟩, fun hmem ↦ ?_⟩
                rcases hmem.1 with rfl | hbp
                · exact hpb rfl
                · exact not_triangle_of_isTree hT hab hbp hap
              have hmb : ∀ q : V, T.Adj b q → q ≠ a → q ≠ v →
                  q ∈ identifyingSet T (S : Set V) a ∆ identifyingSet T (S : Set V) b := by
                intro q hbq hqa hqv
                refine Or.inr ⟨⟨Or.inr hbq, Finset.mem_coe.mpr (Finset.mem_erase.mpr
                  ⟨hqv, Finset.mem_univ _⟩)⟩, fun hmem ↦ ?_⟩
                rcases hmem.1 with rfl | haq
                · exact hqa rfl
                · exact not_triangle_of_isTree hT hab hbq haq
              have hda2 := hdeg_nb_v a hva
              by_cases hda4 : 4 ≤ T.degree a
              · have hrem : 2 ≤ ((T.neighborFinset a).erase b |>.erase v).card := by
                  have h1 := Finset.card_erase_le (s := T.neighborFinset a) (a := b)
                  have h2 : ((T.neighborFinset a).erase b).card ≥ T.degree a - 1 := by
                    rw [← T.card_neighborFinset_eq_degree]
                    exact Finset.pred_card_le_card_erase
                  have h3 : (((T.neighborFinset a).erase b).erase v).card ≥
                      ((T.neighborFinset a).erase b).card - 1 := Finset.pred_card_le_card_erase
                  omega
                obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
                  (by omega : 1 < (((T.neighborFinset a).erase b).erase v).card)
                simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp hq
                exact ⟨p, hma p hp.2.2 hp.2.1 hp.1, q, hma q hq.2.2 hq.2.1 hq.1, hpq⟩
              · by_cases hda3 : T.degree a = 3
                · -- a has 1 neighbor p ∉ {b, v}, and b is not a leaf (else obs5 fails!)
                  have hrem : 1 ≤ (((T.neighborFinset a).erase b).erase v).card := by
                    have h2 : ((T.neighborFinset a).erase b).card ≥ T.degree a - 1 := by
                      rw [← T.card_neighborFinset_eq_degree]
                      exact Finset.pred_card_le_card_erase
                    have h3 : (((T.neighborFinset a).erase b).erase v).card ≥
                        ((T.neighborFinset a).erase b).card - 1 := Finset.pred_card_le_card_erase
                    omega
                  obtain ⟨p, hp⟩ := Finset.card_pos.mp
                    (by omega : 0 < (((T.neighborFinset a).erase b).erase v).card)
                  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp
                  have hdb2 : 2 ≤ T.degree b := by
                    have h1 := hdeg_pos b
                    by_contra hlt
                    have hdb1 : T.degree b = 1 := by omega
                    have hsup_a : IsSupportVertex T a :=
                      ⟨b, hab, isLeafVertex_iff_degree_eq_one.mpr hdb1⟩
                    exact hnot_obs5 a hva hsup_a hda3
                  have hrem_b : 1 ≤ ((T.neighborFinset b).erase a).card := by
                    have h2 : ((T.neighborFinset b).erase a).card ≥ T.degree b - 1 := by
                      rw [← T.card_neighborFinset_eq_degree]
                      exact Finset.pred_card_le_card_erase
                    omega
                  obtain ⟨q, hq⟩ := Finset.card_pos.mp
                    (by omega : 0 < ((T.neighborFinset b).erase a).card)
                  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hq
                  have hqv : q ≠ v := fun heq ↦ hnot_vb (heq ▸ hq.2.symm)
                  have hpq : p ≠ q := fun heq ↦ by
                    subst heq
                    exact not_triangle_of_isTree hT hab hq.2 hp.2.2
                  exact ⟨p, hma p hp.2.2 hp.2.1 hp.1, q, hmb q hq.2 hq.1 hqv, hpq⟩
                · -- deg(a) = 2: then b cannot have deg 1 (support deg 2) or deg 2 (obs6)!
                  have hda2_eq : T.degree a = 2 := by omega
                  have hdb3 : 3 ≤ T.degree b := by
                    have h1 := hdeg_pos b
                    have hne1 : T.degree b ≠ 1 := fun hd1 ↦ by
                      have h3a := hsup_deg3 a ⟨b, hab, isLeafVertex_iff_degree_eq_one.mpr hd1⟩
                      omega
                    have hne2 : T.degree b ≠ 2 := fun hd2 ↦
                      hnot_obs6 a b hva hab hbv.symm hda2_eq hd2
                    omega
                  have hrem_b : 2 ≤ ((T.neighborFinset b).erase a).card := by
                    have h2 : ((T.neighborFinset b).erase a).card ≥ T.degree b - 1 := by
                      rw [← T.card_neighborFinset_eq_degree]
                      exact Finset.pred_card_le_card_erase
                    omega
                  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
                    (by omega : 1 < ((T.neighborFinset b).erase a).card)
                  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp hq
                  have hpv : p ≠ v := fun heq ↦ hnot_vb (heq ▸ hp.2.symm)
                  have hqv : q ≠ v := fun heq ↦ hnot_vb (heq ▸ hq.2.symm)
                  exact ⟨p, hmb p hp.2 hp.1 hpv, q, hmb q hq.2 hq.1 hqv, hpq⟩
            by_cases hvx : T.Adj v x
            · exact hcase_adj x y hxy hxv hyv hvx
            · by_cases hvy : T.Adj v y
              · obtain ⟨p, hp, q, hq, hpq⟩ := hcase_adj y x hxy.symm hyv hxv hvy
                rw [symmDiff_comm] at hp hq
                exact ⟨p, hp, q, hq, hpq⟩
              · -- Neither x nor y is adjacent to v: use RED:IC(T, univ) directly!
                have huniv_red := hasRedundantIdentifyingCode_iff_univ.mp hred
                obtain ⟨p, hp, q, hq, hpq⟩ :=
                  isKDistinguished_two_iff.mp (huniv_red.two_distinguished hxy.ne)
                have hlift : ∀ z : V,
                    z ∈ identifyingSet T Set.univ x ∆ identifyingSet T Set.univ y →
                    z ∈ identifyingSet T (S : Set V) x ∆ identifyingSet T (S : Set V) y := by
                  intro z hz
                  have hzv : z ≠ v := by
                    rintro rfl
                    rcases hz with ⟨⟨rfl | h, _⟩, _⟩ | ⟨⟨rfl | h, _⟩, _⟩
                    · exact hxv rfl
                    · exact hvx h.symm
                    · exact hyv rfl
                    · exact hvy h.symm
                  have hzS : z ∈ (S : Set V) :=
                    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩)
                  rcases hz with ⟨⟨h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩
                  · exact Or.inl ⟨⟨h1, hzS⟩, fun hm ↦ h2 ⟨hm.1, trivial⟩⟩
                  · exact Or.inr ⟨⟨h1, hzS⟩, fun hm ↦ h2 ⟨hm.1, trivial⟩⟩
                exact ⟨p, hlift p hp, q, hlift q hq, hpq⟩
    have hle := redIcNum_le_of_isRedIC hS_red
    have hcardS : S.card = Fintype.card V - 1 := by
      simp [S, Finset.card_erase_of_mem]
    omega
  · -- (⇐) Every vertex is forced into any RED:IC S
    intro hall
    refine le_antisymm (redIcNum_le_card hred) ?_
    refine le_redIcNum_of_forall hred fun S hS ↦ ?_
    have hsub : ∀ v : V, v ∈ S := fun v ↦ by
      rcases hall v with hleaf | hsup | ⟨u, hvu, hsup_u, hdu⟩ | ⟨u, w, hvu, huw, hvw, hdu, hdw⟩
      · obtain ⟨u, hu⟩ := hleaf
        exact Finset.mem_coe.mp (hS.leaf_and_support_mem hu).1
      · obtain ⟨u, hvu, w, huw⟩ := hsup
        have hwv : w = v := by
          have : v ∈ T.neighborSet u := hvu.symm
          rw [huw, Set.mem_singleton_iff] at this
          exact this.symm
        exact Finset.mem_coe.mp (hS.leaf_and_support_mem (hwv ▸ huw)).2
      · have hdu' : (T.neighborSet u).encard = 3 := by
          rw [← T.coe_neighborFinset u, Set.encard_coe_eq_coe_finsetCard,
            T.card_neighborFinset_eq_degree, hdu]; rfl
        exact Finset.mem_coe.mp (hS.mem_of_adj_deg_three_support hsup_u hdu' hvu.symm)
      · have hdu' : (T.neighborSet u).encard = 2 := by
          rw [← T.coe_neighborFinset u, Set.encard_coe_eq_coe_finsetCard,
            T.card_neighborFinset_eq_degree, hdu]; rfl
        have hdw' : (T.neighborSet w).encard = 2 := by
          rw [← T.coe_neighborFinset w, Set.encard_coe_eq_coe_finsetCard,
            T.card_neighborFinset_eq_degree, hdw]; rfl
        exact Finset.mem_coe.mp (hS.mem_of_deg_two_path hvu huw hvw hdu' hdw')
    have htop : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hsub
    simp [htop]

/-- Helper: in a finite acyclic graph `F`, `F.edgeFinset.card + c = Fintype.card W`, where `c` is
the number of connected components of `F`. -/
private theorem card_edgeFinset_add_components_of_isAcyclic {W : Type*} [Fintype W]
    {F : SimpleGraph W} [Fintype F.edgeSet] [Fintype F.ConnectedComponent] (hF : F.IsAcyclic) :
    F.edgeFinset.card + Fintype.card F.ConnectedComponent = Fintype.card W := by
  classical
  -- Each connected component C induces a tree on {w // F.connectedComponentMk w = C},
  -- so |E(C)| + 1 = |C|; summing over all C gives |E(F)| + |CC| = |W|!
  have hpart_v : ∑ C : F.ConnectedComponent,
      (Finset.univ.filter fun w : W ↦ F.connectedComponentMk w = C).card = Fintype.card W := by
    rw [← Finset.card_univ]
    exact Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by simp)
  have hcomp_tree : ∀ C : F.ConnectedComponent,
      let Vc := {w : W // F.connectedComponentMk w = C}
      (F.induce {w : W | F.connectedComponentMk w = C}).IsTree := fun C ↦ by
    have _ : Nonempty {w : W // F.connectedComponentMk w = C} :=
      let ⟨w, hw⟩ := C.exists_rep; ⟨⟨w, hw⟩⟩
    refine ⟨?_, ?_⟩
    · refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
      have hreach : F.Reachable u v :=
        SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
      obtain ⟨p⟩ := hreach
      refine Nonempty.intro ?_
      -- Lift walk p in F to F.induce C (every vertex along p is in the same component!)
      have hmem : ∀ w ∈ p.support, F.connectedComponentMk w = C := fun w hw ↦ by
        have hru : F.Reachable u w :=
          (p.reachable_of_mem_support hw (SimpleGraph.Walk.start_mem_support p)).symm
        exact (SimpleGraph.ConnectedComponent.eq.mpr hru).symm.trans hu
      exact p.induce _ hmem
    · exact hF.embedding (SimpleGraph.Embedding.induce _)
  have hcomp_edge : ∀ C : F.ConnectedComponent,
      (F.edgeFinset.filter fun e ↦
        ∀ u ∈ e, F.connectedComponentMk u = C).card + 1 =
      (Finset.univ.filter fun w : W ↦ F.connectedComponentMk w = C).card := fun C ↦ by
    let Sset : Set W := {w : W | F.connectedComponentMk w = C}
    let Gc := F.induce Sset
    have htree := hcomp_tree C
    have hcard_e := htree.card_edgeFinset
    -- Biject Gc.edgeFinset with F.edgeFinset.filter (all endpoints in C)
    have hbij_e : Gc.edgeFinset.card =
        (F.edgeFinset.filter fun e ↦ ∀ u ∈ e, F.connectedComponentMk u = C).card := by
      let f : Sym2 Sset → Sym2 W := Sym2.map Subtype.val
      have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
      have himg : Gc.edgeFinset.image f =
          F.edgeFinset.filter fun e ↦ ∀ u ∈ e, F.connectedComponentMk u = C := by
        ext e
        simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, Finset.mem_filter]
        constructor
        · rintro ⟨e', he', rfl⟩
          refine ⟨?_, fun u hu ↦ ?_⟩
          · induction e' using Sym2.ind with
            | _ a b => exact he'
          · rw [Sym2.mem_map] at hu
            obtain ⟨w, _, rfl⟩ := hu
            exact w.2
        · rintro ⟨he, hmem⟩
          induction e using Sym2.ind with
          | _ a b =>
            have ha : a ∈ Sset := hmem a (Sym2.mem_mk_left a b)
            have hb : b ∈ Sset := hmem b (Sym2.mem_mk_right a b)
            exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), he, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hf_inj]
    have hcard_v : Fintype.card Sset =
        (Finset.univ.filter fun w : W ↦ F.connectedComponentMk w = C).card := by
      rw [Fintype.card_subtype]; rfl
    dsimp only [Gc, Sset] at hbij_e hcard_v
    omega
  have hpart_e : ∑ C : F.ConnectedComponent,
      (F.edgeFinset.filter fun e ↦ ∀ u ∈ e, F.connectedComponentMk u = C).card =
      F.edgeFinset.card := by
    have hdisj : ((Finset.univ : Finset F.ConnectedComponent) : Set _).PairwiseDisjoint
        (fun C ↦ F.edgeFinset.filter fun e ↦ ∀ u ∈ e, F.connectedComponentMk u = C) := by
      intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ a b =>
        have hc1 := (Finset.mem_filter.mp h1).2 a (Sym2.mem_mk_left a b)
        have hc2 := (Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left a b)
        exact hne (hc1.symm.trans hc2)
    have hbi : Finset.univ.biUnion
        (fun C : F.ConnectedComponent ↦
          F.edgeFinset.filter fun e ↦ ∀ u ∈ e, F.connectedComponentMk u = C) =
        F.edgeFinset := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, he, _⟩; exact he
      · intro he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : F.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          refine ⟨F.connectedComponentMk a, he, fun u hu ↦ ?_⟩
          rw [Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · rfl
          · exact (SimpleGraph.ConnectedComponent.eq.mpr hab.reachable).symm
    rw [← Finset.card_biUnion hdisj, hbi]
  have hsum_all :=
    Finset.sum_congr rfl fun C (_ : C ∈ (Finset.univ : Finset F.ConnectedComponent)) ↦
    hcomp_edge C
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hpart_e, hpart_v] at hsum_all
  exact hsum_all

/-- **Theorem 7** (`paper.md:171`, integer inequality form): If a finite tree `T` of order
$n \ge 4$ admits a RED:IC, then every RED:IC `S` satisfies $4(n + 1) \le 5|S|$, hence
$\lceil \frac{4}{5}(n + 1) \rceil \le \mathrm{RED:IC}(T) \le n$. -/
theorem four_fifths_bound_of_isTree [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hred : HasRedundantIdentifyingCode T) :
    ⌈(4 : ℝ) / 5 * ((Fintype.card V : ℝ) + 1)⌉₊ ≤ redIcNum T ∧
      redIcNum T ≤ Fintype.card V := by
  classical
  refine ⟨?_, redIcNum_le_card hred⟩
  refine le_redIcNum_of_forall hred fun S hS ↦ ?_
  suffices h5 : 4 * (Fintype.card V + 1) ≤ 5 * S.card by
    refine Nat.ceil_le.mpr ?_
    have h5r : (4 : ℝ) * ((Fintype.card V : ℝ) + 1) ≤ 5 * (S.card : ℝ) := by exact_mod_cast h5
    linarith
  -- Step 1: Every connected component C of T.induce S has size ≥ 4 (Obs 2)!
  let F := T.induce (S : Set V)
  let _ : Fintype F.ConnectedComponent :=
    Fintype.ofSurjective F.connectedComponentMk Quot.exists_rep
  have hF_acyc : F.IsAcyclic := hT.isAcyclic.embedding (SimpleGraph.Embedding.induce (S : Set V))
  have hcomp_ge4 : ∀ C : F.ConnectedComponent,
      4 ≤ (Finset.univ.filter fun w : (S : Set V) ↦ F.connectedComponentMk w = C).card := by
    intro C
    let Cset : Set (S : Set V) := {w | F.connectedComponentMk w = C}
    let GC := F.induce Cset
    have : Nonempty Cset := by
      obtain ⟨w, rfl⟩ := C.exists_rep
      exact ⟨⟨w, rfl⟩⟩
    have hGC_red : HasRedundantIdentifyingCode GC := by
      rw [hasRedundantIdentifyingCode_iff_univ, isRedundantIdentifyingCode_iff_exists_two]
      have hnb_eq : ∀ x : Cset, ∀ y : V,
          y ∈ identifyingSet T (S : Set V) x.1.1 ↔
            ∃ z : Cset, z.1.1 = y ∧ z ∈ closedNeighborSet GC x := fun x y ↦ by
        constructor
        · rintro ⟨rfl | hadj, hyS⟩
          · exact ⟨x, rfl, Or.inl rfl⟩
          · have hreach : F.Reachable x.1 ⟨y, hyS⟩ := SimpleGraph.Adj.reachable hadj
            have hcomp : F.connectedComponentMk ⟨y, hyS⟩ = C :=
              (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm.trans x.2
            exact ⟨⟨⟨y, hyS⟩, hcomp⟩, rfl, Or.inr hadj⟩
        · rintro ⟨z, rfl, rfl | hadj⟩
          · exact ⟨Or.inl rfl, z.1.2⟩
          · exact ⟨Or.inr hadj, z.1.2⟩
      constructor
      · intro x
        obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom x.1.1)
        obtain ⟨za, rfl, hza⟩ := (hnb_eq x a).mp ha
        obtain ⟨zb, rfl, hzb⟩ := (hnb_eq x b).mp hb
        exact ⟨za, ⟨hza, trivial⟩, zb, ⟨hzb, trivial⟩, fun h ↦ hab (congrArg (fun t ↦ t.1.1) h)⟩
      · intro x y hxy
        have hne : x.1.1 ≠ y.1.1 := fun h ↦ hxy (Subtype.ext (Subtype.ext h))
        obtain ⟨a, ha, b, hb, hab⟩ := isKDistinguished_two_iff.mp (hS.two_distinguished hne)
        have hlift : ∀ w : V,
            w ∈ identifyingSet T (S : Set V) x.1.1 ∆ identifyingSet T (S : Set V) y.1.1 →
            ∃ z : Cset, z.1.1 = w ∧
              z ∈ identifyingSet GC Set.univ x ∆ identifyingSet GC Set.univ y := fun w hw ↦ by
          rcases hw with ⟨hwx, hwny⟩ | ⟨hwy, hwnx⟩
          · obtain ⟨z, rfl, hzx⟩ := (hnb_eq x w).mp hwx
            exact ⟨z, rfl, Or.inl ⟨⟨hzx, trivial⟩, fun hzy ↦
              hwny ((hnb_eq y z.1.1).mpr ⟨z, rfl, hzy.1⟩)⟩⟩
          · obtain ⟨z, rfl, hzy⟩ := (hnb_eq y w).mp hwy
            exact ⟨z, rfl, Or.inr ⟨⟨hzy, trivial⟩, fun hzx ↦
              hwnx ((hnb_eq x z.1.1).mpr ⟨z, rfl, hzx.1⟩)⟩⟩
        obtain ⟨za, rfl, hza⟩ := hlift a ha
        obtain ⟨zb, rfl, hzb⟩ := hlift b hb
        exact ⟨za, hza, zb, hzb, fun h ↦ hab (congrArg (fun t ↦ t.1.1) h)⟩
    have h4 := four_le_card_of_hasRedIC hGC_red
    simpa [Cset, Fintype.card_subtype] using h4
  -- Sum |C| ≥ 4 over all components of F: 4 * c ≤ |S|
  have h4c_le_S : 4 * Fintype.card F.ConnectedComponent ≤ S.card := by
    have hsum : ∑ C : F.ConnectedComponent,
        (Finset.univ.filter fun w : (S : Set V) ↦ F.connectedComponentMk w = C).card =
        S.card := by
      have h1 := Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset (S : Set V)) (Finset.univ : Finset F.ConnectedComponent)
        F.connectedComponentMk
      simpa using h1
    calc 4 * Fintype.card F.ConnectedComponent
        = ∑ _C : F.ConnectedComponent, 4 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            mul_comm]
      _ ≤ ∑ C : F.ConnectedComponent,
            (Finset.univ.filter fun w : (S : Set V) ↦ F.connectedComponentMk w = C).card :=
          Finset.sum_le_sum fun C _ ↦ hcomp_ge4 C
      _ = S.card := hsum
  -- Step 2: Count edges of T!
  -- |E(T)| = |V| - 1 ≥ |E(F)| + |cross edges between S and Sᶜ|
  have hE_F : F.edgeFinset.card + Fintype.card F.ConnectedComponent = S.card := by
    simpa using card_edgeFinset_add_components_of_isAcyclic hF_acyc
  let E_in : Finset (Sym2 V) := T.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ S
  let E_cross : Finset (Sym2 V) :=
    T.edgeFinset.filter fun e ↦ (∃ u ∈ e, u ∈ S) ∧ (∃ w ∈ e, w ∉ S)
  have hdisj_E : Disjoint E_in E_cross := by
    rw [Finset.disjoint_left]
    intro e hin hcr
    obtain ⟨_, _, w, hwe, hwS⟩ := Finset.mem_filter.mp hcr
    exact hwS ((Finset.mem_filter.mp hin).2 w hwe)
  have hE_le : E_in.card + E_cross.card ≤ T.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hdisj_E]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have hEin_eq : E_in.card = F.edgeFinset.card := by
    let f : Sym2 (S : Set V) → Sym2 V := Sym2.map Subtype.val
    have himg : F.edgeFinset.image f = E_in := by
      ext e
      simp only [E_in, Finset.mem_image, SimpleGraph.mem_edgeFinset, Finset.mem_filter]
      constructor
      · rintro ⟨e', he', rfl⟩
        refine ⟨?_, fun u hu ↦ ?_⟩
        · induction e' using Sym2.ind with
          | _ a b => exact he'
        · rw [Sym2.mem_map] at hu
          obtain ⟨w, _, rfl⟩ := hu
          exact Finset.mem_coe.mp w.2
      · rintro ⟨he, hmem⟩
        induction e using Sym2.ind with
        | _ a b =>
          exact ⟨s(⟨a, Finset.mem_coe.mpr (hmem a (Sym2.mem_mk_left a b))⟩,
            ⟨b, Finset.mem_coe.mpr (hmem b (Sym2.mem_mk_right a b))⟩), he, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  -- Every non-detector x ∉ S has ≥ 2 neighbors in S, contributing ≥ 2 distinct cross edges!
  have hEcross_ge : 2 * (Fintype.card V - S.card) ≤ E_cross.card := by
    let pairs := (Finset.univ \ S).sigma fun x ↦ (T.neighborFinset x).filter (· ∈ S)
    have hpairs_ge : 2 * (Finset.univ \ S).card ≤ pairs.card := by
      rw [Finset.card_sigma]
      calc 2 * (Finset.univ \ S).card
          = ∑ _x ∈ Finset.univ \ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ Finset.univ \ S, ((T.neighborFinset x).filter (· ∈ S)).card := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
            obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom x)
            have hax : T.Adj x a := ha.1.resolve_left fun h ↦ hxS (h ▸ Finset.mem_coe.mp ha.2)
            have hbx : T.Adj x b := hb.1.resolve_left fun h ↦ hxS (h ▸ Finset.mem_coe.mp hb.2)
            have hsub : ({a, b} : Finset V) ⊆ (T.neighborFinset x).filter (· ∈ S) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hza | hzb
              · rw [hza]
                exact Finset.mem_filter.mpr ⟨(T.mem_neighborFinset x a).mpr hax,
                  Finset.mem_coe.mp ha.2⟩
              · rw [hzb]
                exact Finset.mem_filter.mpr ⟨(T.mem_neighborFinset x b).mpr hbx,
                  Finset.mem_coe.mp hb.2⟩
            calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
              _ ≤ ((T.neighborFinset x).filter (· ∈ S)).card := Finset.card_le_card hsub
    have hmap_inj : Set.InjOn (fun p : (x : V) × V ↦ s(p.1, p.2)) (pairs : Set _) := by
      rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      simp only [Finset.mem_coe, pairs, Finset.mem_sigma, Finset.mem_sdiff,
        Finset.mem_filter] at h1 h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h1.2.2 h2.1.2
    have hmap_sub : pairs.image (fun p : (x : V) × V ↦ s(p.1, p.2)) ⊆ E_cross := by
      intro e he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
      simp only [pairs, Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset] at hxy
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy.2.1,
        ⟨y, Sym2.mem_mk_right x y, hxy.2.2⟩, ⟨x, Sym2.mem_mk_left x y, hxy.1.2⟩⟩
    have hcard_sdiff : (Finset.univ \ S).card = Fintype.card V - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    calc 2 * (Fintype.card V - S.card)
        = 2 * (Finset.univ \ S).card := by rw [hcard_sdiff]
      _ ≤ pairs.card := hpairs_ge
      _ = (pairs.image (fun p : (x : V) × V ↦ s(p.1, p.2))).card :=
          (Finset.card_image_of_injOn hmap_inj).symm
      _ ≤ E_cross.card := Finset.card_le_card hmap_sub
  have hT_edges := hT.card_edgeFinset
  have hS_le_V : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

/-- Parent function on `Fin (m + 1)` defining the extremal tree family of order `n = m + 1 ≥ 4`
attaining $\mathrm{RED:IC}(T) = \lceil \frac{4}{5}(n + 1) \rceil$ (`paper.md:187`, Figure 6). -/
def extremalTreeParent (m : ℕ) (i : Fin (m + 1)) : Fin (m + 1) :=
  let k := (m + 2) / 5
  if h0 : i.val = 0 then ⟨0, by omega⟩
  else if hlt : i.val < 5 * k - 1 then
    if hm4 : i.val % 5 = 4 then ⟨i.val - 4, by omega⟩
    else if hm0 : i.val % 5 = 0 then ⟨i.val - 1, by omega⟩
    else ⟨(i.val / 5) * 5, by omega⟩
  else ⟨0, by omega⟩

/-- The extremal tree of order `n = m + 1` (`m ≥ 3`, so `n ≥ 4`) attaining the lower bound of
Theorem 7 (`paper.md:187`, Figure 6). -/
def extremalTree (m : ℕ) : SimpleGraph (Fin (m + 1)) :=
  SimpleGraph.parentTree (extremalTreeParent m)

/-- Helper: `extremalTreeParent m i < i` for every nonzero vertex `i`. -/
private theorem extremalTreeParent_lt (m : ℕ) (i : Fin (m + 1)) (hi : i ≠ 0) :
    extremalTreeParent m i < i := by
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  change (extremalTreeParent m i).val < i.val
  unfold extremalTreeParent
  dsimp only
  simp only [hi0, ↓reduceDIte]
  split_ifs <;> dsimp only <;> omega

/-- `extremalTree m` is a tree for every `m : ℕ`. -/
theorem isTree_extremalTree (m : ℕ) : (extremalTree m).IsTree :=
  SimpleGraph.parentTree_isTree (extremalTreeParent_lt m)

/-- **Sharpness of Theorem 7** (`paper.md:187`, Figure 6): for every $n \ge 4$, there exists a
tree `T` on `Fin n` with $\mathrm{RED:IC}(T) = \lceil \frac{4}{5}(n + 1) \rceil$. -/
theorem exists_tree_attaining_four_fifths_bound {n : ℕ} (hn : 4 ≤ n) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ HasRedundantIdentifyingCode T ∧
      redIcNum T = ⌈(4 : ℝ) / 5 * ((n : ℝ) + 1)⌉₊ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  let T := extremalTree m
  have hT : T.IsTree := isTree_extremalTree m
  let k := (m + 2) / 5
  have hk1 : 1 ≤ k := by omega
  have h5k_le : 5 * k - 1 ≤ m + 1 := by omega
  let S : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun i : Fin (m + 1) ↦ ¬ (i.val < 5 * k - 1 ∧ i.val % 5 = 4)
  have hmemS : ∀ i : Fin (m + 1), i ∈ S ↔ ¬ (i.val < 5 * k - 1 ∧ i.val % 5 = 4) := by
    intro i; simp [S]
  have hadj_iff : ∀ u v : Fin (m + 1), T.Adj u v ↔
      (u.val ≠ 0 ∧ extremalTreeParent m u = v) ∨ (v.val ≠ 0 ∧ extremalTreeParent m v = u) := by
    intro u v
    have hneq : ∀ x : Fin (m + 1), x ≠ 0 ↔ x.val ≠ 0 :=
      fun x ↦ ⟨fun h hv ↦ h (Fin.ext hv), fun hv h ↦ hv (congrArg Fin.val h)⟩
    rw [show T = SimpleGraph.parentTree (extremalTreeParent m) from rfl,
      SimpleGraph.parentTree_adj (extremalTreeParent_lt m)]
    simp only [hneq]
  -- Helper: every center c = 5*q (q < k) has 3 leaves c+1, c+2, c+3 ∈ S adjacent to c!
  have hcenter_leaf : ∀ (q t : ℕ), q < k → 1 ≤ t → t ≤ 3 →
      ∃ hlt : 5 * q + t < m + 1,
        ⟨5 * q + t, hlt⟩ ∈ S ∧
        T.Adj ⟨5 * q, by omega⟩ ⟨5 * q + t, hlt⟩ := by
    intro q t hq ht1 ht3
    have hlt : 5 * q + t < m + 1 := by omega
    refine ⟨hlt, (hmemS _).mpr (by dsimp only; omega),
      (hadj_iff _ _).mpr (Or.inr ⟨by dsimp only; omega, ?_⟩)⟩
    apply Fin.ext
    change (extremalTreeParent m ⟨5 * q + t, hlt⟩).val = 5 * q
    unfold extremalTreeParent
    dsimp only
    have h1 : 5 * q + t ≠ 0 := by omega
    have h2 : 5 * q + t < 5 * ((m + 2) / 5) - 1 := by dsimp only [k] at hq; omega
    have h3 : (5 * q + t) % 5 ≠ 4 := by omega
    have h4 : (5 * q + t) % 5 ≠ 0 := by omega
    simp only [h1, h2, h3, h4, ↓reduceDIte]
    omega
  -- Verify S is a RED:IC using isRedIC_of_isTree_adj!
  have hS_red : IsRedundantIdentifyingCode T (S : Set (Fin (m + 1))) := by
    refine isRedIC_of_isTree_adj hT (fun i ↦ ?_) (fun u v huv ↦ ?_)
    · rw [isAtLeastKDominated_two_iff]
      by_cases hbr : i.val < 5 * k - 1 ∧ i.val % 5 = 4
      · -- Bridge i = 5*q + 4 (q + 1 < k): neighbors 5*q ∈ S and 5*(q+1) ∈ S!
        let c1 : Fin (m + 1) := ⟨i.val - 4, by omega⟩
        let c2 : Fin (m + 1) := ⟨i.val + 1, by omega⟩
        have hc1S : c1 ∈ S := (hmemS c1).mpr (by simp [c1]; omega)
        have hc2S : c2 ∈ S := (hmemS c2).mpr (by simp [c2]; omega)
        have ha1 : T.Adj i c1 := (hadj_iff i c1).mpr (Or.inl ⟨by omega, by
          apply Fin.ext; unfold extremalTreeParent; dsimp only
          have h0 : i.val ≠ 0 := by omega
          have h1 : i.val < 5 * ((m + 2) / 5) - 1 := hbr.1
          simp only [h0, h1, hbr.2, ↓reduceDIte, c1]⟩)
        have ha2 : T.Adj i c2 := (hadj_iff i c2).mpr (Or.inr ⟨by dsimp only [c2]; omega, by
          apply Fin.ext; unfold extremalTreeParent; dsimp only
          have h0 : c2.val ≠ 0 := by simp [c2]
          have h1 : c2.val < 5 * ((m + 2) / 5) - 1 := by simp [c2]; dsimp only [k] at hbr; omega
          have h2 : c2.val % 5 ≠ 4 := by simp [c2]; omega
          have h3 : c2.val % 5 = 0 := by simp [c2]; omega
          simp only [h0, h1, h2, ↓reduceDIte]
          simp only [h3, ↓reduceDIte]
          dsimp only [c2]; omega⟩)
        exact ⟨c1, ⟨Or.inr ha1, Finset.mem_coe.mpr hc1S⟩,
          c2, ⟨Or.inr ha2, Finset.mem_coe.mpr hc2S⟩, by simp [c1, c2, Fin.ext_iff]; omega⟩
      · -- i ∈ S: either i is a center 5*q (q < k) or a leaf whose parent is a center in S!
        have hiS : i ∈ S := (hmemS i).mpr hbr
        by_cases hcen : i.val < 5 * k - 1 ∧ i.val % 5 = 0
        · obtain ⟨hlt, hlS, hadj⟩ := hcenter_leaf (i.val / 5) 1 (by omega) (by omega) (by omega)
          have hi_eq : (⟨5 * (i.val / 5), by omega⟩ : Fin (m + 1)) = i := by
            apply Fin.ext; dsimp only; omega
          rw [hi_eq] at hadj
          exact ⟨i, ⟨Or.inl rfl, Finset.mem_coe.mpr hiS⟩,
            ⟨5 * (i.val / 5) + 1, hlt⟩, ⟨Or.inr hadj, Finset.mem_coe.mpr hlS⟩,
            by simp [Fin.ext_iff]; omega⟩
        · have hi0 : i.val ≠ 0 := fun h0 ↦ hcen ⟨by omega, by omega⟩
          let p := extremalTreeParent m i
          have hip : T.Adj i p := (hadj_iff i p).mpr (Or.inl ⟨hi0, rfl⟩)
          have hpS : p ∈ S := by
            rw [hmemS]
            have hmod : p.val % 5 = 0 := by
              unfold p extremalTreeParent; dsimp only
              simp only [hi0, ↓reduceDIte]
              split_ifs with h1 h2 h3
              · exfalso; exact hbr ⟨h1, h2⟩
              · exfalso; exact hcen ⟨h1, h3⟩
              · dsimp only; omega
              · rfl
            omega
          exact ⟨i, ⟨Or.inl rfl, Finset.mem_coe.mpr hiS⟩,
            p, ⟨Or.inr hip, Finset.mem_coe.mpr hpS⟩, hip.ne⟩
    · -- 2-distinguishing adjacent u ~ v: WLOG v = parent u (with u ≠ 0)!
      have hdir : ∀ x y : Fin (m + 1), x.val ≠ 0 → extremalTreeParent m x = y →
          IsKDistinguished T (S : Set (Fin (m + 1))) 2 x y := by
        intro x y hx0 hxy
        have hxy_adj : T.Adj x y := (hadj_iff x y).mpr (Or.inl ⟨hx0, hxy⟩)
        -- Helper: if center c = 5*q (q < k) is one endpoint of edge x ~ y, and the other
        -- endpoint z is NOT a leaf c+t for two distinct t1, t2 ∈ {1, 2, 3}, those 2 leaves
        -- distinguish x and y!
        have hleaf_dist : ∀ (q t₁ t₂ : ℕ), q < k → 1 ≤ t₁ → t₁ ≤ 3 → 1 ≤ t₂ → t₂ ≤ 3 → t₁ ≠ t₂ →
            ∀ (a b : Fin (m + 1)), T.Adj a b → a.val = 5 * q →
            b.val ≠ 5 * q + t₁ → b.val ≠ 5 * q + t₂ →
            IsKDistinguished T (S : Set (Fin (m + 1))) 2 a b := by
          intro q t₁ t₂ hq ht1a ht1b ht2a ht2b ht12 a b hab ha hb1 hb2
          obtain ⟨h1, hS1, hadj1⟩ := hcenter_leaf q t₁ hq ht1a ht1b
          obtain ⟨h2, hS2, hadj2⟩ := hcenter_leaf q t₂ hq ht2a ht2b
          have ha_eq : (⟨5 * q, by omega⟩ : Fin (m + 1)) = a := Fin.ext ha.symm
          rw [ha_eq] at hadj1 hadj2
          have hnot_b : ∀ (z : Fin (m + 1)), T.Adj a z → z.val ≠ b.val →
              z ∉ identifyingSet T (S : Set (Fin (m + 1))) b := by
            intro z haz hzb hmem
            rcases hmem.1 with rfl | hbz
            · exact hzb rfl
            · exact not_triangle_of_isTree hT hab hbz haz
          rw [isKDistinguished_two_iff]
          exact ⟨⟨5 * q + t₁, h1⟩, Or.inl ⟨⟨Or.inr hadj1, Finset.mem_coe.mpr hS1⟩,
              hnot_b _ hadj1 (by simpa using hb1.symm)⟩,
            ⟨5 * q + t₂, h2⟩, Or.inl ⟨⟨Or.inr hadj2, Finset.mem_coe.mpr hS2⟩,
              hnot_b _ hadj2 (by simpa using hb2.symm)⟩,
            by simp [Fin.ext_iff]; omega⟩
        by_cases hlt : x.val < 5 * k - 1
        · have hlt' : x.val < 5 * ((m + 2) / 5) - 1 := hlt
          by_cases hm4 : x.val % 5 = 4
          · -- x is bridge 5*q + 4, y = 5*q (center q)
            have hy : y.val = 5 * (x.val / 5) := by
              rw [← hxy]; unfold extremalTreeParent; dsimp only
              simp only [hx0, hlt', hm4, ↓reduceDIte]; omega
            rw [isKDistinguished_iff_le_encard, symmDiff_comm]
            exact hleaf_dist (x.val / 5) 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) y x hxy_adj.symm hy (by omega) (by omega)
          · by_cases hm0 : x.val % 5 = 0
            · -- x is center 5*q (q ≥ 1), y = 5*q - 1 (bridge)
              have hy : y.val = x.val - 1 := by
                rw [← hxy]; unfold extremalTreeParent; dsimp only
                simp only [hx0, hlt', hm4, ↓reduceDIte]
                simp only [hm0, ↓reduceDIte]
              exact hleaf_dist (x.val / 5) 1 2 (by omega) (by omega) (by omega) (by omega)
                (by omega)
                (by omega) x y hxy_adj (by omega) (by omega) (by omega)
            · -- x is leaf 5*q + t (t ∈ {1, 2, 3}), y = 5*q (center q)
              have hy : y.val = 5 * (x.val / 5) := by
                rw [← hxy]; unfold extremalTreeParent; dsimp only
                simp only [hx0, hlt', hm4, hm0, ↓reduceDIte]; omega
              rw [isKDistinguished_iff_le_encard, symmDiff_comm]
              by_cases ht1 : x.val % 5 = 1
              · exact hleaf_dist (x.val / 5) 2 3 (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) y x hxy_adj.symm hy (by omega) (by omega)
              · by_cases ht2 : x.val % 5 = 2
                · exact hleaf_dist (x.val / 5) 1 3 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) y x hxy_adj.symm hy (by omega) (by omega)
                · exact hleaf_dist (x.val / 5) 1 2 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) y x hxy_adj.symm hy (by omega) (by omega)
        · -- x ≥ 5*k - 1 is extra leaf attached to center 0
          have hlt' : ¬ x.val < 5 * ((m + 2) / 5) - 1 := hlt
          have hy : y.val = 0 := by
            rw [← hxy]; unfold extremalTreeParent; dsimp only
            simp only [hx0, hlt', ↓reduceDIte]
          rw [isKDistinguished_iff_le_encard, symmDiff_comm]
          exact hleaf_dist 0 1 2 hk1 (by omega) (by omega) (by omega) (by omega) (by omega)
            y x hxy_adj.symm (by simpa using hy) (by omega) (by omega)
      rcases (hadj_iff u v).mp huv with ⟨hu0, huv'⟩ | ⟨hv0, hvu'⟩
      · exact hdir u v hu0 huv'
      · rw [isKDistinguished_iff_le_encard, symmDiff_comm]
        exact hdir v u hv0 hvu'
  -- Compute S.card = (m + 1) - (k - 1) = ⌈4/5 * (m + 2)⌉₊
  have hScard : S.card = (m + 1) - (k - 1) := by
    let B : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < 5 * k - 1 ∧ i.val % 5 = 4
    have hdisj : Disjoint S B := by
      rw [Finset.disjoint_left]
      intro i hiS hiB
      exact (Finset.mem_filter.mp hiS).2 (Finset.mem_filter.mp hiB).2
    have huni : S ∪ B = Finset.univ := by
      ext i; simp only [S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum : S.card + B.card = m + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, huni, Finset.card_univ, Fintype.card_fin]
    have hBcard : B.card = k - 1 := by
      let f : Fin (k - 1) → Fin (m + 1) := fun q ↦ ⟨5 * q.val + 4, by omega⟩
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        apply Fin.ext
        have := congrArg Fin.val hab
        simp only [f] at this
        omega
      have himg : (Finset.univ : Finset (Fin (k - 1))).image f = B := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, B, Finset.mem_filter]
        constructor
        · rintro ⟨q, rfl⟩; simp [f]; omega
        · rintro ⟨hlt, hm4⟩
          refine ⟨⟨i.val / 5, by omega⟩, Fin.ext ?_⟩
          simp [f]; omega
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have hceil_eq : ⌈(4 : ℝ) / 5 * (((m + 1 : ℕ) : ℝ) + 1)⌉₊ = (m + 1) - (k - 1) := by
    have hbound1 : 4 * (m + 2) ≤ 5 * ((m + 1) - (k - 1)) := by omega
    have hbound2 : 5 * ((m + 1) - (k - 1) - 1) < 4 * (m + 2) := by omega
    refine le_antisymm ?_ ?_
    · refine Nat.ceil_le.mpr ?_
      have h1 : (4 : ℝ) * ((m + 1 : ℕ) + 1) ≤ 5 * (((m + 1) - (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hbound1
      linarith
    · by_contra hlt
      push Not at hlt
      have hle : ⌈(4 : ℝ) / 5 * (((m + 1 : ℕ) : ℝ) + 1)⌉₊ ≤ (m + 1) - (k - 1) - 1 := by omega
      have hr := (Nat.ceil_le.mp hle)
      have h2 : (5 : ℝ) * (((m + 1) - (k - 1) - 1 : ℕ) : ℝ) < 4 * (((m + 1 : ℕ) : ℝ) + 1) := by
        exact_mod_cast hbound2
      linarith
  refine ⟨T, hT, ⟨(S : Set _), hS_red⟩, le_antisymm ?_ ?_⟩
  · rw [hceil_eq, ← hScard]
    exact redIcNum_le_of_isRedIC hS_red
  · have hthm7 := four_fifths_bound_of_isTree hT ⟨(S : Set _), hS_red⟩
    simpa using hthm7.1

end Papers.arxiv_2112_01685
