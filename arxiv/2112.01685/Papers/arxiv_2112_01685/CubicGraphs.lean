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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic Graphs: Existence, the $4/7$ Share Bound, and Extremal Families

Formalizes Section 4.4 (Observations 7–8, Theorem 11, and the extremal cubic graph families
$G_{14}$ and $G_6$) of Devin C. Jean and Suk J. Seo, *Fault-tolerant Identifying Codes in Special
Classes of Graphs* (`arXiv:2112.01685`) under standard Lean axioms.

## Main results

* `hasRedIC_of_cubic_closedTwinFree` (**Observation 7**, `paper.md:246`): every closed-twin-free
  cubic graph admits a redundant identifying code.
* `hasRedIC_iff_hasIC_of_cubic` (**Observation 8**, `paper.md:248`): on any cubic graph, a RED:IC
  exists if and only if an IC exists.
* `share_le_seven_fourths_of_cubic`, `four_mul_card_le_seven_mul_card_of_cubic`,
  `four_sevenths_le_minRedIcDensity_of_slowGrowth_cubic` (**Theorem 11**, `paper.md:254`): every
  detector in a cubic graph has share at most $\frac{7}{4}$, yielding $\mathrm{RED:IC\%}(G) \ge
  \frac{4}{7}$ for all finite cubic graphs and all slow-growth infinite cubic graphs.
* `redIcNum_g14RingGraph` (`paper.md:280–295`, Figures 13–14): infinite family of $14m$-vertex
  cubic graphs attaining $\mathrm{RED:IC}(G) = 8m$ ($\mathrm{RED:IC\%}(G) = \frac{4}{7}$).
* `redIcNum_g6RingGraph` (`paper.md:297–314`, Figures 15–16): infinite family of $6m$-vertex
  cubic graphs attaining $\mathrm{RED:IC}(G) = 6m$ ($\mathrm{RED:IC\%}(G) = 1$).
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2112_01685

variable {V : Type*}

/-! ### 1. Observations 7 & 8: Existence on Cubic Graphs -/

/-- In a cubic graph, every open neighborhood is finite of cardinality `3`. -/
theorem finite_neighborSet_of_isCubic {G : SimpleGraph V} (hcub : IsCubic G) (v : V) :
    (G.neighborSet v).Finite :=
  Set.finite_of_encard_eq_coe (hcub v)

/-- In a cubic graph, every closed neighborhood is finite of cardinality `4`. -/
theorem finite_closedNeighborSet_of_isCubic {G : SimpleGraph V} (hcub : IsCubic G) (v : V) :
    (closedNeighborSet G v).Finite :=
  (finite_neighborSet_of_isCubic hcub v).insert v

/-- In a cubic graph, `(closedNeighborSet G v).ncard = 4`. -/
theorem ncard_closedNeighborSet_of_isCubic {G : SimpleGraph V} (hcub : IsCubic G) (v : V) :
    (closedNeighborSet G v).ncard = 4 := by
  have henc := encard_closedNeighborSet G v
  rw [hcub v, ← (finite_closedNeighborSet_of_isCubic hcub v).cast_ncard_eq] at henc
  exact Nat.cast_injective henc

/-- **Observation 7** (`paper.md:246`): Every closed-twin-free cubic graph admits a RED:IC. -/
theorem hasRedIC_of_cubic_closedTwinFree {G : SimpleGraph V} (hcub : IsCubic G)
    (htf : IsClosedTwinFree G) : HasRedundantIdentifyingCode G := by
  rw [hasRedundantIdentifyingCode_iff_univ, isRedundantIdentifyingCode_iff_dom_dist]
  refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [isAtLeastKDominated_iff_le_encard, identifyingSet_univ, encard_closedNeighborSet, hcub v]
    decide
  · rw [isKDistinguished_two_iff, identifyingSet_univ, identifyingSet_univ]
    have hne : closedNeighborSet G u ≠ closedNeighborSet G v := fun heq ↦ htf u v ⟨huv, heq⟩
    have hfin_u := finite_closedNeighborSet_of_isCubic hcub u
    have hfin_v := finite_closedNeighborSet_of_isCubic hcub v
    have hcu := ncard_closedNeighborSet_of_isCubic hcub u
    have hcv := ncard_closedNeighborSet_of_isCubic hcub v
    have hnot_uv : ¬ closedNeighborSet G u ⊆ closedNeighborSet G v := fun hsub ↦
      hne (Set.eq_of_subset_of_ncard_le hsub (by omega) hfin_v)
    have hnot_vu : ¬ closedNeighborSet G v ⊆ closedNeighborSet G u := fun hsub ↦
      hne (Set.eq_of_subset_of_ncard_le hsub (by omega) hfin_u).symm
    obtain ⟨a, hau, hanv⟩ := Set.not_subset.mp hnot_uv
    obtain ⟨b, hbv, hbnu⟩ := Set.not_subset.mp hnot_vu
    exact ⟨a, Or.inl ⟨hau, hanv⟩, b, Or.inr ⟨hbv, hbnu⟩, fun heq ↦ hbnu (heq ▸ hau)⟩

/-- **Observation 8** (`paper.md:248`): On any cubic graph, a RED:IC exists if and only if an
identifying code exists. -/
theorem hasRedIC_iff_hasIC_of_cubic {G : SimpleGraph V} (hcub : IsCubic G) :
    HasRedundantIdentifyingCode G ↔ HasIdentifyingCode G := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S, hS.isIdentifyingCode⟩, fun ⟨S, hS⟩ ↦ ?_⟩
  refine hasRedIC_of_cubic_closedTwinFree hcub fun u v ⟨huv, heq⟩ ↦ huv (hS.2 ?_)
  rw [identifyingSet_eq_inter, identifyingSet_eq_inter, heq]

/-! ### 2. Theorem 11: The $7/4$ Share Bound and $4/7$ Density Lower Bound on Cubic Graphs -/

/-- The share $\mathrm{sh}(x) = \sum_{v \in N[x]} \frac{1}{\mathrm{dom}(v)}$ of a
vertex `x` in a cubic graph `G` with respect to `S` (`paper.md:252–255`). -/
noncomputable def cubicShare {G : SimpleGraph V} (hcub : IsCubic G) (S : Set V) (x : V) : ℝ :=
  ∑ v ∈ (finite_closedNeighborSet_of_isCubic hcub x).toFinset,
    (1 : ℝ) / ((identifyingSet G S v).ncard : ℝ)

/-- Helper: extracting the three distinct neighbors of a vertex in a cubic graph. -/
private theorem exists_three_neighbors_of_isCubic {G : SimpleGraph V} (hcub : IsCubic G) (x : V) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborSet x = {a, b, c} := by
  have hfin := finite_neighborSet_of_isCubic hcub x
  have hnc : (G.neighborSet x).ncard = 3 := by
    have h := hcub x
    rw [← hfin.cast_ncard_eq] at h
    exact Nat.cast_injective h
  obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Set.ncard_eq_three.mp hnc
  exact ⟨a, b, c, hab, hac, hbc, heq⟩

/-- **Theorem 11 (share bound)** (`paper.md:254–255`): In any cubic graph `G` (finite or infinite)
with a RED:IC `S`, every detector `x ∈ S` has share at most `7 / 4`. -/
theorem share_le_seven_fourths_of_cubic {G : SimpleGraph V} (hcub : IsCubic G) {S : Set V}
    (hS : IsRedundantIdentifyingCode G S) {x : V} (hx : x ∈ S) :
    cubicShare hcub S x ≤ 7 / 4 := by
  classical
  -- Basic domination bounds on every vertex v: 2 ≤ dom(v) ≤ 4
  have hdom_ge2 : ∀ v : V, 2 ≤ (identifyingSet G S v).ncard := fun v ↦ by
    have h2 := hS.two_le_dom v
    have hfin : (identifyingSet G S v).Finite :=
      (finite_closedNeighborSet_of_isCubic hcub v).subset Set.inter_subset_left
    rw [isAtLeastKDominated_iff_le_encard, ← hfin.cast_ncard_eq] at h2
    exact Nat.cast_le.mp h2
  have hdom_le4 : ∀ v : V, (identifyingSet G S v).ncard ≤ 4 := fun v ↦ by
    rw [← ncard_closedNeighborSet_of_isCubic hcub v]
    exact Set.ncard_le_ncard Set.inter_subset_left (finite_closedNeighborSet_of_isCubic hcub v)
  obtain ⟨a, b, c, hab, hac, hbc, hnx⟩ := exists_three_neighbors_of_isCubic hcub x
  have hxa : G.Adj x a := by rw [← SimpleGraph.mem_neighborSet, hnx]; simp
  have hxb : G.Adj x b := by rw [← SimpleGraph.mem_neighborSet, hnx]; simp
  have hxc : G.Adj x c := by rw [← SimpleGraph.mem_neighborSet, hnx]; simp
  have hcl_x : closedNeighborSet G x = {x, a, b, c} := by
    rw [closedNeighborSet_eq_insert_neighborSet, hnx]
  -- Expand cubicShare as the sum of 1/dom at x, a, b, c
  have hshare_eq : cubicShare hcub S x =
      (1 : ℝ) / ((identifyingSet G S x).ncard : ℝ) +
      (1 : ℝ) / ((identifyingSet G S a).ncard : ℝ) +
      (1 : ℝ) / ((identifyingSet G S b).ncard : ℝ) +
      (1 : ℝ) / ((identifyingSet G S c).ncard : ℝ) := by
    unfold cubicShare
    have hfin_eq : (finite_closedNeighborSet_of_isCubic hcub x).toFinset = {x, a, b, c} := by
      ext v; simp [hcl_x]
    rw [hfin_eq,
      Finset.sum_insert (by simp [hxa.ne, hxb.ne, hxc.ne]),
      Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    ring
  -- Helper: if dom(u) = 2 and u, v ∈ I(u) with G.Adj u v, then dom(v) = 4!
  have hdom4_of_adj_dom2 : ∀ u v : V, G.Adj u v → u ∈ S → v ∈ S →
      (identifyingSet G S u).ncard = 2 → (identifyingSet G S v).ncard = 4 := by
    intro u v huv huS hvS hdu2
    have hIu_eq : identifyingSet G S u = {u, v} := by
      have hsub : ({u, v} : Set V) ⊆ identifyingSet G S u := by
        intro z hz
        rcases hz with rfl | rfl
        · exact ⟨Or.inl rfl, huS⟩
        · exact ⟨Or.inr huv, hvS⟩
      have hfin : (identifyingSet G S u).Finite :=
        (finite_closedNeighborSet_of_isCubic hcub u).subset Set.inter_subset_left
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair huv.ne, hdu2]) hfin).symm
    have hsub_uv : identifyingSet G S u ⊆ identifyingSet G S v := by
      rw [hIu_eq]
      intro z hz
      rcases hz with rfl | rfl
      · exact ⟨Or.inr huv.symm, huS⟩
      · exact ⟨Or.inl rfl, hvS⟩
    have hsd : identifyingSet G S u ∆ identifyingSet G S v =
        identifyingSet G S v \ identifyingSet G S u := by
      rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub_uv, Set.empty_union]
    have hfin_v : (identifyingSet G S v).Finite :=
      (finite_closedNeighborSet_of_isCubic hcub v).subset Set.inter_subset_left
    have h2dist := hS.two_distinguished huv.ne
    rw [isKDistinguished_iff_le_encard, hsd,
      ← (hfin_v.subset Set.sdiff_subset).cast_ncard_eq] at h2dist
    have h2 : 2 ≤ (identifyingSet G S v \ identifyingSet G S u).ncard := Nat.cast_le.mp h2dist
    have hdiff := Set.ncard_sdiff hsub_uv (hfin_v.subset hsub_uv)
    have hle4 := hdom_le4 v
    omega
  -- Helper: if 3 distinct elements of closedNeighborSet G v lie in S, then 3 ≤ dom(v)!
  have hdom_ge3 : ∀ (v p q r : V), p ≠ q → p ≠ r → q ≠ r →
      p ∈ closedNeighborSet G v → q ∈ closedNeighborSet G v → r ∈ closedNeighborSet G v →
      p ∈ S → q ∈ S → r ∈ S → 3 ≤ (identifyingSet G S v).ncard := by
    intro v p q r hpq hpr hqr hpv hqv hrv hpS hqS hrS
    have hsub : ({p, q, r} : Set V) ⊆ identifyingSet G S v := by
      intro z hz; rcases hz with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    have hfin : (identifyingSet G S v).Finite :=
      (finite_closedNeighborSet_of_isCubic hcub v).subset Set.inter_subset_left
    have h3 : ({p, q, r} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hpq, hpr]), Set.ncard_pair hqr]
    exact h3 ▸ Set.ncard_le_ncard hsub hfin
  -- Helper: given an edge between two neighbors p, q of x (with third neighbor r), bound share!
  have hcase_edge : ∀ p q r : V, p ≠ q → p ≠ r → q ≠ r →
      G.neighborSet x = {p, q, r} → G.Adj p q →
      cubicShare hcub S x ≤ 7 / 4 := by
    intro p q r hpq hpr hqr hnx' hpq_adj
    have hxp : G.Adj x p := by rw [← SimpleGraph.mem_neighborSet, hnx']; simp
    have hxq : G.Adj x q := by rw [← SimpleGraph.mem_neighborSet, hnx']; simp
    have hxr : G.Adj x r := by rw [← SimpleGraph.mem_neighborSet, hnx']; simp
    have hshare_pqr : cubicShare hcub S x =
        (1 : ℝ) / ((identifyingSet G S x).ncard : ℝ) +
        (1 : ℝ) / ((identifyingSet G S p).ncard : ℝ) +
        (1 : ℝ) / ((identifyingSet G S q).ncard : ℝ) +
        (1 : ℝ) / ((identifyingSet G S r).ncard : ℝ) := by
      unfold cubicShare
      have hcl' : closedNeighborSet G x = {x, p, q, r} := by
        rw [closedNeighborSet_eq_insert_neighborSet, hnx']
      have hfin_eq : (finite_closedNeighborSet_of_isCubic hcub x).toFinset = {x, p, q, r} := by
        ext v; simp [hcl']
      rw [hfin_eq,
        Finset.sum_insert (by simp [hxp.ne, hxq.ne, hxr.ne]),
        Finset.sum_insert (by simp [hpq, hpr]),
        Finset.sum_insert (by simp [hqr]),
        Finset.sum_singleton]
      ring
    -- Neither p nor q can be adjacent to r (else N[p] = N[x] or N[q] = N[x], closed twins!)
    have hnot_pr : ¬ G.Adj p r := fun hpr_adj ↦ by
      have hsub : ({x, q, r} : Set V) ⊆ G.neighborSet p := by
        intro z hz; rcases hz with rfl | rfl | rfl
        · exact hxp.symm
        · exact hpq_adj
        · exact hpr_adj
      have hnp : G.neighborSet p = {x, q, r} := by
        have hfin := finite_neighborSet_of_isCubic hcub p
        have hnc : (G.neighborSet p).ncard = 3 := by
          have h := hcub p; rw [← hfin.cast_ncard_eq] at h; exact Nat.cast_injective h
        have h3 : ({x, q, r} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hxq.ne, hxr.ne]), Set.ncard_pair hqr]
        exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hfin).symm
      refine hS.isClosedTwinFree x p ⟨hxp.ne, Set.ext fun z ↦ ?_⟩
      simp only [closedNeighborSet_eq_insert_neighborSet, hnx', hnp, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    have hnot_qr : ¬ G.Adj q r := fun hqr_adj ↦ by
      have hsub : ({x, p, r} : Set V) ⊆ G.neighborSet q := by
        intro z hz; rcases hz with rfl | rfl | rfl
        · exact hxq.symm
        · exact hpq_adj.symm
        · exact hqr_adj
      have hnq : G.neighborSet q = {x, p, r} := by
        have hfin := finite_neighborSet_of_isCubic hcub q
        have hnc : (G.neighborSet q).ncard = 3 := by
          have h := hcub q; rw [← hfin.cast_ncard_eq] at h; exact Nat.cast_injective h
        have h3 : ({x, p, r} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hxp.ne, hxr.ne]), Set.ncard_pair hpr]
        exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hfin).symm
      refine hS.isClosedTwinFree x q ⟨hxq.ne, Set.ext fun z ↦ ?_⟩
      simp only [closedNeighborSet_eq_insert_neighborSet, hnx', hnq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    -- Unique third neighbors z₁ of p and z₂ of q!
    have hex_third : ∀ u v : V, x ≠ v → G.Adj x u → G.Adj u v →
        ∃ z : V, z ≠ x ∧ z ≠ v ∧ G.neighborSet u = {x, v, z} := by
      intro u v hxv hxu huv
      obtain ⟨w₁, w₂, w₃, h12, h13, h23, hnu⟩ := exists_three_neighbors_of_isCubic hcub u
      have hx_in : x ∈ ({w₁, w₂, w₃} : Set V) := hnu ▸ hxu.symm
      have hv_in : v ∈ ({w₁, w₂, w₃} : Set V) := hnu ▸ huv
      rcases hx_in with rfl | rfl | rfl <;> rcases hv_in with rfl | rfl | rfl
      · exact absurd rfl hxv
      · exact ⟨w₃, h13.symm, h23.symm, hnu⟩
      · exact ⟨w₂, h12.symm, h23, by rw [hnu]; ext z; simp; tauto⟩
      · exact ⟨w₃, h23.symm, h13.symm, by rw [hnu]; ext z; simp; tauto⟩
      · exact absurd rfl hxv
      · exact ⟨w₁, h12, h13, by rw [hnu]; ext z; simp; tauto⟩
      · exact ⟨w₂, h23, h12.symm, by rw [hnu]; ext z; simp; tauto⟩
      · exact ⟨w₁, h13, h12, by rw [hnu]; ext z; simp; tauto⟩
      · exact absurd rfl hxv
    obtain ⟨z₁, hz1x, hz1q, hnp⟩ := hex_third p q hxq.ne hxp hpq_adj
    obtain ⟨z₂, hz2x, hz2p, hnq⟩ := hex_third q p hxp.ne hxq hpq_adj.symm
    have hz1r : z₁ ≠ r := fun h ↦ hnot_pr (h ▸ (by rw [← SimpleGraph.mem_neighborSet, hnp]; simp))
    have hz2r : z₂ ≠ r := fun h ↦ hnot_qr (h ▸ (by rw [← SimpleGraph.mem_neighborSet, hnq]; simp))
    have hz1p : z₁ ≠ p := fun h ↦
      G.loopless.irrefl p (by rw [← SimpleGraph.mem_neighborSet, hnp, ← h]; simp)
    have hz2q : z₂ ≠ q := fun h ↦
      G.loopless.irrefl q (by rw [← SimpleGraph.mem_neighborSet, hnq, ← h]; simp)
    -- 2-distinguishing (x, p) forces r ∈ S and z₁ ∈ S!
    have hrz1 : r ∈ S ∧ z₁ ∈ S := by
      have hsub : identifyingSet G S x ∆ identifyingSet G S p ⊆ {r, z₁} := by
        intro w hw
        rw [identifyingSet_symmDiff_eq] at hw
        rcases hw.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : w ∈ ({x, p, q, r} : Set V) := by
            rwa [closedNeighborSet_eq_insert_neighborSet, hnx'] at h1
          rcases h1' with rfl | rfl | rfl | rfl
          · exact absurd (Or.inr hxp.symm) h2
          · exact absurd (Or.inl rfl) h2
          · exact absurd (Or.inr hpq_adj) h2
          · exact Or.inl rfl
        · have h1' : w ∈ ({p, x, q, z₁} : Set V) := by
            rwa [closedNeighborSet_eq_insert_neighborSet, hnp] at h1
          rcases h1' with rfl | rfl | rfl | rfl
          · exact absurd (Or.inr hxp) h2
          · exact absurd (Or.inl rfl) h2
          · exact absurd (Or.inr hxq) h2
          · exact Or.inr rfl
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := isKDistinguished_two_iff.mp (hS.two_distinguished hxp.ne)
      have hw1S : w₁ ∈ S := by rcases hw₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2
      have hw2S : w₂ ∈ S := by rcases hw₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2
      rcases hsub hw₁ with rfl | rfl <;> rcases hsub hw₂ with rfl | rfl
      · exact absurd rfl hw12
      · exact ⟨hw1S, hw2S⟩
      · exact ⟨hw2S, hw1S⟩
      · exact absurd rfl hw12
    -- 2-distinguishing (x, q) forces r ∈ S and z₂ ∈ S!
    have hrz2 : r ∈ S ∧ z₂ ∈ S := by
      have hsub : identifyingSet G S x ∆ identifyingSet G S q ⊆ {r, z₂} := by
        intro w hw
        rw [identifyingSet_symmDiff_eq] at hw
        rcases hw.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : w ∈ ({x, p, q, r} : Set V) := by
            rwa [closedNeighborSet_eq_insert_neighborSet, hnx'] at h1
          rcases h1' with rfl | rfl | rfl | rfl
          · exact absurd (Or.inr hxq.symm) h2
          · exact absurd (Or.inr hpq_adj.symm) h2
          · exact absurd (Or.inl rfl) h2
          · exact Or.inl rfl
        · have h1' : w ∈ ({q, x, p, z₂} : Set V) := by
            rwa [closedNeighborSet_eq_insert_neighborSet, hnq] at h1
          rcases h1' with rfl | rfl | rfl | rfl
          · exact absurd (Or.inr hxq) h2
          · exact absurd (Or.inl rfl) h2
          · exact absurd (Or.inr hxp) h2
          · exact Or.inr rfl
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := isKDistinguished_two_iff.mp (hS.two_distinguished hxq.ne)
      have hw1S : w₁ ∈ S := by rcases hw₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2
      have hw2S : w₂ ∈ S := by rcases hw₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2
      rcases hsub hw₁ with rfl | rfl <;> rcases hsub hw₂ with rfl | rfl
      · exact absurd rfl hw12
      · exact ⟨hw1S, hw2S⟩
      · exact ⟨hw2S, hw1S⟩
      · exact absurd rfl hw12
    obtain ⟨hrS, hz1S⟩ := hrz1
    obtain ⟨_, hz2S⟩ := hrz2
    by_cases hpS : p ∈ S
    · -- Subcase 1a (p ∈ S): dom(x) ≥ 3, dom(p) ≥ 3, dom(q) ≥ 3, dom(r) ≥ 2 ⇒ sh(x) ≤ 3/2 < 7/4!
      have hdx3 : 3 ≤ (identifyingSet G S x).ncard :=
        hdom_ge3 x x p r hxp.ne hxr.ne hpr (Or.inl rfl) (Or.inr hxp) (Or.inr hxr) hx hpS hrS
      have hdp3 : 3 ≤ (identifyingSet G S p).ncard :=
        hdom_ge3 p p x z₁ hxp.ne.symm hz1p.symm hz1x.symm
          (Or.inl rfl) (Or.inr hxp.symm) (Or.inr (by rw [hnp]; simp))
          hpS hx hz1S
      have hdq3 : 3 ≤ (identifyingSet G S q).ncard :=
        hdom_ge3 q x p z₂ hxp.ne hz2x.symm hz2p.symm
          (Or.inr hxq.symm) (Or.inr hpq_adj.symm)
          (Or.inr (by rw [hnq]; simp)) hx hpS hz2S
      have hdr2 := hdom_ge2 r
      have hx_le : (1 : ℝ) / ((identifyingSet G S x).ncard : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdx3)
      have hp_le : (1 : ℝ) / ((identifyingSet G S p).ncard : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdp3)
      have hq_le : (1 : ℝ) / ((identifyingSet G S q).ncard : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdq3)
      have hr_le : (1 : ℝ) / ((identifyingSet G S r).ncard : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdr2)
      rw [hshare_pqr]; linarith
    · by_cases hqS : q ∈ S
      · -- Subcase 1a' (q ∈ S): symmetric!
        have hdx3 : 3 ≤ (identifyingSet G S x).ncard :=
          hdom_ge3 x x q r hxq.ne hxr.ne hqr (Or.inl rfl) (Or.inr hxq) (Or.inr hxr) hx hqS hrS
        have hdp3 : 3 ≤ (identifyingSet G S p).ncard :=
          hdom_ge3 p x q z₁ hxq.ne hz1x.symm hz1q.symm
            (Or.inr hxp.symm) (Or.inr hpq_adj)
            (Or.inr (by rw [hnp]; simp)) hx hqS hz1S
        have hdq3 : 3 ≤ (identifyingSet G S q).ncard :=
          hdom_ge3 q q x z₂ hxq.ne.symm hz2q.symm hz2x.symm
            (Or.inl rfl) (Or.inr hxq.symm)
            (Or.inr (by rw [hnq]; simp)) hqS hx hz2S
        have hdr2 := hdom_ge2 r
        have hx_le : (1 : ℝ) / ((identifyingSet G S x).ncard : ℝ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdx3)
        have hp_le : (1 : ℝ) / ((identifyingSet G S p).ncard : ℝ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdp3)
        have hq_le : (1 : ℝ) / ((identifyingSet G S q).ncard : ℝ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdq3)
        have hr_le : (1 : ℝ) / ((identifyingSet G S r).ncard : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdr2)
        rw [hshare_pqr]; linarith
      · -- Subcase 1b (p ∉ S, q ∉ S): I(x) = {x, r} ⇒ dom(x) = 2 ⇒ dom(r) = 4 ⇒ sh(x) ≤ 7/4!
        have hIx : identifyingSet G S x = {x, r} := by
          ext w
          simp only [identifyingSet_eq_inter, Set.mem_inter_iff,
            closedNeighborSet_eq_insert_neighborSet, hnx', Set.mem_insert_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hwS⟩
            · exact Or.inl rfl
            · exact absurd hwS hpS
            · exact absurd hwS hqS
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hx⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hrS⟩
        have hdx2 : (identifyingSet G S x).ncard = 2 := by rw [hIx, Set.ncard_pair hxr.ne]
        have hdr4 : (identifyingSet G S r).ncard = 4 := hdom4_of_adj_dom2 x r hxr hx hrS hdx2
        have hdp2 := hdom_ge2 p
        have hdq2 := hdom_ge2 q
        have hp_le : (1 : ℝ) / ((identifyingSet G S p).ncard : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdp2)
        have hq_le : (1 : ℝ) / ((identifyingSet G S q).ncard : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdq2)
        rw [hshare_pqr, hdx2, hdr4]; push_cast; linarith
  -- Dispatch Case 1 (some edge among {a, b, c}) vs Case 2 (independent set {a, b, c})!
  by_cases hab_adj : G.Adj a b
  · exact hcase_edge a b c hab hac hbc hnx hab_adj
  · by_cases hac_adj : G.Adj a c
    · exact hcase_edge a c b hac hab hbc.symm (by rw [hnx]; ext z; simp; tauto) hac_adj
    · by_cases hbc_adj : G.Adj b c
      · exact hcase_edge b c a hbc hab.symm hac.symm (by rw [hnx]; ext z; simp; tauto) hbc_adj
      · -- Case 2: No edges among {a, b, c}! Split on dom(x) ∈ {2, 3, 4}!
        have hdx_cases : (identifyingSet G S x).ncard = 2 ∨
            (identifyingSet G S x).ncard = 3 ∨ (identifyingSet G S x).ncard = 4 := by
          have := hdom_ge2 x; have := hdom_le4 x; omega
        rcases hdx_cases with hdx2 | hdx3 | hdx4
        · -- Subcase 2a: dom(x) = 2 ⇒ neighbor y ∈ {a, b, c} in S ⇒ dom(y) = 4 ⇒ sh(x) ≤ 7/4!
          obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := isAtLeastKDominated_two_iff.mp (hS.two_le_dom x)
          obtain ⟨y, hxy, hyS⟩ : ∃ y, G.Adj x y ∧ y ∈ S := by
            by_cases h1 : w₁ = x
            · exact ⟨w₂, hw₂.1.resolve_left fun h2 ↦ hw12 (h1.trans h2.symm), hw₂.2⟩
            · exact ⟨w₁, hw₁.1.resolve_left h1, hw₁.2⟩
          have hdy4 := hdom4_of_adj_dom2 x y hxy hx hyS hdx2
          have hy_mem : y ∈ ({a, b, c} : Set V) := hnx ▸ hxy
          have hda2 := hdom_ge2 a; have hdb2 := hdom_ge2 b; have hdc2 := hdom_ge2 c
          have ha_le : (1 : ℝ) / ((identifyingSet G S a).ncard : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hda2)
          have hb_le : (1 : ℝ) / ((identifyingSet G S b).ncard : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdb2)
          have hc_le : (1 : ℝ) / ((identifyingSet G S c).ncard : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdc2)
          rw [hshare_eq, hdx2]
          rcases hy_mem with rfl | rfl | rfl <;> (rw [hdy4]; push_cast; linarith)
        · -- Subcase 2c: dom(x) = 3 ⇒ two neighbors p, q ∈ S, third r ∉ S!
          -- If dom(p) = 2 then I(p) = {x, p} and I(x) = {x, p, q}, so I(x) ∆ I(p) = {q} (size 1 <
          -- 2)!
          have h3_case : ∀ p q r : V, p ≠ q → p ≠ r → q ≠ r →
              G.neighborSet x = {p, q, r} → p ∈ S → q ∈ S → r ∉ S →
              cubicShare hcub S x ≤ 7 / 4 := by
            intro p q r hpq hpr hqr hnx' hpS hqS hrnS
            have hxp : G.Adj x p := by rw [← SimpleGraph.mem_neighborSet, hnx']; simp
            have hxq : G.Adj x q := by rw [← SimpleGraph.mem_neighborSet, hnx']; simp
            have hxr : G.Adj x r := by rw [← SimpleGraph.mem_neighborSet, hnx']; simp
            have hIx : identifyingSet G S x = {x, p, q} := by
              ext w
              simp only [identifyingSet_eq_inter, Set.mem_inter_iff,
                closedNeighborSet_eq_insert_neighborSet, hnx', Set.mem_insert_iff,
                Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hwS⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd hwS hrnS
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inl rfl, hx⟩
                · exact ⟨Or.inr (Or.inl rfl), hpS⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hqS⟩
            -- Prove 3 ≤ dom(p): if dom(p) = 2 then I(p) = {x, p}, contradicting 2-dist(x, p)!
            have hdp3 : 3 ≤ (identifyingSet G S p).ncard := by
              by_contra hlt
              have hdp2 : (identifyingSet G S p).ncard = 2 := by have := hdom_ge2 p; omega
              have hIp : identifyingSet G S p = {x, p} := by
                have hsub : ({x, p} : Set V) ⊆ identifyingSet G S p := by
                  intro z hz; rcases hz with rfl | rfl
                  · exact ⟨Or.inr hxp.symm, hx⟩
                  · exact ⟨Or.inl rfl, hpS⟩
                have hfin : (identifyingSet G S p).Finite :=
                  (finite_closedNeighborSet_of_isCubic hcub p).subset Set.inter_subset_left
                exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hxp.ne,
                  hdp2]) hfin).symm
              obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ :=
                isKDistinguished_two_iff.mp (hS.two_distinguished hxp.ne)
              have honly : ∀ w ∈ identifyingSet G S x ∆ identifyingSet G S p, w = q := fun w hw ↦ by
                rw [hIx, hIp] at hw
                rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases h1 with rfl | rfl | rfl
                  · exact absurd (Or.inl rfl) h2
                  · exact absurd (Or.inr rfl) h2
                  · rfl
                · rcases h1 with rfl | rfl
                  · exact absurd (Or.inl rfl) h2
                  · exact absurd (Or.inr (Or.inl rfl)) h2
              exact hw12 ((honly w₁ hw₁).trans (honly w₂ hw₂).symm)
            have hshare_pqr : cubicShare hcub S x =
                (1 : ℝ) / ((identifyingSet G S x).ncard : ℝ) +
                (1 : ℝ) / ((identifyingSet G S p).ncard : ℝ) +
                (1 : ℝ) / ((identifyingSet G S q).ncard : ℝ) +
                (1 : ℝ) / ((identifyingSet G S r).ncard : ℝ) := by
              unfold cubicShare
              have hcl' : closedNeighborSet G x = {x, p, q, r} := by
                rw [closedNeighborSet_eq_insert_neighborSet, hnx']
              have hfin_eq : (finite_closedNeighborSet_of_isCubic hcub x).toFinset =
                {x, p, q, r} := by
                ext v; simp [hcl']
              rw [hfin_eq,
                Finset.sum_insert (by simp [hxp.ne, hxq.ne, hxr.ne]),
                Finset.sum_insert (by simp [hpq, hpr]),
                Finset.sum_insert (by simp [hqr]),
                Finset.sum_singleton]
              ring
            have hp_le : (1 : ℝ) / ((identifyingSet G S p).ncard : ℝ) ≤ 1 / 3 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdp3)
            have hq_le : (1 : ℝ) / ((identifyingSet G S q).ncard : ℝ) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdom_ge2 q)
            have hr_le : (1 : ℝ) / ((identifyingSet G S r).ncard : ℝ) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdom_ge2 r)
            rw [hshare_pqr, hdx3]; push_cast; linarith
          -- Since dom(x) = 3 and x ∈ S, exactly 2 of {a, b, c} are in S!
          by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;> by_cases hcS : c ∈ S
          · -- All 3 in S ⇒ dom(x) = 4, contradicts hdx3!
            exfalso
            have heq : identifyingSet G S x = closedNeighborSet G x := by
              ext w
              simp only [identifyingSet_eq_inter, Set.mem_inter_iff,
                closedNeighborSet_eq_insert_neighborSet, hnx, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,
                by rcases h with rfl | rfl | rfl | rfl <;> assumption⟩⟩
            have h4 : (identifyingSet G S x).ncard = 4 := by
              rw [heq]; exact ncard_closedNeighborSet_of_isCubic hcub x
            omega
          · exact h3_case a b c hab hac hbc hnx haS hbS hcS
          · exact h3_case a c b hac hab hbc.symm (by rw [hnx]; ext z; simp; tauto) haS hcS hbS
          · -- Only a ∈ S ⇒ dom(x) = 2, contradicts hdx3!
            exfalso
            have hsub : identifyingSet G S x ⊆ {x, a} := by
              intro w ⟨h1, hwS⟩
              have : w ∈ ({x, a, b, c} : Set V) := hcl_x ▸ h1
              rcases this with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hwS hbS
              · exact absurd hwS hcS
            have hle2 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_pair hxa.ne).le
            omega
          · exact h3_case b c a hbc hab.symm hac.symm (by rw [hnx]; ext z; simp; tauto) hbS hcS haS
          · exfalso
            have hsub : identifyingSet G S x ⊆ {x, b} := by
              intro w ⟨h1, hwS⟩
              have : w ∈ ({x, a, b, c} : Set V) := hcl_x ▸ h1
              rcases this with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hwS haS
              · exact Or.inr rfl
              · exact absurd hwS hcS
            have hle2 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_pair hxb.ne).le
            omega
          · exfalso
            have hsub : identifyingSet G S x ⊆ {x, c} := by
              intro w ⟨h1, hwS⟩
              have : w ∈ ({x, a, b, c} : Set V) := hcl_x ▸ h1
              rcases this with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hwS haS
              · exact absurd hwS hbS
              · exact Or.inr rfl
            have hle2 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_pair hxc.ne).le
            omega
          · exfalso
            have hsub : identifyingSet G S x ⊆ {x} := by
              intro w ⟨h1, hwS⟩
              have : w ∈ ({x, a, b, c} : Set V) := hcl_x ▸ h1
              rcases this with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd hwS haS
              · exact absurd hwS hbS
              · exact absurd hwS hcS
            have hle1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton x).le
            omega
        · -- Subcase 2b: dom(x) = 4 ⇒ sh(x) ≤ 1/4 + 1/2 + 1/2 + 1/2 = 7/4!
          have ha_le : (1 : ℝ) / ((identifyingSet G S a).ncard : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdom_ge2 a)
          have hb_le : (1 : ℝ) / ((identifyingSet G S b).ncard : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdom_ge2 b)
          have hc_le : (1 : ℝ) / ((identifyingSet G S c).ncard : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdom_ge2 c)
          rw [hshare_eq, hdx4]; push_cast; linarith

/-- **Theorem 11 (finite cubic graphs)** (`paper.md:254`): On any finite cubic graph `G`, every
RED:IC `S` satisfies $4 |V(G)| \le 7 |S|$ (hence $\mathrm{RED:IC\%}(G) \ge \frac{4}{7}$). -/
theorem four_mul_card_le_seven_mul_card_of_cubic [Fintype V] {G : SimpleGraph V}
    (hcub : IsCubic G) {S : Finset V} (hS : IsRedundantIdentifyingCode G (S : Set V)) :
    4 * Fintype.card V ≤ 7 * S.card := by
  classical
  have hdom_pos : ∀ v : V, (0 : ℝ) < ((identifyingSet G (S : Set V) v).ncard : ℝ) := fun v ↦ by
    have h2 := hS.two_le_dom v
    have hfin : (identifyingSet G (S : Set V) v).Finite := Set.toFinite _
    rw [isAtLeastKDominated_iff_le_encard, ← hfin.cast_ncard_eq] at h2
    have h2n : 2 ≤ (identifyingSet G (S : Set V) v).ncard := Nat.cast_le.mp h2
    exact Nat.cast_pos.mpr (by omega)
  have hsum_V : (Fintype.card V : ℝ) = ∑ x ∈ S, cubicShare hcub (S : Set V) x := by
    calc (Fintype.card V : ℝ)
        = ∑ _v : V, (1 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ = ∑ v : V, ∑ x ∈ S,
            if v ∈ closedNeighborSet G x then (1 : ℝ) / ((identifyingSet G (S : Set V) v).ncard : ℝ)
            else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard_eq : (S.filter fun x ↦ v ∈ closedNeighborSet G x).card =
              (identifyingSet G (S : Set V) v).ncard := by
            have hset : ((S.filter fun x ↦ v ∈ closedNeighborSet G x : Finset V) : Set V) =
                identifyingSet G (S : Set V) v := by
              ext x
              simp only [Finset.mem_coe, Finset.mem_filter, identifyingSet_eq_inter,
                Set.mem_inter_iff, mem_closedNeighborSet_comm, and_comm]
            rw [← hset, Set.ncard_coe_finset]
          rw [hcard_eq, mul_one_div_cancel (hdom_pos v).ne']
      _ = ∑ x ∈ S, ∑ v : V,
            if v ∈ closedNeighborSet G x then (1 : ℝ) / ((identifyingSet G (S : Set V) v).ncard : ℝ)
            else 0 := Finset.sum_comm
      _ = ∑ x ∈ S, cubicShare hcub (S : Set V) x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          unfold cubicShare
          rw [← Finset.sum_filter]
          congr 1
          ext v
          simp
  have hbound : (Fintype.card V : ℝ) ≤ (7 / 4 : ℝ) * (S.card : ℝ) := by
    rw [hsum_V]
    calc ∑ x ∈ S, cubicShare hcub (S : Set V) x
        ≤ ∑ _x ∈ S, (7 / 4 : ℝ) :=
          Finset.sum_le_sum fun x hx ↦
            share_le_seven_fourths_of_cubic hcub hS (Finset.mem_coe.mp hx)
      _ = (7 / 4 : ℝ) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h47 : (4 : ℝ) * (Fintype.card V : ℝ) ≤ 7 * (S.card : ℝ) := by linarith
  exact_mod_cast h47

/-- **Theorem 11 (finite cubic density form)** (`paper.md:254`): on any finite connected cubic
graph admitting a RED:IC, $\frac{4}{7} \le \mathrm{RED:IC\%}(G)$. -/
theorem four_sevenths_le_minRedIcDensity_of_finite_cubic [Finite V] {G : SimpleGraph V}
    (hcub : IsCubic G) (hconn : G.Connected) (hred : HasRedundantIdentifyingCode G) :
    (4 : ℝ) / 7 ≤ minRedIcDensity G := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [minRedIcDensity_of_finite hconn hred]
  obtain ⟨S, hS, hcard⟩ := exists_isRedIC_card_eq_redIcNum hred
  have h47 := four_mul_card_le_seven_mul_card_of_cubic hcub hS
  rw [hcard] at h47
  have := hconn.nonempty
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ (by norm_num) hpos]
  have h47r : (4 : ℝ) * (Fintype.card V : ℝ) ≤ 7 * (redIcNum G : ℝ) := by exact_mod_cast h47
  linarith

/-- **Theorem 11 (slow-growth infinite cubic graphs)** (`paper.md:254`): on any slow-growth cubic
graph `G` (such as the infinite hexagonal grid `HEX`), every RED:IC `S` satisfies
$\frac{4}{7} \le \mathrm{codeDensity}(G, S)$ (hence $\frac{4}{7} \le \mathrm{RED:IC\%}(G)$). -/
theorem four_sevenths_le_codeDensity_of_slowGrowth_cubic {G : SimpleGraph V}
    (hcub : IsCubic G) (hsg : HasSlowGrowth G) {S : Set V}
    (hS : IsRedundantIdentifyingCode G S) : (4 : ℝ) / 7 ≤ codeDensity G S := by
  classical
  let f : V → V → ℝ := fun u v ↦
    if u ∈ S ∧ v ∈ closedNeighborSet G u then
      (1 : ℝ) / ((identifyingSet G S v).ncard : ℝ)
    else 0
  have hf_dist : ∀ u v : V, 1 < G.dist u v → f u v = 0 := fun u v huv ↦ by
    simp only [f]
    split_ifs with h
    · exfalso
      have hed : G.edist u v ≤ 1 := mem_closedBallSet.mp (by rw [closedBallSet_one]; exact h.2)
      have hd : G.dist u v ≤ 1 := by
        rw [← (hsg.connected u v).coe_dist_eq_edist] at hed; exact Nat.cast_le.mp hed
      omega
    · rfl
  have hf_bdd : ∀ u v : V, |f u v| ≤ 1 := fun u v ↦ by
    simp only [f]
    split_ifs with h
    · have h2 := hS.two_le_dom v
      have hfin : (identifyingSet G S v).Finite :=
        (finite_closedNeighborSet_of_isCubic hcub v).subset Set.inter_subset_left
      rw [isAtLeastKDominated_iff_le_encard, ← hfin.cast_ncard_eq] at h2
      have h2n : 2 ≤ (identifyingSet G S v).ncard := Nat.cast_le.mp h2
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ (identifyingSet G S v).ncard))
        (by positivity)
    · norm_num
  have hres : (1 : ℝ) / (7 / 4 : ℝ) ≤ codeDensity G S := by
    refine hsg.div_le_codeDensity_of_scaled_discharging (Δ := 3) (fun v ↦ by rw [hcub v]; rfl)
      (c₀ := 7 / 4) (by norm_num) hf_dist zero_le_one hf_bdd (q := 1) fun v ↦ ?_
    let Bv := (hsg.finite_closedBallSet v 1).toFinset
    have hBv_eq : Bv = (finite_closedNeighborSet_of_isCubic hcub v).toFinset := by
      ext u; simp [Bv, closedBallSet_one]
    have hfin_I : (identifyingSet G S v).Finite :=
      (finite_closedNeighborSet_of_isCubic hcub v).subset Set.inter_subset_left
    have hdom_pos : (0 : ℝ) < ((identifyingSet G S v).ncard : ℝ) := by
      have h2 := hS.two_le_dom v
      rw [isAtLeastKDominated_iff_le_encard, ← hfin_I.cast_ncard_eq] at h2
      exact Nat.cast_pos.mpr (by have := Nat.cast_le.mp h2; omega)
    rw [Finset.sum_sub_distrib]
    have hin : ∑ u ∈ Bv, f u v = 1 := by
      have hfilt : ∑ u ∈ Bv, f u v =
          ∑ _u ∈ hfin_I.toFinset, (1 : ℝ) / ((identifyingSet G S v).ncard : ℝ) := by
        have hsub : hfin_I.toFinset ⊆ Bv := fun u hu ↦ by
          rw [hBv_eq, Set.Finite.mem_toFinset]
          exact (hfin_I.mem_toFinset.mp hu).1
        rw [← Finset.sum_subset hsub fun u hu hunot ↦ by
          simp only [f]
          split_ifs with h
          · exact absurd (hfin_I.mem_toFinset.mpr ⟨mem_closedNeighborSet_comm.mp h.2, h.1⟩) hunot
          · rfl]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rcases hfin_I.mem_toFinset.mp hu with ⟨huv, huS⟩
        simp only [f, huS, mem_closedNeighborSet_comm.mp huv, and_self, ↓reduceIte]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin_I,
        mul_one_div_cancel hdom_pos.ne']
    by_cases hvS : v ∈ S
    · have hout : ∑ u ∈ Bv, f v u = cubicShare hcub S v := by
        rw [hBv_eq]; unfold cubicShare
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huv := (finite_closedNeighborSet_of_isCubic hcub v).mem_toFinset.mp hu
        simp only [f, hvS, huv, and_self, ↓reduceIte]
      have hsh := share_le_seven_fourths_of_cubic hcub hS hvS
      rw [Set.indicator_of_mem hvS, hin, hout]
      linarith
    · have hout : ∑ u ∈ Bv, f v u = 0 := Finset.sum_eq_zero fun u _ ↦ by simp [f, hvS]
      rw [Set.indicator_of_notMem hvS, hin, hout]
      linarith
  have hq : (1 : ℝ) / (7 / 4 : ℝ) = 4 / 7 := by norm_num
  exact hq ▸ hres

/-- Slow-growth cubic density form of Theorem 11 (`paper.md:254`):
$\frac{4}{7} \le \mathrm{RED:IC\%}(G)$ whenever `G` is cubic, slow-growth, and closed-twin-free. -/
theorem four_sevenths_le_minRedIcDensity_of_slowGrowth_cubic {G : SimpleGraph V}
    (hcub : IsCubic G) (hsg : HasSlowGrowth G) (htf : IsClosedTwinFree G) :
    (4 : ℝ) / 7 ≤ minRedIcDensity G :=
  le_minRedIcDensity_of_forall (hasRedIC_of_cubic_closedTwinFree hcub htf)
    fun _ hS ↦ four_sevenths_le_codeDensity_of_slowGrowth_cubic hcub hsg hS

/-! ### 3. Extremal Cubic Families: $G_{14}$-Ring (Density $4/7$) and $G_6$-Ring (Density $1$) -/

/-- Helper adjacency list for one $14$-vertex $G_{14}$ block (`paper.md:280–295`, Figures 13–14):
vertices `0, 1` are centers ($C$), `2..7` are arms ($A$, detectors), and `8..13` are non-detectors
($U$). Internal edges connect within the same block; two cross-edges connect block `i` to block
`i - 1` (mod `m`). -/
private def g14InternalAdj (a b : Fin 14) : Bool :=
  let pairs : List (Fin 14 × Fin 14) :=
    [(0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7),
     (8, 9), (10, 11), (12, 13),
     (8, 2), (8, 5), (9, 3), (9, 6), (10, 2), (10, 6),
     (11, 3), (11, 7), (12, 5), (13, 4)]
  pairs.any fun p ↦ (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

/-- The infinite family of $14m$-vertex cubic graphs built from $m \ge 1$ copies of $G_{14}$
arranged in a ring (`paper.md:280–295`, Figures 13–14). -/
def g14RingGraph (m : ℕ) : SimpleGraph (Fin m × Fin 14) where
  Adj u v :=
    (u.1 = v.1 ∧ g14InternalAdj u.2 v.2 = true) ∨
    (v.1.val = (u.1.val + 1) % m ∧ ((u.2 = 4 ∧ v.2 = 12) ∨ (u.2 = 7 ∧ v.2 = 13))) ∨
    (u.1.val = (v.1.val + 1) % m ∧ ((v.2 = 4 ∧ u.2 = 12) ∨ (v.2 = 7 ∧ u.2 = 13)))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨h1, h2⟩ | h | h
    · left; refine ⟨h1.symm, ?_⟩
      have hsymm : ∀ a b : Fin 14, g14InternalAdj a b = true → g14InternalAdj b a = true := by
        decide
      exact hsymm u.2 v.2 h2
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · have hloop : ∀ a : Fin 14, g14InternalAdj a a ≠ true := by decide
      exact hloop u.2 h2
    · rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1] at h2; exact absurd h2 (by decide))
    · rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1] at h2; exact absurd h2 (by decide))⟩

/-- **Extremal cubic family attaining $\mathrm{RED:IC\%}(G) = \frac{4}{7}$** (`paper.md:280–295`):
for every $m \ge 1$, `g14RingGraph m` is a cubic graph on $14m$ vertices with
$\mathrm{RED:IC}(G) = 8m$. -/
theorem isCubic_and_redIcNum_g14RingGraph {m : ℕ} (hm : 1 ≤ m) :
    IsCubic (g14RingGraph m) ∧ redIcNum (g14RingGraph m) = 8 * m := by
  classical
  let next : Fin m → Fin m := fun i ↦ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
  let prev : Fin m → Fin m := fun i ↦ ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
  have hprev_next : ∀ i : Fin m, next (prev i) = i := fun i ↦ by
    apply Fin.ext; simp only [next, prev]
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0]; simp only [Nat.zero_add]
      have : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
      rw [this, show m - 1 + 1 = m by omega, Nat.mod_self]
    · have : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = m + (i.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [this, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  have hnext_prev : ∀ i : Fin m, prev (next i) = i := fun i ↦ by
    apply Fin.ext; simp only [next, prev]
    have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self]; simp only [Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [this, show i.val + 1 + m - 1 = m + i.val by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hi]
  -- Explicit neighbor sets of every vertex (i, k) in g14RingGraph m!
  have hnb_list : ∀ (i : Fin m) (k : Fin 14),
      ∃ a b c : Fin m × Fin 14, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        (g14RingGraph m).neighborSet (i, k) = {a, b, c} := by
    intro i k
    have hnb_int : ∀ (a b c : Fin 14), a ≠ b → a ≠ c → b ≠ c →
        k ≠ 4 → k ≠ 7 → k ≠ 12 → k ≠ 13 →
        (∀ x : Fin 14, g14InternalAdj k x = true ↔ x = a ∨ x = b ∨ x = c) →
        ∃ p q r : Fin m × Fin 14, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
          (g14RingGraph m).neighborSet (i, k) = {p, q, r} := by
      intro a b c hab hac hbc hk4 hk7 hk12 hk13 hint
      refine ⟨(i, a), (i, b), (i, c), by simp [hab], by simp [hac], by simp [hbc], ?_⟩
      ext ⟨j, x⟩
      simp only [SimpleGraph.mem_neighborSet, g14RingGraph, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq, hk4, hk7, hk12, hk13, false_and, or_false,
        and_false]
      constructor
      · rintro ⟨rfl, hx⟩; rcases (hint x).mp hx with rfl | rfl | rfl <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, (hint _).mpr (Or.inl rfl)⟩
        · exact ⟨rfl, (hint _).mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨rfl, (hint _).mpr (Or.inr (Or.inr rfl))⟩
    have hnb_cross_out : ∀ (a b d : Fin 14), a ≠ b →
        ((k = 4 ∧ d = 12) ∨ (k = 7 ∧ d = 13)) →
        (∀ x : Fin 14, g14InternalAdj k x = true ↔ x = a ∨ x = b) →
        a ≠ d → b ≠ d →
        ∃ p q r : Fin m × Fin 14, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
          (g14RingGraph m).neighborSet (i, k) = {p, q, r} := by
      intro a b d hab hkd hint had hbd
      refine ⟨(i, a), (i, b), (next i, d), by simp [hab],
        fun h ↦ had (Prod.mk.inj h).2, fun h ↦ hbd (Prod.mk.inj h).2, ?_⟩
      ext ⟨j, x⟩
      simp only [SimpleGraph.mem_neighborSet, g14RingGraph, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq]
      rcases hkd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · constructor
        · rintro (⟨rfl, hx⟩ | ⟨hj, ⟨_, rfl⟩ | ⟨h47, _⟩⟩ | ⟨_, ⟨_, h412⟩ | ⟨_, h413⟩⟩)
          · rcases (hint x).mp hx with rfl | rfl <;> simp
          · exact Or.inr (Or.inr ⟨Fin.ext hj, rfl⟩)
          · exact absurd h47 (by decide)
          · exact absurd h412 (by decide)
          · exact absurd h413 (by decide)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, (hint _).mpr (Or.inl rfl)⟩
          · exact Or.inl ⟨rfl, (hint _).mpr (Or.inr rfl)⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · constructor
        · rintro (⟨rfl, hx⟩ | ⟨hj, ⟨h74, _⟩ | ⟨_, rfl⟩⟩ | ⟨_, ⟨_, h712⟩ | ⟨_, h713⟩⟩)
          · rcases (hint x).mp hx with rfl | rfl <;> simp
          · exact absurd h74 (by decide)
          · exact Or.inr (Or.inr ⟨Fin.ext hj, rfl⟩)
          · exact absurd h712 (by decide)
          · exact absurd h713 (by decide)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, (hint _).mpr (Or.inl rfl)⟩
          · exact Or.inl ⟨rfl, (hint _).mpr (Or.inr rfl)⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
    have hnb_cross_in : ∀ (a b d : Fin 14), a ≠ b →
        ((k = 12 ∧ d = 4) ∨ (k = 13 ∧ d = 7)) →
        (∀ x : Fin 14, g14InternalAdj k x = true ↔ x = a ∨ x = b) →
        a ≠ d → b ≠ d →
        ∃ p q r : Fin m × Fin 14, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
          (g14RingGraph m).neighborSet (i, k) = {p, q, r} := by
      intro a b d hab hkd hint had hbd
      refine ⟨(i, a), (i, b), (prev i, d), by simp [hab],
        fun h ↦ had (Prod.mk.inj h).2, fun h ↦ hbd (Prod.mk.inj h).2, ?_⟩
      ext ⟨j, x⟩
      simp only [SimpleGraph.mem_neighborSet, g14RingGraph, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq]
      rcases hkd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · constructor
        · rintro (⟨rfl, hx⟩ | ⟨_, ⟨h124, _⟩ | ⟨h127, _⟩⟩ | ⟨hj, ⟨rfl, _⟩ | ⟨_, h1213⟩⟩)
          · rcases (hint x).mp hx with rfl | rfl <;> simp
          · exact absurd h124 (by decide)
          · exact absurd h127 (by decide)
          · have hjeq : j = prev i := by
              have : next j = i := Fin.ext hj.symm
              rw [← hnext_prev j, this]
            exact Or.inr (Or.inr ⟨hjeq, rfl⟩)
          · exact absurd h1213 (by decide)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, (hint _).mpr (Or.inl rfl)⟩
          · exact Or.inl ⟨rfl, (hint _).mpr (Or.inr rfl)⟩
          · exact Or.inr (Or.inr ⟨(congrArg Fin.val (hprev_next i)).symm, Or.inl ⟨rfl, rfl⟩⟩)
      · constructor
        · rintro (⟨rfl, hx⟩ | ⟨_, ⟨h134, _⟩ | ⟨h137, _⟩⟩ | ⟨hj, ⟨_, h1312⟩ | ⟨rfl, _⟩⟩)
          · rcases (hint x).mp hx with rfl | rfl <;> simp
          · exact absurd h134 (by decide)
          · exact absurd h137 (by decide)
          · exact absurd h1312 (by decide)
          · have hjeq : j = prev i := by
              have : next j = i := Fin.ext hj.symm
              rw [← hnext_prev j, this]
            exact Or.inr (Or.inr ⟨hjeq, rfl⟩)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, (hint _).mpr (Or.inl rfl)⟩
          · exact Or.inl ⟨rfl, (hint _).mpr (Or.inr rfl)⟩
          · exact Or.inr (Or.inr ⟨(congrArg Fin.val (hprev_next i)).symm, Or.inr ⟨rfl, rfl⟩⟩)
    fin_cases k
    · exact hnb_int 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact hnb_int 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact hnb_int 0 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact hnb_int 0 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact hnb_cross_out 0 13 12 (by decide) (Or.inl ⟨rfl,
      rfl⟩) (by decide) (by decide) (by decide)
    · exact hnb_int 1 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact hnb_int 1 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact hnb_cross_out 1 11 13 (by decide) (Or.inr ⟨rfl,
      rfl⟩) (by decide) (by decide) (by decide)
    · exact hnb_int 2 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact hnb_int 3 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact hnb_int 2 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact hnb_int 3 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact hnb_cross_in 5 13 4 (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
    · exact hnb_cross_in 4 12 7 (by decide) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
  have hcub : IsCubic (g14RingGraph m) := fun ⟨i, k⟩ ↦ by
    obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := hnb_list i k
    rw [heq, Set.encard_insert_of_notMem (by simp [hab, hac]), Set.encard_pair hbc]
    rfl
  -- Detector set S = {(i, k) | k.val < 8} has cardinality 8 * m and is a RED:IC!
  let S : Finset (Fin m × Fin 14) := Finset.univ.filter fun u ↦ u.2.val < 8
  have hScard : S.card = 8 * m := by
    let F : Finset (Fin 14) := Finset.univ.filter fun k : Fin 14 ↦ k.val < 8
    have hEq : S = (Finset.univ : Finset (Fin m)) ×ˢ F := by ext ⟨i, k⟩; simp [S, F]
    rw [hEq, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      show F.card = 8 by decide, mul_comm]
  -- Exact identifying set of every vertex (i, k):
  -- k = 0: {(i,0),(i,2),(i,3),(i,4)} (size 4); k = 1: {(i,1),(i,5),(i,6),(i,7)} (size 4);
  -- k ∈ {2,3,4}: {(i,0),(i,k)} (size 2); k ∈ {5,6,7}: {(i,1),(i,k)} (size 2);
  -- k = 8: {(i,2),(i,5)}; k = 9: {(i,3),(i,6)}; k = 10: {(i,2),(i,6)}; k = 11: {(i,3),(i,7)};
  -- k = 12: {(i,5),(prev i,4)}; k = 13: {(i,4),(prev i,7)}!
  have hI_eq : ∀ (i : Fin m) (k : Fin 14),
      identifyingSet (g14RingGraph m) (S : Set _) (i, k) =
      match k with
      | ⟨0, _⟩ => {(i, 0), (i, 2), (i, 3), (i, 4)}
      | ⟨1, _⟩ => {(i, 1), (i, 5), (i, 6), (i, 7)}
      | ⟨2, _⟩ => {(i, 0), (i, 2)}
      | ⟨3, _⟩ => {(i, 0), (i, 3)}
      | ⟨4, _⟩ => {(i, 0), (i, 4)}
      | ⟨5, _⟩ => {(i, 1), (i, 5)}
      | ⟨6, _⟩ => {(i, 1), (i, 6)}
      | ⟨7, _⟩ => {(i, 1), (i, 7)}
      | ⟨8, _⟩ => {(i, 2), (i, 5)}
      | ⟨9, _⟩ => {(i, 3), (i, 6)}
      | ⟨10, _⟩ => {(i, 2), (i, 6)}
      | ⟨11, _⟩ => {(i, 3), (i, 7)}
      | ⟨12, _⟩ => {(i, 5), (prev i, 4)}
      | ⟨13, _⟩ => {(i, 4), (prev i, 7)} := by
    intro i k
    have hmem_S : ∀ v : Fin m × Fin 14, v ∈ (S : Set _) ↔ v.2.val < 8 := fun v ↦ by simp [S]
    ext ⟨j, x⟩
    simp only [mem_identifyingSet, hmem_S]
    fin_cases k
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · simp
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · simp
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · simp
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · simp
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨_, rfl⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · simp
        · simp only [true_and]; revert x; decide
        · exact absurd hx8 (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · simp
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · simp
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨_, rfl⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · simp
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd hx8 (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · exact absurd hx8 (by decide)
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · exact absurd hx8 (by decide)
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · exact absurd hx8 (by decide)
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩), hx8⟩
        · exact absurd hx8 (by decide)
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨hj, ⟨rfl, _⟩ | ⟨_, h⟩⟩), hx8⟩
        · exact absurd hx8 (by decide)
        · left; refine ⟨rfl, ?_⟩; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · right
          have hjeq : j = prev i := by
            have : next j = i := Fin.ext hj.symm
            rw [← hnext_prev j, this]
          exact ⟨hjeq, rfl⟩
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨(congrArg Fin.val (hprev_next i)).symm,
            Or.inl ⟨rfl, rfl⟩⟩)), by decide⟩
    · simp only [g14RingGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, hint⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨hj, ⟨_, h⟩ | ⟨rfl, _⟩⟩), hx8⟩
        · exact absurd hx8 (by decide)
        · left; refine ⟨rfl, ?_⟩; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · right
          have hjeq : j = prev i := by
            have : next j = i := Fin.ext hj.symm
            rw [← hnext_prev j, this]
          exact ⟨hjeq, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inl ⟨rfl, by decide⟩), by decide⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨(congrArg Fin.val (hprev_next i)).symm,
            Or.inr ⟨rfl, rfl⟩⟩)), by decide⟩
  -- Verify S is a RED:IC! Note every I(u) has size 2 or 4 (EVEN!), and all I(u) are pairwise
  -- distinct!
  -- Wait: two distinct sets of EVEN cardinality {2, 4} ALWAYS have symmetric difference of EVEN
  -- nonzero size, hence ≥ 2!! (Just check I(u) ≠ I(v) for u ≠ v!)
  have hS_red : IsRedundantIdentifyingCode (g14RingGraph m) (S : Set _) := by
    rw [isRedundantIdentifyingCode_iff_dom_dist]
    have hcard_even : ∀ u : Fin m × Fin 14,
        (identifyingSet (g14RingGraph m) (S : Set _) u).ncard = 2 ∨
        (identifyingSet (g14RingGraph m) (S : Set _) u).ncard = 4 := fun ⟨i, k⟩ ↦ by
      rw [hI_eq i k]
      fin_cases k
      · right; rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
          Set.ncard_pair (by simp)]
      · right; rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
          Set.ncard_pair (by simp)]
      all_goals
        left
        rw [Set.ncard_pair (by intro h; have := (Prod.mk.inj h).2; exact absurd this (by decide))]
    refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [isAtLeastKDominated_iff_le_encard, ← (Set.toFinite _).cast_ncard_eq]
      rcases hcard_even u with hu | hu
      · rw [hu]
      · rw [hu]; decide
    · -- Since |I(u)|, |I(v)| ∈ {2, 4} (both even), I(u) ≠ I(v) implies |I(u) ∆ I(v)| ≥ 2!
      have hne_I : identifyingSet (g14RingGraph m) (S : Set _) u ≠
          identifyingSet (g14RingGraph m) (S : Set _) v := by
        intro heq
        rcases u with ⟨i, k⟩; rcases v with ⟨j, l⟩
        rw [hI_eq i k, hI_eq j l] at heq
        -- Compare the set of second coordinates (`Prod.snd '' ... : Set (Fin 14)`)!
        have hsnd : Prod.snd '' (identifyingSet (g14RingGraph m) (S : Set _) (i, k)) =
            Prod.snd '' (identifyingSet (g14RingGraph m) (S : Set _) (j, l)) := by
          rw [hI_eq i k, hI_eq j l, heq]
        have hkl : k = l := by
          let sec : Fin 14 → Finset (Fin 14) := fun a ↦ match a with
            | ⟨0, _⟩ => {0, 2, 3, 4} | ⟨1, _⟩ => {1, 5, 6, 7}
            | ⟨2, _⟩ => {0, 2} | ⟨3, _⟩ => {0, 3} | ⟨4, _⟩ => {0, 4}
            | ⟨5, _⟩ => {1, 5} | ⟨6, _⟩ => {1, 6} | ⟨7, _⟩ => {1, 7}
            | ⟨8, _⟩ => {2, 5} | ⟨9, _⟩ => {3, 6} | ⟨10, _⟩ => {2, 6}
            | ⟨11, _⟩ => {3, 7} | ⟨12, _⟩ => {5, 4} | ⟨13, _⟩ => {4, 7}
          have hsec : ∀ (r : Fin m) (a : Fin 14),
              Prod.snd '' (identifyingSet (g14RingGraph m) (S : Set _) (r, a)) =
                (sec a : Set (Fin 14)) := fun r a ↦ by
            rw [hI_eq r a]
            fin_cases a <;> simp [sec, Set.image_insert_eq, Set.image_singleton]
          have hfin_inj : Function.Injective sec := by decide
          exact hfin_inj (Finset.coe_injective (by rw [← hsec i k, ← hsec j l]; exact hsnd))
        subst hkl
        -- Now k = l and every identifying set contains a unique first-listed coordinate!
        have hij : i = j := by
          fin_cases k
          · have h0 := (Set.ext_iff.mp heq (i, 0)).mp (Set.mem_insert _ _)
            rcases h0 with h | h | h | h <;> exact (Prod.mk.inj h).1
          · have h0 := (Set.ext_iff.mp heq (i, 1)).mp (Set.mem_insert _ _)
            rcases h0 with h | h | h | h <;> exact (Prod.mk.inj h).1
          all_goals
            have h0 := (Set.ext_iff.mp heq _).mp (Set.mem_insert _ _)
            rcases h0 with h | h
            · exact (Prod.mk.inj h).1
            · exact absurd (Prod.mk.inj h).2 (by decide)
        exact huv (Prod.ext hij rfl)
      have hfin_u : (identifyingSet (g14RingGraph m) (S : Set _) u).Finite := Set.toFinite _
      have hfin_v : (identifyingSet (g14RingGraph m) (S : Set _) v).Finite := Set.toFinite _
      have hfin_sd : (identifyingSet (g14RingGraph m) (S : Set _) u ∆
          identifyingSet (g14RingGraph m) (S : Set _) v).Finite := Set.toFinite _
      have hsd_pos : 0 < (identifyingSet (g14RingGraph m) (S : Set _) u ∆
          identifyingSet (g14RingGraph m) (S : Set _) v).ncard := by
        rw [Set.ncard_pos hfin_sd, Set.nonempty_iff_ne_empty, ← Set.bot_eq_empty, ne_eq,
          symmDiff_eq_bot]
        exact hne_I
      have hsd_even : Even (identifyingSet (g14RingGraph m) (S : Set _) u ∆
          identifyingSet (g14RingGraph m) (S : Set _) v).ncard := by
        let Au := hfin_u.toFinset
        let Av := hfin_v.toFinset
        have hsd_eq : (identifyingSet (g14RingGraph m) (S : Set _) u ∆
            identifyingSet (g14RingGraph m) (S : Set _) v).ncard = (Au ∆ Av).card := by
          have : ((Au ∆ Av : Finset _) : Set _) =
              identifyingSet (g14RingGraph m) (S : Set _) u ∆
                identifyingSet (g14RingGraph m) (S : Set _) v := by
            ext z; simp [Au, Av, Set.mem_symmDiff]
          rw [← this, Set.ncard_coe_finset]
        rw [hsd_eq]
        have h1 : (Au ∆ Av).card + 2 * (Au ∩ Av).card = Au.card + Av.card := by
          have hs : (Au ∆ Av).card = (Au \ Av).card + (Av \ Au).card := by
            rw [symmDiff_def, Finset.card_union_of_disjoint
              (Finset.disjoint_left.mpr fun x hx hy ↦
                (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1)]
          have ha := Finset.card_sdiff_add_card_inter Au Av
          have hb : (Av \ Au).card + (Au ∩ Av).card = Av.card := by
            rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter Av Au
          omega
        have hu_ev : Even Au.card := by
          rw [← Set.ncard_eq_toFinset_card _ hfin_u]
          rcases hcard_even u with h2 | h4 <;> [exact ⟨1, by omega⟩; exact ⟨2, by omega⟩]
        have hv_ev : Even Av.card := by
          rw [← Set.ncard_eq_toFinset_card _ hfin_v]
          rcases hcard_even v with h2 | h4 <;> [exact ⟨1, by omega⟩; exact ⟨2, by omega⟩]
        obtain ⟨a, ha⟩ := hu_ev; obtain ⟨b, hb⟩ := hv_ev
        exact ⟨a + b - (Au ∩ Av).card, by omega⟩
      obtain ⟨r, hr⟩ := hsd_even
      rw [isKDistinguished_iff_le_encard, ← hfin_sd.cast_ncard_eq]
      exact_mod_cast (by omega : 2 ≤ (identifyingSet (g14RingGraph m) (S : Set _) u ∆
          identifyingSet (g14RingGraph m) (S : Set _) v).ncard)
  refine ⟨hcub, le_antisymm ?_ ?_⟩
  · exact (redIcNum_le_of_isRedIC hS_red).trans_eq hScard
  · refine le_redIcNum_of_forall ⟨(S : Set _), hS_red⟩ fun T hT ↦ ?_
    have h47 := four_mul_card_le_seven_mul_card_of_cubic hcub hT
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h47
    omega

/-- Helper internal adjacency for one $6$-vertex $G_6$ block (`paper.md:297–314`, Figures 15–16):
vertices `0:a, 1:b, 2:c, 3:d, 4:e, 5:f`, with loose half-edges at `a = 0` and `d = 3`. -/
private def g6InternalAdj (a b : Fin 6) : Bool :=
  let pairs : List (Fin 6 × Fin 6) :=
    [(0, 1), (0, 5), (1, 5), (1, 2), (5, 4), (2, 4), (2, 3), (4, 3)]
  pairs.any fun p ↦ (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

/-- The infinite family of $6m$-vertex cubic graphs built from $m \ge 1$ copies of $G_6$
arranged in a ring (`paper.md:297–314`, Figures 15–16). -/
def g6RingGraph (m : ℕ) : SimpleGraph (Fin m × Fin 6) where
  Adj u v :=
    (u.1 = v.1 ∧ g6InternalAdj u.2 v.2 = true) ∨
    (v.1.val = (u.1.val + 1) % m ∧ u.2 = 3 ∧ v.2 = 0) ∨
    (u.1.val = (v.1.val + 1) % m ∧ v.2 = 3 ∧ u.2 = 0)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨h1, h2⟩ | h | h
    · left; refine ⟨h1.symm, ?_⟩
      have hsymm : ∀ a b : Fin 6, g6InternalAdj a b = true → g6InternalAdj b a = true := by decide
      exact hsymm u.2 v.2 h2
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · have hloop : ∀ a : Fin 6, g6InternalAdj a a ≠ true := by decide
      exact hloop u.2 h2
    · rw [h1] at h2; exact absurd h2 (by decide)
    · rw [h1] at h2; exact absurd h2 (by decide)⟩

/-- **Extremal cubic family attaining $\mathrm{RED:IC}(G) = n$ ($\mathrm{RED:IC\%}(G) = 1$)**
(`paper.md:297–314`): for every $m \ge 1$, `g6RingGraph m` is a cubic graph on $6m$ vertices
with $\mathrm{RED:IC}(G) = 6m$. -/
theorem isCubic_and_redIcNum_g6RingGraph {m : ℕ} (hm : 1 ≤ m) :
    IsCubic (g6RingGraph m) ∧ redIcNum (g6RingGraph m) = 6 * m := by
  classical
  let next : Fin m → Fin m := fun i ↦ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
  let prev : Fin m → Fin m := fun i ↦ ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
  have hprev_next : ∀ i : Fin m, next (prev i) = i := fun i ↦ by
    apply Fin.ext; simp only [next, prev]
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0]; simp only [Nat.zero_add]
      have : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
      rw [this, show m - 1 + 1 = m by omega, Nat.mod_self]
    · have : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = m + (i.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [this, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  have hnext_prev : ∀ i : Fin m, prev (next i) = i := fun i ↦ by
    apply Fin.ext; simp only [next, prev]
    have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self]; simp only [Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [this, show i.val + 1 + m - 1 = m + i.val by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hi]
  -- Explicit neighbor sets of every vertex (i, k) in g6RingGraph m!
  have hnb_eq : ∀ (i : Fin m) (k : Fin 6),
      (g6RingGraph m).neighborSet (i, k) =
      match k with
      | ⟨0, _⟩ => {(i, 1), (i, 5), (prev i, 3)}
      | ⟨1, _⟩ => {(i, 0), (i, 5), (i, 2)}
      | ⟨2, _⟩ => {(i, 1), (i, 4), (i, 3)}
      | ⟨3, _⟩ => {(i, 2), (i, 4), (next i, 0)}
      | ⟨4, _⟩ => {(i, 5), (i, 2), (i, 3)}
      | ⟨5, _⟩ => {(i, 0), (i, 1), (i, 4)} := by
    intro i k
    ext ⟨j, x⟩
    simp only [SimpleGraph.mem_neighborSet, g6RingGraph]
    fin_cases k
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, hint⟩ | ⟨_, h03, _⟩ | ⟨hj, rfl, _⟩)
        · simp only [true_and]
          have : x = 1 ∨ x = 5 := by revert x; decide
          rcases this with rfl | rfl <;> simp
        · exact absurd h03 (by decide)
        · have hjeq : j = prev i := by
            have : next j = i := Fin.ext hj.symm
            rw [← hnext_prev j, this]
          exact Or.inr (Or.inr ⟨hjeq, rfl⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, by decide⟩
        · exact Or.inl ⟨rfl, by decide⟩
        · exact Or.inr (Or.inr ⟨(congrArg Fin.val (hprev_next i)).symm, rfl, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, hint⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩)
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact Or.inl ⟨rfl, by decide⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, hint⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩)
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact Or.inl ⟨rfl, by decide⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, hint⟩ | ⟨hj, _, rfl⟩ | ⟨_, _, h30⟩)
        · simp only [true_and]
          have : x = 2 ∨ x = 4 := by revert x; decide
          rcases this with rfl | rfl <;> simp
        · exact Or.inr (Or.inr ⟨Fin.ext hj, rfl⟩)
        · exact absurd h30 (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, by decide⟩
        · exact Or.inl ⟨rfl, by decide⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, hint⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩)
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact Or.inl ⟨rfl, by decide⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, hint⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩)
        · simp only [true_and]; revert x; decide
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact Or.inl ⟨rfl, by decide⟩
  have hcub : IsCubic (g6RingGraph m) := fun ⟨i, k⟩ ↦ by
    rw [hnb_eq i k]
    fin_cases k <;>
      (rw [Set.encard_insert_of_notMem (by simp), Set.encard_pair (by simp)]; rfl)
  -- Closed-twin-free ⇒ HasRedundantIdentifyingCode via Observation 7!
  have htf : IsClosedTwinFree (g6RingGraph m) := by
    intro ⟨i, k⟩ ⟨j, l⟩ ⟨hne, heq⟩
    -- Project onto second coordinates: all 6 vertex types have pairwise distinct closed-nbhd
    -- projections!
    let sec : Fin 6 → Finset (Fin 6) := fun a ↦ match a with
      | ⟨0, _⟩ => {0, 1, 5, 3} | ⟨1, _⟩ => {1, 0, 5, 2}
      | ⟨2, _⟩ => {2, 1, 4, 3} | ⟨3, _⟩ => {3, 2, 4, 0}
      | ⟨4, _⟩ => {4, 5, 2, 3} | ⟨5, _⟩ => {5, 0, 1, 4}
    have hsec : ∀ (r : Fin m) (a : Fin 6),
        Prod.snd '' closedNeighborSet (g6RingGraph m) (r, a) = (sec a : Set (Fin 6)) := fun r a ↦ by
      rw [closedNeighborSet_eq_insert_neighborSet, hnb_eq r a]
      fin_cases a <;> simp [sec, Set.image_insert_eq, Set.image_singleton]
    have hsnd := congrArg (Set.image Prod.snd) heq
    have hkl : k = l := by
      have hfin_inj : Function.Injective sec := by decide
      exact hfin_inj (Finset.coe_injective (by rw [← hsec i k, ← hsec j l]; exact hsnd))
    subst hkl
    have hij : i = j := by
      have hmem : (i, k) ∈ closedNeighborSet (g6RingGraph m) (j, k) :=
        heq ▸ self_mem_closedNeighborSet _ (i, k)
      rw [closedNeighborSet_eq_insert_neighborSet, hnb_eq j k] at hmem
      fin_cases k <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      all_goals
        rcases hmem with ⟨h, _⟩ | ⟨_, hne'⟩ | ⟨_, hne'⟩ | ⟨_, hne'⟩
        · exact h
        · exact absurd hne' (by decide)
        · exact absurd hne' (by decide)
        · exact absurd hne' (by decide)
    exact hne (Prod.ext hij rfl)
  have hhas := hasRedIC_of_cubic_closedTwinFree hcub htf
  refine ⟨hcub, le_antisymm ?_ ?_⟩
  · have hle := redIcNum_le_card hhas
    simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hle
  · refine le_redIcNum_of_forall hhas fun S hS ↦ ?_
    -- Helper: if N[u] ∆ N[v] ⊆ {p, q}, then p ∈ S and q ∈ S!
    have hforce2 : ∀ (u v p q : Fin m × Fin 6), u ≠ v →
        closedNeighborSet (g6RingGraph m) u ∆ closedNeighborSet (g6RingGraph m) v ⊆ {p, q} →
        p ∈ S ∧ q ∈ S := by
      intro u v p q huv hsub
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := isKDistinguished_two_iff.mp (hS.two_distinguished huv)
      rw [identifyingSet_symmDiff_eq] at hw₁ hw₂
      rcases hsub hw₁.1 with rfl | rfl <;> rcases hsub hw₂.1 with rfl | rfl
      · exact absurd rfl hw12
      · exact ⟨Finset.mem_coe.mp hw₁.2, Finset.mem_coe.mp hw₂.2⟩
      · exact ⟨Finset.mem_coe.mp hw₂.2, Finset.mem_coe.mp hw₁.2⟩
      · exact absurd rfl hw12
    -- For every block i:
    --   N[(i,1)] ∆ N[(i,5)] = {(i,2), (i,4)} ⇒ (i,2), (i,4) ∈ S
    --   N[(i,2)] ∆ N[(i,4)] = {(i,1), (i,5)} ⇒ (i,1), (i,5) ∈ S
    --   N[(i,0)] ∆ N[(i,1)] = {(prev i,3), (i,2)} ⇒ (prev i,3) ∈ S
    --   N[(i,3)] ∆ N[(i,2)] = {(next i,0), (i,1)} ⇒ (next i,0) ∈ S
    have hall : ∀ u : Fin m × Fin 6, u ∈ S := fun ⟨i, k⟩ ↦ by
      have h24 : (i, (2 : Fin 6)) ∈ S ∧ (i, (4 : Fin 6)) ∈ S :=
        hforce2 (i, 1) (i, 5) (i, 2) (i, 4) (by simp) fun w hw ↦ by
          simp only [Set.mem_symmDiff, closedNeighborSet_eq_insert_neighborSet, hnb_eq,
            Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
      have h15 : (i, (1 : Fin 6)) ∈ S ∧ (i, (5 : Fin 6)) ∈ S :=
        hforce2 (i, 2) (i, 4) (i, 1) (i, 5) (by simp) fun w hw ↦ by
          simp only [Set.mem_symmDiff, closedNeighborSet_eq_insert_neighborSet, hnb_eq,
            Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
      have h0 : (i, (0 : Fin 6)) ∈ S := by
        have h := (hforce2 (prev i, 3) (prev i, 2) (next (prev i), 0) (prev i, 1) (by simp)
          fun w hw ↦ by
            simp only [Set.mem_symmDiff, closedNeighborSet_eq_insert_neighborSet, hnb_eq,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto).1
        rwa [hprev_next i] at h
      have h3 : (i, (3 : Fin 6)) ∈ S := by
        have h := (hforce2 (next i, 0) (next i, 1) (prev (next i), 3) (next i, 2) (by simp)
          fun w hw ↦ by
            simp only [Set.mem_symmDiff, closedNeighborSet_eq_insert_neighborSet, hnb_eq,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto).1
        rwa [hnext_prev i] at h
      fin_cases k
      · exact h0
      · exact h15.1
      · exact h24.1
      · exact h3
      · exact h24.2
      · exact h15.2
    have htop : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    simp [htop, Fintype.card_prod, Fintype.card_fin, mul_comm]

end Papers.arxiv_2112_01685
