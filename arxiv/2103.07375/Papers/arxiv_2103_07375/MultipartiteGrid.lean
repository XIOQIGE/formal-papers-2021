module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunjeong Yi, "On the edge dimension and
   fractional edge dimension of graphs", arXiv:2103.07375, https://arxiv.org/abs/2103.07375.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07375.Trees
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Prod

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Fractional Metric and Fractional Edge Dimensions of Multipartite and Grid Graphs

This module formalizes the exact evaluations of $\dim_f(G)$, $\mathrm{edim}(G)$, and
$\mathrm{edim}_f(G)$ for complete $k$-partite graphs $K_{a_1, \dots, a_k}$ ($k \ge 2$) and
Cartesian grid graphs $P_s \square P_t$ ($s, t \ge 2$) in Section 3 of Eunjeong Yi, *On the edge
dimension and fractional edge dimension of graphs* (`arXiv:2103.07375v1`):

1. **Complete $k$-partite graphs $K_{a_1, \dots, a_k}$ ($k \ge 2$, $n = \sum a_i \ge 3$)**:
   $\dim_f(G) = (n - 1) / 2$ if $s = 1$ (where $s$ is the number of singleton parts) and $n / 2$
   otherwise; $\mathrm{edim}_f(G) = (n - 1) / 2$ if $k = 2 \land s = 1$ ($G \cong K_{1, n-1}$)
   and $n / 2$ otherwise; hence $\dim_f(G) \le \mathrm{edim}_f(G)$ with strict inequality iff
   $k \ge 3 \land s = 1$.
2. **Grid graphs $P_s \square P_t$ ($s, t \ge 2$)**: $\dim_f(P_s \square P_t) = 2$,
   $\mathrm{edim}(P_s \square P_t) = 2$, and $\mathrm{edim}_f(P_s \square P_t) = 2$.

## Main declarations

* `singletonPartCount`
* `completeMultipartite_fractionalMetricDim_eq`, `completeMultipartite_fractionalEdgeMetricDim_eq`,
  `completeMultipartite_dim_frac_le_and_lt_iff`
* `gridGraph_fractionalMetricDim_eq`, `gridGraph_edgeMetricDim_eq`,
  `gridGraph_fractionalEdgeMetricDim_eq`

## Source correspondence

* Section 3 (`main.tex:749-755`, `\label{dim_frac_graph}`(e),(f)):
  `completeMultipartite_fractionalMetricDim_eq`, `gridGraph_fractionalMetricDim_eq`.
* Section 3 (`main.tex:880-901`, `\label{edim_frac_kpartite}`): `singletonPartCount`,
  `completeMultipartite_fractionalEdgeMetricDim_eq`,
  `completeMultipartite_dim_frac_le_and_lt_iff`.
* Section 3 (`main.tex:904-991`, `\label{edim_grid}`, `\label{fig_grid}`):
  `gridGraph_edgeMetricDim_eq`, `gridGraph_fractionalEdgeMetricDim_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_07375

open SimpleGraph

/-! ### 4. Complete $k$-Partite Graphs $K_{a_1, \dots, a_k}$ ($k \ge 2$) -/

section CompleteMultipartite

/-- The number $s$ of partite sets of size $1$ in a complete multipartite graph
`completeMultipartiteGraph V`. -/
def singletonPartCount {ι : Type*} [Fintype ι] (V : ι → Type*) [∀ i, Fintype (V i)] : ℕ :=
  (Finset.univ.filter fun i : ι ↦ Fintype.card (V i) = 1).card

private lemma sum_div_two {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i / 2) = (∑ i ∈ s, f i) / 2 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

private lemma completeMultipartite_connected_and_dist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (hk : 2 ≤ Fintype.card ι) :
    (completeMultipartiteGraph V).Connected ∧
      ∀ x y : Σ i, V i, (completeMultipartiteGraph V).dist x y =
        if x = y then 0 else if x.1 ≠ y.1 then 1 else 2 := by
  obtain ⟨i₀, _, _⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  obtain ⟨u₀⟩ := ‹∀ i, Nonempty (V i)› i₀
  have : Nonempty (Σ i, V i) := ⟨⟨i₀, u₀⟩⟩
  let D : (Σ i, V i) → (Σ i, V i) → ℕ := fun x y ↦
    if x = y then 0 else if x.1 ≠ y.1 then 1 else 2
  refine connected_and_dist_eq_of_step (completeMultipartiteGraph V) D
    (fun v ↦ by simp [D]) ?_ ?_
  · intro x y hxy
    by_cases h1 : x.1 ≠ y.1
    · exact ⟨y, h1, by simp [D, hxy, h1]⟩
    · push Not at h1
      obtain ⟨j, hj⟩ : ∃ j : ι, j ≠ x.1 := by
        obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
        by_cases hax : a = x.1
        · exact ⟨b, fun hbx ↦ hab (hax.trans hbx.symm)⟩
        · exact ⟨a, hax⟩
      obtain ⟨w⟩ := ‹∀ i, Nonempty (V i)› j
      have hwy : (⟨j, w⟩ : Σ i, V i) ≠ y := fun h ↦ hj ((congrArg Sigma.fst h).trans h1.symm)
      have hjy : j ≠ y.1 := h1 ▸ hj
      exact ⟨⟨j, w⟩, hj.symm, by simp [D, hxy, h1, hwy, hjy]⟩
  · intro x w y hadj
    dsimp [D]
    by_cases hxy : x = y
    · simp [hxy]
    · by_cases hx1 : x.1 ≠ y.1
      · simp [hxy, hx1]
      · push Not at hx1
        have hwy : w ≠ y := fun h ↦ hadj (hx1.trans (congrArg Sigma.fst h).symm)
        simp [hxy, hx1, hwy]
        split_ifs <;> omega

private lemma isTwin_same_part {ι : Type*} (V : ι → Type*) {i : ι} {u v : V i} (huv : u ≠ v) :
    (completeMultipartiteGraph V).IsTwin ⟨i, u⟩ ⟨i, v⟩ :=
  (isTwin_iff_forall_adj_of_ne _ _ _).mpr
    ⟨fun h ↦ huv (eq_of_heq (Sigma.mk.inj h).2), fun _ _ _ ↦ Iff.rfl⟩

private lemma isTwin_singleton_parts {ι : Type*} (V : ι → Type*) [∀ i, Fintype (V i)]
    {i j : ι} (hij : i ≠ j) (hi : Fintype.card (V i) = 1) (hj : Fintype.card (V j) = 1)
    (u : V i) (v : V j) :
    (completeMultipartiteGraph V).IsTwin ⟨i, u⟩ ⟨j, v⟩ := by
  refine (isTwin_iff_forall_adj_of_ne _ _ _).mpr
    ⟨fun h ↦ hij (Sigma.mk.inj h).1, fun w hwu hwv ↦ ?_⟩
  have hwi : w.1 ≠ i := fun h ↦ by
    subst h
    have : Subsingleton (V w.1) := Fintype.card_le_one_iff_subsingleton.mp hi.le
    exact hwu (Sigma.ext rfl (heq_of_eq (Subsingleton.elim w.2 u)))
  have hwj : w.1 ≠ j := fun h ↦ by
    subst h
    have : Subsingleton (V w.1) := Fintype.card_le_one_iff_subsingleton.mp hj.le
    exact hwv (Sigma.ext rfl (heq_of_eq (Subsingleton.elim w.2 v)))
  exact ⟨fun _ ↦ hwj.symm, fun _ ↦ hwi.symm⟩

/-- For any complete $k$-partite graph $G = K_{a_1, \dots, a_k}$ ($k \ge 2$, nonempty parts) of
order $n = \sum_{i=1}^k a_i$ with $s$ singleton partite sets,
$\dim_f(G) = (n - 1) / 2$ if $s = 1$ and $n / 2$ otherwise. -/
theorem completeMultipartite_fractionalMetricDim_eq {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (hk : 2 ≤ Fintype.card ι) :
    (completeMultipartiteGraph V).fractionalMetricDim =
      if singletonPartCount V = 1 then ((Fintype.card (Σ i, V i) : ℝ) - 1) / 2
      else (Fintype.card (Σ i, V i) : ℝ) / 2 := by
  classical
  let G := completeMultipartiteGraph V
  obtain ⟨hconn, hdist⟩ := completeMultipartite_connected_and_dist V hk
  have part_ge2_lb : ∀ {g : (Σ i, V i) → ℝ}, G.IsResolvingFun g → ∀ i : ι,
      2 ≤ Fintype.card (V i) → (Fintype.card (V i) : ℝ) / 2 ≤ ∑ u : V i, g ⟨i, u⟩ := by
    intro g hg i hi2
    have h := half_card_le_sum_of_forall_one_le_add (S := (Finset.univ : Finset (V i)))
      (by simpa using hi2) (g := fun u ↦ g ⟨i, u⟩) fun u _ v _ huv ↦
        hg.one_le_add_of_isTwin (isTwin_same_part V huv)
    simpa using h
  by_cases hs1 : singletonPartCount V = 1
  · simp only [hs1, ↓reduceIte]
    obtain ⟨i₀, hi₀_mem⟩ := Finset.card_eq_one.mp hs1
    have hi₀_in : i₀ ∈ Finset.univ.filter fun i : ι ↦ Fintype.card (V i) = 1 :=
      hi₀_mem.symm ▸ Finset.mem_singleton_self i₀
    have hi₀_card : Fintype.card (V i₀) = 1 := (Finset.mem_filter.mp hi₀_in).2
    have other_ge2 : ∀ i : ι, i ≠ i₀ → 2 ≤ Fintype.card (V i) := fun i hi_ne ↦ by
      have hpos : 1 ≤ Fintype.card (V i) := Fintype.card_pos
      by_contra hlt
      have hc1 : Fintype.card (V i) = 1 := by omega
      have hm : i ∈ Finset.univ.filter fun j : ι ↦ Fintype.card (V j) = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc1⟩
      rw [hi₀_mem, Finset.mem_singleton] at hm
      exact hi_ne hm
    apply le_antisymm
    · -- Upper bound: h = 0 on V i₀, 1/2 on all other parts!
      let h : (Σ i, V i) → ℝ := fun x ↦ if x.1 = i₀ then 0 else 1 / 2
      have hh_res : G.IsResolvingFun h := by
        refine ⟨fun x ↦ by dsimp [h]; split_ifs <;> norm_num, fun x y hxy ↦ ?_⟩
        -- Exhibit two distinct vertices z₁ ≠ z₂ outside V i₀ belonging to R_v{x, y}!
        have two_outside : ∃ z₁ z₂ : Σ i, V i, z₁ ≠ z₂ ∧ z₁.1 ≠ i₀ ∧ z₂.1 ≠ i₀ ∧
            z₁ ∈ G.vertexResolvingFinset x y ∧ z₂ ∈ G.vertexResolvingFinset x y := by
          by_cases hx0 : x.1 = i₀
          · have hy0 : y.1 ≠ i₀ := fun hy0 ↦ hxy <| by
              rcases x with ⟨ix, ux⟩; rcases y with ⟨iy, uy⟩
              dsimp at hx0 hy0
              cases hx0.symm
              cases hy0.symm
              have : Subsingleton (V i₀) := Fintype.card_le_one_iff_subsingleton.mp hi₀_card.le
              exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim ux uy))
            obtain ⟨u', hu'⟩ : ∃ u' : V y.1, u' ≠ y.2 :=
              Fintype.exists_ne_of_one_lt_card (by linarith [other_ge2 y.1 hy0]) y.2
            refine ⟨y, ⟨y.1, u'⟩, fun hEq ↦ hu' (eq_of_heq (Sigma.mk.inj hEq).2).symm,
              hy0, hy0, ?_, ?_⟩
            · rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff]
              exact G.right_mem_vertexResolvingSet_of_ne hxy
            · rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
                hconn.mem_vertexResolvingSet_iff_dist, hdist, hdist]
              have hne1 : (⟨y.1, u'⟩ : Σ i, V i) ≠ x := fun hEq ↦
                hy0 ((Sigma.mk.inj hEq).1.trans hx0)
              have hne2 : (⟨y.1, u'⟩ : Σ i, V i) ≠ y := fun hEq ↦
                hu' (eq_of_heq (Sigma.mk.inj hEq).2)
              have hp1 : y.1 ≠ x.1 := hx0 ▸ hy0
              simp [hne1, hne2, hp1]
          · by_cases hy0 : y.1 = i₀
            · obtain ⟨u', hu'⟩ : ∃ u' : V x.1, u' ≠ x.2 :=
                Fintype.exists_ne_of_one_lt_card (by linarith [other_ge2 x.1 hx0]) x.2
              refine ⟨x, ⟨x.1, u'⟩, fun hEq ↦ hu' (eq_of_heq (Sigma.mk.inj hEq).2).symm,
                hx0, hx0, ?_, ?_⟩
              · rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff]
                exact G.self_mem_vertexResolvingSet_of_ne hxy
              · rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
                  hconn.mem_vertexResolvingSet_iff_dist, hdist, hdist]
                have hne1 : (⟨x.1, u'⟩ : Σ i, V i) ≠ x := fun hEq ↦
                  hu' (eq_of_heq (Sigma.mk.inj hEq).2)
                have hne2 : (⟨x.1, u'⟩ : Σ i, V i) ≠ y := fun hEq ↦
                  hx0 ((congrArg Sigma.fst hEq).trans hy0)
                have hp2 : x.1 ≠ y.1 := hy0 ▸ hx0
                simp [hne1, hne2, hp2]
            · exact ⟨x, y, hxy, hx0, hy0,
                (mem_vertexResolvingFinset_iff _ _ _ _).mpr
                  (G.self_mem_vertexResolvingSet_of_ne hxy),
                (mem_vertexResolvingFinset_iff _ _ _ _).mpr
                  (G.right_mem_vertexResolvingSet_of_ne hxy)⟩
        obtain ⟨z₁, z₂, hne_z, hz1, hz2, hm1, hm2⟩ := two_outside
        have hpair : ({z₁, z₂} : Finset (Σ i, V i)) ⊆ G.vertexResolvingFinset x y := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hm1
          · exact (Finset.mem_singleton.mp hz') ▸ hm2
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
          (f := h) (fun z _ _ ↦ by dsimp [h]; split_ifs <;> norm_num)
        rw [Finset.sum_pair hne_z] at hle
        simp only [h, hz1, hz2, ↓reduceIte] at hle
        linarith
      refine (G.fractionalMetricDim_le_sum hh_res).trans_eq ?_
      have hsum : ∑ x : Σ i, V i, h x =
          ∑ i ∈ Finset.univ.erase i₀, ((Fintype.card (V i) : ℝ) / 2) := by
        rw [Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h0 : ∑ u : V i₀, h ⟨i₀, u⟩ = 0 := by simp [h]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [h, hine, Finset.sum_const, nsmul_eq_mul]
        ring
      have hcard_tot : (Fintype.card (Σ i, V i) : ℝ) =
          1 + ∑ i ∈ Finset.univ.erase i₀, (Fintype.card (V i) : ℝ) := by
        have hc : Fintype.card (Σ i, V i) = ∑ i : ι, Fintype.card (V i) := Fintype.card_sigma
        have hcR : (Fintype.card (Σ i, V i) : ℝ) = ∑ i : ι, (Fintype.card (V i) : ℝ) := by
          exact_mod_cast hc
        rw [hcR, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀_card, Nat.cast_one]
      rw [hsum, sum_div_two, hcard_tot]
      ring
    · -- Lower bound: sum part_ge2_lb over i ≠ i₀!
      refine G.le_fractionalMetricDim_of_forall fun g hg ↦ ?_
      have hle_sum : ∑ i ∈ Finset.univ.erase i₀, ((Fintype.card (V i) : ℝ) / 2) ≤
          ∑ x : Σ i, V i, g x := by
        rw [Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h0 : 0 ≤ ∑ u : V i₀, g ⟨i₀, u⟩ := Finset.sum_nonneg fun u _ ↦ hg.nonneg ⟨i₀, u⟩
        have hrest := Finset.sum_le_sum fun i (hi : i ∈ Finset.univ.erase i₀) ↦
          part_ge2_lb hg i (other_ge2 i (Finset.mem_erase.mp hi).1)
        linarith
      have hcard_tot : (Fintype.card (Σ i, V i) : ℝ) - 1 =
          ∑ i ∈ Finset.univ.erase i₀, (Fintype.card (V i) : ℝ) := by
        have hc : Fintype.card (Σ i, V i) = ∑ i : ι, Fintype.card (V i) := Fintype.card_sigma
        have hcR : (Fintype.card (Σ i, V i) : ℝ) = ∑ i : ι, (Fintype.card (V i) : ℝ) := by
          exact_mod_cast hc
        rw [hcR, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀_card, Nat.cast_one]
        ring
      rw [sum_div_two] at hle_sum
      linarith
  · -- s ≠ 1: either s = 0 or s ≥ 2, in both cases dim_f(G) = n / 2!
    simp only [hs1, ↓reduceIte]
    apply le_antisymm G.fractionalMetricDim_le_half_card
    refine G.le_fractionalMetricDim_of_forall fun g hg ↦ ?_
    let S1_idx := Finset.univ.filter fun i : ι ↦ Fintype.card (V i) = 1
    let S2_idx := Finset.univ.filter fun i : ι ↦ 2 ≤ Fintype.card (V i)
    have hpart_idx : (Finset.univ : Finset ι) = S1_idx ∪ S2_idx := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, S1_idx, S2_idx, Finset.mem_filter, true_and,
        true_iff]
      have hpos : 1 ≤ Fintype.card (V i) := Fintype.card_pos
      omega
    have hdisj_idx : Disjoint S1_idx S2_idx :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have c1 := (Finset.mem_filter.mp h1).2
        have c2 := (Finset.mem_filter.mp h2).2
        omega
    have hs_part : (S1_idx.card : ℝ) / 2 ≤ ∑ i ∈ S1_idx, ∑ u : V i, g ⟨i, u⟩ := by
      by_cases hs0 : S1_idx.card = 0
      · rw [Finset.card_eq_zero.mp hs0]
        norm_num
      · have hs2 : 2 ≤ S1_idx.card := by
          change S1_idx.card ≠ 1 at hs1; omega
        let SingVerts : Finset (Σ i, V i) := S1_idx.sigma fun i ↦ Finset.univ
        have hSV_card : SingVerts.card = S1_idx.card := by
          have h1 : ∀ i ∈ S1_idx, Fintype.card (V i) = 1 := fun i hi ↦
            (Finset.mem_filter.mp hi).2
          simp only [SingVerts, Finset.card_sigma, Finset.card_univ]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        have hSV_sum : ∑ x ∈ SingVerts, g x = ∑ i ∈ S1_idx, ∑ u : V i, g ⟨i, u⟩ :=
          Finset.sum_sigma S1_idx (fun _ ↦ Finset.univ) g
        rw [← hSV_card, ← hSV_sum]
        refine half_card_le_sum_of_forall_one_le_add (hSV_card ▸ hs2) fun x hx y hy hxy ↦ ?_
        have hx1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
        have hy1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).2
        have hne_i : x.1 ≠ y.1 := fun hEq ↦ hxy <| by
          rcases x with ⟨ix, ux⟩; rcases y with ⟨iy, uy⟩
          dsimp at hEq; subst hEq
          have : Subsingleton (V ix) := Fintype.card_le_one_iff_subsingleton.mp hx1.le
          exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim ux uy))
        exact hg.one_le_add_of_isTwin (isTwin_singleton_parts V hne_i hx1 hy1 x.2 y.2)
    have h2_part : ∑ i ∈ S2_idx, ((Fintype.card (V i) : ℝ) / 2) ≤
        ∑ i ∈ S2_idx, ∑ u : V i, g ⟨i, u⟩ :=
      Finset.sum_le_sum fun i hi ↦ part_ge2_lb hg i (Finset.mem_filter.mp hi).2
    have htot_g : ∑ x : Σ i, V i, g x =
        (∑ i ∈ S1_idx, ∑ u : V i, g ⟨i, u⟩) + ∑ i ∈ S2_idx, ∑ u : V i, g ⟨i, u⟩ := by
      rw [Fintype.sum_sigma, hpart_idx, Finset.sum_union hdisj_idx]
    have htot_n : (Fintype.card (Σ i, V i) : ℝ) / 2 =
        (S1_idx.card : ℝ) / 2 + ∑ i ∈ S2_idx, ((Fintype.card (V i) : ℝ) / 2) := by
      have hc : Fintype.card (Σ i, V i) = ∑ i : ι, Fintype.card (V i) := Fintype.card_sigma
      rw [hc, hpart_idx, Finset.sum_union hdisj_idx]
      have hc1 : ∑ i ∈ S1_idx, Fintype.card (V i) = S1_idx.card := by
        have h1 : ∀ i ∈ S1_idx, Fintype.card (V i) = 1 := fun i hi ↦ (Finset.mem_filter.mp hi).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hc1, Nat.cast_add, Nat.cast_sum, add_div]
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    linarith

/-- For any complete $k$-partite graph $G = K_{a_1, \dots, a_k}$ ($k \ge 2$, nonempty parts) of
order $n = \sum_{i=1}^k a_i \ge 3$, $\mathrm{edim}_f(G) = (n - 1) / 2$ if $k = 2 \land s = 1$
($G \cong K_{1, n-1}$) and $n / 2$ otherwise. -/
theorem completeMultipartite_fractionalEdgeMetricDim_eq {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (hk : 2 ≤ Fintype.card ι)
    (hn : 3 ≤ Fintype.card (Σ i, V i)) :
    (completeMultipartiteGraph V).fractionalEdgeMetricDim =
      if Fintype.card ι = 2 ∧ singletonPartCount V = 1 then
        ((Fintype.card (Σ i, V i) : ℝ) - 1) / 2
      else (Fintype.card (Σ i, V i) : ℝ) / 2 := by
  classical
  let G := completeMultipartiteGraph V
  obtain ⟨hconn, hdist⟩ := completeMultipartite_connected_and_dist V hk
  by_cases hs1 : singletonPartCount V = 1
  · obtain ⟨i₀, hi₀_mem⟩ := Finset.card_eq_one.mp hs1
    have hi₀_in : i₀ ∈ Finset.univ.filter fun i : ι ↦ Fintype.card (V i) = 1 :=
      hi₀_mem.symm ▸ Finset.mem_singleton_self i₀
    have hi₀_card : Fintype.card (V i₀) = 1 := (Finset.mem_filter.mp hi₀_in).2
    have other_ge2 : ∀ i : ι, i ≠ i₀ → 2 ≤ Fintype.card (V i) := fun i hi_ne ↦ by
      have hpos : 1 ≤ Fintype.card (V i) := Fintype.card_pos
      by_contra hlt
      have hc1 : Fintype.card (V i) = 1 := by omega
      have hm : i ∈ Finset.univ.filter fun j : ι ↦ Fintype.card (V j) = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc1⟩
      rw [hi₀_mem, Finset.mem_singleton] at hm
      exact hi_ne hm
    have part_ge2_elb : ∀ {g : (Σ i, V i) → ℝ}, G.IsEdgeResolvingFun g → ∀ i : ι,
        2 ≤ Fintype.card (V i) → (Fintype.card (V i) : ℝ) / 2 ≤ ∑ u : V i, g ⟨i, u⟩ := by
      intro g hg i hi2
      have h := half_card_le_sum_of_forall_one_le_add (S := (Finset.univ : Finset (V i)))
        (by simpa using hi2) (g := fun u ↦ g ⟨i, u⟩) fun u _ v _ huv ↦
          obs_twin_d hconn hn (isTwin_same_part V huv) hg
      simpa using h
    by_cases hk2 : Fintype.card ι = 2
    · -- k = 2 and s = 1 (K_{1, n-1}): bipartite!
      simp only [hk2, hs1, and_self, ↓reduceIte]
      apply le_antisymm
      · have hbip : G.IsBipartite := by
          let eq2 : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hk2
          exact ⟨Coloring.mk (fun x ↦ eq2 x.1) fun hadj heq ↦ hadj (eq2.injective heq)⟩
        exact (Connected.fractionalEdgeMetricDim_le_fractionalMetricDim_of_isBipartite hconn
          hbip).trans_eq
          (by simp only [completeMultipartite_fractionalMetricDim_eq V hk, hs1, ↓reduceIte])
      · refine G.le_fractionalEdgeMetricDim_of_forall fun g hg ↦ ?_
        have hle_sum : ∑ i ∈ Finset.univ.erase i₀, ((Fintype.card (V i) : ℝ) / 2) ≤
            ∑ x : Σ i, V i, g x := by
          rw [Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          have h0 : 0 ≤ ∑ u : V i₀, g ⟨i₀, u⟩ := Finset.sum_nonneg fun u _ ↦ hg.nonneg ⟨i₀, u⟩
          have hrest := Finset.sum_le_sum fun i (hi : i ∈ Finset.univ.erase i₀) ↦
            part_ge2_elb hg i (other_ge2 i (Finset.mem_erase.mp hi).1)
          linarith
        have hcard_tot : (Fintype.card (Σ i, V i) : ℝ) - 1 =
            ∑ i ∈ Finset.univ.erase i₀, (Fintype.card (V i) : ℝ) := by
          have hc : Fintype.card (Σ i, V i) = ∑ i : ι, Fintype.card (V i) := Fintype.card_sigma
          have hcR : (Fintype.card (Σ i, V i) : ℝ) = ∑ i : ι, (Fintype.card (V i) : ℝ) := by
            exact_mod_cast hc
          rw [hcR, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀_card,
            Nat.cast_one]
          ring
        rw [sum_div_two] at hle_sum
        linarith
    · -- k ≥ 3 and s = 1: edim_f(G) = n / 2 (main.tex:900)!
      simp only [hk2, false_and, ↓reduceIte]
      apply le_antisymm G.fractionalEdgeMetricDim_le_half_card
      refine G.le_fractionalEdgeMetricDim_of_forall fun g hg ↦ ?_
      have hk3 : 2 < Fintype.card ι := by omega
      have herase_gt1 : 1 < (Finset.univ.erase i₀ : Finset ι).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]; omega
      obtain ⟨i₁, hi₁_m, i₂, hi₂_m, hi12⟩ := Finset.one_lt_card.mp herase_gt1
      have hi10 : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁_m).1
      have hi20 : i₂ ≠ i₀ := (Finset.mem_erase.mp hi₂_m).1
      obtain ⟨u₀⟩ := ‹∀ i, Nonempty (V i)› i₀
      obtain ⟨z₁⟩ := ‹∀ i, Nonempty (V i)› i₂
      let v : Σ i, V i := ⟨i₀, u₀⟩
      let z : Σ i, V i := ⟨i₂, z₁⟩
      -- For every x : V i₁, R_e{s(z, v), s(z, ⟨i₁, x⟩)} ⊆ {v, ⟨i₁, x⟩}!
      have per_x : ∀ x : V i₁, 1 ≤ g v + g ⟨i₁, x⟩ := fun x ↦ by
        let e₁ : G.edgeSet := ⟨s(z, v), hi20⟩
        let e₂ : G.edgeSet := ⟨s(z, ⟨i₁, x⟩), hi12.symm⟩
        have hvx : v ≠ ⟨i₁, x⟩ := fun h ↦ hi10.symm (Sigma.mk.inj h).1
        have he_ne : e₁ ≠ e₂ := fun hEq ↦ by
          have hm : v ∈ e₂.1 := by
            rw [← congrArg Subtype.val hEq]; exact Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp hm with h | h
          · exact hi20.symm (Sigma.mk.inj h).1
          · exact hvx h
        have hsub : G.edgeResolvingFinset e₁.1 e₂.1 ⊆ {v, ⟨i₁, x⟩} := by
          intro w hw
          rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
            hconn.mem_edgeResolvingSet_iff_dist] at hw
          dsimp only [e₁, e₂] at hw
          simp only [SimpleGraph.edgeDist_mk, hdist] at hw
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hwz : w = z
          · subst hwz; simp at hw
          · have hwv : w ≠ v := hnot.1
            have hwx : w ≠ ⟨i₁, x⟩ := hnot.2
            -- Notice w.1 ≠ i₀ because V i₀ has cardinality 1 (so w.1 = i₀ → w = v)!
            have hw_i0 : w.1 ≠ i₀ := fun h0 ↦ hwv <| by
              rcases w with ⟨iw, uw⟩
              dsimp at h0
              cases h0.symm
              have : Subsingleton (V i₀) := Fintype.card_le_one_iff_subsingleton.mp hi₀_card.le
              exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim uw u₀))
            simp only [hwz, hwv, hwx, ↓reduceIte] at hw
            dsimp [v, z] at hw
            simp only [hw_i0, not_false_eq_true, ↓reduceIte] at hw
            by_cases hw_i2 : w.1 = i₂
            · simp [hw_i2, hi12.symm] at hw
            · simp only [hw_i2, not_false_eq_true, ↓reduceIte] at hw
              split_ifs at hw <;> omega
        have hle := (hg.one_le_sum he_ne).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hg.nonneg u)
        rwa [Finset.sum_pair hvx] at hle
      -- Combine (1) ∑_{x : V i₁} (g v + g ⟨i₁, x⟩) ≥ α and (2) ∑_{x : V i₁} g ⟨i₁, x⟩ ≥ α / 2:
      let α : ℝ := (Fintype.card (V i₁) : ℝ)
      have hα2 : 2 ≤ Fintype.card (V i₁) := other_ge2 i₁ hi10
      have hα_pos : 0 < α := by dsimp [α]; exact_mod_cast (by omega : 0 < Fintype.card (V i₁))
      have hsum_1 : α ≤ α * g v + ∑ x : V i₁, g ⟨i₁, x⟩ := by
        have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ per_x x
        simpa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, α] using h
      have hsum_2 : α / 2 ≤ ∑ x : V i₁, g ⟨i₁, x⟩ := part_ge2_elb hg i₁ hα2
      have hcomb_01 : (1 + α) / 2 ≤ (∑ u : V i₀, g ⟨i₀, u⟩) + ∑ x : V i₁, g ⟨i₁, x⟩ := by
        have hv_sum : ∑ u : V i₀, g ⟨i₀, u⟩ = g v := by
          have hsub0 : Subsingleton (V i₀) := Fintype.card_le_one_iff_subsingleton.mp hi₀_card.le
          have huniv0 : (Finset.univ : Finset (V i₀)) = {u₀} := by
            ext u; simp [Subsingleton.elim u u₀]
          rw [huniv0, Finset.sum_singleton]
        rw [hv_sum]
        have hα_ge2 : (2 : ℝ) ≤ α := by dsimp [α]; exact_mod_cast hα2
        have hmul2 : (α - 1) * (α / 2) ≤ (α - 1) * ∑ x : V i₁, g ⟨i₁, x⟩ :=
          mul_le_mul_of_nonneg_left hsum_2 (by linarith)
        have htot_α : α * ((1 + α) / 2) ≤ α * (g v + ∑ x : V i₁, g ⟨i₁, x⟩) := by nlinarith
        exact le_of_mul_le_mul_left htot_α hα_pos
      -- Sum over remaining parts j ∈ (univ.erase i₀).erase i₁:
      let Rest := (Finset.univ.erase i₀).erase i₁
      have hrest_lb : ∑ j ∈ Rest, ((Fintype.card (V j) : ℝ) / 2) ≤
          ∑ j ∈ Rest, ∑ u : V j, g ⟨j, u⟩ :=
        Finset.sum_le_sum fun j hj ↦
          part_ge2_elb hg j (other_ge2 j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1)
      have htot_g : ∑ w : Σ i, V i, g w =
          (∑ u : V i₀, g ⟨i₀, u⟩) + (∑ x : V i₁, g ⟨i₁, x⟩) +
          ∑ j ∈ Rest, ∑ u : V j, g ⟨j, u⟩ := by
        rw [Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_m, add_assoc]
      have htot_n : (Fintype.card (Σ i, V i) : ℝ) / 2 =
          (1 + α) / 2 + ∑ j ∈ Rest, ((Fintype.card (V j) : ℝ) / 2) := by
        have hc : Fintype.card (Σ i, V i) = ∑ i : ι, Fintype.card (V i) := Fintype.card_sigma
        have hcR : (Fintype.card (Σ i, V i) : ℝ) = ∑ i : ι, (Fintype.card (V i) : ℝ) := by
          exact_mod_cast hc
        rw [hcR, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_m, hi₀_card, Nat.cast_one,
          sum_div_two]
        dsimp [α, Rest]
        ring
      linarith
  · -- s ≠ 1: dim_f(G) = n / 2 implies edim_f(G) = n / 2 by Theorem 2.16(a)!
    simp only [hs1, and_false, ↓reduceIte]
    have hdf : G.fractionalMetricDim = (Fintype.card (Σ i, V i) : ℝ) / 2 := by
      simp only [G, completeMultipartite_fractionalMetricDim_eq V hk, hs1, ↓reduceIte]
    exact edim_frac_eq_half_card_of_dim_frac_eq_half_card hconn hn hdf

/-- Comparison of $\dim_f(G)$ and $\mathrm{edim}_f(G)$ on complete $k$-partite graphs ($k \ge 2$,
$n \ge 3$): $\dim_f(G) \le \mathrm{edim}_f(G)$, with strict inequality if and only if $k \ge 3$ and
$s = 1$. -/
theorem completeMultipartite_dim_frac_le_and_lt_iff {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (hk : 2 ≤ Fintype.card ι)
    (hn : 3 ≤ Fintype.card (Σ i, V i)) :
    (completeMultipartiteGraph V).fractionalMetricDim ≤
      (completeMultipartiteGraph V).fractionalEdgeMetricDim ∧
    ((completeMultipartiteGraph V).fractionalMetricDim <
      (completeMultipartiteGraph V).fractionalEdgeMetricDim ↔
        3 ≤ Fintype.card ι ∧ singletonPartCount V = 1) := by
  rw [completeMultipartite_fractionalMetricDim_eq V hk,
    completeMultipartite_fractionalEdgeMetricDim_eq V hk hn]
  by_cases hs1 : singletonPartCount V = 1
  · by_cases hk2 : Fintype.card ι = 2
    · simp [hs1, hk2]
    · have hk3 : 3 ≤ Fintype.card ι := by omega
      simp only [hs1, hk2, false_and, ↓reduceIte, hk3, and_self, iff_true]
      constructor <;> linarith
  · simp [hs1]

end CompleteMultipartite

/-! ### 5. Grid Graphs $P_s \square P_t$ ($s, t \ge 2$) -/

section Grids

private lemma pathGraph_dist_eq {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).Connected ∧
      ∀ i j : Fin n, (pathGraph n).dist i j = max i.1 j.1 - min i.1 j.1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let D : Fin n → Fin n → ℕ := fun i j ↦ max i.1 j.1 - min i.1 j.1
  refine connected_and_dist_eq_of_step (pathGraph n) D (fun v ↦ by simp [D]) ?_ ?_
  · intro i j hij
    have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    by_cases hlt : i.1 < j.1
    · refine ⟨⟨i.1 + 1, by have := j.2; omega⟩, pathGraph_adj.mpr (Or.inl rfl), ?_⟩
      dsimp [D]; omega
    · refine ⟨⟨i.1 - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by dsimp; omega)), ?_⟩
      dsimp [D]; omega
  · intro i w j hadj
    rw [pathGraph_adj] at hadj
    dsimp [D]
    omega

private lemma gridGraph_connected_and_dist {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (pathGraph s □ pathGraph t).Connected ∧
      ∀ u v : Fin s × Fin t, (pathGraph s □ pathGraph t).dist u v =
        (max u.1.1 v.1.1 - min u.1.1 v.1.1) + (max u.2.1 v.2.1 - min u.2.1 v.2.1) := by
  have : Nonempty (Fin s × Fin t) := ⟨(⟨0, hs⟩, ⟨0, ht⟩)⟩
  let D : Fin s × Fin t → Fin s × Fin t → ℕ := fun u v ↦
    (max u.1.1 v.1.1 - min u.1.1 v.1.1) + (max u.2.1 v.2.1 - min u.2.1 v.2.1)
  refine connected_and_dist_eq_of_step (pathGraph s □ pathGraph t) D
    (fun v ↦ by simp [D]) ?_ ?_
  · intro u v huv
    by_cases h1 : u.1 ≠ v.1
    · obtain ⟨w₁, hw₁_adj, hw₁_d⟩ : ∃ w₁ : Fin s, (pathGraph s).Adj u.1 w₁ ∧
          max u.1.1 v.1.1 - min u.1.1 v.1.1 = (max w₁.1 v.1.1 - min w₁.1 v.1.1) + 1 := by
        have hne := Fin.val_ne_of_ne h1
        by_cases hlt : u.1.1 < v.1.1
        · exact ⟨⟨u.1.1 + 1, by have := v.1.2; omega⟩, pathGraph_adj.mpr (Or.inl rfl),
            by dsimp; omega⟩
        · exact ⟨⟨u.1.1 - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by dsimp; omega)),
            by dsimp; omega⟩
      exact ⟨(w₁, u.2), boxProd_adj.mpr (Or.inl ⟨hw₁_adj, rfl⟩), by dsimp [D]; omega⟩
    · push Not at h1
      have h2 : u.2 ≠ v.2 := fun h2 ↦ huv (Prod.ext h1 h2)
      obtain ⟨w₂, hw₂_adj, hw₂_d⟩ : ∃ w₂ : Fin t, (pathGraph t).Adj u.2 w₂ ∧
          max u.2.1 v.2.1 - min u.2.1 v.2.1 = (max w₂.1 v.2.1 - min w₂.1 v.2.1) + 1 := by
        have hne := Fin.val_ne_of_ne h2
        by_cases hlt : u.2.1 < v.2.1
        · exact ⟨⟨u.2.1 + 1, by have := v.2.2; omega⟩, pathGraph_adj.mpr (Or.inl rfl),
            by dsimp; omega⟩
        · exact ⟨⟨u.2.1 - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by dsimp; omega)),
            by dsimp; omega⟩
      exact ⟨(u.1, w₂), boxProd_adj.mpr (Or.inr ⟨hw₂_adj, rfl⟩), by dsimp [D]; omega⟩
  · intro u w v hadj
    rw [boxProd_adj] at hadj
    dsimp [D]
    rcases hadj with ⟨ha1, heq2⟩ | ⟨ha2, heq1⟩
    · rw [pathGraph_adj] at ha1; rw [heq2]; omega
    · rw [pathGraph_adj] at ha2; rw [heq1]; omega

private lemma gridGraph_isBipartite (s t : ℕ) : (pathGraph s □ pathGraph t).IsBipartite := by
  refine ⟨Coloring.mk
    (fun p : Fin s × Fin t ↦ (⟨(p.1.1 + p.2.1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
  intro x y hadj heq
  have hmod : (x.1.1 + x.2.1) % 2 = (y.1.1 + y.2.1) % 2 := congrArg Fin.val heq
  rw [boxProd_adj] at hadj
  rcases hadj with ⟨ha1, h2⟩ | ⟨ha2, h1⟩
  · rw [pathGraph_adj] at ha1; rw [h2] at hmod; omega
  · rw [pathGraph_adj] at ha2; rw [h1] at hmod; omega

private lemma gridGraph_metricDim_le_two {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (pathGraph s □ pathGraph t).metricDim ≤ 2 := by
  classical
  obtain ⟨hconn, hdist⟩ := gridGraph_connected_and_dist (by omega : 1 ≤ s) (by omega : 1 ≤ t)
  let c₀ : Fin s × Fin t := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c₁ : Fin s × Fin t := (⟨0, by omega⟩, ⟨t - 1, by omega⟩)
  let B : Finset (Fin s × Fin t) := {c₀, c₁}
  have hgen : (pathGraph s □ pathGraph t).IsMetricGenerator (B : Set (Fin s × Fin t)) := by
    rw [hconn.isMetricGenerator_iff_dist]
    intro x y hxy
    by_contra hnot
    push Not at hnot
    have h0 := hnot c₀ (Finset.mem_insert_self _ _)
    have h1 := hnot c₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hdist, hdist] at h0 h1
    dsimp [c₀, c₁] at h0 h1
    have := x.1.2; have := x.2.2; have := y.1.2; have := y.2.2
    have hne : x.1.1 ≠ y.1.1 ∨ x.2.1 ≠ y.2.1 := by
      by_contra hEq; push Not at hEq
      exact hxy (Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2))
    omega
  exact ((pathGraph s □ pathGraph t).metricDim_le_of_isMetricGenerator hgen).trans
    Finset.card_le_two

private lemma two_le_gridGraph_fractionalEdgeMetricDim {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    2 ≤ (pathGraph s □ pathGraph t).fractionalEdgeMetricDim := by
  classical
  let G := pathGraph s □ pathGraph t
  obtain ⟨hconn, hdist⟩ := gridGraph_connected_and_dist (by omega : 1 ≤ s) (by omega : 1 ≤ t)
  refine G.le_fractionalEdgeMetricDim_of_forall fun g hg ↦ ?_
  -- Four corner edge pairs (main.tex:915):
  let s0 : Fin s := ⟨0, by omega⟩
  let s1 : Fin s := ⟨1, by omega⟩
  let sm2 : Fin s := ⟨s - 2, by omega⟩
  let sm1 : Fin s := ⟨s - 1, by omega⟩
  let t0 : Fin t := ⟨0, by omega⟩
  let t1 : Fin t := ⟨1, by omega⟩
  let tm2 : Fin t := ⟨t - 2, by omega⟩
  let tm1 : Fin t := ⟨t - 1, by omega⟩
  -- Corner (1): (0, 0)
  let e1a : G.edgeSet :=
    ⟨s((s0, t0), (s1, t0)), boxProd_adj.mpr (Or.inl ⟨pathGraph_adj.mpr (Or.inl rfl), rfl⟩)⟩
  let e1b : G.edgeSet :=
    ⟨s((s0, t0), (s0, t1)), boxProd_adj.mpr (Or.inr ⟨pathGraph_adj.mpr (Or.inl rfl), rfl⟩)⟩
  -- Corner (2): (0, t - 1)
  let e2a : G.edgeSet :=
    ⟨s((s0, tm1), (s1, tm1)), boxProd_adj.mpr (Or.inl ⟨pathGraph_adj.mpr (Or.inl rfl), rfl⟩)⟩
  let e2b : G.edgeSet := ⟨s((s0, tm1), (s0, tm2)),
    boxProd_adj.mpr (Or.inr ⟨pathGraph_adj.mpr (Or.inr (by dsimp [tm1, tm2]; omega)), rfl⟩)⟩
  -- Corner (3): (s - 1, 0)
  let e3a : G.edgeSet := ⟨s((sm1, t0), (sm2, t0)),
    boxProd_adj.mpr (Or.inl ⟨pathGraph_adj.mpr (Or.inr (by dsimp [sm1, sm2]; omega)), rfl⟩)⟩
  let e3b : G.edgeSet :=
    ⟨s((sm1, t0), (sm1, t1)), boxProd_adj.mpr (Or.inr ⟨pathGraph_adj.mpr (Or.inl rfl), rfl⟩)⟩
  -- Corner (4): (s - 1, t - 1)
  let e4a : G.edgeSet := ⟨s((sm1, tm1), (sm2, tm1)),
    boxProd_adj.mpr (Or.inl ⟨pathGraph_adj.mpr (Or.inr (by dsimp [sm1, sm2]; omega)), rfl⟩)⟩
  let e4b : G.edgeSet := ⟨s((sm1, tm1), (sm1, tm2)),
    boxProd_adj.mpr (Or.inr ⟨pathGraph_adj.mpr (Or.inr (by dsimp [tm1, tm2]; omega)), rfl⟩)⟩
  have mk_ne : ∀ {p q r : Fin s × Fin t} (ea eb : G.edgeSet),
      ea.1 = s(p, q) → eb.1 = s(p, r) → q ≠ r → ea ≠ eb := by
    intro p q r ea eb ha hb hqr hEq
    have hm : q ∈ eb.1 := by rw [← congrArg Subtype.val hEq, ha]; exact Sym2.mem_mk_right _ _
    rw [hb] at hm
    rcases Sym2.mem_iff.mp hm with hqp | hqr'
    · have : ea.1 = s(q, q) := by rw [ha, hqp]
      have hadj := ea.2; rw [this] at hadj; exact G.loopless.irrefl q hadj
    · exact hqr hqr'
  have hne1 : e1a ≠ e1b := mk_ne e1a e1b rfl rfl (fun h ↦ by
    have := congrArg (fun p ↦ p.1.1) h; dsimp [s1, s0] at this; omega)
  have hne2 : e2a ≠ e2b := mk_ne e2a e2b rfl rfl (fun h ↦ by
    have := congrArg (fun p ↦ p.1.1) h; dsimp [s1, s0] at this; omega)
  have hne3 : e3a ≠ e3b := mk_ne e3a e3b rfl rfl (fun h ↦ by
    have := congrArg (fun p ↦ p.1.1) h; dsimp [sm2, sm1] at this; omega)
  have hne4 : e4a ≠ e4b := mk_ne e4a e4b rfl rfl (fun h ↦ by
    have := congrArg (fun p ↦ p.1.1) h; dsimp [sm2, sm1] at this; omega)
  let R1 : Finset (Fin s × Fin t) :=
    Finset.univ.filter fun p ↦ (0 < p.1.1 ∧ p.2.1 = 0) ∨ (p.1.1 = 0 ∧ 0 < p.2.1)
  let R2 : Finset (Fin s × Fin t) :=
    Finset.univ.filter fun p ↦ (0 < p.1.1 ∧ p.2.1 = t - 1) ∨ (p.1.1 = 0 ∧ p.2.1 < t - 1)
  let R3 : Finset (Fin s × Fin t) :=
    Finset.univ.filter fun p ↦ (p.1.1 < s - 1 ∧ p.2.1 = 0) ∨ (p.1.1 = s - 1 ∧ 0 < p.2.1)
  let R4 : Finset (Fin s × Fin t) :=
    Finset.univ.filter fun p ↦ (p.1.1 < s - 1 ∧ p.2.1 = t - 1) ∨ (p.1.1 = s - 1 ∧ p.2.1 < t - 1)
  have hsub1 : G.edgeResolvingFinset e1a.1 e1b.1 ⊆ R1 := by
    intro p hp
    rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
      hconn.mem_edgeResolvingSet_iff_dist] at hp
    dsimp only [e1a, e1b] at hp
    simp only [SimpleGraph.edgeDist_mk, hdist] at hp
    dsimp [s0, s1, t0, t1] at hp
    rw [Finset.mem_filter]
    have := p.1.2; have := p.2.2
    exact ⟨Finset.mem_univ p, by omega⟩
  have hsub2 : G.edgeResolvingFinset e2a.1 e2b.1 ⊆ R2 := by
    intro p hp
    rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
      hconn.mem_edgeResolvingSet_iff_dist] at hp
    dsimp only [e2a, e2b] at hp
    simp only [SimpleGraph.edgeDist_mk, hdist] at hp
    dsimp [s0, s1, tm1, tm2] at hp
    rw [Finset.mem_filter]
    have := p.1.2; have := p.2.2
    exact ⟨Finset.mem_univ p, by omega⟩
  have hsub3 : G.edgeResolvingFinset e3a.1 e3b.1 ⊆ R3 := by
    intro p hp
    rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
      hconn.mem_edgeResolvingSet_iff_dist] at hp
    dsimp only [e3a, e3b] at hp
    simp only [SimpleGraph.edgeDist_mk, hdist] at hp
    dsimp [sm1, sm2, t0, t1] at hp
    rw [Finset.mem_filter]
    have := p.1.2; have := p.2.2
    exact ⟨Finset.mem_univ p, by omega⟩
  have hsub4 : G.edgeResolvingFinset e4a.1 e4b.1 ⊆ R4 := by
    intro p hp
    rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
      hconn.mem_edgeResolvingSet_iff_dist] at hp
    dsimp only [e4a, e4b] at hp
    simp only [SimpleGraph.edgeDist_mk, hdist] at hp
    dsimp [sm1, sm2, tm1, tm2] at hp
    rw [Finset.mem_filter]
    have := p.1.2; have := p.2.2
    exact ⟨Finset.mem_univ p, by omega⟩
  have h1 := (hg.one_le_sum hne1).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun p _ _ ↦ hg.nonneg p)
  have h2 := (hg.one_le_sum hne2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun p _ _ ↦ hg.nonneg p)
  have h3 := (hg.one_le_sum hne3).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun p _ _ ↦ hg.nonneg p)
  have h4 := (hg.one_le_sum hne4).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub4 fun p _ _ ↦ hg.nonneg p)
  -- Pointwise at each vertex p, at most 2 of R1, R2, R3, R4 contain p!
  have pt_le : ∀ p : Fin s × Fin t,
      (if p ∈ R1 then g p else 0) + (if p ∈ R2 then g p else 0) +
      (if p ∈ R3 then g p else 0) + (if p ∈ R4 then g p else 0) ≤ 2 * g p := by
    intro p
    have hgp := hg.nonneg p
    have c_le2 : (if p ∈ R1 then (1 : ℕ) else 0) + (if p ∈ R2 then 1 else 0) +
        (if p ∈ R3 then 1 else 0) + (if p ∈ R4 then 1 else 0) ≤ 2 := by
      simp only [R1, R2, R3, R4, Finset.mem_filter, Finset.mem_univ, true_and]
      have := p.1.2; have := p.2.2
      split_ifs <;> omega
    have hcast : ((if p ∈ R1 then (1 : ℝ) else 0) + (if p ∈ R2 then 1 else 0) +
        (if p ∈ R3 then 1 else 0) + (if p ∈ R4 then 1 else 0)) ≤ 2 := by
      exact_mod_cast c_le2
    have hmul := mul_le_mul_of_nonneg_right hcast hgp
    have hlhs : ((if p ∈ R1 then (1 : ℝ) else 0) + (if p ∈ R2 then 1 else 0) +
        (if p ∈ R3 then 1 else 0) + (if p ∈ R4 then 1 else 0)) * g p =
        (if p ∈ R1 then g p else 0) + (if p ∈ R2 then g p else 0) +
        (if p ∈ R3 then g p else 0) + (if p ∈ R4 then g p else 0) := by
      split_ifs <;> ring
    linarith
  have sum_R : ∀ R : Finset (Fin s × Fin t),
      ∑ p ∈ R, g p = ∑ p : Fin s × Fin t, if p ∈ R then g p else 0 := fun R ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [sum_R R1] at h1
  rw [sum_R R2] at h2
  rw [sum_R R3] at h3
  rw [sum_R R4] at h4
  have hsum_pt := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ pt_le p
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
  linarith

/-- For $s, t \ge 2$, $\dim_f(P_s \square P_t) = 2$. -/
theorem gridGraph_fractionalMetricDim_eq {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (pathGraph s □ pathGraph t).fractionalMetricDim = 2 := by
  obtain ⟨hconn, _⟩ := gridGraph_connected_and_dist (by omega : 1 ≤ s) (by omega : 1 ≤ t)
  refine le_antisymm ?_ ?_
  · exact (obs_frac_a _).trans (by exact_mod_cast gridGraph_metricDim_le_two hs ht)
  · exact (two_le_gridGraph_fractionalEdgeMetricDim hs ht).trans
      (Connected.fractionalEdgeMetricDim_le_fractionalMetricDim_of_isBipartite hconn
        (gridGraph_isBipartite s t))

/-- For $s, t \ge 2$, $\mathrm{edim}(P_s \square P_t) = 2$. -/
theorem gridGraph_edgeMetricDim_eq {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (pathGraph s □ pathGraph t).edgeMetricDim = 2 := by
  obtain ⟨hconn, _⟩ := gridGraph_connected_and_dist (by omega : 1 ≤ s) (by omega : 1 ≤ t)
  refine le_antisymm ?_ ?_
  · exact (hconn.edgeMetricDim_le_metricDim_of_isBipartite (gridGraph_isBipartite s t)).trans
      (gridGraph_metricDim_le_two hs ht)
  · have h2 : (2 : ℝ) ≤ ((pathGraph s □ pathGraph t).edgeMetricDim : ℝ) :=
      (two_le_gridGraph_fractionalEdgeMetricDim hs ht).trans (obs_frac_b _)
    exact_mod_cast h2

/-- For $s, t \ge 2$, $\mathrm{edim}_f(P_s \square P_t) = 2$. -/
theorem gridGraph_fractionalEdgeMetricDim_eq {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (pathGraph s □ pathGraph t).fractionalEdgeMetricDim = 2 := by
  refine le_antisymm ?_ (two_le_gridGraph_fractionalEdgeMetricDim hs ht)
  exact (obs_frac_b _).trans_eq (by rw [gridGraph_edgeMetricDim_eq hs ht]; norm_num)

end Grids

end Papers.arxiv_2103_07375

end
