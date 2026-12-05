module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Sharp bounds on
   the zeroth-order general Randić index of trees in terms of domination number",
   arXiv:2103.15288v1, https://arxiv.org/abs/2103.15288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15288.SubdividedStarConstruction

/-!
# Subdivided-Star Bounds on the Zeroth-Order General Randić Index (`arXiv:2103.15288v1`)

Formalization (under standard Lean axioms) of Section 3 Theorem 3.3 (``) and
Section 4 Theorem 4.2 (``) of Chang Liu and Jianping Li, *Sharp bounds on the
zeroth-order general Randić index of trees in terms of domination number*
(`Zeroth-order.tex`, `arXiv:2103.15288v1`), establishing sharp
lower bounds for $0 < \alpha < 1$ and sharp upper bounds for $\alpha \in (-\infty, 0) \cup
(1, \infty)$ on $^0R_\alpha(T)$ in terms of order $n$ and domination number $\gamma$, with
equality if and only if $T \in \mathcal{F}_3(n, \gamma)$.

## Main declarations

- **Section 3 Theorem 3.3 (``, $0 < \alpha < 1$)**:
  - `Papers.arxiv_2103_15288.boundF3_le_genZerothOrderRandicIndex`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF3_iff`.
- **Section 4 Theorem 4.2 (``, $\alpha < 0 \lor 1 < \alpha$)**:
  - `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_le_boundF3_of_compl`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF3_iff_of_compl`.
- Re-exports the canonical subdivided-star construction and concrete witnesses from
  `Papers.arxiv_2103_15288.SubdividedStarConstruction`.

## Source correspondence

- `Zeroth-order.tex` (`arXiv:2103.15288v1`):
  - Section 3, Theorem 3.3 (``, lines 493–527):
    `boundF3_le_genZerothOrderRandicIndex`, `genZerothOrderRandicIndex_eq_boundF3_iff`.
  - Section 4, Theorem 4.2 (``, lines 553–561):
    `genZerothOrderRandicIndex_le_boundF3_of_compl`,
    `genZerothOrderRandicIndex_eq_boundF3_iff_of_compl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_15288

open SimpleGraph
open scoped Finset

/-! ### 1. Combinatorial Leaf-Deletion and Extremal Characterization Helpers -/

private lemma card_subtype_ne_eq {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private lemma genZerothOrderRandicIndex_deleteVertex_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₁ v₂ : V} (hdeg₁ : G.degree v₁ = 1)
    (hv₁₂ : G.Adj v₁ v₂) (α : ℝ) :
    G.genZerothOrderRandicIndex α =
      (G.deleteVertex v₁).genZerothOrderRandicIndex α -
        ((G.degree v₂ - 1 : ℕ) : ℝ) ^ α + (G.degree v₂ : ℝ) ^ α + 1 := by
  let T₁ := G.deleteVertex v₁
  let v₂' : {x : V // x ≠ v₁} := ⟨v₂, hv₁₂.ne'⟩
  obtain ⟨hd₂, hd_ne⟩ := G.degree_deleteVertex_of_degree_eq_one hdeg₁ hv₁₂
  have hv₂_mem : v₂ ∈ (Finset.univ : Finset V).erase v₁ :=
    Finset.mem_erase.mpr ⟨hv₁₂.ne', Finset.mem_univ v₂⟩
  have hG_sum : G.genZerothOrderRandicIndex α =
      (G.degree v₁ : ℝ) ^ α + ((G.degree v₂ : ℝ) ^ α +
        ∑ v ∈ ((Finset.univ : Finset V).erase v₁).erase v₂, (G.degree v : ℝ) ^ α) := by
    rw [genZerothOrderRandicIndex_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₁),
      ← Finset.add_sum_erase _ _ hv₂_mem]
  have hT_sum : T₁.genZerothOrderRandicIndex α =
      (T₁.degree v₂' : ℝ) ^ α +
        ∑ x ∈ (Finset.univ : Finset {x : V // x ≠ v₁}).erase v₂', (T₁.degree x : ℝ) ^ α := by
    rw [genZerothOrderRandicIndex_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₂')]
  have hrest :
      ∑ x ∈ (Finset.univ : Finset {x : V // x ≠ v₁}).erase v₂', (T₁.degree x : ℝ) ^ α =
        ∑ v ∈ ((Finset.univ : Finset V).erase v₁).erase v₂, (G.degree v : ℝ) ^ α := by
    refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
    · intro x hx
      have hxv₂ : x.1 ≠ v₂ := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      exact Finset.mem_erase.mpr ⟨hxv₂, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro v hv
      obtain ⟨hvv₂, hvv₁⟩ := Finset.mem_erase.mp hv
      exact ⟨⟨v, (Finset.mem_erase.mp hvv₁).1⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ hvv₂ (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
    · intro x hx
      have hxv₂ : x.1 ≠ v₂ := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      rw [hd_ne x.1 x.2 hxv₂]
  rw [hG_sum, hT_sum, hrest, hdeg₁, hd₂, Nat.cast_one, Real.one_rpow]
  ring

private lemma inTreeFamilyF3_of_degree_le_two_of_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hT : G.IsTree) (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (hcard : Fintype.card V = n)
    (hdom : G.dominationNumber = γ) (hdeg : ∀ v : V, G.degree v ≤ 2) :
    InTreeFamilyF3 G n γ := by
  have hiso := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
  rw [hcard] at hiso
  obtain ⟨iso⟩ := hiso
  have hγ : γ = (n + 2) / 3 := by
    rw [← hdom, iso.dominationNumber_eq, dominationNumber_pathGraph]
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl <;> subst hγ
  · exact (inTreeFamilyF3_congr iso 2 1).mpr inTreeFamilyF3_pathGraph_two
  · exact (inTreeFamilyF3_congr iso 3 1).mpr inTreeFamilyF3_pathGraph_three
  · exact (inTreeFamilyF3_congr iso 4 2).mpr inTreeFamilyF3_pathGraph_four

private lemma path_diff_eq_of_ge_five {n γ : ℕ} (hn5 : 5 ≤ n) (hγ : γ = (n + 2) / 3) (α : ℝ) :
    ((n : ℝ) - 2) * (2 : ℝ) ^ α + 2 - boundF3 n γ α =
      ((n - γ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ α -
        (((n - γ : ℕ) : ℝ) ^ α + ((n - γ - 2 : ℕ) : ℝ)) := by
  rw [boundF3_def]
  have hc1 : ((n - γ : ℕ) : ℝ) = (n : ℝ) - (γ : ℝ) := Nat.cast_sub (by omega)
  have hc2 : ((γ - 1 : ℕ) : ℝ) = (γ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc3 : ((n - γ - 1 : ℕ) : ℝ) = (n : ℝ) - (γ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), hc1, Nat.cast_one]
  have hc4 : ((n - γ - 2 : ℕ) : ℝ) = (n : ℝ) - (γ : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), hc1, Nat.cast_ofNat]
  rw [hc2, hc3, hc4]
  simp only [hc1]
  ring

private lemma inTreeFamilyF3_of_dominationNumber_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hT : G.IsTree) (hn : 2 ≤ n) (hcard : Fintype.card V = n)
    (hdom : G.dominationNumber = 1) :
    InTreeFamilyF3 G n 1 := by
  classical
  obtain ⟨D, hD_dom, hD_card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [hdom] at hD_card
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hD_card
  have hadj_c : ∀ u : V, u ≠ c → G.Adj c u := fun u huc ↦ by
    obtain ⟨z, hz, huz⟩ := hD_dom u (by simp [huc])
    rw [Finset.mem_coe, Finset.mem_singleton] at hz
    exact (hz ▸ huz).symm
  have hnbr_c : G.neighborFinset c = Finset.univ.erase c := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.ne', hadj_c u⟩
  have hdeg_c : G.degree c = n - 1 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr_c,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard]
  have hdeg_ge : ∀ v : V, 1 ≤ G.degree v := hT.one_le_degree (hcard ▸ hn)
  have hsum_deg : ∑ v : V, G.degree v = 2 * (n - 1) := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 := hT.card_edgeFinset
    omega
  have herase_sum : ∑ u ∈ Finset.univ.erase c, G.degree u = n - 1 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ c)
    omega
  have hdeg_leaf : ∀ u : V, u ≠ c → G.degree u = 1 := fun u huc ↦ by
    have hmem : u ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩
    have hsub_sum : ∑ v ∈ Finset.univ.erase c, (G.degree v - 1) = 0 := by
      have hadd : ∑ v ∈ Finset.univ.erase c, ((G.degree v - 1) + 1) =
          ∑ v ∈ Finset.univ.erase c, G.degree v :=
        Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdeg_ge v)
      rw [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard, smul_eq_mul,
        mul_one, herase_sum] at hadd
      omega
    have h0 := Finset.sum_eq_zero_iff.mp hsub_sum u hmem
    have := hdeg_ge u
    omega
  rw [inTreeFamilyF3_iff]
  refine ⟨hT, hn, hcard, hdom, c, hdeg_c, fun u hadj ↦ Or.inl (hdeg_leaf u hadj.ne'), ?_, ?_⟩
  · have hemp : (Finset.univ.filter fun u : V ↦ G.Adj c u ∧ G.degree u = 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ ⟨hadj, hd2⟩
      have := hdeg_leaf u hadj.ne'; omega
    rw [hemp, Finset.card_empty]
  · have heq : (Finset.univ.filter fun u : V ↦ G.Adj c u ∧ G.degree u = 1) =
        G.neighborFinset c := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hdeg_leaf u h.ne'⟩⟩
    rw [heq, G.card_neighborFinset_eq_degree, hdeg_c]
    omega

private lemma boundF3_case1_diff {n γ d : ℕ} (hn4 : 4 ≤ n) (hγ2 : 2 ≤ γ) (h2γ : 2 * γ ≤ n - 1)
    (hd2 : 2 ≤ d) (α : ℝ) :
    (boundF3 (n - 1) γ α - ((d - 1 : ℕ) : ℝ) ^ α + (d : ℝ) ^ α + 1) - boundF3 n γ α =
      (((d - 1 + 1 : ℕ) : ℝ) ^ α - ((d - 1 : ℕ) : ℝ) ^ α) -
        (((n - γ - 1 + 1 : ℕ) : ℝ) ^ α - ((n - γ - 1 : ℕ) : ℝ) ^ α) := by
  rw [boundF3_def, boundF3_def]
  have hn1 : n - 1 - γ = n - γ - 1 := by omega
  have hn2 : n - γ - 1 + 1 = n - γ := by omega
  have hd1 : d - 1 + 1 = d := by omega
  have hc : ((n - γ - 1 : ℕ) : ℝ) = ((n - γ : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hn1, hn2, hd1]
  linear_combination hc

private lemma boundF3_case2_eq {n γ : ℕ} (hn4 : 4 ≤ n) (hγ2 : 2 ≤ γ) (h2γ : 2 * γ ≤ n) (α : ℝ) :
    boundF3 n γ α = boundF3 (n - 1) (γ - 1) α + (2 : ℝ) ^ α := by
  rw [boundF3_def, boundF3_def]
  have hsub : n - 1 - (γ - 1) = n - γ := by omega
  have hc : ((γ - 1 - 1 : ℕ) : ℝ) = ((γ - 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub, hc]
  ring

private lemma case1_inTreeFamilyF3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hT : G.IsTree) (hn4 : 4 ≤ n) (hγ2 : 2 ≤ γ) (hcard : Fintype.card V = n)
    (hdom : G.dominationNumber = γ) {v₁ v₂ v₃ : V}
    (hv₁₂ : G.Adj v₁ v₂) (hv₂₃ : G.Adj v₂ v₃) (hv₁₃ : v₁ ≠ v₃)
    (hdeg₁ : G.degree v₁ = 1)
    (hleaf₂ : ∀ w : V, G.Adj v₂ w → w ≠ v₃ → G.degree w = 1)
    (hdeg₂_eq : G.degree v₂ = n - γ)
    (hF3_T1 : InTreeFamilyF3 (G.deleteVertex v₁) (n - 1) γ) :
    InTreeFamilyF3 G n γ := by
  let T₁ := G.deleteVertex v₁
  let v₂' : {x : V // x ≠ v₁} := ⟨v₂, hv₁₂.ne'⟩
  let v₃' : {x : V // x ≠ v₁} := ⟨v₃, hv₁₃.symm⟩
  obtain ⟨hd₂', hd_ne⟩ := G.degree_deleteVertex_of_degree_eq_one hdeg₁ hv₁₂
  have h2γ_T1 : 2 * γ ≤ n - 1 := by
    have hF := hF3_T1
    rw [inTreeFamilyF3_iff] at hF
    rcases hF with ⟨hT₁, _, hcard₁, hdom₁, _⟩
    have hle := hT₁.two_mul_dominationNumber_le_card (by omega)
    rw [hcard₁, hdom₁] at hle
    exact hle
  have hγ_eq2 : γ = 2 := by
    by_contra hγ_ne2
    have hγ3 : 3 ≤ γ := by omega
    obtain ⟨_, ⟨e⟩⟩ :=
      (inTreeFamilyF3_iff_iso_subdividedStarGraph (by omega) (by omega) h2γ_T1).mp hF3_T1
    have hdeg_ev2 : (subdividedStarGraph (n - 1) γ).degree (e v₂') = n - γ - 1 := by
      rw [e.degree_eq v₂', hd₂', hdeg₂_eq]
    have hev2_zero : (e v₂').1 = 0 := by
      rw [degree_subdividedStarGraph (by omega) (by omega) h2γ_T1] at hdeg_ev2
      by_contra hne0
      simp only [hne0, ↓reduceIte] at hdeg_ev2
      split_ifs at hdeg_ev2 <;> omega
    have hev2 : e v₂' = ⟨0, by omega⟩ := Fin.ext hev2_zero
    let a₁ : Fin (n - 1) := ⟨1, by omega⟩
    let a₂ : Fin (n - 1) := ⟨2, by omega⟩
    have ha_ne : e.symm a₁ ≠ e.symm a₂ := fun h ↦ by
      have hval := congrArg Fin.val (e.symm.injective h); dsimp [a₁, a₂] at hval; omega
    obtain ⟨a, ha_or, ha_ne_v3⟩ : ∃ a : Fin (n - 1), (a = a₁ ∨ a = a₂) ∧ e.symm a ≠ v₃' := by
      by_cases h1 : e.symm a₁ = v₃'
      · exact ⟨a₂, Or.inr rfl, fun h2 ↦ ha_ne (h1.trans h2.symm)⟩
      · exact ⟨a₁, Or.inl rfl, h1⟩
    have hadj_sub : (subdividedStarGraph (n - 1) γ).Adj (e v₂') a := by
      rw [hev2, subdividedStarGraph_adj]
      rcases ha_or with rfl | rfl
      · exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [a₁] at hv; omega,
          Or.inl ⟨rfl, le_rfl, by dsimp [a₁]; omega⟩⟩
      · exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [a₂] at hv; omega,
          Or.inl ⟨rfl, by dsimp [a₂]; omega, by dsimp [a₂]; omega⟩⟩
    have hdeg_a : (subdividedStarGraph (n - 1) γ).degree a = 2 := by
      rw [degree_subdividedStarGraph (by omega) (by omega) h2γ_T1]
      rcases ha_or with rfl | rfl
      · have h0 : a₁.1 ≠ 0 := by dsimp [a₁]; omega
        have hm : a₁.1 ≤ γ - 1 := by dsimp [a₁]; omega
        simp only [h0, hm, ↓reduceIte]
      · have h0 : a₂.1 ≠ 0 := by dsimp [a₂]; omega
        have hm : a₂.1 ≤ γ - 1 := by dsimp [a₂]; omega
        simp only [h0, hm, ↓reduceIte]
    let u := e.symm a
    have hadj_T1 : T₁.Adj v₂' u := by
      have h := e.symm.map_adj_iff.mpr hadj_sub
      rwa [e.symm_apply_apply] at h
    have hdeg_u_T1 : T₁.degree u = 2 := by
      rw [← e.degree_eq u, e.apply_symm_apply, hdeg_a]
    have hadj_G : G.Adj v₂ u.1 := hadj_T1
    have hdeg_u_G : G.degree u.1 = 1 := hleaf₂ u.1 hadj_G (fun h ↦ ha_ne_v3 (Subtype.ext h))
    have hdeg_eq := hd_ne u.1 u.2 hadj_G.ne'
    change T₁.degree u = G.degree u.1 at hdeg_eq
    omega
  subst hγ_eq2
  have hcl_card : (G.closedNeighborFinset v₂).card = n - 1 := by
    rw [G.closedNeighborFinset_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₂),
      G.card_neighborFinset_eq_degree, hdeg₂_eq]
    omega
  have hsdiff_card : (Finset.univ \ G.closedNeighborFinset v₂).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hcl_card]
    omega
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hw₀_not : w₀ ∉ G.closedNeighborFinset v₂ := by
    have hm : w₀ ∈ ({w₀} : Finset V) := Finset.mem_singleton_self w₀
    rw [← hw₀_eq, Finset.mem_sdiff] at hm
    exact hm.2
  have hw₀_ne_v₂ : w₀ ≠ v₂ := fun h ↦ hw₀_not (h ▸ G.self_mem_closedNeighborFinset v₂)
  have hw₀_nadj_v₂ : ¬G.Adj v₂ w₀ := fun h ↦
    hw₀_not ((G.mem_closedNeighborFinset v₂ w₀).mpr (Or.inr h))
  have hw₀_nbr_eq : ∀ z : V, G.Adj w₀ z → z = v₃ := fun z hwz ↦ by
    have hzw₀ : z ≠ w₀ := hwz.ne'
    have hz_cl : z ∈ G.closedNeighborFinset v₂ := by
      by_contra hnot
      have hm : z ∈ Finset.univ \ G.closedNeighborFinset v₂ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩
      rw [hw₀_eq, Finset.mem_singleton] at hm
      exact hzw₀ hm
    rcases (G.mem_closedNeighborFinset v₂ z).mp hz_cl with rfl | hv₂z
    · exact absurd hwz.symm hw₀_nadj_v₂
    · by_contra hzv₃
      have hdegz : G.degree z = 1 := hleaf₂ z hv₂z hzv₃
      obtain ⟨_, _, huniq⟩ := (G.degree_eq_one_iff_existsUnique_adj (v := z)).mp hdegz
      exact hw₀_ne_v₂ ((huniq w₀ hwz.symm).trans (huniq v₂ hv₂z.symm).symm)
  have hdeg_w₀_ge : 1 ≤ G.degree w₀ := hT.one_le_degree (by omega) w₀
  rw [← G.card_neighborFinset_eq_degree] at hdeg_w₀_ge
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hdeg_w₀_ge
  have hadj_w₀_v₃ : G.Adj w₀ v₃ :=
    (hw₀_nbr_eq z₀ ((G.mem_neighborFinset w₀ z₀).mp hz₀)) ▸ (G.mem_neighborFinset w₀ z₀).mp hz₀
  have hnbr_w₀ : G.neighborFinset w₀ = {v₃} := by
    ext z
    simp only [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨hw₀_nbr_eq z, fun h ↦ h ▸ hadj_w₀_v₃⟩
  have hdeg_w₀ : G.degree w₀ = 1 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr_w₀, Finset.card_singleton]
  have hnbr_v₃ : G.neighborFinset v₃ = {v₂, w₀} := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hv₃y ↦ ?_, fun h ↦ h.elim (fun hy ↦ hy ▸ hv₂₃.symm) (fun hy ↦ hy ▸ hadj_w₀_v₃.symm)⟩
    by_cases hy_cl : y ∈ G.closedNeighborFinset v₂
    · rcases (G.mem_closedNeighborFinset v₂ y).mp hy_cl with rfl | hv₂y
      · exact Or.inl rfl
      · exfalso
        have hdegy : G.degree y = 1 := hleaf₂ y hv₂y hv₃y.ne'
        obtain ⟨_, _, huniq⟩ := (G.degree_eq_one_iff_existsUnique_adj (v := y)).mp hdegy
        exact hv₂₃.ne ((huniq v₂ hv₂y.symm).trans (huniq v₃ hv₃y.symm).symm)
    · have hm : y ∈ Finset.univ \ G.closedNeighborFinset v₂ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_cl⟩
      rw [hw₀_eq, Finset.mem_singleton] at hm
      exact Or.inr hm
  have hdeg_v₃ : G.degree v₃ = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr_v₃, Finset.card_pair hw₀_ne_v₂.symm]
  rw [inTreeFamilyF3_iff]
  refine ⟨hT, by omega, hcard, hdom, v₂, hdeg₂_eq, ?_, ?_, ?_⟩
  · intro u hadj
    by_cases huv₃ : u = v₃
    · subst huv₃
      exact Or.inr ⟨hdeg_v₃, w₀, hw₀_ne_v₂, hadj_w₀_v₃.symm, hdeg_w₀⟩
    · exact Or.inl (hleaf₂ u hadj huv₃)
  · have hset : (Finset.univ.filter fun u : V ↦ G.Adj v₂ u ∧ G.degree u = 2) = {v₃} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hadj, hd2⟩ ↦ ?_, fun h ↦ h ▸ ⟨hv₂₃, hdeg_v₃⟩⟩
      by_contra huv₃
      have := hleaf₂ u hadj huv₃; omega
    rw [hset, Finset.card_singleton]
  · have hset : (Finset.univ.filter fun u : V ↦ G.Adj v₂ u ∧ G.degree u = 1) =
        (G.neighborFinset v₂).erase v₃ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        mem_neighborFinset]
      exact ⟨fun ⟨hadj, hd1⟩ ↦ ⟨fun huv₃ ↦ by rw [huv₃, hdeg_v₃] at hd1; omega, hadj⟩,
        fun ⟨huv₃, hadj⟩ ↦ ⟨hadj, hleaf₂ u hadj huv₃⟩⟩
    rw [hset, Finset.card_erase_of_mem ((G.mem_neighborFinset v₂ v₃).mpr hv₂₃),
      G.card_neighborFinset_eq_degree, hdeg₂_eq]

private lemma subdividedStar_directLeaf_adj {m k : ℕ} (hk : 1 ≤ k)
    {a z : Fin m} (ha1 : k ≤ a.1) (ha2 : a.1 ≤ m - k) :
    (subdividedStarGraph m k).Adj a z ↔ z.1 = 0 := by
  rw [subdividedStarGraph_adj]
  simp only [ne_eq, Fin.ext_iff]
  omega

private def subdividedStarSwapDirectLeafIso {m k : ℕ} (hk : 1 ≤ k)
    {a b : Fin m} (ha1 : k ≤ a.1) (ha2 : a.1 ≤ m - k) (hb1 : k ≤ b.1) (hb2 : b.1 ≤ m - k) :
    subdividedStarGraph m k ≃g subdividedStarGraph m k := by
  let sw : Fin m ≃ Fin m := Equiv.swap a b
  have hfwd : ∀ x y : Fin m,
      (subdividedStarGraph m k).Adj x y → (subdividedStarGraph m k).Adj (sw x) (sw y) := by
    intro x y hxy
    by_cases hxa : x = a
    · subst x
      have hy0 : y.1 = 0 := (subdividedStar_directLeaf_adj hk ha1 ha2).mp hxy
      have hya : y ≠ a := fun h ↦ by rw [h] at hy0; omega
      have hyb : y ≠ b := fun h ↦ by rw [h] at hy0; omega
      dsimp only [sw]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact (subdividedStar_directLeaf_adj hk hb1 hb2).mpr hy0
    · by_cases hxb : x = b
      · subst x
        have hy0 : y.1 = 0 := (subdividedStar_directLeaf_adj hk hb1 hb2).mp hxy
        have hya : y ≠ a := fun h ↦ by rw [h] at hy0; omega
        have hyb : y ≠ b := fun h ↦ by rw [h] at hy0; omega
        dsimp only [sw]
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact (subdividedStar_directLeaf_adj hk ha1 ha2).mpr hy0
      · dsimp only [sw]
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        by_cases hya : y = a
        · subst y
          rw [Equiv.swap_apply_left]
          have hx0 : x.1 = 0 := (subdividedStar_directLeaf_adj hk ha1 ha2).mp hxy.symm
          exact ((subdividedStar_directLeaf_adj hk hb1 hb2).mpr hx0).symm
        · by_cases hyb : y = b
          · subst y
            rw [Equiv.swap_apply_right]
            have hx0 : x.1 = 0 := (subdividedStar_directLeaf_adj hk hb1 hb2).mp hxy.symm
            exact ((subdividedStar_directLeaf_adj hk ha1 ha2).mpr hx0).symm
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
            exact hxy
  exact ⟨sw, fun {x y} ↦
    ⟨fun h ↦ by
      have h2 := hfwd (sw x) (sw y) h
      dsimp only [sw] at h2 ⊢
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_self] at h2,
     hfwd x y⟩⟩

private lemma case2_inTreeFamilyF3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hT : G.IsTree) (hn4 : 4 ≤ n) (hγ2 : 2 ≤ γ) (hcard : Fintype.card V = n)
    (hdom : G.dominationNumber = γ) {v₁ v₂ : V}
    (hv₁₂ : G.Adj v₁ v₂) (hdeg₁ : G.degree v₁ = 1) (hdeg₂ : G.degree v₂ = 2)
    (hF3_T1 : InTreeFamilyF3 (G.deleteVertex v₁) (n - 1) (γ - 1)) :
    InTreeFamilyF3 G n γ := by
  have h2γ : 2 * γ ≤ n := by
    have hle := hT.two_mul_dominationNumber_le_card (by omega)
    rw [hcard, hdom] at hle
    exact hle
  let T₁ := G.deleteVertex v₁
  let v₂' : {x : V // x ≠ v₁} := ⟨v₂, hv₁₂.ne'⟩
  have hd₂' : T₁.degree v₂' = 1 := by
    rw [G.degree_deleteVertex_of_adj hv₁₂, hdeg₂]
  have hv₁_adj_iff : ∀ z : V, G.Adj v₁ z ↔ z = v₂ := fun z ↦ by
    obtain ⟨_, _, huniq⟩ := (G.degree_eq_one_iff_existsUnique_adj (v := v₁)).mp hdeg₁
    exact ⟨fun h ↦ (huniq z h).trans (huniq v₂ hv₁₂).symm, fun h ↦ h ▸ hv₁₂⟩
  obtain ⟨_, ⟨e⟩⟩ :=
    (inTreeFamilyF3_iff_iso_subdividedStarGraph (by omega) (by omega) (by omega)).mp hF3_T1
  let x₂ : Fin (n - 1) := e v₂'
  have hdeg_x₂ : (subdividedStarGraph (n - 1) (γ - 1)).degree x₂ = 1 := by
    rw [show x₂ = e v₂' from rfl, e.degree_eq v₂', hd₂']
  have hx₂_ge : γ - 1 ≤ x₂.1 := by
    rw [degree_subdividedStarGraph (by omega) (by omega) (by omega)] at hdeg_x₂
    by_contra hlt
    by_cases h0 : x₂.1 = 0
    · simp only [h0, ↓reduceIte] at hdeg_x₂; omega
    · have hm : x₂.1 ≤ γ - 1 - 1 := by omega
      simp only [h0, hm, ↓reduceIte] at hdeg_x₂; omega
  have hx₂_le : x₂.1 ≤ n - γ := by
    by_contra hgt
    have hx₂_lt : x₂.1 < n - 1 := x₂.2
    let i₀ : Fin (n - 1) := ⟨x₂.1 - (n - γ), by omega⟩
    let B : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun z : Fin (n - 1) ↦ 0 ≤ z.1 ∧ z.1 ≤ γ - 2
    have hi₀_mem : i₀ ∈ B :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by dsimp [i₀]; omega⟩
    have hx₂_not_B : x₂ ∉ B.erase i₀ := fun hm ↦ by
      have := (Finset.mem_filter.mp (Finset.erase_subset _ _ hm)).2.2
      omega
    let S₀ : Finset (Fin (n - 1)) := insert x₂ (B.erase i₀)
    have hB_card : B.card = γ - 1 := by
      have himg : B.image Fin.val = Finset.Icc 0 (γ - 2) := by
        ext k
        simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Icc]
        exact ⟨fun ⟨z, hz, hzk⟩ ↦ hzk ▸ hz, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Icc]
      omega
    have hS₀_card : S₀.card = γ - 1 := by
      rw [Finset.card_insert_of_notMem hx₂_not_B, Finset.card_erase_of_mem hi₀_mem, hB_card]
      omega
    have h0_mem_S₀ : (⟨0, by omega⟩ : Fin (n - 1)) ∈ S₀ :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀] at hv; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by dsimp; omega⟩⟩)
    have hS₀_dom :
        (subdividedStarGraph (n - 1) (γ - 1)).IsDominatingSet (S₀ : Set (Fin (n - 1))) := by
      intro z hz
      have hz_not : z ∉ S₀ := Finset.mem_coe.not.mp hz
      have hz0 : z.1 ≠ 0 := fun h0 ↦ hz_not ((Fin.ext h0 : z = ⟨0, by omega⟩) ▸ h0_mem_S₀)
      by_cases hdir : z.1 ≤ n - γ
      · refine ⟨⟨0, by omega⟩, Finset.mem_coe.mpr h0_mem_S₀,
          subdividedStarGraph_adj.mpr ⟨fun h ↦ ?_, Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩⟩
        have hv := congrArg Fin.val h; dsimp at hv; omega
      · have hzlt : z.1 < n - 1 := z.2
        let m : Fin (n - 1) := ⟨z.1 - (n - γ), by omega⟩
        have hm_ne_i₀ : m ≠ i₀ := fun h ↦ hz_not (by
          have hv := congrArg Fin.val h; dsimp [m, i₀] at hv
          have hzx : z = x₂ := by ext; omega
          exact hzx ▸ Finset.mem_insert_self x₂ _)
        have hm_S₀ : m ∈ S₀ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hm_ne_i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _,
            by dsimp [m]; omega⟩⟩)
        refine ⟨m, Finset.mem_coe.mpr hm_S₀, subdividedStarGraph_adj.mpr ⟨fun h ↦ ?_,
          Or.inr (Or.inr (Or.inr ⟨by dsimp [m]; omega, by dsimp [m]; omega,
            by dsimp [m]; omega⟩))⟩⟩
        have hv := congrArg Fin.val h; dsimp [m] at hv; omega
    let emb : Fin (n - 1) ↪ V :=
      e.symm.toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    let D : Finset V := S₀.map emb
    have hv₂_mem_D : v₂ ∈ D := by
      refine Finset.mem_map.mpr ⟨x₂, Finset.mem_insert_self x₂ _, ?_⟩
      change (e.symm (e v₂')).1 = v₂
      rw [e.symm_apply_apply]
    have hD_dom : G.IsDominatingSet (D : Set V) := by
      intro u hu
      have hu_not : u ∉ D := Finset.mem_coe.not.mp hu
      by_cases huv₁ : u = v₁
      · subst huv₁
        exact ⟨v₂, Finset.mem_coe.mpr hv₂_mem_D, hv₁₂⟩
      · let u' : {x : V // x ≠ v₁} := ⟨u, huv₁⟩
        have heu_not : e u' ∉ (S₀ : Set (Fin (n - 1))) := fun hm ↦
          hu_not (Finset.mem_map.mpr ⟨e u', Finset.mem_coe.mp hm, by
            change (e.symm (e u')).1 = u; rw [e.symm_apply_apply]⟩)
        obtain ⟨w, hwS₀, hadj_w⟩ := hS₀_dom (e u') heu_not
        have hadj_T1 : T₁.Adj u' (e.symm w) := by
          have h := e.symm.map_adj_iff.mpr hadj_w
          rwa [e.symm_apply_apply] at h
        exact ⟨emb w, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨w, Finset.mem_coe.mp hwS₀, rfl⟩),
          hadj_T1⟩
    have hle := G.dominationNumber_le_of_isDominatingSet hD_dom
    rw [hdom, Finset.card_map, hS₀_card] at hle
    omega
  let t₀ : Fin (n - 1) := ⟨γ - 1, by omega⟩
  let swIso := subdividedStarSwapDirectLeafIso (m := n - 1) (k := γ - 1) (a := x₂) (b := t₀)
    (by omega) hx₂_ge (by omega) le_rfl (by dsimp [t₀]; omega)
  let e' : T₁ ≃g subdividedStarGraph (n - 1) (γ - 1) := e.trans swIso
  have he'_v2 : e' v₂' = t₀ := Equiv.swap_apply_left x₂ t₀
  let toFin : V → Fin n := fun v ↦
    if hv : v = v₁ then ⟨n - 1, by omega⟩ else ⟨(e' ⟨v, hv⟩).1, by have := (e' ⟨v, hv⟩).2; omega⟩
  let ofFin : Fin n → V := fun k ↦
    if hk : k.1 = n - 1 then v₁ else (e'.symm ⟨k.1, by have := k.2; omega⟩).1
  have hleft : Function.LeftInverse ofFin toFin := fun v ↦ by
    by_cases hv : v = v₁
    · subst hv; dsimp only [toFin, ofFin]; simp only [↓reduceDIte]
    · have hlt : (e' ⟨v, hv⟩).1 ≠ n - 1 := by have := (e' ⟨v, hv⟩).2; omega
      dsimp only [toFin, ofFin]
      simp only [hv, hlt, ↓reduceDIte, Fin.eta, e'.symm_apply_apply]
  have hright : Function.RightInverse ofFin toFin := fun k ↦ by
    by_cases hk : k.1 = n - 1
    · ext; dsimp only [ofFin, toFin]; simp only [hk, ↓reduceDIte]
    · have hne : (e'.symm ⟨k.1, by have := k.2; omega⟩).1 ≠ v₁ :=
        (e'.symm ⟨k.1, by have := k.2; omega⟩).2
      ext
      dsimp only [ofFin, toFin]
      simp only [hk, hne, ↓reduceDIte, Subtype.coe_eta, e'.apply_symm_apply]
  let eqvG : V ≃ Fin n := ⟨toFin, ofFin, hleft, hright⟩
  have hadjG : ∀ x y : Fin n,
      (subdividedStarGraph n γ).Adj x y ↔ G.Adj (ofFin x) (ofFin y) := by
    intro x y
    have hxlt := x.2; have hylt := y.2
    by_cases hx : x.1 = n - 1 <;> by_cases hy : y.1 = n - 1
    · dsimp only [ofFin]
      simp only [hx, hy, ↓reduceDIte]
      have hxy : x = y := Fin.ext (hx.trans hy.symm)
      subst hxy
      exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ absurd rfl h.ne⟩
    · dsimp only [ofFin]
      simp only [hx, hy, ↓reduceDIte]
      rw [hv₁_adj_iff]
      let y' : Fin (n - 1) := ⟨y.1, by omega⟩
      have hy_eq : (e'.symm y').1 = v₂ ↔ y.1 = γ - 1 := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hv : e'.symm y' = v₂' := Subtype.ext h
          have hy' : y' = t₀ := by rw [← he'_v2, ← hv, e'.apply_symm_apply]
          exact congrArg Fin.val hy'
        · have hy' : y' = t₀ := Fin.ext h
          have hv : e'.symm y' = v₂' := by rw [hy', ← he'_v2, e'.symm_apply_apply]
          exact congrArg Subtype.val hv
      rw [hy_eq, subdividedStarGraph_adj]
      simp only [ne_eq, Fin.ext_iff]
      omega
    · dsimp only [ofFin]
      simp only [hx, hy, ↓reduceDIte]
      rw [G.adj_comm, hv₁_adj_iff]
      let x' : Fin (n - 1) := ⟨x.1, by omega⟩
      have hx_eq : (e'.symm x').1 = v₂ ↔ x.1 = γ - 1 := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hv : e'.symm x' = v₂' := Subtype.ext h
          have hx' : x' = t₀ := by rw [← he'_v2, ← hv, e'.apply_symm_apply]
          exact congrArg Fin.val hx'
        · have hx' : x' = t₀ := Fin.ext h
          have hv : e'.symm x' = v₂' := by rw [hx', ← he'_v2, e'.symm_apply_apply]
          exact congrArg Subtype.val hv
      rw [hx_eq, subdividedStarGraph_adj]
      simp only [ne_eq, Fin.ext_iff]
      omega
    · dsimp only [ofFin]
      simp only [hx, hy, ↓reduceDIte]
      let x' : Fin (n - 1) := ⟨x.1, by omega⟩
      let y' : Fin (n - 1) := ⟨y.1, by omega⟩
      have hT1_adj : G.Adj (e'.symm x').1 (e'.symm y').1 ↔
          (subdividedStarGraph (n - 1) (γ - 1)).Adj x' y' := by
        change T₁.Adj (e'.symm x') (e'.symm y') ↔ _
        rw [e'.symm.map_adj_iff]
      rw [hT1_adj, subdividedStarGraph_adj, subdividedStarGraph_adj]
      simp only [x', y', ne_eq, Fin.ext_iff]
      omega
  have hiso : G ≃g subdividedStarGraph n γ :=
    ⟨eqvG, fun {a b} ↦ by
      have h := hadjG (eqvG a) (eqvG b)
      change (subdividedStarGraph n γ).Adj (eqvG a) (eqvG b) ↔
        G.Adj (ofFin (toFin a)) (ofFin (toFin b)) at h
      rwa [hleft a, hleft b] at h⟩
  exact (inTreeFamilyF3_iff_iso_subdividedStarGraph (by omega) (by omega) h2γ).mpr
    ⟨hcard, ⟨hiso⟩⟩

/-! ### 2. Section 3 Theorem 3.3 and Section 4 Theorem 4.2 -/

private lemma boundF3_inductive_both (α : ℝ) :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {γ : ℕ},
      G.IsTree → 2 ≤ n → Fintype.card V = n → G.dominationNumber = γ →
      ((0 < α ∧ α < 1) →
        boundF3 n γ α ≤ G.genZerothOrderRandicIndex α ∧
          (G.genZerothOrderRandicIndex α = boundF3 n γ α → InTreeFamilyF3 G n γ)) ∧
      ((α < 0 ∨ 1 < α) →
        G.genZerothOrderRandicIndex α ≤ boundF3 n γ α ∧
          (G.genZerothOrderRandicIndex α = boundF3 n γ α → InTreeFamilyF3 G n γ)) := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro V _ G _ γ hT hn hcard hdom
  classical
  by_cases hpath : ∀ v : V, G.degree v ≤ 2
  · by_cases hn4 : n ≤ 4
    · have hF3 := inTreeFamilyF3_of_degree_le_two_of_le_four hT hn hn4 hcard hdom hpath
      have heq := genZerothOrderRandicIndex_eq_boundF3_of_inTreeFamilyF3 hF3 α
      exact ⟨fun _ ↦ ⟨heq.symm.le, fun _ ↦ hF3⟩, fun _ ↦ ⟨heq.le, fun _ ↦ hF3⟩⟩
    · have hiso := hT.nonempty_iso_pathGraph_of_degree_le_two hpath
      rw [hcard] at hiso
      obtain ⟨iso⟩ := hiso
      have hγ : γ = (n + 2) / 3 := by
        rw [← hdom, iso.dominationNumber_eq, dominationNumber_pathGraph]
      have hR : G.genZerothOrderRandicIndex α = ((n : ℝ) - 2) * (2 : ℝ) ^ α + 2 := by
        rw [iso.genZerothOrderRandicIndex_eq, genZerothOrderRandicIndex_pathGraph hn]
      have hdiff := path_diff_eq_of_ge_five (by omega) hγ α
      refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hα ↦ ?_⟩
      · have hstrict := Real.rpow_add_sub_two_lt_mul_two_rpow (k := n - γ) (by omega) h0 h1
        have hlt : boundF3 n γ α < G.genZerothOrderRandicIndex α := by linarith
        exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne'⟩
      · have hstrict := Real.mul_two_rpow_lt_rpow_add_sub_two (k := n - γ) (by omega) hα
        have hlt : G.genZerothOrderRandicIndex α < boundF3 n γ α := by linarith
        exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
  · push Not at hpath
    obtain ⟨v₀, hv₀⟩ := hpath
    have hn4 : 4 ≤ n := by
      have hv₀_deg : G.degree v₀ + 1 ≤ Fintype.card V := by
        rw [← G.card_neighborFinset_eq_degree,
          ← Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀)]
        exact Finset.card_le_univ _
      omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hγ1 : 1 ≤ γ := hdom ▸ G.one_le_dominationNumber_of_nonempty
    by_cases hγ_one : γ = 1
    · subst hγ_one
      have hF3 := inTreeFamilyF3_of_dominationNumber_eq_one hT hn hcard hdom
      have heq := genZerothOrderRandicIndex_eq_boundF3_of_inTreeFamilyF3 hF3 α
      exact ⟨fun _ ↦ ⟨heq.symm.le, fun _ ↦ hF3⟩, fun _ ↦ ⟨heq.le, fun _ ↦ hF3⟩⟩
    · have hγ2 : 2 ≤ γ := by omega
      obtain ⟨v₁, v₂, v₃, hv₁₂, hv₂₃, hv₁₃, hdeg₁, _, hleaf₂⟩ :=
        hT.exists_end_of_longestPath (by omega)
      let T₁ := G.deleteVertex v₁
      have hT₁ : T₁.IsTree := hT.isTree_deleteVertex_of_degree_eq_one hdeg₁
      have hcard₁ : Fintype.card {x : V // x ≠ v₁} = n - 1 := by rw [card_subtype_ne_eq, hcard]
      have hR_step : G.genZerothOrderRandicIndex α = T₁.genZerothOrderRandicIndex α -
          ((G.degree v₂ - 1 : ℕ) : ℝ) ^ α + (G.degree v₂ : ℝ) ^ α + 1 :=
        genZerothOrderRandicIndex_deleteVertex_leaf G hdeg₁ hv₁₂ α
      have hd₂_ge2 : 2 ≤ G.degree v₂ := by
        rw [← G.card_neighborFinset_eq_degree]
        refine (Finset.card_pair hv₁₃).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
        rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hv₁₂.symm
        · rw [Finset.mem_singleton.mp hz]; exact hv₂₃
      have hdom_le : T₁.dominationNumber ≤ γ := hdom ▸ G.dominationNumber_deleteVertex_le hdeg₁
      have hdom_ge : γ ≤ T₁.dominationNumber + 1 :=
        hdom ▸ G.le_dominationNumber_deleteVertex_add_one v₁
      rcases (show T₁.dominationNumber = γ ∨ T₁.dominationNumber = γ - 1 by omega) with
        hdom₁ | hdom₁
      · obtain ⟨ih_Ioo, ih_compl⟩ :=
          ih (n - 1) (by omega) (G := T₁) hT₁ (by omega) hcard₁ hdom₁
        have h2γ_T1 : 2 * γ ≤ n - 1 := by
          have hle := hT₁.two_mul_dominationNumber_le_card (by omega)
          rw [hcard₁, hdom₁] at hle; exact hle
        have hd₂_le : G.degree v₂ ≤ n - γ := by
          have := G.degree_add_dominationNumber_le_card v₂; omega
        have hcdiff := boundF3_case1_diff hn4 hγ2 h2γ_T1 hd₂_ge2 α
        by_cases hd₂_eq : G.degree v₂ = n - γ
        · rw [hd₂_eq, sub_self] at hcdiff
          rw [hd₂_eq] at hR_step
          refine ⟨fun hIoo ↦ ?_, fun hα ↦ ?_⟩
          · obtain ⟨ih_le, ih_eq⟩ := ih_Ioo hIoo
            exact ⟨by linarith, fun heq ↦ case1_inTreeFamilyF3 hT hn4 hγ2 hcard hdom hv₁₂ hv₂₃
              hv₁₃ hdeg₁ hleaf₂ hd₂_eq (ih_eq (by linarith))⟩
          · obtain ⟨ih_le, ih_eq⟩ := ih_compl hα
            exact ⟨by linarith, fun heq ↦ case1_inTreeFamilyF3 hT hn4 hγ2 hcard hdom hv₁₂ hv₂₃
              hv₁₃ hdeg₁ hleaf₂ hd₂_eq (ih_eq (by linarith))⟩
        · refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hα ↦ ?_⟩
          · obtain ⟨ih_le, _⟩ := ih_Ioo ⟨h0, h1⟩
            have hinc := Real.rpow_add_one_sub_rpow_lt_of_lt h0 h1
              (a := G.degree v₂ - 1) (b := n - γ - 1) (by omega) (by omega)
            have hstrict : boundF3 n γ α < G.genZerothOrderRandicIndex α := by linarith
            exact ⟨hstrict.le, fun heq ↦ absurd heq hstrict.ne'⟩
          · obtain ⟨ih_le, _⟩ := ih_compl hα
            have hinc := Real.lt_rpow_add_one_sub_rpow_of_lt hα
              (a := G.degree v₂ - 1) (b := n - γ - 1) (by omega) (by omega)
            have hstrict : G.genZerothOrderRandicIndex α < boundF3 n γ α := by linarith
            exact ⟨hstrict.le, fun heq ↦ absurd heq hstrict.ne⟩
      · have hd₂_eq2 : G.degree v₂ = 2 := by
          by_contra hd_ne2
          have hlt_card : ({v₁, v₃} : Finset V).card < (G.neighborFinset v₂).card := by
            rw [G.card_neighborFinset_eq_degree, Finset.card_pair hv₁₃]; omega
          obtain ⟨v₁', hv₁'_nbr, hv₁'_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
          rw [mem_neighborFinset] at hv₁'_nbr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₁'_not
          have hdeg₁' : G.degree v₁' = 1 := hleaf₂ v₁' hv₁'_nbr hv₁'_not.2
          have heq_dom := G.dominationNumber_eq_dominationNumber_deleteVertex_of_two_leaf_neighbors
            (Ne.symm hv₁'_not.1) hdeg₁ hdeg₁' hv₁₂ hv₁'_nbr.symm
          change T₁.dominationNumber = G.dominationNumber at heq_dom; omega
        have h2γ : 2 * γ ≤ n := by
          have := hT.two_mul_dominationNumber_le_card (hcard ▸ hn); omega
        obtain ⟨ih_Ioo, ih_compl⟩ :=
          ih (n - 1) (by omega) (G := T₁) hT₁ (by omega) hcard₁ hdom₁
        have hR_two : G.genZerothOrderRandicIndex α =
            T₁.genZerothOrderRandicIndex α + (2 : ℝ) ^ α := by
          rw [hR_step, hd₂_eq2]; norm_num; ring
        have hB_two := boundF3_case2_eq hn4 hγ2 h2γ α
        refine ⟨fun hIoo ↦ ?_, fun hα ↦ ?_⟩
        · obtain ⟨ih_le, ih_eq⟩ := ih_Ioo hIoo
          exact ⟨by linarith, fun heq ↦
            case2_inTreeFamilyF3 hT hn4 hγ2 hcard hdom hv₁₂ hdeg₁ hd₂_eq2 (ih_eq (by linarith))⟩
        · obtain ⟨ih_le, ih_eq⟩ := ih_compl hα
          exact ⟨by linarith, fun heq ↦
            case2_inTreeFamilyF3 hT hn4 hγ2 hcard hdom hv₁₂ hdeg₁ hd₂_eq2 (ih_eq (by linarith))⟩

/-- Sharp lower bound on the zeroth-order general Randić index of an `n`-vertex tree `G` (`2 ≤ n`)
with domination number `γ` when `0 < α < 1`:
`boundF3 n γ α ≤ G.genZerothOrderRandicIndex α`. -/
theorem boundF3_le_genZerothOrderRandicIndex {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hT : G.IsTree) (hn : 2 ≤ n) (hcard : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    boundF3 n γ α ≤ G.genZerothOrderRandicIndex α :=
  ((boundF3_inductive_both α n hT hn hcard hdom).1 ⟨h0, h1⟩).1

/-- Equality characterization for `boundF3_le_genZerothOrderRandicIndex` when `0 < α < 1`:
`G.genZerothOrderRandicIndex α = boundF3 n γ α` holds if and only if `InTreeFamilyF3 G n γ`. -/
theorem genZerothOrderRandicIndex_eq_boundF3_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hT : G.IsTree) (hn : 2 ≤ n) (hcard : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α = boundF3 n γ α ↔ InTreeFamilyF3 G n γ :=
  ⟨((boundF3_inductive_both α n hT hn hcard hdom).1 ⟨h0, h1⟩).2,
    fun h ↦ genZerothOrderRandicIndex_eq_boundF3_of_inTreeFamilyF3 h α⟩

/-- Sharp upper bound on the zeroth-order general Randić index of an `n`-vertex tree `G` (`2 ≤ n`)
with domination number `γ` when `α < 0` or `1 < α`:
`G.genZerothOrderRandicIndex α ≤ boundF3 n γ α`. -/
theorem genZerothOrderRandicIndex_le_boundF3_of_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hT : G.IsTree) (hn : 2 ≤ n) (hcard : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    G.genZerothOrderRandicIndex α ≤ boundF3 n γ α :=
  ((boundF3_inductive_both α n hT hn hcard hdom).2 hα).1

/-- Equality characterization for `genZerothOrderRandicIndex_le_boundF3_of_compl` when `α < 0` or
`1 < α`: `G.genZerothOrderRandicIndex α = boundF3 n γ α` holds if and only if
`InTreeFamilyF3 G n γ`. -/
theorem genZerothOrderRandicIndex_eq_boundF3_iff_of_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hT : G.IsTree) (hn : 2 ≤ n) (hcard : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    G.genZerothOrderRandicIndex α = boundF3 n γ α ↔ InTreeFamilyF3 G n γ :=
  ⟨((boundF3_inductive_both α n hT hn hcard hdom).2 hα).2,
    fun h ↦ genZerothOrderRandicIndex_eq_boundF3_of_inTreeFamilyF3 h α⟩

end Papers.arxiv_2103_15288
