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

/-!
# Unbounded Additive Gap Between Edge Dimension and Fractional Edge Dimension

This module formalizes the closing remark of Section 3 (`main.tex:1005-1007`) of Eunjeong Yi,
*On the edge dimension and fractional edge dimension of graphs* (`arXiv:2103.07375`), proving that
$\mathrm{edim}(G) - \mathrm{edim}_f(G)$ can be arbitrarily large via both complete-graph and tree
constructions:

1. **Complete graphs $K_n$ ($n \ge 3$)**: $\mathrm{edim}(K_n) = n - 1$,
   $\mathrm{edim}_f(K_n) = n / 2$, and $\mathrm{edim}(K_n) - \mathrm{edim}_f(K_n) = (n - 2) / 2$.
2. **Trees with uniform exterior terminal degree**: proves $\mathrm{edim}(T) = \dim(T)$ for every
   finite tree with a branch vertex, derives $\mathrm{edim}(T) = \dim(T) = (\alpha - 1) k$,
   $\mathrm{edim}_f(T) = \dim_f(T) = (\alpha / 2) k$, and
   $\mathrm{edim}(T) - \mathrm{edim}_f(T) = ((\alpha - 2) / 2) k$ whenever $T$ has $k \ge 1$
   exterior major vertices all of terminal degree $\alpha \ge 3$, and exhibits the explicit
   caterpillar family `uniformMajorTree k α` realizing all parameters $k \ge 1$, $\alpha \ge 3$.

## Main declarations

* `completeGraph_edgeMetricDim_eq`, `completeGraph_fractionalEdgeMetricDim_eq`,
  `completeGraph_edim_sub_edim_frac`, `exists_edim_sub_edim_frac_gt`.
* `tree_edgeMetricDim_eq_metricDim`, `tree_edim_and_edim_frac_of_uniform_terminalDegree`,
  `uniformMajorTree`, `exists_isTree_edim_sub_edim_frac_gt`.

## Source correspondence

* Section 3, Closing Remark (`main.tex:1005-1007`, `arXiv:2103.07375`):
  `completeGraph_edgeMetricDim_eq`, `completeGraph_fractionalEdgeMetricDim_eq`,
  `completeGraph_edim_sub_edim_frac`, `exists_edim_sub_edim_frac_gt`,
  `tree_edgeMetricDim_eq_metricDim`, `tree_edim_and_edim_frac_of_uniform_terminalDegree`,
  `uniformMajorTree`, `exists_isTree_edim_sub_edim_frac_gt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_07375

open SimpleGraph

universe u

/-! ### 1. Complete Graph Separation $\mathrm{edim}(K_n) - \mathrm{edim}_f(K_n) = (n - 2) / 2$ -/

section CompleteGraphGap

private lemma isTwin_completeGraph_of_ne {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    (completeGraph (Fin n)).IsTwin x y :=
  (isTwin_iff_forall_adj_of_ne (completeGraph (Fin n)) x y).mpr
    ⟨hxy, fun w hwx hwy ↦ by simp [hwx.symm, hwy.symm]⟩

private lemma exists_mem_notMem_completeGraph_edge {n : ℕ}
    {e₁ e₂ : (completeGraph (Fin n)).edgeSet} (hne : e₁ ≠ e₂) :
    ∃ v : Fin n, v ∈ e₁.1 ∧ v ∉ e₂.1 := by
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ a b =>
    induction s₂ using Sym2.ind with
    | _ c d =>
      by_contra hnot
      push Not at hnot
      obtain rfl | rfl := Sym2.mem_iff.mp (hnot a (by simp)) <;>
        obtain rfl | rfl := Sym2.mem_iff.mp (hnot b (by simp))
      · exact (completeGraph (Fin n)).loopless.irrefl b hs₁
      · exact hne rfl
      · exact hne (Subtype.ext Sym2.eq_swap)
      · exact (completeGraph (Fin n)).loopless.irrefl b hs₁

/-- For every $n \ge 3$, the complete graph $K_n$ has $\mathrm{edim}(K_n) = n - 1$. -/
theorem completeGraph_edgeMetricDim_eq {n : ℕ} (hn : 3 ≤ n) :
    (completeGraph (Fin n)).edgeMetricDim = n - 1 := by
  classical
  have hconn : (completeGraph (Fin n)).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact connected_top
  refine le_antisymm ?_ ?_
  · let z₀ : Fin n := ⟨0, by omega⟩
    let S : Finset (Fin n) := Finset.univ.erase z₀
    have hcard_S : S.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, Fintype.card_fin]
    have hgen : (completeGraph (Fin n)).IsEdgeMetricGenerator (S : Set (Fin n)) := by
      intro e₁ e₂ hne
      obtain ⟨v₁, hv₁₁, hv₁₂⟩ := exists_mem_notMem_completeGraph_edge hne
      obtain ⟨v₂, hv₂₂, hv₂₁⟩ := exists_mem_notMem_completeGraph_edge hne.symm
      have hv12 : v₁ ≠ v₂ := fun h ↦ hv₁₂ (h ▸ hv₂₂)
      by_cases hv1 : v₁ ≠ z₀
      · refine ⟨v₁, Finset.mem_erase.mpr ⟨hv1, Finset.mem_univ v₁⟩, ?_⟩
        rw [((completeGraph (Fin n)).edgeEDist_eq_zero_iff).mpr hv₁₁]
        exact fun h0 ↦ hv₁₂ (((completeGraph (Fin n)).edgeEDist_eq_zero_iff).mp h0.symm)
      · push Not at hv1
        have hv2 : v₂ ≠ z₀ := fun h ↦ hv12 (hv1.trans h.symm)
        refine ⟨v₂, Finset.mem_erase.mpr ⟨hv2, Finset.mem_univ v₂⟩, ?_⟩
        intro hEq
        rw [((completeGraph (Fin n)).edgeEDist_eq_zero_iff).mpr hv₂₂] at hEq
        exact hv₂₁ (((completeGraph (Fin n)).edgeEDist_eq_zero_iff).mp hEq)
    exact ((completeGraph (Fin n)).edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq hcard_S
  · obtain ⟨S, hcard, hS⟩ := (completeGraph (Fin n)).exists_finset_card_eq_edgeMetricDim
    rw [← hcard]
    have hcompl_sub : (Sᶜ : Finset (Fin n)).card ≤ 1 := by
      by_contra hgt
      have h2 : 1 < (Sᶜ : Finset (Fin n)).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
      obtain ⟨z, hzS, rfl | rfl⟩ := obs_twin_b hconn (by rw [Fintype.card_fin]; exact hn)
        (isTwin_completeGraph_of_ne hxy) hS
      · exact (Finset.mem_compl.mp hx) hzS
      · exact (Finset.mem_compl.mp hy) hzS
    have htot := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at htot
    omega

/-- For every $n \ge 3$, the complete graph $K_n$ has $\mathrm{edim}_f(K_n) = n / 2$. -/
theorem completeGraph_fractionalEdgeMetricDim_eq {n : ℕ} (hn : 3 ≤ n) :
    (completeGraph (Fin n)).fractionalEdgeMetricDim = (n : ℝ) / 2 := by
  have hconn : (completeGraph (Fin n)).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact connected_top
  refine le_antisymm ?_ ?_
  · simpa [Fintype.card_fin] using (completeGraph (Fin n)).fractionalEdgeMetricDim_le_half_card
  · refine (completeGraph (Fin n)).le_fractionalEdgeMetricDim_of_forall fun g hg ↦ ?_
    have h := half_card_le_sum_of_forall_one_le_add (S := (Finset.univ : Finset (Fin n)))
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      fun x _ y _ hxy ↦ obs_twin_d hconn (by rw [Fintype.card_fin]; exact hn)
        (isTwin_completeGraph_of_ne hxy) hg
    simpa [Finset.card_univ, Fintype.card_fin] using h

/-- For every $n \ge 3$, $\mathrm{edim}(K_n) - \mathrm{edim}_f(K_n) = (n - 2) / 2$. -/
theorem completeGraph_edim_sub_edim_frac {n : ℕ} (hn : 3 ≤ n) :
    ((completeGraph (Fin n)).edgeMetricDim : ℝ) -
      (completeGraph (Fin n)).fractionalEdgeMetricDim = ((n : ℝ) - 2) / 2 := by
  rw [completeGraph_edgeMetricDim_eq hn, completeGraph_fractionalEdgeMetricDim_eq hn,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

/-- There exist finite connected graphs $G$ for which $\mathrm{edim}(G) - \mathrm{edim}_f(G)$ is
arbitrarily large. -/
theorem exists_edim_sub_edim_frac_gt (M : ℝ) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.Connected ∧ M < (G.edgeMetricDim : ℝ) - G.fractionalEdgeMetricDim := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max M 1)
  let n := 2 * m + 3
  have hn : 3 ≤ n := by omega
  have hconn : (completeGraph (Fin n)).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact connected_top
  refine ⟨Fin n, inferInstance, completeGraph (Fin n), hconn, ?_⟩
  rw [completeGraph_edim_sub_edim_frac hn]
  have hM_lt : M < (m : ℝ) := (le_max_left M 1).trans_lt hm
  have hnR : (n : ℝ) = 2 * (m : ℝ) + 3 := by dsimp [n]; push_cast; ring
  linarith

end CompleteGraphGap

/-! ### 2. Tree Integral-Fractional Edge Dimension Separation -/

section TreeSeparationRemark

variable {V : Type u}

private noncomputable def gapStep {T : SimpleGraph V} (hT : T.IsTree) {v u : V}
    (h : T.IsTerminalLeafOf v u) : V :=
  Classical.choose (hT.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf h)

private lemma gapStep_adj {T : SimpleGraph V} (hT : T.IsTree) {v u : V}
    (h : T.IsTerminalLeafOf v u) : T.Adj v (gapStep hT h) :=
  (Classical.choose_spec (hT.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf h)).1.1

private lemma mem_bridgeReachSet_gapStep {T : SimpleGraph V} (hT : T.IsTree) {v u : V}
    (h : T.IsTerminalLeafOf v u) : u ∈ T.bridgeReachSet (gapStep hT h) v :=
  (Classical.choose_spec (hT.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf h)).1.2

/-- Kelenc--Tratnik--Yero tree edge-dimension identity: for every finite tree $T$ possessing at
least one branch vertex, $\mathrm{edim}(T) = \dim(T) = \sigma(T) - ex(T)$. -/
theorem tree_edgeMetricDim_eq_metricDim [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hb : ∃ v : V, T.IsBranchVertex v) :
    T.edgeMetricDim = T.metricDim := by
  classical
  cases nonempty_fintype V
  refine le_antisymm
    (hT.connected.edgeMetricDim_le_metricDim_of_isBipartite (isTree_isBipartite hT)) ?_
  rw [hT.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet hb]
  obtain ⟨S, hcard, hS⟩ := T.exists_finset_card_eq_edgeMetricDim
  rw [← hcard]
  let B : (Σ v : T.exteriorBranchSet, T.terminalLeafSet v.1) → Finset V :=
    fun q ↦ S ∩ (T.bridgeReachSet (gapStep hT q.2.2) q.1.1).toFinset
  let U : Finset (Σ v : T.exteriorBranchSet, T.terminalLeafSet v.1) := Finset.univ
  have hdisj : (U : Set (Σ v : T.exteriorBranchSet, T.terminalLeafSet v.1)).PairwiseDisjoint B :=
    fun q₁ _ q₂ _ hne ↦ by
      have hpair : (q₁.1.1, q₁.2.1) ≠ (q₂.1.1, q₂.2.1) := fun hEq ↦ hne <| by
        rcases q₁ with ⟨⟨v₁, hv₁⟩, ⟨u₁, hu₁⟩⟩
        rcases q₂ with ⟨⟨v₂, hv₂⟩, ⟨u₂, hu₂⟩⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
        rfl
      have hd := hT.disjoint_terminal_bridgeReachSet_of_ne q₁.2.2 q₂.2.2
        (gapStep_adj hT q₁.2.2) (mem_bridgeReachSet_gapStep hT q₁.2.2)
        (gapStep_adj hT q₂.2.2) (mem_bridgeReachSet_gapStep hT q₂.2.2) hpair
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Set.disjoint_left.mp hd
        (Set.mem_toFinset.mp (Finset.mem_inter.mp hx₁).2)
        (Set.mem_toFinset.mp (Finset.mem_inter.mp hx₂).2)
  have htot : ∑ v : T.exteriorBranchSet, ∑ u : T.terminalLeafSet v.1, (B ⟨v, u⟩).card ≤ S.card := by
    rw [← Fintype.sum_sigma (f := fun q ↦ (B q).card)]
    change ∑ q ∈ U, (B q).card ≤ S.card
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨_, -, hxq⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxq).1
  have per_v : ∀ v : T.exteriorBranchSet,
      T.terminalDegree v.1 - 1 ≤ ∑ u : T.terminalLeafSet v.1, (B ⟨v, u⟩).card := fun v ↦ by
    have hcard_L : Fintype.card (T.terminalLeafSet v.1) = T.terminalDegree v.1 := by
      rw [terminalDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← hcard_L]
    by_cases hall : ∀ u : T.terminalLeafSet v.1, 1 ≤ (B ⟨v, u⟩).card
    · calc Fintype.card (T.terminalLeafSet v.1) - 1
          ≤ Fintype.card (T.terminalLeafSet v.1) := Nat.sub_le _ _
        _ = ∑ _u : T.terminalLeafSet v.1, 1 := by simp
        _ ≤ ∑ u : T.terminalLeafSet v.1, (B ⟨v, u⟩).card := Finset.sum_le_sum fun u _ ↦ hall u
    · push Not at hall
      obtain ⟨u₀, hu₀_zero⟩ := hall
      have hother : ∀ u ∈ (Finset.univ : Finset (T.terminalLeafSet v.1)).erase u₀,
          1 ≤ (B ⟨v, u⟩).card := fun u hu ↦ by
        have hne_u : u.1 ≠ u₀.1 := fun h ↦ (Finset.ne_of_mem_erase hu) (Subtype.ext h)
        by_contra hlt
        have he0 : B ⟨v, u₀⟩ = ∅ := Finset.card_eq_zero.mp (by omega)
        have he1 : B ⟨v, u⟩ = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨hy_ne, hdist⟩ := hT.exists_dist_eq_of_disjoint_terminal_branch u₀.2 u.2 hne_u.symm
          (gapStep_adj hT u₀.2) (mem_bridgeReachSet_gapStep hT u₀.2)
          (gapStep_adj hT u.2) (mem_bridgeReachSet_gapStep hT u.2)
        let e₁ : T.edgeSet := ⟨s(v.1, gapStep hT u₀.2), gapStep_adj hT u₀.2⟩
        let e₂ : T.edgeSet := ⟨s(v.1, gapStep hT u.2), gapStep_adj hT u.2⟩
        have he_ne : e₁ ≠ e₂ := fun hEq ↦ by
          have hm : gapStep hT u₀.2 ∈ e₂.1 := by
            rw [← congrArg Subtype.val hEq]; exact Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp hm with h1 | h2
          · exact (gapStep_adj hT u₀.2).ne h1.symm
          · exact hy_ne h2
        obtain ⟨s, hsS, hdiff⟩ := (hT.connected.isEdgeMetricGenerator_iff_dist _).mp hS he_ne
        have hs_out : s ∉ T.bridgeReachSet (gapStep hT u₀.2) v.1 ∪
            T.bridgeReachSet (gapStep hT u.2) v.1 := by
          rintro (hm | hm)
          · have : s ∈ B ⟨v, u₀⟩ := Finset.mem_inter.mpr ⟨hsS, Set.mem_toFinset.mpr hm⟩
            simp [he0] at this
          · have : s ∈ B ⟨v, u⟩ := Finset.mem_inter.mpr ⟨hsS, Set.mem_toFinset.mpr hm⟩
            simp [he1] at this
        obtain ⟨hd1, hd2⟩ := hdist s hs_out
        apply hdiff
        simp only [e₁, e₂, SimpleGraph.edgeDist_mk, hd1, hd2]
      calc Fintype.card (T.terminalLeafSet v.1) - 1
          = (Finset.univ.erase u₀).card := (Finset.card_erase_of_mem (Finset.mem_univ u₀)).symm
        _ = ∑ _u ∈ Finset.univ.erase u₀, 1 := by simp
        _ ≤ ∑ u ∈ Finset.univ.erase u₀, (B ⟨v, u⟩).card := Finset.sum_le_sum hother
        _ ≤ ∑ u : T.terminalLeafSet v.1, (B ⟨v, u⟩).card :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset u₀ Finset.univ)
  let E := (Set.toFinite T.exteriorBranchSet).toFinset
  have hsum_sub : ∑ v : T.exteriorBranchSet, (T.terminalDegree v.1 - 1) =
      T.leafSet.ncard - T.exteriorBranchSet.ncard := by
    have hbij : ∑ v : T.exteriorBranchSet, (T.terminalDegree v.1 - 1) =
        ∑ v ∈ E, (T.terminalDegree v - 1) :=
      Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ (Set.Finite.mem_toFinset _).mpr v.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (Set.Finite.mem_toFinset _).mp hv⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have h1 : ∑ v ∈ E, (T.terminalDegree v - 1) + E.card = ∑ v ∈ E, T.terminalDegree v := by
      rw [show E.card = ∑ _v ∈ E, 1 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have := ((Set.Finite.mem_toFinset _).mp hv).terminalDegree_pos
      omega
    have hleaf := hT.ncard_leafSet_eq_sum_terminalDegree hb
    have hext := Set.ncard_eq_toFinset_card T.exteriorBranchSet (Set.toFinite _)
    change T.leafSet.ncard = ∑ v ∈ E, T.terminalDegree v at hleaf
    change T.exteriorBranchSet.ncard = E.card at hext
    omega
  exact hsum_sub ▸ (Finset.sum_le_sum fun v _ ↦ per_v v).trans htot

/-- If a finite tree $T$ has $k \ge 1$ exterior major vertices all of uniform terminal degree
$\alpha \ge 3$, then $\mathrm{edim}(T) = \dim(T) = (\alpha - 1) k$,
$\mathrm{edim}_f(T) = \dim_f(T) = (\alpha / 2) k$, and
$\mathrm{edim}(T) - \mathrm{edim}_f(T) = ((\alpha - 2) / 2) k$. -/
theorem tree_edim_and_edim_frac_of_uniform_terminalDegree [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k α : ℕ} (hk : 1 ≤ k) (hα : 3 ≤ α)
    (hext_card : T.exteriorBranchSet.ncard = k)
    (hunif : ∀ v ∈ T.exteriorBranchSet, T.terminalDegree v = α) :
    T.edgeMetricDim = (α - 1) * k ∧
      T.metricDim = (α - 1) * k ∧
      T.fractionalEdgeMetricDim = ((α : ℝ) / 2) * (k : ℝ) ∧
      T.fractionalMetricDim = ((α : ℝ) / 2) * (k : ℝ) ∧
      (T.edgeMetricDim : ℝ) - T.fractionalEdgeMetricDim = (((α : ℝ) - 2) / 2) * (k : ℝ) := by
  classical
  have hne_ext : T.exteriorBranchSet.Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hne_ext
  have hb : ∃ v : V, T.IsBranchVertex v := ⟨v₀, hv₀.isBranchVertex⟩
  have hcard4 : 4 ≤ Fintype.card V := by
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23⟩ := isBranchVertex_iff.mp hv₀.isBranchVertex
    have hsub : ({v₀, a₁, a₂, a₃} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ,
      Finset.card_insert_of_notMem (by simp [ha₁.ne, ha₂.ne, ha₃.ne]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_pair h23] at hle
    exact hle
  have hleaf : T.leafSet.ncard = α * k := by
    let E := (Set.toFinite T.exteriorBranchSet).toFinset
    have hl := hT.ncard_leafSet_eq_sum_terminalDegree hb
    change T.leafSet.ncard = ∑ v ∈ E, T.terminalDegree v at hl
    have hc : ∑ v ∈ E, T.terminalDegree v = ∑ v ∈ E, α :=
      Finset.sum_congr rfl fun v hv ↦ hunif v ((Set.Finite.mem_toFinset _).mp hv)
    have hEcard : E.card = k := by
      rw [← Set.ncard_eq_toFinset_card T.exteriorBranchSet (Set.toFinite _), hext_card]
    rw [hl, hc, Finset.sum_const, smul_eq_mul, hEcard, Nat.mul_comm]
  have hex1_zero : exteriorMajorDegOneCount T = 0 := by
    rw [exteriorMajorDegOneCount_def]
    have hemp : exteriorMajorDegOneSet T = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        obtain ⟨hw1, hw2⟩ := mem_exteriorMajorDegOneSet.mp hw
        have h2 := hunif w hw1
        omega
    rw [hemp, Set.ncard_empty]
  have hdim : T.metricDim = (α - 1) * k := by
    rw [hT.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet hb, hleaf, hext_card]
    calc α * k - k = ((α - 1) + 1) * k - k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ α)]
      _ = (α - 1) * k + k - k := by rw [Nat.add_mul, Nat.one_mul]
      _ = (α - 1) * k := Nat.add_sub_cancel _ _
  have hedim : T.edgeMetricDim = (α - 1) * k :=
    (tree_edgeMetricDim_eq_metricDim hT hb).trans hdim
  have hfedim : T.fractionalEdgeMetricDim = ((α : ℝ) / 2) * (k : ℝ) := by
    rw [tree_fractionalEdgeMetricDim_eq hT (by omega : 3 ≤ Fintype.card V), hleaf, hex1_zero]
    push_cast
    ring
  have hfdim : T.fractionalMetricDim = ((α : ℝ) / 2) * (k : ℝ) :=
    (tree_fractionalEdgeMetricDim_eq_fractionalMetricDim hT (by omega)).symm.trans hfedim
  refine ⟨hedim, hdim, hfedim, hfdim, ?_⟩
  rw [hedim, hfedim, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ α), Nat.cast_one]
  ring

/-- Explicit caterpillar tree `uniformMajorTree k α` on `Fin k × Option (Fin α)` consisting of a
path of $k$ spine vertices `(i, none)` each attached to $\alpha$ pendant leaves `(i, some t)`. -/
def uniformMajorTree (k α : ℕ) : SimpleGraph (Fin k × Option (Fin α)) where
  Adj u v :=
    match u.2, v.2 with
    | none, none => u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1
    | none, some _ => u.1 = v.1
    | some _, none => u.1 = v.1
    | some _, some _ => False
  symm.symm u v := by
    rcases u with ⟨i, o₁⟩
    rcases v with ⟨j, o₂⟩
    cases o₁ <;> cases o₂
    · exact Or.symm
    · exact Eq.symm
    · exact Eq.symm
    · exact id
  loopless.irrefl u := by
    rcases u with ⟨i, o⟩
    cases o <;> simp

private lemma uniformMajorTree_isTree {k α : ℕ} (hk : 1 ≤ k) :
    (uniformMajorTree k α).IsTree := by
  refine ⟨?_, ?_⟩
  · have reach_spine : ∀ n : ℕ, ∀ hn : n < k,
        (uniformMajorTree k α).Reachable (⟨0, hk⟩, none) (⟨n, hn⟩, none) := by
      intro n
      induction n with
      | zero => intro _; exact Reachable.refl _
      | succ n ih =>
        intro hn
        exact (ih (by omega)).trans (Adj.reachable (Or.inl rfl))
    have reach_zero : ∀ v : Fin k × Option (Fin α),
        (uniformMajorTree k α).Reachable (⟨0, hk⟩, none) v := by
      rintro ⟨i, (_ | t)⟩
      · exact reach_spine i.1 i.2
      · exact (reach_spine i.1 i.2).trans (Adj.reachable (by rfl))
    have : Nonempty (Fin k × Option (Fin α)) := ⟨(⟨0, hk⟩, none)⟩
    exact Connected.mk fun u v ↦ (reach_zero u).symm.trans (reach_zero v)
  · rw [isAcyclic_iff_forall_adj_isBridge]
    intro u v hadj
    rw [isBridge_iff]
    rintro ⟨w⟩
    have cut_sep : ∀ (P : Fin k × Option (Fin α) → Prop),
        P u → ¬ P v →
        (∀ a b, (uniformMajorTree k α).Adj a b → s(a, b) ≠ s(u, v) → (P a ↔ P b)) → False := by
      intro P hPu hPv hpres
      have walk_pres : ∀ {x y} (p : ((uniformMajorTree k α).deleteEdges {s(u, v)}).Walk x y),
          P x → P y := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons a b c hab q ih =>
          rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
          exact fun ha ↦ ih ((hpres a b hab.1 hab.2).mp ha)
      exact hPv (walk_pres w hPu)
    rcases u with ⟨i, (_ | t₁)⟩ <;> rcases v with ⟨j, (_ | t₂)⟩
    · dsimp [uniformMajorTree] at hadj
      rcases hadj with hij | hji
      · refine cut_sep (fun x ↦ x.1.1 ≤ i.1) (le_rfl) (by dsimp; omega) fun a b hab hne ↦ ?_
        rcases a with ⟨a₁, (_ | _)⟩ <;> rcases b with ⟨b₁, (_ | _)⟩
        · dsimp [uniformMajorTree] at hab
          rcases hab with h1 | h2
          · by_cases ha_i : a₁.1 = i.1
            · exfalso; apply hne
              have ha_eq : a₁ = i := Fin.ext ha_i
              have hb_eq : b₁ = j := Fin.ext (by omega)
              rw [ha_eq, hb_eq]
            · dsimp; omega
          · by_cases hb_i : b₁.1 = i.1
            · exfalso; apply hne
              have hb_eq : b₁ = i := Fin.ext hb_i
              have ha_eq : a₁ = j := Fin.ext (by omega)
              rw [ha_eq, hb_eq]; exact Sym2.eq_swap
            · dsimp; omega
        · change a₁ = b₁ at hab; subst hab; rfl
        · change a₁ = b₁ at hab; subst hab; rfl
        · exact hab.elim
      · refine cut_sep (fun x ↦ j.1 < x.1.1) (by dsimp; omega) (by dsimp; omega)
          fun a b hab hne ↦ ?_
        rcases a with ⟨a₁, (_ | _)⟩ <;> rcases b with ⟨b₁, (_ | _)⟩
        · dsimp [uniformMajorTree] at hab
          rcases hab with h1 | h2
          · by_cases ha_j : a₁.1 = j.1
            · exfalso; apply hne
              have ha_eq : a₁ = j := Fin.ext ha_j
              have hb_eq : b₁ = i := Fin.ext (by omega)
              rw [ha_eq, hb_eq]; exact Sym2.eq_swap
            · dsimp; omega
          · by_cases hb_j : b₁.1 = j.1
            · exfalso; apply hne
              have hb_eq : b₁ = j := Fin.ext hb_j
              have ha_eq : a₁ = i := Fin.ext (by omega)
              rw [ha_eq, hb_eq]
            · dsimp; omega
        · change a₁ = b₁ at hab; subst hab; rfl
        · change a₁ = b₁ at hab; subst hab; rfl
        · exact hab.elim
    · change i = j at hadj; subst hadj
      refine cut_sep (fun x ↦ x ≠ (i, some t₂)) (by simp) (by simp) fun a b hab hne ↦ ?_
      rcases a with ⟨a₁, (_ | s₁)⟩ <;> rcases b with ⟨b₁, (_ | s₂)⟩
      · simp
      · change a₁ = b₁ at hab; subst hab
        by_cases heq : a₁ = i ∧ s₂ = t₂
        · exfalso; exact hne (by rw [heq.1, heq.2])
        · simp [Prod.ext_iff, heq]
      · change a₁ = b₁ at hab; subst hab
        by_cases heq : a₁ = i ∧ s₁ = t₂
        · exfalso; exact hne (by rw [heq.1, heq.2]; exact Sym2.eq_swap)
        · simp [Prod.ext_iff, heq]
      · exact hab.elim
    · change i = j at hadj; subst hadj
      refine cut_sep (fun x ↦ x = (i, some t₁)) rfl (by simp) fun a b hab hne ↦ ?_
      rcases a with ⟨a₁, (_ | s₁)⟩ <;> rcases b with ⟨b₁, (_ | s₂)⟩
      · simp
      · change a₁ = b₁ at hab; subst hab
        by_cases heq : a₁ = i ∧ s₂ = t₁
        · exfalso; exact hne (by rw [heq.1, heq.2]; exact Sym2.eq_swap)
        · simp [Prod.ext_iff, heq]
      · change a₁ = b₁ at hab; subst hab
        by_cases heq : a₁ = i ∧ s₁ = t₁
        · exfalso; exact hne (by rw [heq.1, heq.2])
        · simp [Prod.ext_iff, heq]
      · exact hab.elim
    · exact hadj.elim

private lemma uniformMajorTree_exterior_and_terminal {k α : ℕ} (hk : 1 ≤ k) (hα : 3 ≤ α) :
    (uniformMajorTree k α).exteriorBranchSet.ncard = k ∧
      ∀ v ∈ (uniformMajorTree k α).exteriorBranchSet,
        (uniformMajorTree k α).terminalDegree v = α := by
  let T := uniformMajorTree k α
  have hT : T.IsTree := uniformMajorTree_isTree hk
  have spine_br : ∀ i : Fin k, T.IsBranchVertex (i, none) := fun i ↦ by
    let t₀ : Fin α := ⟨0, by omega⟩
    let t₁ : Fin α := ⟨1, by omega⟩
    let t₂ : Fin α := ⟨2, by omega⟩
    exact ⟨(i, some t₀), (i, some t₁), (i, some t₂), rfl, rfl, rfl,
      by simp [t₀, t₁], by simp [t₀, t₂], by simp [t₁, t₂]⟩
  have pendant_leaf : ∀ (i : Fin k) (t : Fin α), T.IsLeaf (i, some t) := fun i t ↦
    ⟨(i, none), rfl, fun w hw ↦ by
      rcases w with ⟨j, (_ | _)⟩
      · change i = j at hw; exact Prod.ext hw.symm rfl
      · exact hw.elim⟩
  have pendant_not_br : ∀ (i : Fin k) (t : Fin α), ¬ T.IsBranchVertex (i, some t) :=
    fun i t hbr ↦ hbr.not_isLeaf (pendant_leaf i t)
  have spine_not_leaf : ∀ i : Fin k, ¬ T.IsLeaf (i, none) :=
    fun i hl ↦ (spine_br i).not_isLeaf hl
  have term_set : ∀ i : Fin k,
      T.terminalLeafSet (i, none) = Set.range (fun t : Fin α ↦ (i, some t)) := by
    intro i
    ext u
    simp only [mem_terminalLeafSet_iff, Set.mem_range]
    refine ⟨fun hu ↦ ?_, ?_⟩
    · rcases u with ⟨j, (_ | t)⟩
      · exact (spine_not_leaf j hu.isLeaf).elim
      · by_cases hij : j = i
        · subst hij; exact ⟨t, rfl⟩
        · exfalso
          have hlt := hu.dist_lt (spine_br j) (fun h ↦ hij (Prod.mk.inj h).1)
          have hd1 : T.dist (j, some t) (j, none) = 1 := dist_eq_one_iff_adj.mpr (by rfl)
          have hadj_not : ¬ T.Adj (j, some t) (i, none) := fun h ↦ hij h
          have hd2 : 2 ≤ T.dist (j, some t) (i, none) := by
            obtain ⟨p, hp⟩ := (hT.connected (j, some t) (i, none)).exists_walk_length_eq_dist
            rw [← hp]
            cases p with
            | cons ha q =>
              cases q with
              | nil => exact (hadj_not ha).elim
              | cons _ _ => simp
          omega
    · rintro ⟨t, rfl⟩
      refine ⟨spine_br i, pendant_leaf i t, fun w hw hne ↦ ?_⟩
      rcases w with ⟨j, (_ | s)⟩
      · have hij : i ≠ j := fun h ↦ hne (Prod.ext h.symm rfl)
        have hd1 : T.dist (i, some t) (i, none) = 1 := dist_eq_one_iff_adj.mpr (by rfl)
        have hadj_not : ¬ T.Adj (i, some t) (j, none) := hij
        have hd2 : 2 ≤ T.dist (i, some t) (j, none) := by
          obtain ⟨p, hp⟩ := (hT.connected (i, some t) (j, none)).exists_walk_length_eq_dist
          rw [← hp]
          cases p with
          | cons ha q =>
            cases q with
            | nil => exact (hadj_not ha).elim
            | cons _ _ => simp
        omega
      · exact (pendant_not_br j s hw).elim
  have term_deg : ∀ i : Fin k, T.terminalDegree (i, none) = α := fun i ↦ by
    rw [terminalDegree_def, term_set i, ← Set.image_univ,
      Set.ncard_image_of_injective _ (fun _ _ h ↦ Option.some.inj (Prod.mk.inj h).2),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have ext_eq : T.exteriorBranchSet =
      Set.range (fun i : Fin k ↦ ((i, none) : Fin k × Option (Fin α))) := by
    ext v
    simp only [mem_exteriorBranchSet_iff, Set.mem_range]
    refine ⟨fun hv ↦ ?_, ?_⟩
    · rcases v with ⟨i, (_ | s)⟩
      · exact ⟨i, rfl⟩
      · exact (pendant_not_br i s hv.isBranchVertex).elim
    · rintro ⟨i, rfl⟩
      exact ⟨spine_br i, by rw [term_deg i]; omega⟩
  refine ⟨?_, ?_⟩
  · rw [ext_eq, ← Set.image_univ,
      Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro v hv
    rw [ext_eq] at hv
    obtain ⟨i, rfl⟩ := hv
    exact term_deg i

/-- There exist finite trees $T$ for which $\mathrm{edim}(T) - \mathrm{edim}_f(T)$ is arbitrarily
large. -/
theorem exists_isTree_edim_sub_edim_frac_gt (M : ℝ) :
    ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W),
      T.IsTree ∧ M < (T.edgeMetricDim : ℝ) - T.fractionalEdgeMetricDim := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max M 1)
  let k := 2 * m + 1
  have hk : 1 ≤ k := by omega
  have hα : 3 ≤ (3 : ℕ) := le_rfl
  have hT := uniformMajorTree_isTree (α := 3) hk
  obtain ⟨hext, hunif⟩ := uniformMajorTree_exterior_and_terminal hk hα
  obtain ⟨_, _, _, _, hdiff⟩ :=
    tree_edim_and_edim_frac_of_uniform_terminalDegree hT hk hα hext hunif
  refine ⟨Fin k × Option (Fin 3), inferInstance, uniformMajorTree k 3, hT, ?_⟩
  rw [hdiff]
  have hM_lt : M < (m : ℝ) := (le_max_left M 1).trans_lt hm
  have hkR : (k : ℝ) = 2 * (m : ℝ) + 1 := by dsimp [k]; push_cast; ring
  linarith

end TreeSeparationRemark

end Papers.arxiv_2103_07375
