module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Dai, "Minimum leader selection for
   Structural Controllability of Undirected Graphs with Leader-follower Framework",
   arXiv:2112.01169, https://arxiv.org/abs/2112.01169. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01169.CriticalSets

/-!
# Simplification Graph and Necessary Conditions for Minimal Perfect Critical Sets in Trees

This module formalizes the simplification-graph eigenvector transfer and the structural
necessary conditions for critical sets, perfect critical sets, and minimal perfect critical sets
(MPCS) of trees from Sections 3.1–3.3 of Li Dai's *Minimum leader selection for Structural
Controllability of Undirected Graphs with Leader-follower Framework* (`arXiv:2112.01169`).

## Main declarations

- **Simplification graph (`§3.1`)**:
  `isLaplacianEigenvector_simplifiedGraph_of_support`,
  `isLaplacianEigenvector_of_simplifiedGraph_sum_zero`, `isCriticalSet_simplifiedGraph_iff`, and
  `not_isCriticalSet_simplifiedGraph_iff_unamended`.
- **Pendant-vertex and leaf-leader criteria (`§3.2`)**:
  `two_le_card_pendant_of_isCriticalSet_of_isTree`,
  `isLeaderControllable_of_card_inter_pendant_le_one`, and
  `not_connected_induce_of_isPerfectCriticalSet_of_isTree`.
- **Structure of the simplification graph (`§3.2`)**:
  `simplifiedCompl_adj_false_of_isMinimalPerfectCriticalSet`,
  `simplifiedGraph_degree_eq_two_of_isMinimalPerfectCriticalSet`, and
  `simplifiedGraph_isTree_of_isMinimalPerfectCriticalSet_of_three_le_card`.
- **Nonexistence of isolated MPCS of size at least 3 (`§3.3`)**:
  `not_isMinimalPerfectCriticalSet_of_isolated_of_three_le_card` and
  `isMinimalPerfectCriticalSet_isolated_iff`.

## Source correspondence

- `main.tex` §3.1 (L305-317): simplification graph `\tilde{G}`
  and eigenvector/critical-set transfer.
- `main.tex` §3.2 (L320-465): `\label{proposition4}`, and `\label{propositionForDegreeInBarS}`.
- `main.tex` §3.3 (L579-595): `\label{TheoremForIsolatedVertexSet}`
  and its characterization of isolated MPCSs of size 2.

## Formalization Notes

- In `\label{proposition4}` and `\label{theoremForLeafivesLeaders}`, the tree `G` must be
  nontrivial (`2 ≤ |V|`), since a 1-vertex tree has no vertices of degree 1.
- In §3.1 (L315-316), the backward direction of the critical-set equivalence for `\tilde{G}`
  requires either no outside vertex adjacent to all of `S` or connectedness of `\tilde{G}` (and
  `|S| ≥ 2`), as disconnecting `\tilde{G}` by deleting universal neighbors in `\bar{S}` can
  otherwise create isolated components in `\tilde{G}`
  (`not_isCriticalSet_simplifiedGraph_iff_unamended`).
- In §3.3 (L594-595), the characterization of isolated MPCSs requires `2 ≤ |V|`, since the full
  vertex set of a 1-vertex graph is a singleton MPCS.
-/

public section

namespace Papers.arxiv_2112_01169

open scoped Matrix

section SimplificationGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Decidability of adjacency in the simplification graph `simplifiedGraph G S`. -/
instance instDecidableRelSimplifiedGraphAdj {S : Finset V} :
    DecidableRel (simplifiedGraph G S).Adj :=
  fun u v ↦ decidable_of_iff' _ (simplifiedGraph_adj G S u v)

variable {G}

private lemma lapMatrix_mulVec_apply_univ {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (z : W → ℝ) (v : W) :
    (H.lapMatrix ℝ *ᵥ z) v = ∑ u : W, if H.Adj v u then z v - z u else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp [SimpleGraph.mem_neighborFinset]

private lemma simplifiedS_card_eq (S : Finset V) :
    (simplifiedS G S).card = S.card := by
  refine Finset.card_bij (fun v _ ↦ v.1)
    (fun v hv ↦ (mem_simplifiedS_iff G S v).mp hv)
    (fun a₁ _ a₂ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, subset_simplifiedVerts G S hv⟩, ?_, rfl⟩)
  exact (mem_simplifiedS_iff G S _).mpr hv

private lemma sum_simplifiedS_eq (S : Finset V) (y : V → ℝ) (y' : ↥(simplifiedVerts G S) → ℝ)
    (hy' : ∀ v : ↥(simplifiedVerts G S), y' v = y v.1) :
    ∑ u ∈ simplifiedS G S, y' u = ∑ u ∈ S, y u := by
  refine Finset.sum_bij (fun u _ ↦ u.1)
    (fun u hu ↦ (mem_simplifiedS_iff G S u).mp hu)
    (fun a₁ _ a₂ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, subset_simplifiedVerts G S hu⟩,
      (mem_simplifiedS_iff G S _).mpr hu, rfl⟩)
    (fun u _ ↦ hy' u)

private lemma lapMatrix_mulVec_eq_simplifiedGraph_add {S : Finset V} (y : V → ℝ)
    (y' : ↥(simplifiedVerts G S) → ℝ)
    (hy' : ∀ v : ↥(simplifiedVerts G S), y' v = y v.1)
    (hzero : ∀ w ∉ S, y w = 0)
    (v : ↥(simplifiedVerts G S)) :
    (G.lapMatrix ℝ *ᵥ y) v.1 =
      ((simplifiedGraph G S).lapMatrix ℝ *ᵥ y') v +
        if v.1 ∈ S then
          ((Finset.univ.filter fun w ↦ w ∉ S ∧ neighborsIn G S w = S).card : ℝ) * y' v
        else 0 := by
  rw [lapMatrix_mulVec_apply_univ, lapMatrix_mulVec_apply_univ]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ simplifiedVerts G S)]
  have hkeep :
      (∑ u ∈ Finset.univ.filter (· ∈ simplifiedVerts G S),
        if G.Adj v.1 u then y v.1 - y u else 0) =
        ∑ u : ↥(simplifiedVerts G S),
          if (simplifiedGraph G S).Adj v u then y' v - y' u else 0 := by
    refine Finset.sum_bij (fun (u : V) hu ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun u _ ↦ ?_)
    simp [simplifiedGraph_adj, hy']
  rw [hkeep]
  congr 1
  by_cases hvS : v.1 ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvS h]
    have hdrop :
        (∑ u ∈ Finset.univ.filter (· ∉ simplifiedVerts G S),
          if G.Adj v.1 u then y v.1 - y u else 0) =
          ∑ u ∈ Finset.univ.filter (· ∉ simplifiedVerts G S),
            if neighborsIn G S u = S then y' v else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huV : u ∉ simplifiedVerts G S := (Finset.mem_filter.mp hu).2
      have huS : u ∉ S := fun h ↦ huV (subset_simplifiedVerts G S h)
      have hyu : y u = 0 := hzero u huS
      rw [mem_simplifiedVerts_iff, not_or, not_and_or] at huV
      rcases huV.2 with hnot | hfull
      · have hemp : neighborsIn G S u = ∅ := by
          simpa [Finset.not_nonempty_iff_eq_empty] using hnot
        have hnadj : ¬ G.Adj v.1 u := by
          intro hadj
          have hmem : v.1 ∈ neighborsIn G S u :=
            (mem_neighborsIn_iff G S u v.1).mpr ⟨hadj.symm, hvS⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty v.1 hmem
        have hne : neighborsIn G S u ≠ S := by
          intro heq
          rw [heq] at hemp
          exact Finset.Nonempty.ne_empty ⟨v.1, hvS⟩ hemp
        simp [hnadj, hne]
      · have hfull' : neighborsIn G S u = S := not_ne_iff.mp hfull
        have hadj : G.Adj v.1 u := by
          have hmem : v.1 ∈ neighborsIn G S u := hfull'.symm ▸ hvS
          exact ((mem_neighborsIn_iff G S u v.1).mp hmem).1.symm
        simp [hadj, hfull', hyu, hy']
    rw [hdrop, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    refine congrArg (fun s : Finset V ↦ (s.card : ℝ)) ?_
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_simplifiedVerts_iff, not_or,
      not_and_or]
    constructor
    · rintro ⟨⟨hwS, _⟩, hfull⟩
      exact ⟨hwS, hfull⟩
    · rintro ⟨hwS, hfull⟩
      exact ⟨⟨hwS, Or.inr (not_not.mpr hfull)⟩, hfull⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvS]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have huV : u ∉ simplifiedVerts G S := (Finset.mem_filter.mp hu).2
    have huS : u ∉ S := fun h ↦ huV (subset_simplifiedVerts G S h)
    simp [hzero v.1 hvS, hzero u huS]

private lemma lapMatrix_mulVec_of_notMem_simplifiedVerts {S : Finset V} (y : V → ℝ)
    (hzero : ∀ w ∉ S, y w = 0) {w : V} (hw : w ∉ simplifiedVerts G S) :
    (G.lapMatrix ℝ *ᵥ y) w =
      if neighborsIn G S w = S then - ∑ u ∈ S, y u else 0 := by
  have hwS : w ∉ S := fun h ↦ hw (subset_simplifiedVerts G S h)
  have hyw : y w = 0 := hzero w hwS
  rw [lapMatrix_mulVec_apply_univ]
  rw [mem_simplifiedVerts_iff, not_or, not_and_or] at hw
  rcases hw.2 with hnot | hfull
  · have hemp : neighborsIn G S w = ∅ := by
      simpa [Finset.not_nonempty_iff_eq_empty] using hnot
    have hzeroSum : (∑ u : V, if G.Adj w u then y w - y u else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases huS : u ∈ S
      · have hnadj : ¬ G.Adj w u := by
          intro hadj
          have hmem : u ∈ neighborsIn G S w :=
            (mem_neighborsIn_iff G S w u).mpr ⟨hadj, huS⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty u hmem
        simp [hnadj]
      · simp [hyw, hzero u huS]
    rw [hzeroSum]
    by_cases hS_eq : neighborsIn G S w = S
    · have hS0 : S = ∅ := hS_eq.symm.trans hemp
      simp [hS0]
    · simp [hS_eq]
  · have hfull' : neighborsIn G S w = S := not_ne_iff.mp hfull
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hfull' h,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have hcomp0 : (∑ u ∈ Finset.univ.filter (· ∉ S),
        if G.Adj w u then y w - y u else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      simp [hyw, hzero u (Finset.mem_filter.mp hu).2]
    rw [hcomp0, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun u _ ↦ u)
      (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ h)
      (fun u hu ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
      (fun u hu ↦ ?_)
    have huS : u ∈ S := (Finset.mem_filter.mp hu).2
    have hmem : u ∈ neighborsIn G S w := hfull'.symm ▸ huS
    have hadj : G.Adj w u := ((mem_neighborsIn_iff G S w u).mp hmem).1
    simp [hadj, hyw]

/-- Restricting a Laplacian eigenvector of `G` supported on `S` to `simplifiedVerts G S`
yields a Laplacian eigenvector of `simplifiedGraph G S` with eigenvalue shifted down by the
number of vertices outside `S` adjacent to every vertex of `S`. -/
theorem isLaplacianEigenvector_simplifiedGraph_of_support {S : Finset V} {μ : ℝ} {y : V → ℝ}
    (hy : IsLaplacianEigenvector G μ y) (hzero : ∀ v ∉ S, y v = 0) :
    IsLaplacianEigenvector (simplifiedGraph G S)
      (μ - ((Finset.univ.filter fun w ↦ w ∉ S ∧ neighborsIn G S w = S).card : ℝ))
      (fun v ↦ y v.1) := by
  let y' : ↥(simplifiedVerts G S) → ℝ := fun v ↦ y v.1
  let m : ℝ := ((Finset.univ.filter fun w ↦ w ∉ S ∧ neighborsIn G S w = S).card : ℝ)
  rw [isLaplacianEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro hy'0
    apply hy.ne_zero
    funext v
    by_cases hv : v ∈ S
    · have hv' := congrFun hy'0 ⟨v, subset_simplifiedVerts G S hv⟩
      simpa [y'] using hv'
    · exact hzero v hv
  · funext v
    have hrel := lapMatrix_mulVec_eq_simplifiedGraph_add y y' (fun _ ↦ rfl) hzero v
    have hGv := congrFun hy.mulVec_eq v.1
    rw [Pi.smul_apply, smul_eq_mul] at hGv ⊢
    by_cases hvS : v.1 ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvS h] at hrel
      change ((simplifiedGraph G S).lapMatrix ℝ *ᵥ y') v = (μ - m) * y' v
      linarith
    · have hyv : y v.1 = 0 := hzero v.1 hvS
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvS, add_zero] at hrel
      change ((simplifiedGraph G S).lapMatrix ℝ *ᵥ y') v = (μ - m) * y' v
      rw [← hrel, hGv]
      simp [y', hyv]

/-- Extending a Laplacian eigenvector `y'` of `simplifiedGraph G S` vanishing outside
`simplifiedS G S` by `0` outside `simplifiedVerts G S` yields a Laplacian eigenvector of `G` with
shifted eigenvalue whenever either `y'` sums to `0` over `S` or no vertex outside `S` is adjacent
to all of `S`. -/
theorem isLaplacianEigenvector_of_simplifiedGraph_sum_zero {S : Finset V} {μ : ℝ}
    {y' : ↥(simplifiedVerts G S) → ℝ}
    (hy' : IsLaplacianEigenvector (simplifiedGraph G S) μ y')
    (hzero : ∀ v ∉ simplifiedS G S, y' v = 0)
    (hbal : (∑ u ∈ simplifiedS G S, y' u = 0) ∨ ∀ w ∉ S, neighborsIn G S w ≠ S) :
    IsLaplacianEigenvector G
      (μ + ((Finset.univ.filter fun w ↦ w ∉ S ∧ neighborsIn G S w = S).card : ℝ))
      (fun v ↦ if hv : v ∈ simplifiedVerts G S then y' ⟨v, hv⟩ else 0) := by
  let y : V → ℝ := fun v ↦ if hv : v ∈ simplifiedVerts G S then y' ⟨v, hv⟩ else 0
  have hy_zero : ∀ w ∉ S, y w = 0 := by
    intro w hwS
    dsimp only [y]
    split_ifs with hwV
    · have hw_not : (⟨w, hwV⟩ : ↥(simplifiedVerts G S)) ∉ simplifiedS G S := by
        simpa [mem_simplifiedS_iff] using hwS
      exact hzero ⟨w, hwV⟩ hw_not
    · rfl
  have hy'_eq : ∀ v : ↥(simplifiedVerts G S), y' v = y v.1 := by
    intro v
    dsimp only [y]
    split_ifs with hv
    · rfl
    · exact absurd v.2 hv
  rw [isLaplacianEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro hy0
    apply hy'.ne_zero
    funext v
    have hv0 := congrFun hy0 v.1
    split_ifs at hv0 with hv
    · exact hv0
    · exact absurd v.2 hv
  · funext v
    change (G.lapMatrix ℝ *ᵥ y) v =
      (μ + ((Finset.univ.filter fun w ↦ w ∉ S ∧ neighborsIn G S w = S).card : ℝ)) • y v
    rw [smul_eq_mul]
    by_cases hv : v ∈ simplifiedVerts G S
    · have hrel := lapMatrix_mulVec_eq_simplifiedGraph_add y y' hy'_eq hy_zero ⟨v, hv⟩
      have hGv := congrFun hy'.mulVec_eq ⟨v, hv⟩
      rw [Pi.smul_apply, smul_eq_mul] at hGv
      by_cases hvS : v ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvS h] at hrel
        have hyv : y v = y' ⟨v, hv⟩ := (hy'_eq ⟨v, hv⟩).symm
        rw [hrel, hGv, hyv]
        ring
      · have hy'v : y' ⟨v, hv⟩ = 0 := hzero ⟨v, hv⟩ (by simpa [mem_simplifiedS_iff] using hvS)
        have hyv : y v = 0 := hy_zero v hvS
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvS, add_zero] at hrel
        rw [hrel, hGv, hy'v, hyv]
        ring
    · have hrel := lapMatrix_mulVec_of_notMem_simplifiedVerts y hy_zero hv
      have hvS : v ∉ S := fun h ↦ hv (subset_simplifiedVerts G S h)
      have hyv : y v = 0 := hy_zero v hvS
      rw [hrel, hyv, mul_zero]
      split_ifs with hfull
      · rcases hbal with hsum | hne
        · have hSsum : ∑ u ∈ S, y u = ∑ u ∈ simplifiedS G S, y' u :=
            (sum_simplifiedS_eq S y y' hy'_eq).symm
          rw [hSsum, hsum, neg_zero]
        · exact absurd hfull (hne v hvS)
      · rfl

/-- Critical-set equivalence between `G` and `simplifiedGraph G S` when `2 ≤ S.card` and either
no vertex outside `S` is adjacent to every vertex of `S` or `simplifiedGraph G S` is connected. -/
theorem isCriticalSet_simplifiedGraph_iff {S : Finset V} (hcard : 2 ≤ S.card)
    (hcond : (∀ w ∉ S, neighborsIn G S w ≠ S) ∨ (simplifiedGraph G S).Connected) :
    IsCriticalSet G S ↔ IsCriticalSet (simplifiedGraph G S) (simplifiedS G S) := by
  constructor
  · intro hS
    rw [isCriticalSet_iff] at hS ⊢
    obtain ⟨hne, μ, y, hy, hzero⟩ := hS
    refine ⟨?_, _, fun v ↦ y v.1, isLaplacianEigenvector_simplifiedGraph_of_support hy hzero, ?_⟩
    · obtain ⟨v, hv⟩ := hne
      exact ⟨⟨v, subset_simplifiedVerts G S hv⟩, (mem_simplifiedS_iff G S _).mpr hv⟩
    · intro v hv
      exact hzero v.1 (by simpa [mem_simplifiedS_iff] using hv)
  · intro hS
    rw [isCriticalSet_iff] at hS
    obtain ⟨_, μ, y', hy', hzero'⟩ := hS
    rcases hcond with hne_all | hconn_sub
    · rw [isCriticalSet_iff]
      refine ⟨Finset.card_pos.mp (by omega), _, _,
        isLaplacianEigenvector_of_simplifiedGraph_sum_zero hy' hzero' (Or.inr hne_all), ?_⟩
      intro w hwS
      split_ifs with hwV
      · have hw_not : (⟨w, hwV⟩ : ↥(simplifiedVerts G S)) ∉ simplifiedS G S := by
          simpa [mem_simplifiedS_iff] using hwS
        exact hzero' ⟨w, hwV⟩ hw_not
      · rfl
    · by_cases hcompl : (simplifiedCompl G S).Nonempty
      · obtain ⟨w₀, hw₀⟩ := hcompl
        have hw₀_not : w₀ ∉ simplifiedS G S := by
          simpa [mem_simplifiedS_iff] using (mem_simplifiedCompl_iff G S w₀).mp hw₀
        have hsum_univ : ∑ u : ↥(simplifiedVerts G S), y' u = 0 :=
          (hy'.sum_eq_zero_of_exists_zero hconn_sub ⟨w₀, hzero' w₀ hw₀_not⟩).2
        have hsum_S : ∑ u ∈ simplifiedS G S, y' u = 0 := by
          have hsplit := Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset ↥(simplifiedVerts G S)) (· ∈ simplifiedS G S) (f := y')
          have hfilt :
              (Finset.univ : Finset ↥(simplifiedVerts G S)).filter (· ∈ simplifiedS G S) =
                simplifiedS G S := by
            ext u
            simp
          have hcomp0 :
              ∑ u ∈ (Finset.univ : Finset ↥(simplifiedVerts G S)).filter
                (· ∉ simplifiedS G S), y' u = 0 :=
            Finset.sum_eq_zero fun u hu ↦ hzero' u (Finset.mem_filter.mp hu).2
          rw [hfilt, hcomp0, add_zero] at hsplit
          exact hsplit.trans hsum_univ
        rw [isCriticalSet_iff]
        refine ⟨Finset.card_pos.mp (by omega), _, _,
          isLaplacianEigenvector_of_simplifiedGraph_sum_zero hy' hzero' (Or.inl hsum_S), ?_⟩
        intro w hwS
        split_ifs with hwV
        · have hw_not : (⟨w, hwV⟩ : ↥(simplifiedVerts G S)) ∉ simplifiedS G S := by
            simpa [mem_simplifiedS_iff] using hwS
          exact hzero' ⟨w, hwV⟩ hw_not
        · rfl
      · rw [Finset.not_nonempty_iff_eq_empty] at hcompl
        refine isCriticalSet_of_neighborsIn_empty_or_eq hcard fun v hvS ↦ ?_
        have hvV : v ∉ simplifiedVerts G S := by
          intro hvV
          have hmem : (⟨v, hvV⟩ : ↥(simplifiedVerts G S)) ∈ simplifiedCompl G S :=
            (mem_simplifiedCompl_iff G S _).mpr hvS
          rw [hcompl] at hmem
          exact Finset.notMem_empty _ hmem
        rw [mem_simplifiedVerts_iff, not_or, not_and_or] at hvV
        rcases hvV.2 with hnot | hfull
        · left
          simpa [Finset.not_nonempty_iff_eq_empty] using hnot
        · right
          exact not_ne_iff.mp hfull

/-- Disproof of the unamended backward critical-set equivalence for `\tilde{G}` (§3.1, L315-316):
on `P₄` (`Fin 4`, path `0-1-2-3`), `S = {1, 3}` is a proper subset of size `2`, and `S` is a
critical set of `\tilde{G}` (deleting `2` leaves `3` isolated) even though `S` is not a critical
set of `P₄`. -/
theorem not_isCriticalSet_simplifiedGraph_iff_unamended :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ S.card →
        (IsCriticalSet G S ↔ IsCriticalSet (simplifiedGraph G S) (simplifiedS G S))) := by
  intro h
  let p4 : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  let : DecidableRel p4.Adj := fun i j ↦ inferInstanceAs (Decidable (_ ∨ _))
  have hconn : p4.Connected := ⟨fun u v ↦ by
    have r01 : p4.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
    have r12 : p4.Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
    have r23 : p4.Reachable 2 3 := SimpleGraph.Adj.reachable (by decide)
    have h0 : ∀ x : Fin 4, p4.Reachable 0 x := fun x ↦ match x with
      | 0 => .refl 0 | 1 => r01 | 2 => r01.trans r12 | 3 => (r01.trans r12).trans r23
    exact (h0 u).symm.trans (h0 v)⟩
  let S : Finset (Fin 4) := {1, 3}
  have hCS_tilde : IsCriticalSet (simplifiedGraph p4 S) (simplifiedS p4 S) := by
    have h2 : (2 : Fin 4) ∉ simplifiedVerts p4 S := by
      rw [mem_simplifiedVerts_iff]; rintro (h2S | ⟨_, h2ne⟩)
      · exact absurd h2S (by decide)
      · refine h2ne (Finset.ext fun x ↦ ⟨fun hx ↦ ((mem_neighborsIn_iff p4 S 2 x).mp hx).2, ?_⟩)
        intro hx; refine (mem_neighborsIn_iff p4 S 2 x).mpr ⟨?_, hx⟩
        rcases Finset.mem_insert.mp hx with rfl | hx3
        · decide
        · rw [Finset.mem_singleton.mp hx3]; decide
    have h3 : ∀ u : Fin 4, p4.Adj 3 u → u = 2 := by
      intro u hu; exact Fin.ext (by rcases hu with h1 | h2 <;> omega)
    rw [isCriticalSet_iff]
    refine ⟨⟨⟨3, subset_simplifiedVerts p4 S (by decide)⟩,
      (mem_simplifiedS_iff p4 S _).mpr (by decide)⟩, 0,
      fun v ↦ if v.1 = 3 then 1 else 0, (isLaplacianEigenvector_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro h0; simpa using congrFun h0 ⟨3, subset_simplifiedVerts p4 S (by decide)⟩
    · funext v; rw [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul, zero_mul]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hadj : (simplifiedGraph p4 S).Adj v u
      · have hadjG := (simplifiedGraph_adj p4 S v u).mp hadj
        have hv3 : v.1 ≠ 3 := fun hv3 ↦ h2 ((h3 u.1 (hv3 ▸ hadjG)) ▸ u.2)
        have hu3 : u.1 ≠ 3 := fun hu3 ↦ h2 ((h3 v.1 (hu3 ▸ hadjG.symm)) ▸ v.2)
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hadj hn]; simp [hv3, hu3]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hadj]
    · intro v hv
      have : v.1 ≠ 3 := fun h3' ↦ hv ((mem_simplifiedS_iff p4 S v).mpr (h3' ▸ by decide))
      simp [this]
  obtain ⟨_, μ, y, hy, hzero⟩ := (isCriticalSet_iff p4 S).mp
    ((h (Fin 4) p4 hconn S (by decide) (by decide) (by decide)).mpr hCS_tilde)
  have hy0 : y 0 = 0 := hzero 0 (by decide); have hy2 : y 2 = 0 := hzero 2 (by decide)
  have hL (v : Fin 4) := congrFun hy.mulVec_eq v
  simp only [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul] at hL
  have h0 := hL 0; have h2 := hL 2
  simp only [Fin.sum_univ_four, p4, hy0, hy2, mul_zero] at h0 h2
  have hy1 : y 1 = 0 := by simpa using h0
  have hy3 : y 3 = 0 := by simpa [hy1] using h2
  exact hy.ne_zero (funext fun v ↦ match v with | 0 => hy0 | 1 => hy1 | 2 => hy2 | 3 => hy3)

end SimplificationGraph

section TreeHelpers

private lemma isTree_induce_univ {V : Type*} [Fintype V] {G : SimpleGraph V} (htree : G.IsTree) :
    (G.induce ((Finset.univ : Finset V) : Set V)).IsTree := by
  let e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := fun v ↦ v.1
      invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (SimpleGraph.Iso.isTree_iff e).mpr htree

private lemma isTree_induce_erase_of_degree_one {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V}
    (hU : (G.induce (U : Set V)).IsTree) (x : ↥(U : Set V))
    (hdeg : (G.induce (U : Set V)).degree x = 1) :
    (G.induce ((U.erase x.1 : Finset V) : Set V)).IsTree := by
  let H : SimpleGraph ↥(U : Set V) := G.induce (U : Set V)
  have hconn_compl : (H.induce {x}ᶜ).Connected :=
    SimpleGraph.Connected.induce_compl_singleton_of_degree_eq_one hU.connected hdeg
  have hacyc_compl : (H.induce {x}ᶜ).IsAcyclic := hU.isAcyclic.induce {x}ᶜ
  have htree_compl : (H.induce {x}ᶜ).IsTree := ⟨hconn_compl, hacyc_compl⟩
  let e : (G.induce ((U.erase x.1 : Finset V) : Set V)) ≃g (H.induce {x}ᶜ) :=
    { toFun := fun v ↦
        ⟨⟨v.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp v.2)).2⟩,
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp v.2)).1 (congrArg Subtype.val h)⟩
      invFun := fun v ↦
        ⟨v.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h ↦ v.2 (Subtype.ext h), Finset.mem_coe.mp v.1.2⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (SimpleGraph.Iso.isTree_iff e).mpr htree_compl

private lemma degree_induce_eq_of_neighbors_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {v : ↥(U : Set V)}
    (hclosed : ∀ w : V, G.Adj v.1 w → w ∈ U) :
    (G.induce (U : Set V)).degree v = G.degree v.1 := by
  classical
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ (G.mem_neighborFinset v.1 w.1).mpr
      ((SimpleGraph.mem_neighborFinset (G.induce (U : Set V)) v w).mp hw))
    (fun a₁ _ a₂ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ?_)
  have hadj : G.Adj v.1 w := (G.mem_neighborFinset v.1 w).mp hw
  refine ⟨⟨w, Finset.mem_coe.mpr (hclosed w hadj)⟩, ?_, rfl⟩
  exact (SimpleGraph.mem_neighborFinset _ v _).mpr hadj

private lemma exists_boundary_edge_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hconn : G.Connected) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  classical
  obtain ⟨u₀, hu₀⟩ := hne
  have hex : ∃ v₀ : V, v₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hproper (Finset.eq_univ_of_forall hall)
  obtain ⟨v₀, hv₀⟩ := hex
  obtain ⟨p⟩ := hconn u₀ v₀
  induction p with
  | nil => exact absurd hu₀ hv₀
  | @cons a b c hadj tail ih =>
    by_cases hbS : b ∈ S
    · exact ih hbS hv₀
    · exact ⟨a, hu₀, b, hbS, hadj⟩

private lemma reachable_induce_compl_adj_eq {V : Type*} {G : SimpleGraph V} {v₀ a w : V}
    (htree : G.IsTree) (ha_adj : G.Adj v₀ a) (hw_adj : G.Adj v₀ w)
    (ha_ne : a ≠ v₀) (hw_ne : w ≠ v₀)
    (hreach : (G.induce {v₀}ᶜ).Reachable ⟨a, ha_ne⟩ ⟨w, hw_ne⟩) :
    w = a := by
  classical
  by_contra hne_wa
  obtain ⟨q, hq_path⟩ := hreach.exists_isPath
  let f := (SimpleGraph.Embedding.induce (G := G) ({v₀}ᶜ : Set V)).toHom
  have hq'_path : (q.map f).IsPath := hq_path.map Subtype.val_injective
  let p₂ : G.Walk a w :=
    SimpleGraph.Walk.cons ha_adj.symm (SimpleGraph.Walk.cons hw_adj .nil)
  have hp₂_path : p₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p₂, ha_ne, Ne.symm hne_wa, hw_ne.symm]
  have heq : q.map f = p₂ :=
    Subtype.mk.inj (htree.isAcyclic.subsingleton_path a w |>.elim
      ⟨q.map f, hq'_path⟩ ⟨p₂, hp₂_path⟩)
  have hv₀_mem : v₀ ∈ p₂.support := by simp [p₂]
  have hv₀_mem' : v₀ ∈ (q.map f).support := heq ▸ hv₀_mem
  rw [SimpleGraph.Walk.support_map] at hv₀_mem'
  obtain ⟨z, _, hzeq⟩ := List.mem_map.mp hv₀_mem'
  exact z.2 (Set.mem_singleton_iff.mpr hzeq)

private lemma disjoint_reach_induce_compl_adj {V : Type*} {G : SimpleGraph V} {v₀ a₁ a₂ : V}
    (htree : G.IsTree) (ha₁_adj : G.Adj v₀ a₁) (ha₂_adj : G.Adj v₀ a₂) (hne₁₂ : a₁ ≠ a₂) :
    ∀ x : {z : V // z ≠ v₀},
      ¬ ((G.induce {v₀}ᶜ).Reachable ⟨a₁, ha₁_adj.ne.symm⟩ x ∧
         (G.induce {v₀}ᶜ).Reachable ⟨a₂, ha₂_adj.ne.symm⟩ x) := by
  intro x ⟨h1, h2⟩
  have h12 :
      (G.induce {v₀}ᶜ).Reachable ⟨a₁, ha₁_adj.ne.symm⟩ ⟨a₂, ha₂_adj.ne.symm⟩ :=
    h1.trans h2.symm
  exact hne₁₂.symm (reachable_induce_compl_adj_eq htree ha₁_adj ha₂_adj _ _ h12)

end TreeHelpers

section TreeNecessities

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma exists_isPerfectCriticalSet_subset_of_isCriticalSet {S : Finset V}
    (hS : IsCriticalSet G S) :
    ∃ T : Finset V, T ⊆ S ∧ IsPerfectCriticalSet G T := by
  rw [isCriticalSet_iff] at hS
  obtain ⟨_, μ, y, hy, hzero⟩ := hS
  let T : Finset V := S.filter fun v ↦ y v ≠ 0
  have hT_sub : T ⊆ S := Finset.filter_subset _ S
  have hT_ne : T.Nonempty := by
    have hex : ∃ v : V, y v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy.ne_zero (funext hall)
    obtain ⟨v, hv⟩ := hex
    have hvS : v ∈ S := by
      by_contra hvS
      exact hv (hzero v hvS)
    exact ⟨v, Finset.mem_filter.mpr ⟨hvS, hv⟩⟩
  refine ⟨T, hT_sub, (isPerfectCriticalSet_iff G T).mpr ⟨hT_ne, μ, y, hy, ?_, ?_⟩⟩
  · intro v hvT
    by_cases hvS : v ∈ S
    · by_contra hynz
      exact hvT (Finset.mem_filter.mpr ⟨hvS, hynz⟩)
    · exact hzero v hvS
  · intro v hvT
    exact (Finset.mem_filter.mp hvT).2

private lemma closed_erase_of_degree_one_notMem {T U : Finset V}
    (hT : IsPerfectCriticalSet G T) (hTU : T ⊆ U)
    (hclosed : ∀ v ∈ T, ∀ w : V, G.Adj v w → w ∈ U)
    {x : ↥(U : Set V)} (hxT : x.1 ∉ T)
    (hdeg : (G.induce (U : Set V)).degree x = 1) :
    ∀ v ∈ T, ∀ w : V, G.Adj v w → w ∈ U.erase x.1 := by
  intro v hvT w hadj
  refine Finset.mem_erase.mpr ⟨?_, hclosed v hvT w hadj⟩
  intro hweq
  subst hweq
  have hsub1 : neighborsIn G T x.1 ⊆ {v} := by
    intro z hz
    have hz_adj : G.Adj x.1 z := ((mem_neighborsIn_iff G T x.1 z).mp hz).1
    have hzT : z ∈ T := ((mem_neighborsIn_iff G T x.1 z).mp hz).2
    have hzU : z ∈ U := hTU hzT
    have hvU : v ∈ U := hTU hvT
    obtain ⟨y, _, hy_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hy1 : (⟨z, Finset.mem_coe.mpr hzU⟩ : ↥(U : Set V)) = y :=
      hy_uniq ⟨z, Finset.mem_coe.mpr hzU⟩ hz_adj
    have hy2 : (⟨v, Finset.mem_coe.mpr hvU⟩ : ↥(U : Set V)) = y :=
      hy_uniq ⟨v, Finset.mem_coe.mpr hvU⟩ hadj.symm
    exact Finset.mem_singleton.mpr (congrArg Subtype.val (hy1.trans hy2.symm))
  have hv_mem : v ∈ neighborsIn G T x.1 :=
    (mem_neighborsIn_iff G T x.1 v).mpr ⟨hadj.symm, hvT⟩
  have hcard1 : (neighborsIn G T x.1).card = 1 :=
    le_antisymm (Finset.card_le_card hsub1 |>.trans_eq (Finset.card_singleton v))
      (Finset.card_pos.mpr ⟨v, hv_mem⟩)
  exact card_neighborsIn_ne_one_of_isPerfectCriticalSet hT hxT hcard1

private lemma two_le_card_pendant_aux {T : Finset V} (hT : IsPerfectCriticalSet G T)
    (hT2 : 2 ≤ T.card) :
    ∀ n : ℕ, ∀ U : Finset V, U.card = n → T ⊆ U →
      (G.induce (U : Set V)).IsTree →
      (∀ v ∈ T, ∀ w : V, G.Adj v w → w ∈ U) →
      2 ≤ (T.filter fun v ↦ G.degree v = 1).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hcard hTU hU_tree hclosed
    have hU2 : 2 ≤ U.card := hT2.trans (Finset.card_le_card hTU)
    have hcard_coe : 1 < Fintype.card U := by
      rw [Fintype.card_coe]
      exact hU2
    have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp hcard_coe
    obtain ⟨u₁, u₂, hu_ne, hu₁_deg, hu₂_deg⟩ :=
      SimpleGraph.IsTree.exists_ne_and_degree_eq_one hU_tree
    by_cases h1 : u₁.1 ∈ T
    · by_cases h2 : u₂.1 ∈ T
      · have hd1 : G.degree u₁.1 = 1 :=
          (degree_induce_eq_of_neighbors_subset (hclosed u₁.1 h1)).symm.trans hu₁_deg
        have hd2 : G.degree u₂.1 = 1 :=
          (degree_induce_eq_of_neighbors_subset (hclosed u₂.1 h2)).symm.trans hu₂_deg
        have hsub : ({u₁.1, u₂.1} : Finset V) ⊆ T.filter fun v ↦ G.degree v = 1 := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact Finset.mem_filter.mpr ⟨h1, hd1⟩
          · rw [Finset.mem_singleton] at hz2
            subst hz2
            exact Finset.mem_filter.mpr ⟨h2, hd2⟩
        have hne12 : u₁.1 ≠ u₂.1 := fun h ↦ hu_ne (Subtype.ext h)
        have hpair : ({u₁.1, u₂.1} : Finset V).card = 2 := Finset.card_pair hne12
        exact hpair ▸ Finset.card_le_card hsub
      · have hx_inU : u₂.1 ∈ U := Finset.mem_coe.mp u₂.2
        have hTU' : T ⊆ U.erase u₂.1 := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun hzeq ↦ h2 (hzeq ▸ hz), hTU hz⟩
        have hlt : (U.erase u₂.1).card < n := hcard ▸ Finset.card_erase_lt_of_mem hx_inU
        exact ih (U.erase u₂.1).card hlt (U.erase u₂.1) rfl hTU'
          (isTree_induce_erase_of_degree_one hU_tree u₂ hu₂_deg)
          (closed_erase_of_degree_one_notMem hT hTU hclosed h2 hu₂_deg)
    · have hx_inU : u₁.1 ∈ U := Finset.mem_coe.mp u₁.2
      have hTU' : T ⊆ U.erase u₁.1 := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hzeq ↦ h1 (hzeq ▸ hz), hTU hz⟩
      have hlt : (U.erase u₁.1).card < n := hcard ▸ Finset.card_erase_lt_of_mem hx_inU
      exact ih (U.erase u₁.1).card hlt (U.erase u₁.1) rfl hTU'
        (isTree_induce_erase_of_degree_one hU_tree u₁ hu₁_deg)
        (closed_erase_of_degree_one_notMem hT hTU hclosed h1 hu₁_deg)

/-- Every critical set of a nontrivial finite tree contains at least two pendant vertices. -/
theorem two_le_card_pendant_of_isCriticalSet_of_isTree (htree : G.IsTree)
    (hnontriv : 2 ≤ Fintype.card V) {S : Finset V} (hS : IsCriticalSet G S) :
    2 ≤ (S.filter fun v ↦ G.degree v = 1).card := by
  obtain ⟨T, hTS, hT⟩ := exists_isPerfectCriticalSet_subset_of_isCriticalSet hS
  have hT2 : 2 ≤ T.card :=
    two_le_card_of_isCriticalSet htree.connected hnontriv hT.isCriticalSet
  have hT_pend : 2 ≤ (T.filter fun v ↦ G.degree v = 1).card :=
    two_le_card_pendant_aux hT hT2 (Fintype.card V) Finset.univ rfl (Finset.subset_univ T)
      (isTree_induce_univ htree) (fun _ _ w _ ↦ Finset.mem_univ w)
  exact hT_pend.trans (Finset.card_le_card (Finset.filter_subset_filter _ hTS))

/-- A nontrivial finite tree is controllable whenever the follower set `F` contains at most one
pendant vertex (equivalently, at least `|S_0| - 1` pendant vertices are chosen as leaders). -/
theorem isLeaderControllable_of_card_inter_pendant_le_one (htree : G.IsTree)
    (hnontriv : 2 ≤ Fintype.card V) (F : Finset V)
    (hF : (F ∩ Finset.univ.filter (fun v ↦ G.degree v = 1)).card ≤ 1) :
    IsLeaderControllable G F := by
  rw [isLeaderControllable_iff_forall_mpcs]
  intro S hS
  have hS_cs : IsCriticalSet G S := ((isMinimalPerfectCriticalSet_iff G S).mp hS).1.isCriticalSet
  have h2 : 2 ≤ (S.filter fun v ↦ G.degree v = 1).card :=
    two_le_card_pendant_of_isCriticalSet_of_isTree htree hnontriv hS_cs
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsubF : S ⊆ F := by
    intro v hv
    by_contra hvF
    have hmem : v ∈ S ∩ Fᶜ := Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr hvF⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty v hmem
  have hsub_pend :
      S.filter (fun v ↦ G.degree v = 1) ⊆ F ∩ Finset.univ.filter (fun v ↦ G.degree v = 1) := by
    intro v hv
    obtain ⟨hvS, hvdeg⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_inter.mpr ⟨hsubF hvS, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvdeg⟩⟩
  have hle := Finset.card_le_card hsub_pend
  omega

/-- For any proper perfect critical set `S` of a tree `G`, the induced subgraph `G[S]` is
disconnected. -/
theorem not_connected_induce_of_isPerfectCriticalSet_of_isTree (htree : G.IsTree)
    {S : Finset V} (hS : IsPerfectCriticalSet G S) (hproper : S ≠ Finset.univ) :
    ¬ (G.induce (S : Set V)).Connected := by
  intro hconn_S
  have hne : S.Nonempty := (isPerfectCriticalSet_iff G S).mp hS |>.1
  obtain ⟨u₀, hu₀, v, hvS, hadj_u₀v⟩ :=
    exists_boundary_edge_of_connected htree.connected hne hproper
  have hv_mem : u₀ ∈ neighborsIn G S v :=
    (mem_neighborsIn_iff G S v u₀).mpr ⟨hadj_u₀v.symm, hu₀⟩
  have hcard_ne1 := card_neighborsIn_ne_one_of_isPerfectCriticalSet hS hvS
  have hcard_pos : 1 ≤ (neighborsIn G S v).card := Finset.card_pos.mpr ⟨u₀, hv_mem⟩
  have hcard_ge2 : 1 < (neighborsIn G S v).card := by omega
  obtain ⟨u₁, hu₁_in, u₂, hu₂_in, hu₁₂⟩ := Finset.one_lt_card.mp hcard_ge2
  obtain ⟨hadj₁, hu₁S⟩ := (mem_neighborsIn_iff G S v u₁).mp hu₁_in
  obtain ⟨hadj₂, hu₂S⟩ := (mem_neighborsIn_iff G S v u₂).mp hu₂_in
  obtain ⟨q, hq_path⟩ :=
    hconn_S.exists_isPath ⟨u₁, Finset.mem_coe.mpr hu₁S⟩ ⟨u₂, Finset.mem_coe.mpr hu₂S⟩
  let f := (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom
  have hq'_path : (q.map f).IsPath := hq_path.map Subtype.val_injective
  have hne_v_u₁ : v ≠ u₁ := hadj₁.ne
  have hne_v_u₂ : v ≠ u₂ := hadj₂.ne
  let p₂ : G.Walk u₁ u₂ := SimpleGraph.Walk.cons hadj₁.symm (SimpleGraph.Walk.cons hadj₂ .nil)
  have hp₂_path : p₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p₂, hne_v_u₁.symm, hu₁₂, hne_v_u₂]
  have heq_path : q.map f = p₂ :=
    Subtype.mk.inj (htree.isAcyclic.subsingleton_path u₁ u₂ |>.elim
      ⟨q.map f, hq'_path⟩ ⟨p₂, hp₂_path⟩)
  have hv_in_p₂ : v ∈ p₂.support := by simp [p₂]
  have hv_in_q : v ∈ (q.map f).support := heq_path ▸ hv_in_p₂
  rw [SimpleGraph.Walk.support_map] at hv_in_q
  obtain ⟨w, _, hweq⟩ := List.mem_map.mp hv_in_q
  have hwS : w.1 ∈ S := Finset.mem_coe.mp w.2
  exact hvS (hweq ▸ hwS)

/-- In the simplification graph `\tilde{G}` associated with a minimal perfect critical set `S` of
a tree `G`, no two vertices of `simplifiedCompl G S` are adjacent. -/
theorem simplifiedCompl_adj_false_of_isMinimalPerfectCriticalSet (htree : G.IsTree)
    {S : Finset V} (hS : IsMinimalPerfectCriticalSet G S) :
    ∀ u ∈ simplifiedCompl G S, ∀ v ∈ simplifiedCompl G S, ¬ (simplifiedGraph G S).Adj u v := by
  intro u hu v hv hadj
  rw [simplifiedGraph_adj] at hadj
  have hbridge : G.IsBridge s(u.1, v.1) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic hadj
  let G' : SimpleGraph V := G.deleteEdges {s(u.1, v.1)}
  have hnreach : ¬ G'.Reachable u.1 v.1 := SimpleGraph.isBridge_iff.mp hbridge
  have huS : u.1 ∉ S := (mem_simplifiedCompl_iff G S u).mp hu
  have hvS : v.1 ∉ S := (mem_simplifiedCompl_iff G S v).mp hv
  obtain ⟨a, ha_in⟩ := (neighborsIn_of_mem_simplifiedCompl G hu).1
  obtain ⟨hadj_ua, haS⟩ := (mem_neighborsIn_iff G S u.1 a).mp ha_in
  obtain ⟨b, hb_in⟩ := (neighborsIn_of_mem_simplifiedCompl G hv).1
  obtain ⟨hadj_vb, hbS⟩ := (mem_neighborsIn_iff G S v.1 b).mp hb_in
  have hne_av : a ≠ v.1 := fun h ↦ hvS (h ▸ haS)
  have hne_bu : b ≠ u.1 := fun h ↦ huS (h ▸ hbS)
  have hG'ua : G'.Adj u.1 a :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hadj_ua, by simp [hne_av, hadj_ua.ne.symm]⟩
  have hG'vb : G'.Adj v.1 b :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hadj_vb, by simp [hne_bu, hadj_vb.ne.symm]⟩
  have hr_ua : G'.Reachable u.1 a := hG'ua.reachable
  have hnr_ub : ¬ G'.Reachable u.1 b := fun hr ↦ hnreach (hr.trans hG'vb.reachable.symm)
  let S₁ : Finset V := S.filter fun x ↦ ¬ G'.Reachable u.1 x
  have hb_S₁ : b ∈ S₁ := Finset.mem_filter.mpr ⟨hbS, hnr_ub⟩
  have ha_notS₁ : a ∉ S₁ := fun h ↦ (Finset.mem_filter.mp h).2 hr_ua
  have hS₁_ssub : S₁ ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, fun heq ↦ ha_notS₁ (heq ▸ haS)⟩
  obtain ⟨hS_pcs, hmin⟩ := (isMinimalPerfectCriticalSet_iff G S).mp hS
  obtain ⟨_, μ, y, hy, hy0, hynz⟩ := (isPerfectCriticalSet_iff G S).mp hS_pcs
  let y₁ : V → ℝ := fun x ↦ if x ∈ S₁ then y x else 0
  have hS₁_pcs : IsPerfectCriticalSet G S₁ := by
    rw [isPerfectCriticalSet_iff]
    refine ⟨⟨b, hb_S₁⟩, μ, y₁, (isLaplacianEigenvector_iff G μ y₁).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro hy₁0
      have hb0 := congrFun hy₁0 b
      simp only [y₁, hb_S₁, ↓reduceIte, Pi.zero_apply] at hb0
      exact hynz b hbS hb0
    · funext x
      rw [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul]
      by_cases hrx : G'.Reachable u.1 x
      · have hx_notS₁ : x ∉ S₁ := fun hx ↦ (Finset.mem_filter.mp hx).2 hrx
        have hy₁x : y₁ x = 0 := by simp [y₁, hx_notS₁]
        have hsum0 : (∑ w : V, if G.Adj x w then y₁ x - y₁ w else 0) = 0 := by
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          split_ifs with hadj_xw
          · have hw_notS₁ : w ∉ S₁ := by
              intro hwS₁
              obtain ⟨hwS, hnr_uw⟩ := Finset.mem_filter.mp hwS₁
              have hne_wu : w ≠ u.1 := fun h ↦ huS (h ▸ hwS)
              have hne_wv : w ≠ v.1 := fun h ↦ hvS (h ▸ hwS)
              have hG'xw : G'.Adj x w :=
                SimpleGraph.deleteEdges_adj.mpr ⟨hadj_xw, by simp [hne_wu, hne_wv]⟩
              exact hnr_uw (hrx.trans hG'xw.reachable)
            simp [y₁, hw_notS₁, hy₁x]
          · rfl
        rw [hsum0, hy₁x, mul_zero]
      · have hy₁x : y₁ x = y x := by
          by_cases hxS : x ∈ S
          · simp [y₁, S₁, hxS, hrx]
          · have hxS₁ : x ∉ S₁ := fun hx ↦ hxS (Finset.mem_filter.mp hx).1
            simp [y₁, hxS₁, hy0 x hxS]
        have hsum_eq :
            (∑ w : V, if G.Adj x w then y₁ x - y₁ w else 0) =
              ∑ w : V, if G.Adj x w then y x - y w else 0 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs with hadj_xw
          · have hy₁w : y₁ w = y w := by
              by_cases hwS : w ∈ S
              · have hne_wu : w ≠ u.1 := fun h ↦ huS (h ▸ hwS)
                have hne_wv : w ≠ v.1 := fun h ↦ hvS (h ▸ hwS)
                have hG'xw : G'.Adj x w :=
                  SimpleGraph.deleteEdges_adj.mpr ⟨hadj_xw, by simp [hne_wu, hne_wv]⟩
                have hnr_uw : ¬ G'.Reachable u.1 w :=
                  fun hruw ↦ hrx (hruw.trans hG'xw.reachable.symm)
                simp [y₁, S₁, hwS, hnr_uw]
              · have hwS₁ : w ∉ S₁ := fun hw ↦ hwS (Finset.mem_filter.mp hw).1
                simp [y₁, hwS₁, hy0 w hwS]
            rw [hy₁x, hy₁w]
          · rfl
        rw [hsum_eq, ← lapMatrix_mulVec_apply_univ G y x, hy.mulVec_eq, Pi.smul_apply,
          smul_eq_mul, hy₁x]
    · intro x hx
      simp [y₁, hx]
    · intro x hx
      simp only [y₁, hx, ↓reduceIte]
      exact hynz x (Finset.mem_filter.mp hx).1
  exact hmin S₁ hS₁_ssub hS₁_pcs

/-- Every vertex in `simplifiedCompl G S` has degree `2` in `simplifiedGraph G S` whenever `S` is
a minimal perfect critical set of a tree `G`. -/
theorem simplifiedGraph_degree_eq_two_of_isMinimalPerfectCriticalSet (htree : G.IsTree)
    {S : Finset V} (hS : IsMinimalPerfectCriticalSet G S) :
    ∀ v ∈ simplifiedCompl G S, (simplifiedGraph G S).degree v = 2 := by
  classical
  intro v hv
  have hno_adj := simplifiedCompl_adj_false_of_isMinimalPerfectCriticalSet htree hS v hv
  have hdeg_eq : (simplifiedGraph G S).degree v = (neighborsIn G S v.1).card := by
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ ?_)
      (fun a₁ _ a₂ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_)
    · have hadj : (simplifiedGraph G S).Adj v w :=
        (SimpleGraph.mem_neighborFinset _ v w).mp hw
      have hwS : w.1 ∈ S := by
        by_contra hw_notS
        have hw_compl : w ∈ simplifiedCompl G S := (mem_simplifiedCompl_iff G S w).mpr hw_notS
        exact hno_adj w hw_compl hadj
      exact (mem_neighborsIn_iff G S v.1 w.1).mpr
        ⟨(simplifiedGraph_adj G S v w).mp hadj, hwS⟩
    · obtain ⟨hadj, hwS⟩ := (mem_neighborsIn_iff G S v.1 w).mp hw
      refine ⟨⟨w, subset_simplifiedVerts G S hwS⟩, ?_, rfl⟩
      exact (SimpleGraph.mem_neighborFinset _ v _).mpr
        ((simplifiedGraph_adj G S v _).mpr hadj)
  rw [hdeg_eq]
  have hne : (neighborsIn G S v.1).Nonempty := (neighborsIn_of_mem_simplifiedCompl G hv).1
  have hvS : v.1 ∉ S := (mem_simplifiedCompl_iff G S v).mp hv
  have hPCS : IsPerfectCriticalSet G S := ((isMinimalPerfectCriticalSet_iff G S).mp hS).1
  have hne1 : (neighborsIn G S v.1).card ≠ 1 :=
    card_neighborsIn_ne_one_of_isPerfectCriticalSet hPCS hvS
  have hge2 : 2 ≤ (neighborsIn G S v.1).card := by
    have hpos : 1 ≤ (neighborsIn G S v.1).card := Finset.card_pos.mpr hne
    omega
  by_contra hne2
  have hgt2 : 2 < (neighborsIn G S v.1).card := by omega
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (neighborsIn G S v.1).card)
  have hrem_pos : 0 < ((neighborsIn G S v.1).erase a₁ |>.erase a₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₁₂.symm, ha₂⟩),
      Finset.card_erase_of_mem ha₁]
    omega
  obtain ⟨a₃, ha₃_erase⟩ := Finset.card_pos.mp hrem_pos
  have ha₃_ne₂ : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃_erase).1
  have ha₃_ne₁ : a₃ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₃_erase).2).1
  have ha₃ : a₃ ∈ neighborsIn G S v.1 :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp ha₃_erase).2).2
  obtain ⟨hadj₁, ha₁S⟩ := (mem_neighborsIn_iff G S v.1 a₁).mp ha₁
  obtain ⟨hadj₂, ha₂S⟩ := (mem_neighborsIn_iff G S v.1 a₂).mp ha₂
  obtain ⟨hadj₃, ha₃S⟩ := (mem_neighborsIn_iff G S v.1 a₃).mp ha₃
  let v₀ : V := v.1
  let G'' : SimpleGraph ({v₀}ᶜ : Set V) := G.induce {v₀}ᶜ
  have ha₁_ne : a₁ ≠ v₀ := hadj₁.ne.symm
  have ha₂_ne : a₂ ≠ v₀ := hadj₂.ne.symm
  let C₁ : Finset V := S.filter fun x ↦ ∃ (hx : x ≠ v₀), G''.Reachable ⟨a₁, ha₁_ne⟩ ⟨x, hx⟩
  let C₂ : Finset V := S.filter fun x ↦ ∃ (hx : x ≠ v₀), G''.Reachable ⟨a₂, ha₂_ne⟩ ⟨x, hx⟩
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, hx₁_ne, hr₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, hx₂_ne, hr₂⟩ := Finset.mem_filter.mp hx₂
    exact disjoint_reach_induce_compl_adj htree hadj₁ hadj₂ ha₁₂ ⟨x, hx₁_ne⟩ ⟨hr₁, hr₂⟩
  have ha₁_C₁ : a₁ ∈ C₁ := Finset.mem_filter.mpr ⟨ha₁S, ha₁_ne, SimpleGraph.Reachable.refl _⟩
  have ha₂_C₂ : a₂ ∈ C₂ := Finset.mem_filter.mpr ⟨ha₂S, ha₂_ne, SimpleGraph.Reachable.refl _⟩
  have ha₃_notC₁ : a₃ ∉ C₁ := by
    intro h
    obtain ⟨_, ha₃_ne, hr₁⟩ := Finset.mem_filter.mp h
    exact ha₃_ne₁ (reachable_induce_compl_adj_eq htree hadj₁ hadj₃ ha₁_ne ha₃_ne hr₁)
  have ha₃_notC₂ : a₃ ∉ C₂ := by
    intro h
    obtain ⟨_, ha₃_ne, hr₂⟩ := Finset.mem_filter.mp h
    exact ha₃_ne₂ (reachable_induce_compl_adj_eq htree hadj₂ hadj₃ ha₂_ne ha₃_ne hr₂)
  let T : Finset V := C₁ ∪ C₂
  have hT_ssub : T ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.union_subset (Finset.filter_subset _ S)
      (Finset.filter_subset _ S), fun heq ↦ ?_⟩
    have ha₃_T : a₃ ∈ T := heq ▸ ha₃S
    rcases Finset.mem_union.mp ha₃_T with h | h
    · exact ha₃_notC₁ h
    · exact ha₃_notC₂ h
  obtain ⟨_, hmin⟩ := (isMinimalPerfectCriticalSet_iff G S).mp hS
  obtain ⟨_, μ, y, hy, hy0, hynz⟩ := (isPerfectCriticalSet_iff G S).mp hPCS
  have hya₁ : y a₁ ≠ 0 := hynz a₁ ha₁S
  have hya₂ : y a₂ ≠ 0 := hynz a₂ ha₂S
  let z : V → ℝ := fun x ↦
    if x ∈ C₁ then y x / y a₁ else if x ∈ C₂ then - (y x / y a₂) else 0
  have hT_pcs : IsPerfectCriticalSet G T := by
    rw [isPerfectCriticalSet_iff]
    refine ⟨⟨a₁, Finset.mem_union_left C₂ ha₁_C₁⟩, μ, z,
      (isLaplacianEigenvector_iff G μ z).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro hz0
      have ha₁0 := congrFun hz0 a₁
      simp only [z, ha₁_C₁, ↓reduceIte, Pi.zero_apply, div_self hya₁] at ha₁0
      norm_num at ha₁0
    · funext x
      rw [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul]
      by_cases hxv₀ : x = v₀
      · subst hxv₀
        have hx_notC₁ : v₀ ∉ C₁ := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
        have hx_notC₂ : v₀ ∉ C₂ := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
        have hzv₀ : z v₀ = 0 := by simp [z, hx_notC₁, hx_notC₂]
        have hsum_v₀ :
            (∑ w : V, if G.Adj v₀ w then z v₀ - z w else 0) =
              ∑ w : V, if w = a₁ then -1 else if w = a₂ then 1 else 0 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hwa₁ : w = a₁
          · have hadj_v₀a₁ : G.Adj v₀ a₁ := hadj₁
            rw [hwa₁]
            simp [hadj_v₀a₁, hzv₀, z, ha₁_C₁, div_self hya₁]
          · by_cases hwa₂ : w = a₂
            · have hadj_v₀a₂ : G.Adj v₀ a₂ := hadj₂
              have ha₂_notC₁ : a₂ ∉ C₁ := Finset.disjoint_right.mp hdisj ha₂_C₂
              rw [hwa₂]
              simp [hadj_v₀a₂, hzv₀, ha₁₂.symm, z, ha₂_notC₁, ha₂_C₂, div_self hya₂]
            · simp only [hwa₁, ↓reduceIte, hwa₂]
              split_ifs with hadj_vw
              · have hw_notC₁ : w ∉ C₁ := fun h ↦ by
                  obtain ⟨_, hw_ne', hr⟩ := Finset.mem_filter.mp h
                  exact hwa₁ (reachable_induce_compl_adj_eq htree hadj₁ hadj_vw ha₁_ne hw_ne' hr)
                have hw_notC₂ : w ∉ C₂ := fun h ↦ by
                  obtain ⟨_, hw_ne', hr⟩ := Finset.mem_filter.mp h
                  exact hwa₂ (reachable_induce_compl_adj_eq htree hadj₂ hadj_vw ha₂_ne hw_ne' hr)
                simp [hzv₀, z, hw_notC₁, hw_notC₂]
              · rfl
        rw [hsum_v₀, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha₁₂.symm, Finset.mem_univ a₂⟩)]
        have hrest0 :
            ∑ x ∈ (Finset.univ.erase a₁).erase a₂,
              (if x = a₁ then (-1 : ℝ) else if x = a₂ then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hwa₂ : w ≠ a₂ := (Finset.mem_erase.mp hw).1
          have hwa₁ : w ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          simp [hwa₁, hwa₂]
        rw [hrest0, hzv₀]
        simp [ha₁₂.symm]
      · by_cases hr₁ : G''.Reachable ⟨a₁, ha₁_ne⟩ ⟨x, hxv₀⟩
        · have hzx : z x = y x / y a₁ := by
            by_cases hxS : x ∈ S
            · have hxC₁ : x ∈ C₁ := Finset.mem_filter.mpr ⟨hxS, hxv₀, hr₁⟩
              simp [z, hxC₁]
            · have hxC₁ : x ∉ C₁ := fun h ↦ hxS (Finset.mem_filter.mp h).1
              have hxC₂ : x ∉ C₂ := fun h ↦ hxS (Finset.mem_filter.mp h).1
              simp [z, hxC₁, hxC₂, hy0 x hxS]
          have hsum_eq :
              (∑ w : V, if G.Adj x w then z x - z w else 0) =
                (∑ w : V, if G.Adj x w then y x - y w else 0) / y a₁ := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            split_ifs with hadj_xw
            · have hzw : z w = y w / y a₁ := by
                by_cases hwv₀ : w = v₀
                · subst hwv₀
                  have hw_notC₁ : v₀ ∉ C₁ := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
                  have hw_notC₂ : v₀ ∉ C₂ := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
                  simp [z, hw_notC₁, hw_notC₂, hy0 v₀ hvS]
                · have hr₁w : G''.Reachable ⟨a₁, ha₁_ne⟩ ⟨w, hwv₀⟩ :=
                    hr₁.trans (SimpleGraph.Adj.reachable (G := G'') hadj_xw)
                  by_cases hwS : w ∈ S
                  · have hwC₁ : w ∈ C₁ := Finset.mem_filter.mpr ⟨hwS, hwv₀, hr₁w⟩
                    simp [z, hwC₁]
                  · have hwC₁ : w ∉ C₁ := fun h ↦ hwS (Finset.mem_filter.mp h).1
                    have hwC₂ : w ∉ C₂ := fun h ↦ hwS (Finset.mem_filter.mp h).1
                    simp [z, hwC₁, hwC₂, hy0 w hwS]
              rw [hzx, hzw]
              ring
            · ring
          rw [hsum_eq, ← lapMatrix_mulVec_apply_univ G y x, hy.mulVec_eq, Pi.smul_apply,
            smul_eq_mul, hzx]
          ring
        · by_cases hr₂ : G''.Reachable ⟨a₂, ha₂_ne⟩ ⟨x, hxv₀⟩
          · have hzx : z x = - (y x / y a₂) := by
              by_cases hxS : x ∈ S
              · have hxC₂ : x ∈ C₂ := Finset.mem_filter.mpr ⟨hxS, hxv₀, hr₂⟩
                have hx_notC₁ : x ∉ C₁ := Finset.disjoint_right.mp hdisj hxC₂
                simp [z, hx_notC₁, hxC₂]
              · have hxC₁ : x ∉ C₁ := fun h ↦ hxS (Finset.mem_filter.mp h).1
                have hxC₂ : x ∉ C₂ := fun h ↦ hxS (Finset.mem_filter.mp h).1
                simp [z, hxC₁, hxC₂, hy0 x hxS]
            have hsum_eq :
                (∑ w : V, if G.Adj x w then z x - z w else 0) =
                  - ((∑ w : V, if G.Adj x w then y x - y w else 0) / y a₂) := by
              rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              split_ifs with hadj_xw
              · have hzw : z w = - (y w / y a₂) := by
                  by_cases hwv₀ : w = v₀
                  · subst hwv₀
                    have hw_notC₁ : v₀ ∉ C₁ := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
                    have hw_notC₂ : v₀ ∉ C₂ := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
                    simp [z, hw_notC₁, hw_notC₂, hy0 v₀ hvS]
                  · have hr₂w : G''.Reachable ⟨a₂, ha₂_ne⟩ ⟨w, hwv₀⟩ :=
                      hr₂.trans (SimpleGraph.Adj.reachable (G := G'') hadj_xw)
                    by_cases hwS : w ∈ S
                    · have hwC₂ : w ∈ C₂ := Finset.mem_filter.mpr ⟨hwS, hwv₀, hr₂w⟩
                      have hw_notC₁ : w ∉ C₁ := Finset.disjoint_right.mp hdisj hwC₂
                      simp [z, hw_notC₁, hwC₂]
                    · have hwC₁ : w ∉ C₁ := fun h ↦ hwS (Finset.mem_filter.mp h).1
                      have hwC₂ : w ∉ C₂ := fun h ↦ hwS (Finset.mem_filter.mp h).1
                      simp [z, hwC₁, hwC₂, hy0 w hwS]
                rw [hzx, hzw]
                ring
              · ring
            rw [hsum_eq, ← lapMatrix_mulVec_apply_univ G y x, hy.mulVec_eq, Pi.smul_apply,
              smul_eq_mul, hzx]
            ring
          · have hx_notC₁ : x ∉ C₁ := fun h ↦ hr₁ (Finset.mem_filter.mp h).2.2
            have hx_notC₂ : x ∉ C₂ := fun h ↦ hr₂ (Finset.mem_filter.mp h).2.2
            have hzx : z x = 0 := by simp [z, hx_notC₁, hx_notC₂]
            have hsum0 : (∑ w : V, if G.Adj x w then z x - z w else 0) = 0 := by
              refine Finset.sum_eq_zero fun w _ ↦ ?_
              split_ifs with hadj_xw
              · have hzw : z w = 0 := by
                  by_cases hwv₀ : w = v₀
                  · subst hwv₀
                    have hw_notC₁ : v₀ ∉ C₁ := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
                    have hw_notC₂ : v₀ ∉ C₂ := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
                    simp [z, hw_notC₁, hw_notC₂]
                  · have hadj'' : G''.Adj ⟨x, hxv₀⟩ ⟨w, hwv₀⟩ := hadj_xw
                    have hnr₁w : ¬ G''.Reachable ⟨a₁, ha₁_ne⟩ ⟨w, hwv₀⟩ :=
                      fun h ↦ hr₁ (h.trans hadj''.reachable.symm)
                    have hnr₂w : ¬ G''.Reachable ⟨a₂, ha₂_ne⟩ ⟨w, hwv₀⟩ :=
                      fun h ↦ hr₂ (h.trans hadj''.reachable.symm)
                    have hw_notC₁ : w ∉ C₁ := fun h ↦ hnr₁w (Finset.mem_filter.mp h).2.2
                    have hw_notC₂ : w ∉ C₂ := fun h ↦ hnr₂w (Finset.mem_filter.mp h).2.2
                    simp [z, hw_notC₁, hw_notC₂]
                rw [hzx, hzw, sub_zero]
              · rfl
            rw [hsum0, hzx, mul_zero]
    · intro x hxT
      have hx' := Finset.mem_union.not.mp hxT
      rw [not_or] at hx'
      simp [z, hx'.1, hx'.2]
    · intro x hxT
      rcases Finset.mem_union.mp hxT with hxC₁ | hxC₂
      · have hxS : x ∈ S := (Finset.mem_filter.mp hxC₁).1
        simp only [z, hxC₁, ↓reduceIte]
        exact div_ne_zero (hynz x hxS) hya₁
      · have hxS : x ∈ S := (Finset.mem_filter.mp hxC₂).1
        have hx_notC₁ : x ∉ C₁ := Finset.disjoint_right.mp hdisj hxC₂
        simp only [z, hx_notC₁, hxC₂, ↓reduceIte, neg_ne_zero]
        exact div_ne_zero (hynz x hxS) hya₂
  exact hmin T hT_ssub hT_pcs

private lemma neighborsIn_ne_univ_of_isMinimalPerfectCriticalSet_of_isTree
    (htree : G.IsTree) {S : Finset V} (hS : IsMinimalPerfectCriticalSet G S)
    (hcard : 3 ≤ S.card) {w : V} (hw : w ∉ S) :
    neighborsIn G S w ≠ S := by
  intro hfull
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < S.card)
  let T : Finset V := {u₁, u₂}
  have hT_card : T.card = 2 := Finset.card_pair hu₁₂
  have hT_sub : T ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hu₁
    · rw [Finset.mem_singleton.mp hx2]
      exact hu₂
  have hT_ssub : T ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub, fun heq ↦ ?_⟩
    have hcard_eq : T.card = S.card := congrArg Finset.card heq
    omega
  have hPCS : IsPerfectCriticalSet G S := ((isMinimalPerfectCriticalSet_iff G S).mp hS).1
  have hmin := ((isMinimalPerfectCriticalSet_iff G S).mp hS).2
  have hT_N : ∀ x ∉ T, neighborsIn G T x = ∅ ∨ neighborsIn G T x = T := by
    intro x hxT
    by_cases hxw : x = w
    · subst hxw
      right
      ext z
      rw [mem_neighborsIn_iff]
      constructor
      · exact fun h ↦ h.2
      · intro hzT
        have hz_mem : z ∈ neighborsIn G S x := hfull.symm ▸ hT_sub hzT
        exact ⟨((mem_neighborsIn_iff G S x z).mp hz_mem).1, hzT⟩
    · by_cases hxS : x ∈ S
      · left
        ext z
        simp only [mem_neighborsIn_iff, Finset.notMem_empty, iff_false, not_and]
        intro hadj hzT
        have hwx : G.Adj w x :=
          ((mem_neighborsIn_iff G S w x).mp (hfull.symm ▸ hxS)).1
        have hwz : G.Adj w z :=
          ((mem_neighborsIn_iff G S w z).mp (hfull.symm ▸ hT_sub hzT)).1
        have hxz : x ≠ z := hadj.ne
        have hwx_ne : w ≠ x := hwx.ne
        have hwz_ne : w ≠ z := hwz.ne
        let cyc : G.Walk w w :=
          SimpleGraph.Walk.cons hwx
            (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hwz.symm .nil))
        have hcyc : cyc.IsCycle := by
          rw [SimpleGraph.Walk.cons_isCycle_iff]
          refine ⟨?_, ?_⟩
          · rw [SimpleGraph.Walk.isPath_def]
            simp [hxz, hwz_ne.symm, hxw]
          · simp [hwx_ne.symm, hxz, hwz_ne]
        exact htree.isAcyclic cyc hcyc
      · left
        have hle1 : (neighborsIn G S x).card ≤ 1 := by
          by_contra hgt1
          obtain ⟨a, ha, b, hb, hab⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < (neighborsIn G S x).card)
          obtain ⟨hxa, haS⟩ := (mem_neighborsIn_iff G S x a).mp ha
          obtain ⟨hxb, hbS⟩ := (mem_neighborsIn_iff G S x b).mp hb
          have hwa : G.Adj w a :=
            ((mem_neighborsIn_iff G S w a).mp (hfull.symm ▸ haS)).1
          have hwb : G.Adj w b :=
            ((mem_neighborsIn_iff G S w b).mp (hfull.symm ▸ hbS)).1
          let p₁ : G.Walk a b :=
            SimpleGraph.Walk.cons hxa.symm (SimpleGraph.Walk.cons hxb .nil)
          let p₂ : G.Walk a b :=
            SimpleGraph.Walk.cons hwa.symm (SimpleGraph.Walk.cons hwb .nil)
          have hp₁_path : p₁.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            simp [p₁, hxa.ne.symm, hab, hxb.ne]
          have hp₂_path : p₂.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            simp [p₂, hwa.ne.symm, hab, hwb.ne]
          have heq : p₁ = p₂ :=
            Subtype.mk.inj (htree.isAcyclic.subsingleton_path a b |>.elim
              ⟨p₁, hp₁_path⟩ ⟨p₂, hp₂_path⟩)
          have hxw' : x = w := by
            have := congrArg (fun p ↦ p.support[1]?) heq
            simpa [p₁, p₂] using this
          exact hxw hxw'
        have hne1 := card_neighborsIn_ne_one_of_isPerfectCriticalSet hPCS hxS
        have hempS : neighborsIn G S x = ∅ := Finset.card_eq_zero.mp (by omega)
        ext z
        simp only [mem_neighborsIn_iff, Finset.notMem_empty, iff_false, not_and]
        intro hadj hzT
        have hmem : z ∈ neighborsIn G S x :=
          (mem_neighborsIn_iff G S x z).mpr ⟨hadj, hT_sub hzT⟩
        rw [hempS] at hmem
        exact Finset.notMem_empty z hmem
  have hT_mpcs : IsMinimalPerfectCriticalKSet G T 2 :=
    (isMinimalPerfectCriticalKSet_two_iff htree.connected hT_card).mpr hT_N
  have hT_pcs : IsPerfectCriticalSet G T :=
    ((isMinimalPerfectCriticalSet_iff G T).mp
      ((isMinimalPerfectCriticalKSet_iff G T 2).mp hT_mpcs).1).1
  exact hmin T hT_ssub hT_pcs

/-- For any minimal perfect critical set `S` of cardinality at least `3` in a tree `G`, the
simplification graph `simplifiedGraph G S` is itself a tree. -/
theorem simplifiedGraph_isTree_of_isMinimalPerfectCriticalSet_of_three_le_card
    (htree : G.IsTree) {S : Finset V} (hS : IsMinimalPerfectCriticalSet G S)
    (hcard : 3 ≤ S.card) :
    (simplifiedGraph G S).IsTree := by
  classical
  have hacyc : (simplifiedGraph G S).IsAcyclic := by
    rw [simplifiedGraph_def]
    exact htree.isAcyclic.induce _
  have hno_univ : ∀ w ∉ S, neighborsIn G S w ≠ S := fun w hw ↦
    neighborsIn_ne_univ_of_isMinimalPerfectCriticalSet_of_isTree htree hS hcard hw
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let v₀ : ↥(simplifiedVerts G S) := ⟨s₀, subset_simplifiedVerts G S hs₀⟩
  have hpre : (simplifiedGraph G S).Preconnected := by
    intro x y
    by_contra hnot
    have hcomp_to_S : ∀ z : ↥(simplifiedVerts G S),
        ∃ u : V, ∃ hu : u ∈ S,
          (simplifiedGraph G S).Reachable z ⟨u, subset_simplifiedVerts G S hu⟩ := by
      intro z
      by_cases hzS : z.1 ∈ S
      · exact ⟨z.1, hzS, SimpleGraph.Reachable.refl _⟩
      · have hz_compl : z ∈ simplifiedCompl G S := (mem_simplifiedCompl_iff G S z).mpr hzS
        obtain ⟨u, hu_in⟩ := (neighborsIn_of_mem_simplifiedCompl G hz_compl).1
        obtain ⟨hadj, huS⟩ := (mem_neighborsIn_iff G S z.1 u).mp hu_in
        refine ⟨u, huS, SimpleGraph.Adj.reachable ?_⟩
        exact (simplifiedGraph_adj G S z ⟨u, subset_simplifiedVerts G S huS⟩).mpr hadj
    let S₁ : Finset V := S.filter fun u ↦
      ∃ hu : u ∈ simplifiedVerts G S, (simplifiedGraph G S).Reachable v₀ ⟨u, hu⟩
    have hv₀_S₁ : s₀ ∈ S₁ :=
      Finset.mem_filter.mpr ⟨hs₀, subset_simplifiedVerts G S hs₀, SimpleGraph.Reachable.refl _⟩
    have hS₁_ne : S₁.Nonempty := ⟨s₀, hv₀_S₁⟩
    have hS₁_ssub : S₁ ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, fun heq ↦ ?_⟩
      have hReach_both : ∀ a : ↥(simplifiedVerts G S), (simplifiedGraph G S).Reachable v₀ a := by
        intro a
        obtain ⟨u, huS, hru⟩ := hcomp_to_S a
        have huS₁ : u ∈ S₁ := heq ▸ huS
        obtain ⟨_, huV, hrv₀⟩ := Finset.mem_filter.mp huS₁
        exact hrv₀.trans hru.symm
      exact hnot ((hReach_both x).symm.trans (hReach_both y))
    obtain ⟨hS_pcs, hmin⟩ := (isMinimalPerfectCriticalSet_iff G S).mp hS
    obtain ⟨_, μ, y_eig, hy_eig, hy0, hynz⟩ := (isPerfectCriticalSet_iff G S).mp hS_pcs
    let y₁ : V → ℝ := fun z ↦ if z ∈ S₁ then y_eig z else 0
    have hS₁_pcs : IsPerfectCriticalSet G S₁ := by
      rw [isPerfectCriticalSet_iff]
      refine ⟨hS₁_ne, μ, y₁, (isLaplacianEigenvector_iff G μ y₁).mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · intro hy₁0
        have hs0 := congrFun hy₁0 s₀
        simp only [y₁, hv₀_S₁, ↓reduceIte, Pi.zero_apply] at hs0
        exact hynz s₀ hs₀ hs0
      · funext z
        rw [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul]
        by_cases hrz : ∃ hz : z ∈ simplifiedVerts G S,
            (simplifiedGraph G S).Reachable v₀ ⟨z, hz⟩
        · obtain ⟨hzV, hrz_reach⟩ := hrz
          have hy₁z : y₁ z = y_eig z := by
            by_cases hzS : z ∈ S
            · have hzS₁ : z ∈ S₁ := Finset.mem_filter.mpr ⟨hzS, hzV, hrz_reach⟩
              simp [y₁, hzS₁]
            · have hzS₁ : z ∉ S₁ := fun h ↦ hzS (Finset.mem_filter.mp h).1
              simp [y₁, hzS₁, hy0 z hzS]
          have hsum_eq :
              (∑ w : V, if G.Adj z w then y₁ z - y₁ w else 0) =
                ∑ w : V, if G.Adj z w then y_eig z - y_eig w else 0 := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            split_ifs with hadj
            · have hy₁w : y₁ w = y_eig w := by
                by_cases hwS : w ∈ S
                · have hwV : w ∈ simplifiedVerts G S := subset_simplifiedVerts G S hwS
                  have hadj' : (simplifiedGraph G S).Adj ⟨z, hzV⟩ ⟨w, hwV⟩ :=
                    (simplifiedGraph_adj G S _ _).mpr hadj
                  have hwS₁ : w ∈ S₁ :=
                    Finset.mem_filter.mpr ⟨hwS, hwV, hrz_reach.trans hadj'.reachable⟩
                  simp [y₁, hwS₁]
                · have hwS₁ : w ∉ S₁ := fun h ↦ hwS (Finset.mem_filter.mp h).1
                  simp [y₁, hwS₁, hy0 w hwS]
              rw [hy₁z, hy₁w]
            · rfl
          rw [hsum_eq, ← lapMatrix_mulVec_apply_univ G y_eig z, hy_eig.mulVec_eq,
            Pi.smul_apply, smul_eq_mul, hy₁z]
        · have hz_notS₁ : z ∉ S₁ := by
            intro h
            obtain ⟨_, hzV, hrz'⟩ := Finset.mem_filter.mp h
            exact hrz ⟨hzV, hrz'⟩
          have hy₁z : y₁ z = 0 := by simp [y₁, hz_notS₁]
          have hsum0 : (∑ w : V, if G.Adj z w then y₁ z - y₁ w else 0) = 0 := by
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            split_ifs with hadj
            · have hw_notS₁ : w ∉ S₁ := by
                intro hwS₁
                obtain ⟨hwS, hwV, hrw⟩ := Finset.mem_filter.mp hwS₁
                by_cases hzV : z ∈ simplifiedVerts G S
                · have hadj' : (simplifiedGraph G S).Adj ⟨z, hzV⟩ ⟨w, hwV⟩ :=
                    (simplifiedGraph_adj G S _ _).mpr hadj
                  exact hrz ⟨hzV, hrw.trans hadj'.reachable.symm⟩
                · have hzS : z ∉ S := fun h ↦ hzV (subset_simplifiedVerts G S h)
                  have hzV' := hzV
                  rw [mem_simplifiedVerts_iff, not_or, not_and_or] at hzV'
                  rcases hzV'.2 with hnot | hfull
                  · have hemp : neighborsIn G S z = ∅ := by
                      simpa [Finset.not_nonempty_iff_eq_empty] using hnot
                    have hmem : w ∈ neighborsIn G S z :=
                      (mem_neighborsIn_iff G S z w).mpr ⟨hadj, hwS⟩
                    rw [hemp] at hmem
                    exact Finset.notMem_empty w hmem
                  · exact hno_univ z hzS (not_ne_iff.mp hfull)
              simp [y₁, hw_notS₁, hy₁z]
            · rfl
          rw [hsum0, hy₁z, mul_zero]
      · intro z hz
        simp [y₁, hz]
      · intro z hz
        simp only [y₁, hz, ↓reduceIte]
        exact hynz z (Finset.mem_filter.mp hz).1
    exact hmin S₁ hS₁_ssub hS₁_pcs
  have : Nonempty ↥(simplifiedVerts G S) := ⟨v₀⟩
  exact ⟨⟨hpre⟩, hacyc⟩

end TreeNecessities

section IsolatedMPCSNonexistence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A tree admits no minimal perfect critical set `S` of cardinality at least `3` whose induced
subgraph `G[S]` has no edges (i.e., `S` is an independent set). -/
theorem not_isMinimalPerfectCriticalSet_of_isolated_of_three_le_card
    (htree : G.IsTree) {S : Finset V} (hiso : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hcard : 3 ≤ S.card) :
    ¬ IsMinimalPerfectCriticalSet G S := by
  intro hMPCS
  have htree_simp : (simplifiedGraph G S).IsTree :=
    simplifiedGraph_isTree_of_isMinimalPerfectCriticalSet_of_three_le_card htree hMPCS hcard
  have hnontriv : 2 ≤ Fintype.card V :=
    (by omega : 2 ≤ S.card).trans (Finset.card_le_univ S)
  have hPCS : IsPerfectCriticalSet G S := ((isMinimalPerfectCriticalSet_iff G S).mp hMPCS).1
  have hpend := two_le_card_pendant_of_isCriticalSet_of_isTree htree hnontriv hPCS.isCriticalSet
  obtain ⟨v₀, hv₀_pend⟩ :=
    Finset.card_pos.mp (by omega : 0 < (S.filter fun v ↦ G.degree v = 1).card)
  obtain ⟨hv₀S, hv₀_deg⟩ := Finset.mem_filter.mp hv₀_pend
  obtain ⟨_, μ, y, hy, hzero, hnz⟩ := (isPerfectCriticalSet_iff G S).mp hPCS
  have hdeg_eq_mu : ∀ v ∈ S, (G.degree v : ℝ) = μ := by
    intro v hvS
    have heq := hy.apply_eq v
    have hsum0 : ∑ u ∈ G.neighborFinset v, y u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have huS : u ∉ S := fun huS ↦ hiso v hvS u huS hadj
      exact hzero u huS
    rw [hsum0, sub_zero] at heq
    exact mul_right_cancel₀ (hnz v hvS) heq
  have hμ : μ = 1 := by
    have h := hdeg_eq_mu v₀ hv₀S
    rw [hv₀_deg, Nat.cast_one] at h
    exact h.symm
  have hdeg_one_S : ∀ v ∈ S, G.degree v = 1 := by
    intro v hvS
    have h := hdeg_eq_mu v hvS
    rw [hμ] at h
    exact Nat.cast_injective (R := ℝ) (by simpa using h)
  have hno_univ : ∀ w ∉ S, neighborsIn G S w ≠ S := fun w hw ↦
    neighborsIn_ne_univ_of_isMinimalPerfectCriticalSet_of_isTree htree hMPCS hcard hw
  have hdeg_simp_S : ∀ v ∈ simplifiedS G S, (simplifiedGraph G S).degree v = 1 := by
    intro v hv
    have hvS : v.1 ∈ S := (mem_simplifiedS_iff G S v).mp hv
    have hdeg_eq : (simplifiedGraph G S).degree v = G.degree v.1 := by
      simp only [SimpleGraph.degree]
      refine Finset.card_bij (fun w _ ↦ w.1)
        (fun w hw ↦ (G.mem_neighborFinset v.1 w.1).mpr
          ((simplifiedGraph_adj G S v w).mp ((SimpleGraph.mem_neighborFinset _ v w).mp hw)))
        (fun a₁ _ a₂ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ?_)
      have hadj : G.Adj v.1 w := (G.mem_neighborFinset v.1 w).mp hw
      have hwV : w ∈ simplifiedVerts G S := by
        rw [mem_simplifiedVerts_iff]
        by_cases hwS : w ∈ S
        · exact Or.inl hwS
        · refine Or.inr ⟨⟨v.1, (mem_neighborsIn_iff G S w v.1).mpr ⟨hadj.symm, hvS⟩⟩,
            hno_univ w hwS⟩
      refine ⟨⟨w, hwV⟩, ?_, rfl⟩
      exact (SimpleGraph.mem_neighborFinset _ v _).mpr ((simplifiedGraph_adj G S v _).mpr hadj)
    rw [hdeg_eq, hdeg_one_S v.1 hvS]
  have hdeg_simp_compl : ∀ v ∈ simplifiedCompl G S, (simplifiedGraph G S).degree v = 2 :=
    simplifiedGraph_degree_eq_two_of_isMinimalPerfectCriticalSet htree hMPCS
  have hfiltS :
      (Finset.univ : Finset ↥(simplifiedVerts G S)).filter (·.1 ∈ S) = simplifiedS G S := by
    ext v
    simp [mem_simplifiedS_iff]
  have hfiltC :
      (Finset.univ : Finset ↥(simplifiedVerts G S)).filter (·.1 ∉ S) = simplifiedCompl G S := by
    ext v
    simp [mem_simplifiedCompl_iff]
  have hsum_deg :
      ∑ v : ↥(simplifiedVerts G S), (simplifiedGraph G S).degree v =
        (simplifiedS G S).card + 2 * (simplifiedCompl G S).card := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset ↥(simplifiedVerts G S)) (·.1 ∈ S), hfiltS, hfiltC]
    have hs1 :
        ∑ v ∈ simplifiedS G S, (simplifiedGraph G S).degree v = (simplifiedS G S).card := by
      rw [Finset.sum_congr rfl hdeg_simp_S, Finset.sum_const, smul_eq_mul, mul_one]
    have hs2 :
        ∑ v ∈ simplifiedCompl G S, (simplifiedGraph G S).degree v =
          2 * (simplifiedCompl G S).card := by
      rw [Finset.sum_congr rfl hdeg_simp_compl, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs1, hs2]
  have hcard_verts :
      (simplifiedS G S).card + (simplifiedCompl G S).card =
        Fintype.card ↥(simplifiedVerts G S) := by
    have h1 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset ↥(simplifiedVerts G S)) (·.1 ∈ S) (f := fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h1
    rwa [hfiltS, hfiltC] at h1
  have hhand := (simplifiedGraph G S).sum_degrees_eq_twice_card_edges
  have hedge := htree_simp.card_edgeFinset
  have hS_card : (simplifiedS G S).card = S.card := simplifiedS_card_eq S
  omega

/-- An independent vertex set `S` of a nontrivial finite tree `G` is a minimal perfect critical
set if and only if `|S| = 2` and every vertex outside `S` is adjacent either to all of `S` or to
none of `S`. -/
theorem isMinimalPerfectCriticalSet_isolated_iff (htree : G.IsTree)
    (hnontriv : 2 ≤ Fintype.card V) {S : Finset V}
    (hiso : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    IsMinimalPerfectCriticalSet G S ↔
      S.card = 2 ∧ ∀ v ∉ S, neighborsIn G S v = ∅ ∨ neighborsIn G S v = S := by
  constructor
  · intro hS
    have hPCS : IsPerfectCriticalSet G S := ((isMinimalPerfectCriticalSet_iff G S).mp hS).1
    have hge2 : 2 ≤ S.card :=
      two_le_card_of_isCriticalSet htree.connected hnontriv hPCS.isCriticalSet
    have hlt3 : S.card < 3 := by
      by_contra h3
      exact not_isMinimalPerfectCriticalSet_of_isolated_of_three_le_card htree hiso (by omega) hS
    have hcard2 : S.card = 2 := by omega
    refine ⟨hcard2, ?_⟩
    exact (isMinimalPerfectCriticalKSet_two_iff htree.connected hcard2).mp
      ((isMinimalPerfectCriticalKSet_iff G S 2).mpr ⟨hS, hcard2⟩)
  · rintro ⟨hcard2, hN⟩
    have hK2 : IsMinimalPerfectCriticalKSet G S 2 :=
      (isMinimalPerfectCriticalKSet_two_iff htree.connected hcard2).mpr hN
    exact (isMinimalPerfectCriticalKSet_iff G S 2).mp hK2 |>.1

end IsolatedMPCSNonexistence

end Papers.arxiv_2112_01169
