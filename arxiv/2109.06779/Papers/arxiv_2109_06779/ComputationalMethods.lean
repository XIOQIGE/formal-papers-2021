module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ulrickson, "Autonomous Domination",
   arXiv:2109.06779 (v1), https://arxiv.org/abs/2109.06779. Original paper copyright (c) 2021
   Peter Ulrickson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2109_06779.AutonomousDomination

/-!
# Computational Methods, Clique Partitions, and Disjoint Unions

Reconfiguration tools for independent sets and induced complements, the uniform secure-domination
upper bound, the clique-partition formula with single-edge cross-partition barriers, and additivity
of autonomous domination over binary and indexed disjoint unions from Section 3 of Peter Ulrickson,
"Autonomous Domination" (`arXiv:2109.06779v1`).

## Main declarations

- **Independent sets, induced-complement reconfiguration, and uniform secure-domination bound**:
  `IsAutonomousDominatingFamily.exists_superset_of_isIndepSet_of_finite`,
  `IsAutonomousDominatingFamily.exists_superset_of_isIndepSet`,
  `IsAutonomousDominatingSet.exists_reflTransGen_superset_of_isIndepSet`,
  `card_le_autonomousDominationNumber_of_isIndepSet`,
  `reflTransGen_adjacentDominatingSets_of_superset_isDominatingSet`,
  `IsAutonomousDominatingFamily.mem_of_superset_isIndepSet_isDominatingSet`,
  `IsAutonomousDominatingFamily.mem_of_superset_of_connected`,
  `IsAutonomousDominatingSet.reflTransGen_of_superset_isIndepSet`,
  `autonomousDominationNumber_le_of_forall_isSecureDominatingSet`.
- **Clique-partition formula**:
  `Papers.arxiv_2109_06779.dominationNumber_eq_of_clique_partition`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_eq_of_clique_partition`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_eq_of_clique_partition`.
- **Disjoint unions and connected components**:
  `Papers.arxiv_2109_06779.isSecureDominatingSet_sum_iff`,
  `Papers.arxiv_2109_06779.guardSecureDominationNumber_sum`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingSet_sum_iff`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_sum`,
  `Papers.arxiv_2109_06779.isAutonomousDominatingSet_sigmaGraph_iff`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_sigmaGraph`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_eq_sum_connectedComponents`.

## Source correspondence

Formalizes Sections 3.2, 3.3, and 3.5 of
`autonomousDomination.tex` (`arXiv:2109.06779v1`):
- ``:
  `IsAutonomousDominatingFamily.exists_superset_of_isIndepSet_of_finite`,
  `IsAutonomousDominatingFamily.exists_superset_of_isIndepSet`,
  `IsAutonomousDominatingSet.exists_reflTransGen_superset_of_isIndepSet`,
  `card_le_autonomousDominationNumber_of_isIndepSet`.
- ``:
  `reflTransGen_adjacentDominatingSets_of_superset_isDominatingSet`,
  `IsAutonomousDominatingFamily.mem_of_superset_isIndepSet_isDominatingSet`,
  `IsAutonomousDominatingFamily.mem_of_superset_of_connected`,
  `IsAutonomousDominatingSet.reflTransGen_of_superset_isIndepSet`.
- ``:
  `autonomousDominationNumber_le_of_forall_isSecureDominatingSet`.
- ``:
  `dominationNumber_eq_of_clique_partition`,
  `autonomousDominationNumber_eq_of_clique_partition`,
  `eternalDominationNumber_eq_of_clique_partition`.
- ``:
  `isAutonomousDominatingSet_sum_iff`, `autonomousDominationNumber_sum`,
  `isAutonomousDominatingSet_sigmaGraph_iff`, `autonomousDominationNumber_sigmaGraph`,
  `autonomousDominationNumber_eq_sum_connectedComponents`.

## Formalization Notes

In `` (`autonomousDomination.tex:279-285`), the statement that if every
dominating set of size $k$ is secure dominating then $\gamma_{\mathrm{aut}}(G) \le k$ requires
$\gamma(G) \le k$ so that at least one dominating set of size $k$ exists when $k \le |V(G)|$;
without $\gamma(G) \le k$, on $P_4$ at $k = 1$ the hypothesis holds vacuously while
$\gamma_{\mathrm{aut}}(P_4) = 2 > 1$ (proved in `BasicExamples.lean` and documented in
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2109_06779

open SimpleGraph Function

/-! ### 1. Independent Sets, Induced-Complement Reconfiguration, and Secure-Domination Bound -/

section Reconfiguration

variable {V : Type*}

/-- Every autonomous dominating family of `G` contains a superset of any finite independent set `I`
of `G`. -/
theorem IsAutonomousDominatingFamily.exists_superset_of_isIndepSet_of_finite {G : SimpleGraph V}
    {ℱ : Set (Set V)} (hℱ : IsAutonomousDominatingFamily G ℱ) {I : Set V}
    (hI : G.IsIndepSet I) (hIfin : I.Finite) : ∃ S ∈ ℱ, I ⊆ S :=
  hℱ.isSetEternalDominatingFamily.exists_superset_of_isIndepSet hI hIfin

/-- On a finite graph `G`, every autonomous dominating family contains a superset of any
independent set `I` of `G`. -/
theorem IsAutonomousDominatingFamily.exists_superset_of_isIndepSet [Finite V] {G : SimpleGraph V}
    {ℱ : Set (Set V)} (hℱ : IsAutonomousDominatingFamily G ℱ) {I : Set V}
    (hI : G.IsIndepSet I) : ∃ S ∈ ℱ, I ⊆ S :=
  hℱ.exists_superset_of_isIndepSet_of_finite hI I.toFinite

/-- From any autonomous dominating finset `S` and any independent finset `I` of `G`, a finite
sequence of legal guard moves reaches a dominating finset `S'` of the same cardinality containing
`I`. -/
theorem IsAutonomousDominatingSet.exists_reflTransGen_superset_of_isIndepSet
    {G : SimpleGraph V} {S I : Finset V} (hS : IsAutonomousDominatingSet G (S : Set V))
    (hI : G.IsIndepSet (I : Set V)) :
    ∃ S' : Finset V,
      Relation.ReflTransGen G.AdjacentDominatingSets (S : Set V) (S' : Set V) ∧
        I ⊆ S' ∧ S'.card = S.card := by
  obtain ⟨T, hST, hIT⟩ :=
    hS.isAutonomousDominatingFamily_reflTransGen.exists_superset_of_isIndepSet_of_finite
      hI I.finite_toSet
  obtain ⟨S', rfl, hcard⟩ := exists_finset_card_eq_of_reflTransGen_adjacentDominatingSets hST
  exact ⟨S', hST, Finset.coe_subset.mp hIT, hcard⟩

/-- Every independent finset in a finite graph `G` has cardinality at most
`autonomousDominationNumber G`. -/
theorem card_le_autonomousDominationNumber_of_isIndepSet [Fintype V] {G : SimpleGraph V}
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) : I.card ≤ autonomousDominationNumber G :=
  hI.card_le_eternalDominationNumber.trans
    (eternalDominationNumber_le_autonomousDominationNumber G)

/-- **Induced-complement reconfiguration**: if `I` dominates `G` and the induced subgraph on `Iᶜ`
is preconnected, then any two equal-cardinality supersets `S` and `T` of `I` are connected by a
finite sequence of legal guard moves fixing `I`. -/
theorem reflTransGen_adjacentDominatingSets_of_superset_isDominatingSet {G : SimpleGraph V}
    {I S T : Finset V} (hI_dom : G.IsDominatingSet (I : Set V))
    (hcompl : (G.induce (I : Set V)ᶜ).Preconnected) (hIS : I ⊆ S) (hIT : I ⊆ T)
    (hcard : S.card = T.card) :
    Relation.ReflTransGen G.AdjacentDominatingSets (S : Set V) (T : Set V) := by
  classical
  let U := ↑((I : Set V)ᶜ)
  let H : SimpleGraph U := G.induce (I : Set V)ᶜ
  let unlift : Finset U → Finset V := fun C ↦ I ∪ C.map (Function.Embedding.subtype _)
  let emb : ∀ X : Finset V, {x // x ∈ X \ I} ↪ U := fun X ↦
    ⟨fun x ↦ ⟨x.1, fun hxI ↦ (Finset.mem_sdiff.mp x.2).2 (Finset.mem_coe.mp hxI)⟩,
      fun x y h ↦ Subtype.ext (congrArg (Subtype.val : U → V) h)⟩
  let lift : Finset V → Finset U := fun X ↦ (X \ I).attach.map (emb X)
  have hunlift_lift : ∀ {X : Finset V}, I ⊆ X → unlift (lift X) = X := fun {X} hIX ↦ by
    ext z
    by_cases hzI : z ∈ I
    · exact ⟨fun _ ↦ hIX hzI, fun _ ↦ Finset.mem_union_left _ hzI⟩
    · refine ⟨fun hz ↦ ?_, fun hzX ↦ Finset.mem_union_right _ ?_⟩
      · rcases Finset.mem_union.mp hz with h | h
        · exact absurd h hzI
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
          obtain ⟨a, -, hau⟩ := Finset.mem_map.mp hu
          have hval : a.1 = u.1 := congrArg Subtype.val hau
          change u.1 ∈ X
          exact hval ▸ (Finset.mem_sdiff.mp a.2).1
      · refine Finset.mem_map.mpr ⟨⟨z, fun h ↦ hzI (Finset.mem_coe.mp h)⟩, ?_, rfl⟩
        exact Finset.mem_map.mpr
          ⟨⟨z, Finset.mem_sdiff.mpr ⟨hzX, hzI⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hlift_card : (lift S).card = (lift T).card := by
    simp only [lift, Finset.card_map, Finset.card_attach,
      Finset.card_sdiff_of_subset hIS, Finset.card_sdiff_of_subset hIT, hcard]
  have hstep : ∀ {C C' : Finset U}, H.AdjacentSets (C : Set U) (C' : Set U) →
      G.AdjacentDominatingSets (unlift C : Set V) (unlift C' : Set V) := by
    intro C C' hadj
    obtain ⟨u, hu, v, hv, hadjuv, rfl⟩ := (H.adjacentSets_coe_iff C C').mp hadj
    have hdom : ∀ D : Finset U, G.IsDominatingSet (unlift D : Set V) := fun D ↦
      hI_dom.mono (Finset.coe_subset.mpr Finset.subset_union_left)
    refine (G.adjacentDominatingSets_iff _ _).mpr ⟨hdom C, hdom _, ?_⟩
    refine (G.adjacentSets_coe_iff (unlift C) (unlift (insert v (C.erase u)))).mpr
      ⟨u.1, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩), v.1, ?_, hadjuv, ?_⟩
    · simp only [unlift, Finset.mem_union, Finset.mem_map, Function.Embedding.subtype_apply,
        not_or, not_exists, not_and]
      exact ⟨fun hvI ↦ v.2 (Finset.mem_coe.mpr hvI), fun w hw hwu ↦ hv (Subtype.ext hwu ▸ hw)⟩
    · ext z
      simp only [unlift, Finset.mem_union, Finset.mem_map, Finset.mem_insert, Finset.mem_erase,
        Function.Embedding.subtype_apply]
      constructor
      · rintro (hzI | ⟨w, rfl | ⟨hwne, hwC⟩, rfl⟩)
        · exact Or.inr ⟨fun hzu ↦ u.2 (hzu ▸ Finset.mem_coe.mpr hzI), Or.inl hzI⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun hwu ↦ hwne (Subtype.ext hwu), Or.inr ⟨w, hwC, rfl⟩⟩
      · rintro (rfl | ⟨hzne, hzI | ⟨w, hwC, rfl⟩⟩)
        · exact Or.inr ⟨v, Or.inl rfl, rfl⟩
        · exact Or.inl hzI
        · exact Or.inr ⟨w, Or.inr ⟨fun hwu ↦ hzne (congrArg Subtype.val hwu), hwC⟩, rfl⟩
  have hlift_rel : ∀ B : Finset U,
      Relation.ReflTransGen (fun X Y : Finset U ↦ H.AdjacentSets (X : Set U) (Y : Set U))
        (lift S) B →
      Relation.ReflTransGen G.AdjacentDominatingSets
        (unlift (lift S) : Set V) (unlift B : Set V) := by
    intro B hrel
    induction hrel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih => exact ih.tail (hstep hadj)
  have hres := hlift_rel (lift T) (hcompl.reflTransGen_adjacentSets_of_card_eq hlift_card)
  rwa [hunlift_lift hIS, hunlift_lift hIT] at hres

/-- If `ℱ` is an autonomous dominating family of `G`, `I` is an independent dominating finset whose
complement induces a preconnected subgraph, and all members of `ℱ` have `ncard` equal to `|T|`,
then every superset `T` of `I` belongs to `ℱ`. -/
theorem IsAutonomousDominatingFamily.mem_of_superset_isIndepSet_isDominatingSet
    {G : SimpleGraph V} {ℱ : Set (Set V)} (hℱ : IsAutonomousDominatingFamily G ℱ)
    {I T : Finset V} (hI_indep : G.IsIndepSet (I : Set V))
    (hI_dom : G.IsDominatingSet (I : Set V)) (hcompl : (G.induce (I : Set V)ᶜ).Preconnected)
    (hIT : I ⊆ T) (hcard : ∀ S ∈ ℱ, S.ncard = T.card) : (T : Set V) ∈ ℱ := by
  obtain ⟨S₀, hS₀, hIS₀⟩ := hℱ.exists_superset_of_isIndepSet_of_finite hI_indep I.finite_toSet
  rcases Nat.eq_zero_or_pos T.card with hT0 | hTpos
  · obtain rfl : T = ∅ := Finset.card_eq_zero.mp hT0
    obtain rfl : I = ∅ := Finset.subset_empty.mp hIT
    have : IsEmpty V := G.isDominatingSet_empty_iff.mp (by simpa using hI_dom)
    have hS₀_eq : S₀ = ((∅ : Finset V) : Set V) := by simp [Set.eq_empty_of_isEmpty S₀]
    exact hS₀_eq ▸ hS₀
  · have hS₀_ncard : S₀.ncard = T.card := hcard S₀ hS₀
    have hS₀_fin : S₀.Finite := Set.finite_of_ncard_pos (by omega)
    let A : Finset V := hS₀_fin.toFinset
    have hA_coe : (A : Set V) = S₀ := hS₀_fin.coe_toFinset
    have hIA : I ⊆ A := Finset.coe_subset.mp (hA_coe.symm ▸ hIS₀)
    have hAc : A.card = T.card := by
      rw [← Set.ncard_coe_finset, hA_coe, hS₀_ncard]
    exact hℱ.mem_of_reflTransGen hS₀
      (hA_coe ▸ reflTransGen_adjacentDominatingSets_of_superset_isDominatingSet hI_dom hcompl hIA
        hIT hAc)

/-- Connected specialization: if `ℱ` is an autonomous dominating family of `G`, `I` is an
independent dominating finset whose complement induces a connected subgraph, and all members of `ℱ`
have `ncard` equal to `|T|`, then every superset `T` of `I` belongs to `ℱ`. -/
theorem IsAutonomousDominatingFamily.mem_of_superset_of_connected
    {G : SimpleGraph V} {ℱ : Set (Set V)} (hℱ : IsAutonomousDominatingFamily G ℱ)
    {I T : Finset V} (hI_indep : G.IsIndepSet (I : Set V))
    (hI_dom : G.IsDominatingSet (I : Set V)) (hcompl : (G.induce (I : Set V)ᶜ).Connected)
    (hIT : I ⊆ T) (hcard : ∀ S ∈ ℱ, S.ncard = T.card) : (T : Set V) ∈ ℱ :=
  hℱ.mem_of_superset_isIndepSet_isDominatingSet hI_indep hI_dom hcompl.preconnected hIT hcard

/-- Finset-orbit specialization: if `S` is an autonomous dominating finset, `I` is an independent
dominating finset whose complement induces a preconnected subgraph, `I ⊆ T`, and `S.card = T.card`,
then `T` is reachable from `S` via a finite sequence of legal guard moves. -/
theorem IsAutonomousDominatingSet.reflTransGen_of_superset_isIndepSet
    {G : SimpleGraph V} {S I T : Finset V} (hS : IsAutonomousDominatingSet G (S : Set V))
    (hI_indep : G.IsIndepSet (I : Set V)) (hI_dom : G.IsDominatingSet (I : Set V))
    (hcompl : (G.induce (I : Set V)ᶜ).Preconnected) (hIT : I ⊆ T) (hcard : S.card = T.card) :
    Relation.ReflTransGen G.AdjacentDominatingSets (S : Set V) (T : Set V) := by
  obtain ⟨S', hSS', hIS', hS'c⟩ := hS.exists_reflTransGen_superset_of_isIndepSet hI_indep
  exact hSS'.trans (reflTransGen_adjacentDominatingSets_of_superset_isDominatingSet hI_dom hcompl
    hIS' hIT (hS'c.trans hcard))

/-- **Uniform secure-domination upper bound**: if `G.dominationNumber ≤ k` and every dominating
finset of `G` of cardinality `k` is secure dominating, then `autonomousDominationNumber G ≤ k`. -/
theorem autonomousDominationNumber_le_of_forall_isSecureDominatingSet [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : G.dominationNumber ≤ k)
    (hsec : ∀ S : Finset V, S.card = k →
      G.IsDominatingSet (S : Set V) → G.IsGuardSecureDominatingSet (S : Set V)) :
    autonomousDominationNumber G ≤ k := by
  classical
  by_cases hle : k ≤ Fintype.card V
  · obtain ⟨D, hD_dom, hD_card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    have hrem : k - D.card ≤ (Finset.univ \ D).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]; omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hrem
    let S₀ : Finset V := D ∪ E
    have hdisj : Disjoint D E :=
      Finset.disjoint_left.mpr fun x hxD hxE ↦ (Finset.mem_sdiff.mp (hE_sub hxE)).2 hxD
    have hS₀_card : S₀.card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hE_card, hD_card, Nat.add_sub_of_le hk]
    have hS₀_dom : G.IsDominatingSet (S₀ : Set V) :=
      hD_dom.mono (Finset.coe_subset.mpr Finset.subset_union_left)
    let ℱ : Set (Set V) :=
      {T | G.IsDominatingSet T ∧ ∃ S : Finset V, (S : Set V) = T ∧ S.card = k}
    have hclosed : ∀ S : Finset V, S.card = k → ∀ T',
        G.AdjacentDominatingSets (S : Set V) T' → T' ∈ ℱ := fun S hSc T' hadj ↦ by
      obtain ⟨A, rfl, hAc⟩ := exists_finset_card_eq_of_reflTransGen_adjacentDominatingSets
        (Relation.ReflTransGen.single hadj)
      exact ⟨hadj.isDominatingSet_right, A, rfl, hAc.trans hSc⟩
    have hℱ : IsAutonomousDominatingFamily G ℱ := by
      refine (isAutonomousDominatingFamily_iff G ℱ).mpr
        ⟨⟨(S₀ : Set V), hS₀_dom, S₀, rfl, hS₀_card⟩, fun _ hT ↦ hT.1, ?_, ?_⟩
      · rintro _ ⟨hdom, S, rfl, hSc⟩ v hv
        obtain ⟨_, hstep⟩ := (G.isGuardSecureDominatingSet_iff (S : Set V)).mp (hsec S hSc hdom)
        obtain ⟨T', hadj, hvT'⟩ := hstep v hv
        exact ⟨T', hclosed S hSc T' hadj, hadj, hvT'⟩
      · rintro _ ⟨_, S, rfl, hSc⟩ T' hadj
        exact hclosed S hSc T' hadj
    exact (autonomousDominationNumber_le_of_isAutonomousDominatingSet
      ((isAutonomousDominatingSet_iff G _).mpr ⟨ℱ, hℱ, hS₀_dom, S₀, rfl, hS₀_card⟩)).trans_eq
      hS₀_card
  · exact (autonomousDominationNumber_le_card G).trans (by omega)

end Reconfiguration

/-! ### 2. Clique-Partition Formula -/

section CliquePartition

variable {V : Type*}

private lemma nonempty_inter_of_isDominatingSet_clique_partition [Finite V] {ι : Type*}
    [Fintype ι] {G : SimpleGraph V} {S : ι → Set V} (hcov : (⋃ i, S i) = Set.univ)
    (hsize : ∀ i, Fintype.card ι < (S i).ncard)
    (hbarrier : ∀ i j, i ≠ j → ∀ u ∈ S i, (G.neighborSet u ∩ S j).Subsingleton)
    {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) (hcard : D.card ≤ Fintype.card ι)
    (j : ι) : ((D : Set V) ∩ S j).Nonempty := by
  classical
  cases nonempty_fintype V
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : S j ⊆ ⋃ u ∈ D, (G.neighborSet u ∩ S j) := fun x hxj ↦ by
    have hxD : x ∉ (D : Set V) := fun hxD ↦ Set.notMem_empty x (hempty ▸ ⟨hxD, hxj⟩)
    obtain ⟨u, huD, hadj⟩ := (G.isDominatingSet_iff (D : Set V)).mp hD x hxD
    exact Set.mem_iUnion₂.mpr ⟨u, huD, hadj.symm, hxj⟩
  have hsub_fin : (S j).toFinset ⊆ D.biUnion fun u ↦ (G.neighborSet u ∩ S j).toFinset := by
    intro x hx
    obtain ⟨u, huD, hxu⟩ := Set.mem_iUnion₂.mp (hsub (Set.mem_toFinset.mp hx))
    exact Finset.mem_biUnion.mpr ⟨u, huD, Set.mem_toFinset.mpr hxu⟩
  have hle1 : ∀ u ∈ D, ((G.neighborSet u ∩ S j).toFinset).card ≤ 1 := fun u huD ↦ by
    obtain ⟨i, hui⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ u)
    have hij : i ≠ j := fun h ↦ by
      subst h; exact Set.notMem_empty u (hempty ▸ ⟨huD, hui⟩)
    have hss := hbarrier i j hij u hui
    exact Finset.card_le_one.mpr fun a ha b hb ↦
      hss (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
  have hc1 : ((S j).toFinset).card ≤ D.card := calc
    ((S j).toFinset).card
        ≤ (D.biUnion fun u ↦ (G.neighborSet u ∩ S j).toFinset).card := Finset.card_le_card hsub_fin
    _ ≤ ∑ u ∈ D, ((G.neighborSet u ∩ S j).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ D, 1 := Finset.sum_le_sum hle1
    _ = D.card := by simp
  have hnc : (S j).ncard = ((S j).toFinset).card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hlt := hsize j
  omega

private lemma isDominatingSet_of_forall_inter_nonempty {ι : Type*} {G : SimpleGraph V}
    {S : ι → Set V} (hcov : (⋃ i, S i) = Set.univ) (hclique : ∀ i, G.IsClique (S i))
    {T : Set V} (hinter : ∀ i, (T ∩ S i).Nonempty) : G.IsDominatingSet T := by
  refine (G.isDominatingSet_iff T).mpr fun x hxT ↦ ?_
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
  obtain ⟨u, huT, hui⟩ := hinter i
  exact ⟨u, huT, hclique i hxi hui fun hxu ↦ hxT (hxu ▸ huT)⟩

/-- **Clique-partition domination formula**: if `V` is partitioned into `|ι|` cliques `S i`, each
strictly larger than `|ι|`, such that any vertex in `S i` has at most one neighbor in `S j` for
`i ≠ j`, then `G.dominationNumber = Fintype.card ι`. -/
theorem dominationNumber_eq_of_clique_partition [Fintype V] {ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {S : ι → Set V} (hdisj : Pairwise (Disjoint on S))
    (hcov : (⋃ i, S i) = Set.univ) (hclique : ∀ i, G.IsClique (S i))
    (hsize : ∀ i, Fintype.card ι < (S i).ncard)
    (hbarrier : ∀ i j, i ≠ j → ∀ u ∈ S i, (G.neighborSet u ∩ S j).Subsingleton) :
    G.dominationNumber = Fintype.card ι := by
  classical
  refine le_antisymm ?_ ?_
  · have hne : ∀ i, (S i).Nonempty := fun i ↦
      Set.nonempty_of_ncard_ne_zero (by have := hsize i; omega)
    choose f hf using hne
    let D₀ : Finset V := Finset.univ.image f
    have hdom : G.IsDominatingSet (D₀ : Set V) :=
      isDominatingSet_of_forall_inter_nonempty hcov hclique fun i ↦
        ⟨f i, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i)), hf i⟩
    exact (G.dominationNumber_le_of_isDominatingSet hdom).trans
      (Finset.card_image_le.trans_eq Finset.card_univ)
  · obtain ⟨D, hD, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    by_contra hlt
    have hinter := nonempty_inter_of_isDominatingSet_clique_partition hcov hsize hbarrier hD
      (by omega)
    choose g hg using hinter
    have hinj : Function.Injective g := fun i j hij ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hg i).2 (hij ▸ (hg j).2)
    have hsub : Finset.univ.image g ⊆ D := fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_coe.mp (hg i).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hDcard] at hle
    exact hlt hle

/-- **Clique-partition autonomous domination formula**: if `V` is partitioned into `|ι|` cliques
`S i`, each strictly larger than `|ι|`, such that any vertex in `S i` has at most one neighbor in
`S j` for `i ≠ j`, then `autonomousDominationNumber G = Fintype.card ι`. -/
theorem autonomousDominationNumber_eq_of_clique_partition [Fintype V] {ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {S : ι → Set V} (hdisj : Pairwise (Disjoint on S))
    (hcov : (⋃ i, S i) = Set.univ) (hclique : ∀ i, G.IsClique (S i))
    (hsize : ∀ i, Fintype.card ι < (S i).ncard)
    (hbarrier : ∀ i j, i ≠ j → ∀ u ∈ S i, (G.neighborSet u ∩ S j).Subsingleton) :
    autonomousDominationNumber G = Fintype.card ι := by
  classical
  have hdom_eq := dominationNumber_eq_of_clique_partition hdisj hcov hclique hsize hbarrier
  refine le_antisymm ?_
    (hdom_eq.symm.trans_le (dominationNumber_le_autonomousDominationNumber G))
  refine autonomousDominationNumber_le_of_forall_isSecureDominatingSet hdom_eq.le
    fun D hDc hDdom ↦ (G.isGuardSecureDominatingSet_coe_iff D).mpr fun v hvD ↦ ?_
  obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
  have hinter := nonempty_inter_of_isDominatingSet_clique_partition hcov hsize hbarrier hDdom hDc.le
  obtain ⟨u, huD, hui⟩ := hinter i
  have huD' : u ∈ D := Finset.mem_coe.mp huD
  have huv : u ≠ v := fun h ↦ hvD (h ▸ huD')
  refine ⟨u, huD', hclique i hui hvi huv, ?_⟩
  refine isDominatingSet_of_forall_inter_nonempty hcov hclique fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _), hvi⟩
  · obtain ⟨w, hwD, hwj⟩ := hinter j
    have hwu : w ≠ u := fun h ↦
      Set.disjoint_left.mp (hdisj hji) hwj (h ▸ hui)
    exact ⟨w, Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, Finset.mem_coe.mp hwD⟩)), hwj⟩

/-- **Clique-partition eternal domination formula**: under the same clique-partition and single-edge
barrier hypotheses, `G.eternalDominationNumber = Fintype.card ι`. -/
theorem eternalDominationNumber_eq_of_clique_partition [Fintype V] {ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {S : ι → Set V} (hdisj : Pairwise (Disjoint on S))
    (hcov : (⋃ i, S i) = Set.univ) (hclique : ∀ i, G.IsClique (S i))
    (hsize : ∀ i, Fintype.card ι < (S i).ncard)
    (hbarrier : ∀ i j, i ≠ j → ∀ u ∈ S i, (G.neighborSet u ∩ S j).Subsingleton) :
    G.eternalDominationNumber = Fintype.card ι :=
  le_antisymm
    ((eternalDominationNumber_le_autonomousDominationNumber G).trans_eq
      (autonomousDominationNumber_eq_of_clique_partition hdisj hcov hclique hsize hbarrier))
    ((dominationNumber_eq_of_clique_partition hdisj hcov hclique hsize hbarrier).symm.trans_le
      G.dominationNumber_le_eternalDominationNumber)

end CliquePartition

/-! ### 3. Disjoint Unions and Connected Components -/

section DisjointUnions

variable {V W : Type*}

private lemma sInf_card_sum_eq [Finite V] [Finite W] {P : Set (V ⊕ W) → Prop}
    {P₁ : Set V → Prop} {P₂ : Set W → Prop}
    (hiff : ∀ S : Set (V ⊕ W), P S ↔ P₁ (Sum.inl ⁻¹' S) ∧ P₂ (Sum.inr ⁻¹' S))
    (h₁ : P₁ Set.univ) (h₂ : P₂ Set.univ) :
    sInf {k | ∃ S : Finset (V ⊕ W), P (S : Set (V ⊕ W)) ∧ S.card = k} =
      sInf {k | ∃ S₁ : Finset V, P₁ (S₁ : Set V) ∧ S₁.card = k} +
        sInf {k | ∃ S₂ : Finset W, P₂ (S₂ : Set W) ∧ S₂.card = k} := by
  cases nonempty_fintype V
  cases nonempty_fintype W
  let s₀ : Set ℕ := {k | ∃ S : Finset (V ⊕ W), P (S : Set (V ⊕ W)) ∧ S.card = k}
  let s₁ : Set ℕ := {k | ∃ S₁ : Finset V, P₁ (S₁ : Set V) ∧ S₁.card = k}
  let s₂ : Set ℕ := {k | ∃ S₂ : Finset W, P₂ (S₂ : Set W) ∧ S₂.card = k}
  obtain ⟨S₁, hS₁, hc₁⟩ := Nat.sInf_mem (s := s₁)
    ⟨Fintype.card V, Finset.univ, by simpa using h₁, Finset.card_univ⟩
  obtain ⟨S₂, hS₂, hc₂⟩ := Nat.sInf_mem (s := s₂)
    ⟨Fintype.card W, Finset.univ, by simpa using h₂, Finset.card_univ⟩
  obtain ⟨S, hS, hc⟩ := Nat.sInf_mem (s := s₀)
    ⟨Fintype.card (V ⊕ W), Finset.univ, (hiff _).mpr ⟨by simpa using h₁, by simpa using h₂⟩,
      Finset.card_univ⟩
  refine le_antisymm ?_ ?_
  · have hP : P ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [hiff]
      have hL : Sum.inl ⁻¹' ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) = (S₁ : Set V) := by
        ext; simp
      have hR : Sum.inr ⁻¹' ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) = (S₂ : Set W) := by
        ext; simp
      exact ⟨hL ▸ hS₁, hR ▸ hS₂⟩
    exact (Nat.sInf_le (s := s₀) ⟨S₁.disjSum S₂, hP, rfl⟩).trans_eq
      (by rw [Finset.card_disjSum, hc₁, hc₂])
  · obtain ⟨hSL, hSR⟩ := (hiff (S : Set (V ⊕ W))).mp hS
    have hL : Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp
    have hR : Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp
    rw [hL] at hSL; rw [hR] at hSR
    rw [← hc, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add (Nat.sInf_le (s := s₁) ⟨S.toLeft, hSL, rfl⟩)
      (Nat.sInf_le (s := s₂) ⟨S.toRight, hSR, rfl⟩)

/-- A subset `S` is a secure dominating set of `G ⊕g H` iff its left and right preimages are
secure dominating sets of `G` and `H`. -/
theorem isSecureDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    (G ⊕g H).IsGuardSecureDominatingSet S ↔
      G.IsGuardSecureDominatingSet (Sum.inl ⁻¹' S) ∧
        H.IsGuardSecureDominatingSet (Sum.inr ⁻¹' S) := by
  simp only [isGuardSecureDominatingSet_iff, isDominatingSet_sum_iff]
  constructor
  · rintro ⟨⟨hdomL, hdomR⟩, hstep⟩
    refine ⟨⟨hdomL, fun u hu ↦ ?_⟩, ⟨hdomR, fun w hw ↦ ?_⟩⟩
    · obtain ⟨T', hadj, huT'⟩ := hstep (.inl u) hu
      rcases (G.adjacentDominatingSets_sum_iff H S T').mp hadj with ⟨hadjL, _, _⟩ | ⟨_, heqL, _⟩
      · exact ⟨Sum.inl ⁻¹' T', hadjL, huT'⟩
      · exact (hu ((Set.ext_iff.mp heqL u).mpr huT')).elim
    · obtain ⟨T', hadj, hwT'⟩ := hstep (.inr w) hw
      rcases (G.adjacentDominatingSets_sum_iff H S T').mp hadj with ⟨_, _, heqR⟩ | ⟨_, _, hadjR⟩
      · exact (hw ((Set.ext_iff.mp heqR w).mpr hwT')).elim
      · exact ⟨Sum.inr ⁻¹' T', hadjR, hwT'⟩
  · rintro ⟨⟨hdomL, hstepL⟩, ⟨hdomR, hstepR⟩⟩
    refine ⟨⟨hdomL, hdomR⟩, ?_⟩
    rintro (u | w) hx
    · obtain ⟨A', hadjL, huA'⟩ := hstepL u hx
      let T' : Set (V ⊕ W) := Sum.inl '' A' ∪ Sum.inr '' (Sum.inr ⁻¹' S)
      have hL : Sum.inl ⁻¹' T' = A' := by ext; simp [T']
      have hR : Sum.inr ⁻¹' T' = Sum.inr ⁻¹' S := by ext; simp [T']
      exact ⟨T', (G.adjacentDominatingSets_sum_iff H S T').mpr
        (Or.inl ⟨hL ▸ hadjL, hdomR, hR.symm⟩), Or.inl ⟨u, huA', rfl⟩⟩
    · obtain ⟨B', hadjR, hwB'⟩ := hstepR w hx
      let T' : Set (V ⊕ W) := Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' B'
      have hL : Sum.inl ⁻¹' T' = Sum.inl ⁻¹' S := by ext; simp [T']
      have hR : Sum.inr ⁻¹' T' = B' := by ext; simp [T']
      exact ⟨T', (G.adjacentDominatingSets_sum_iff H S T').mpr
        (Or.inr ⟨hdomL, hL.symm, hR ▸ hadjR⟩), Or.inr ⟨w, hwB', rfl⟩⟩

/-- The secure domination number is additive over binary disjoint sums:
$\gamma_s(G \oplus H) = \gamma_s(G) + \gamma_s(H)$. -/
theorem secureDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).guardSecureDominationNumber =
      G.guardSecureDominationNumber + H.guardSecureDominationNumber := by
  simp only [guardSecureDominationNumber_def]
  exact sInf_card_sum_eq (isSecureDominatingSet_sum_iff G H) G.isGuardSecureDominatingSet_univ
    H.isGuardSecureDominatingSet_univ

/-- A subset `S` is an autonomous dominating set of `G ⊕g H` iff its left and right preimages are
autonomous dominating sets of `G` and `H`. -/
theorem isAutonomousDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    IsAutonomousDominatingSet (G ⊕g H) S ↔
      IsAutonomousDominatingSet G (Sum.inl ⁻¹' S) ∧
        IsAutonomousDominatingSet H (Sum.inr ⁻¹' S) := by
  simp only [isAutonomousDominatingSet_iff]
  constructor
  · rintro ⟨ℱ, hℱ, hSℱ⟩
    have het := ((G ⊕g H).isSetEternalDominatingFamily_iff ℱ).mp hℱ.isSetEternalDominatingFamily
    refine ⟨⟨(fun T ↦ Sum.inl ⁻¹' T) '' ℱ,
        (isAutonomousDominatingFamily_iff G _).mpr ⟨⟨_, ⟨S, hSℱ, rfl⟩⟩, ?_, ?_, ?_⟩,
        ⟨S, hSℱ, rfl⟩⟩,
      ⟨(fun T ↦ Sum.inr ⁻¹' T) '' ℱ,
        (isAutonomousDominatingFamily_iff H _).mpr ⟨⟨_, ⟨S, hSℱ, rfl⟩⟩, ?_, ?_, ?_⟩,
        ⟨S, hSℱ, rfl⟩⟩⟩
    · rintro _ ⟨T, hT, rfl⟩; exact ((G.isDominatingSet_sum_iff H T).mp (het.2.1 T hT)).1
    · rintro _ ⟨T, hT, rfl⟩ u hu
      obtain ⟨T', hT', hadj, huT'⟩ := het.2.2 T hT (.inl u) hu
      rcases (G.adjacentDominatingSets_sum_iff H T T').mp hadj with ⟨hadjL, _, _⟩ | ⟨_, heqL, _⟩
      · exact ⟨Sum.inl ⁻¹' T', ⟨T', hT', rfl⟩, hadjL, huT'⟩
      · exact (hu ((Set.ext_iff.mp heqL u).mpr huT')).elim
    · rintro _ ⟨T, hT, rfl⟩ A' hadjL
      let T' : Set (V ⊕ W) := Sum.inl '' A' ∪ Sum.inr '' (Sum.inr ⁻¹' T)
      have hL : Sum.inl ⁻¹' T' = A' := by ext; simp [T']
      have hR : Sum.inr ⁻¹' T' = Sum.inr ⁻¹' T := by ext; simp [T']
      have hadj : (G ⊕g H).AdjacentDominatingSets T T' :=
        (G.adjacentDominatingSets_sum_iff H T T').mpr
          (Or.inl ⟨hL ▸ hadjL, ((G.isDominatingSet_sum_iff H T).mp (het.2.1 T hT)).2, hR.symm⟩)
      exact ⟨T', hℱ.closed hT hadj, hL⟩
    · rintro _ ⟨T, hT, rfl⟩; exact ((G.isDominatingSet_sum_iff H T).mp (het.2.1 T hT)).2
    · rintro _ ⟨T, hT, rfl⟩ w hw
      obtain ⟨T', hT', hadj, hwT'⟩ := het.2.2 T hT (.inr w) hw
      rcases (G.adjacentDominatingSets_sum_iff H T T').mp hadj with ⟨_, _, heqR⟩ | ⟨_, _, hadjR⟩
      · exact (hw ((Set.ext_iff.mp heqR w).mpr hwT')).elim
      · exact ⟨Sum.inr ⁻¹' T', ⟨T', hT', rfl⟩, hadjR, hwT'⟩
    · rintro _ ⟨T, hT, rfl⟩ B' hadjR
      let T' : Set (V ⊕ W) := Sum.inl '' (Sum.inl ⁻¹' T) ∪ Sum.inr '' B'
      have hL : Sum.inl ⁻¹' T' = Sum.inl ⁻¹' T := by ext; simp [T']
      have hR : Sum.inr ⁻¹' T' = B' := by ext; simp [T']
      have hadj : (G ⊕g H).AdjacentDominatingSets T T' :=
        (G.adjacentDominatingSets_sum_iff H T T').mpr
          (Or.inr ⟨((G.isDominatingSet_sum_iff H T).mp (het.2.1 T hT)).1, hL.symm, hR ▸ hadjR⟩)
      exact ⟨T', hℱ.closed hT hadj, hR⟩
  · rintro ⟨⟨ℱ₁, hℱ₁, hS₁⟩, ⟨ℱ₂, hℱ₂, hS₂⟩⟩
    let ℱ : Set (Set (V ⊕ W)) := {T | Sum.inl ⁻¹' T ∈ ℱ₁ ∧ Sum.inr ⁻¹' T ∈ ℱ₂}
    refine ⟨ℱ, (isAutonomousDominatingFamily_iff (G ⊕g H) ℱ).mpr ⟨⟨S, hS₁, hS₂⟩, fun T hT ↦
      (G.isDominatingSet_sum_iff H T).mpr ⟨hℱ₁.isDominatingSet hT.1, hℱ₂.isDominatingSet hT.2⟩,
      ?_, ?_⟩, ⟨hS₁, hS₂⟩⟩
    · rintro T ⟨hT₁, hT₂⟩ (u | w) hx
      · have het₁ := (G.isSetEternalDominatingFamily_iff ℱ₁).mp hℱ₁.isSetEternalDominatingFamily
        obtain ⟨A', hA', hadjL, huA'⟩ := het₁.2.2 _ hT₁ u hx
        let T' : Set (V ⊕ W) := Sum.inl '' A' ∪ Sum.inr '' (Sum.inr ⁻¹' T)
        have hL : Sum.inl ⁻¹' T' = A' := by ext; simp [T']
        have hR : Sum.inr ⁻¹' T' = Sum.inr ⁻¹' T := by ext; simp [T']
        exact ⟨T', ⟨hL ▸ hA', hR ▸ hT₂⟩, (G.adjacentDominatingSets_sum_iff H T T').mpr
          (Or.inl ⟨hL ▸ hadjL, hℱ₂.isDominatingSet hT₂, hR.symm⟩), Or.inl ⟨u, huA', rfl⟩⟩
      · have het₂ := (H.isSetEternalDominatingFamily_iff ℱ₂).mp hℱ₂.isSetEternalDominatingFamily
        obtain ⟨B', hB', hadjR, hwB'⟩ := het₂.2.2 _ hT₂ w hx
        let T' : Set (V ⊕ W) := Sum.inl '' (Sum.inl ⁻¹' T) ∪ Sum.inr '' B'
        have hL : Sum.inl ⁻¹' T' = Sum.inl ⁻¹' T := by ext; simp [T']
        have hR : Sum.inr ⁻¹' T' = B' := by ext; simp [T']
        exact ⟨T', ⟨hL ▸ hT₁, hR ▸ hB'⟩, (G.adjacentDominatingSets_sum_iff H T T').mpr
          (Or.inr ⟨hℱ₁.isDominatingSet hT₁, hL.symm, hR ▸ hadjR⟩), Or.inr ⟨w, hwB', rfl⟩⟩
    · rintro T ⟨hT₁, hT₂⟩ T' hadj
      rcases (G.adjacentDominatingSets_sum_iff H T T').mp hadj with ⟨hadjL, _, heqR⟩ |
        ⟨_, heqL, hadjR⟩
      · exact ⟨hℱ₁.closed hT₁ hadjL, heqR ▸ hT₂⟩
      · exact ⟨heqL ▸ hT₁, hℱ₂.closed hT₂ hadjR⟩

/-- The autonomous domination number is additive over binary disjoint sums:
$\gamma_{\mathrm{aut}}(G \oplus H) = \gamma_{\mathrm{aut}}(G) + \gamma_{\mathrm{aut}}(H)$. -/
theorem autonomousDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    autonomousDominationNumber (G ⊕g H) =
      autonomousDominationNumber G + autonomousDominationNumber H := by
  rw [autonomousDominationNumber_def, autonomousDominationNumber_def,
    autonomousDominationNumber_def]
  exact sInf_card_sum_eq (isAutonomousDominatingSet_sum_iff G H) (isAutonomousDominatingSet_univ G)
    (isAutonomousDominatingSet_univ H)

/-- A subset `S` is an autonomous dominating set of `sigmaGraph G` iff every fiber
`Sigma.mk i ⁻¹' S` is an autonomous dominating set of `G i`. -/
theorem isAutonomousDominatingSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    IsAutonomousDominatingSet (sigmaGraph G) S ↔
      ∀ i, IsAutonomousDominatingSet (G i) (Sigma.mk i ⁻¹' S) := by
  classical
  simp only [isAutonomousDominatingSet_iff]
  constructor
  · rintro ⟨ℱ, hℱ, hSℱ⟩ i
    have het :=
      ((sigmaGraph G).isSetEternalDominatingFamily_iff ℱ).mp hℱ.isSetEternalDominatingFamily
    refine ⟨(fun T ↦ Sigma.mk i ⁻¹' T) '' ℱ,
      (isAutonomousDominatingFamily_iff (G i) _).mpr ⟨⟨_, ⟨S, hSℱ, rfl⟩⟩, ?_, ?_, ?_⟩,
      ⟨S, hSℱ, rfl⟩⟩
    · rintro _ ⟨T, hT, rfl⟩; exact (isDominatingSet_sigmaGraph_iff G T).mp (het.2.1 T hT) i
    · rintro _ ⟨T, hT, rfl⟩ u hu
      obtain ⟨T', hT', hadj, huT'⟩ := het.2.2 T hT ⟨i, u⟩ hu
      obtain ⟨i₀, hadj₀, hother⟩ := (adjacentDominatingSets_sigmaGraph_iff G T T').mp hadj
      by_cases hii₀ : i = i₀
      · subst hii₀; exact ⟨Sigma.mk i ⁻¹' T', ⟨T', hT', rfl⟩, hadj₀, huT'⟩
      · exact (hu ((Set.ext_iff.mp (hother i hii₀).2 u).mpr huT')).elim
    · rintro _ ⟨T, hT, rfl⟩ A' hadj_i
      let T' : Set (Σ j, W j) := {p | if hji : p.1 = i then hji ▸ p.2 ∈ A' else p ∈ T}
      have hfib_i : Sigma.mk i ⁻¹' T' = A' := by ext v; simp [T']
      have hfib_ne : ∀ j, j ≠ i → Sigma.mk j ⁻¹' T' = Sigma.mk j ⁻¹' T := fun j hj ↦ by
        ext v; simp [T', hj]
      have hadj : (sigmaGraph G).AdjacentDominatingSets T T' :=
        (adjacentDominatingSets_sigmaGraph_iff G T T').mpr ⟨i, hfib_i ▸ hadj_i, fun j hj ↦
          ⟨(isDominatingSet_sigmaGraph_iff G T).mp (het.2.1 T hT) j, (hfib_ne j hj).symm⟩⟩
      exact ⟨T', hℱ.closed hT hadj, hfib_i⟩
  · intro h
    choose ℱ hℱ hmem using h
    let 𝒢 : Set (Set (Σ i, W i)) := {T | ∀ i, Sigma.mk i ⁻¹' T ∈ ℱ i}
    refine ⟨𝒢, (isAutonomousDominatingFamily_iff (sigmaGraph G) 𝒢).mpr ⟨⟨S, hmem⟩, fun T hT ↦
      (isDominatingSet_sigmaGraph_iff G T).mpr fun i ↦ (hℱ i).isDominatingSet (hT i), ?_, ?_⟩, hmem⟩
    · rintro T hT ⟨i, u⟩ hu
      have heti :=
        ((G i).isSetEternalDominatingFamily_iff (ℱ i)).mp (hℱ i).isSetEternalDominatingFamily
      obtain ⟨A', hA', hadj, huA'⟩ := heti.2.2 _ (hT i) u hu
      let T' : Set (Σ j, W j) := {p | if hji : p.1 = i then hji ▸ p.2 ∈ A' else p ∈ T}
      have hfib_i : Sigma.mk i ⁻¹' T' = A' := by ext v; simp [T']
      have hfib_ne : ∀ j, j ≠ i → Sigma.mk j ⁻¹' T' = Sigma.mk j ⁻¹' T := fun j hj ↦ by
        ext v; simp [T', hj]
      refine ⟨T', fun j ↦ ?_, (adjacentDominatingSets_sigmaGraph_iff G T T').mpr
        ⟨i, hfib_i ▸ hadj, fun j hj ↦ ⟨(hℱ j).isDominatingSet (hT j), (hfib_ne j hj).symm⟩⟩,
        by simpa [T'] using huA'⟩
      by_cases hji : j = i
      · subst hji; exact hfib_i ▸ hA'
      · rw [hfib_ne j hji]; exact hT j
    · rintro T hT T' hadj j
      obtain ⟨i, hadj_i, hother⟩ := (adjacentDominatingSets_sigmaGraph_iff G T T').mp hadj
      by_cases hji : j = i
      · subst hji; exact (hℱ j).closed (hT j) hadj_i
      · rw [← (hother j hji).2]; exact hT j

/-- The autonomous domination number is additive over finite indexed disjoint unions:
$\gamma_{\mathrm{aut}}(\bigsqcup_i G_i) = \sum_i \gamma_{\mathrm{aut}}(G_i)$. -/
theorem autonomousDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    autonomousDominationNumber (sigmaGraph G) = ∑ i : ι, autonomousDominationNumber (G i) := by
  refine le_antisymm ?_ ?_
  · classical
    choose f hf hcard using fun i ↦ exists_isAutonomousDominatingSet_card_eq (G i)
    have haut : IsAutonomousDominatingSet (sigmaGraph G)
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isAutonomousDominatingSet_sigmaGraph_iff G _).mpr fun i ↦ by
        have hpre : Sigma.mk i ⁻¹'
            ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) = (f i : Set (W i)) := by
          ext; simp
        exact hpre ▸ hf i
    exact (autonomousDominationNumber_le_of_isAutonomousDominatingSet haut).trans_eq
      (by simp [Finset.card_sigma, hcard])
  · obtain ⟨S, hS, hcard⟩ := exists_isAutonomousDominatingSet_card_eq (sigmaGraph G)
    have hfib := (isAutonomousDominatingSet_sigmaGraph_iff G (S : Set (Σ i, W i))).mp hS
    have hle : ∀ i, autonomousDominationNumber (G i) ≤
        (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := fun i ↦ by
      have hi := hfib i
      have hpre : Sigma.mk i ⁻¹' (S : Set (Σ i, W i)) =
          ((S.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (W i)) : Set (W i)) := by
        ext; simp
      rw [hpre] at hi
      exact autonomousDominationNumber_le_of_isAutonomousDominatingSet hi
    have hsum : (Finset.univ.sigma fun i ↦
        S.preimage (Sigma.mk i) sigma_mk_injective.injOn) = S := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      ∑ i : ι, autonomousDominationNumber (G i)
          ≤ ∑ i : ι, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        Finset.sum_le_sum fun i _ ↦ hle i
      _ = (Finset.univ.sigma fun i ↦
            S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        (Finset.card_sigma _ _).symm
      _ = S.card := by rw [hsum]
      _ = autonomousDominationNumber (sigmaGraph G) := hcard

/-- The autonomous domination number of a finite graph equals the sum of the autonomous domination
numbers of its connected components. -/
theorem autonomousDominationNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    autonomousDominationNumber G =
      ∑ c : G.ConnectedComponent, autonomousDominationNumber (G.induce c.supp) := by
  rw [iso_autonomousDominationNumber_eq G.connectedComponentSigmaIso,
    autonomousDominationNumber_sigmaGraph]
  rfl

end DisjointUnions

end Papers.arxiv_2109_06779
