module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Arocha, Jorge Fernández-Hidalgo,
   "Reconstructing triangulations of 3-manifolds from their intersection matrix",
   arXiv:2102.13230, https://arxiv.org/abs/2102.13230. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13230.Defs

/-!
# Classification of 2-Dimensional Shells

Formalizes the shell-isomorphism API, verification of canonical 2D and 3D shell models, and the
classification of $2$-lineal and $2$-cyclic shells from Section 3 of Arocha and Fernández-Hidalgo
(`arXiv:2102.13230`, `shells.tex`):
- Equivalence, vertex-count, and facet-count invariants of `SpansShell` under injective
  embeddings, vertex bijections, and facet permutations (`spansShell_refl`, `spansShell_symm`,
  `spansShell_trans`, `spansShell_of_injective_image`, `spansShell_of_equiv_image`,
  `spansShell_map_equiv`, `spansShell_comp_perm`, `card_biUnion_eq_of_spansShell`,
  `card_image_eq_of_spansShell`).
- Verification that canonical 2D and 3D shell models (`facets2LW`, `facets2CW`, `facetsLE4`,
  `facetsLE5`, `facetsLE6Ordered`, `facetsCE5`, `facetsCE6`, `facetsLS5`, `facetsLF6`, `facetsLF7`,
  `facetsLF8`, `facetsCS6`, `facetsCF8`) satisfy `IsLinealShellFacets` / `IsCyclicShellFacets`.
- Model-realization helpers (`RealizesModel`, `spansShell_of_realizesModel`,
  `card_inter_image_filter`, `card_filter_le`, `inter_univ_image_eq`, `subset_image_of_card_eq`,
  `filter_inter_card_eq`, `realizesModel_close_of_filter`, `pair_sub_of_inter_triple_eq_two`,
  `exists_new_vertex_of_inter_pair`) shared with the $3$-dimensional classification.
- Classification of $2$-lineal shells (`classification_twoLinealShell`, Theorem 3.5) and $2$-cyclic
  shells (`classification_twoCyclicShell`, `classification_twoCyclicShell_of_four_le`, Theorem 3.6),
  together with the $k = 3$ $3$-page book counterexample (`book2D`, `complexBook2D`,
  `book2D_not_classification`).

## Source correspondence & errata

- `shells.tex` (Section 3, Theorems 3.5–3.6).
- Source discrepancies: `shells.tex` Theorem 3.6 omits the $3$-page book exclusion at $k = 3$,
  falsified
  by `book2D` / `complexBook2D`; repaired via `hno_book` (`classification_twoCyclicShell`) and
  unconditionally for $k \ge 4$ (`classification_twoCyclicShell_of_four_le`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_13230

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
  PaperLib.PreAbstractSimplicialComplex

/-! ### 1. Basic `SpansShell` API and invariance -/

section SpansShellAPI

variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- `SpansShell` is reflexive. -/
theorem spansShell_refl {k : ℕ} (H : Fin k → Finset V) : SpansShell H H :=
  spansShell_iff.mpr ⟨SimplicialEquiv.refl _⟩

/-- `SpansShell` is symmetric. -/
theorem spansShell_symm {k m : ℕ} {H : Fin k → Finset V} {M : Fin m → Finset W}
    (h : SpansShell H M) : SpansShell M H :=
  spansShell_iff.mpr ((spansShell_iff.mp h).elim fun e ↦ ⟨e.symm⟩)

/-- `SpansShell` is transitive. -/
theorem spansShell_trans {k m r : ℕ} {H : Fin k → Finset V} {M : Fin m → Finset W}
    {N : Fin r → Finset U} (h₁ : SpansShell H M) (h₂ : SpansShell M N) : SpansShell H N :=
  spansShell_iff.mpr ((spansShell_iff.mp h₁).elim fun e₁ ↦
    (spansShell_iff.mp h₂).elim fun e₂ ↦ ⟨e₁.trans e₂⟩)

private lemma mem_singleton_ofFacetFinset_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (H : Fin k → Finset α) (v : α) :
    ({v} : Finset α) ∈ ofFacetFinset (Finset.univ.image H) ↔ ∃ i : Fin k, v ∈ H i := by
  rw [mem_ofFacetFinset_iff]
  simp only [Finset.singleton_nonempty, true_and, Finset.mem_image, Finset.mem_univ,
    Finset.singleton_subset_iff, exists_exists_eq_and]

/-- An injective map `f : V → W` sending the facet set of `H` onto that of `M` induces
`SpansShell H M` on their active subcomplexes. -/
theorem spansShell_of_injective_image {k m : ℕ} {H : Fin k → Finset V} {M : Fin m → Finset W}
    (f : V → W) (hf : Function.Injective f)
    (himg : Finset.univ.image (fun i ↦ (H i).image f) = Finset.univ.image M) :
    SpansShell H M := by
  let PH := ofFacetFinset (Finset.univ.image H)
  let PM := ofFacetFinset (Finset.univ.image M)
  let g : {v : V // ({v} : Finset V) ∈ PH} → {w : W // ({w} : Finset W) ∈ PM} := fun v ↦
    ⟨f v.1, (mem_singleton_ofFacetFinset_iff M (f v.1)).mpr (by
      obtain ⟨i, hvi⟩ := (mem_singleton_ofFacetFinset_iff H v.1).mp v.2
      have him : (H i).image f ∈ Finset.univ.image M := by
        rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp him
      exact ⟨j, hj ▸ Finset.mem_image_of_mem f hvi⟩)⟩
  have hgbij : Function.Bijective g :=
    ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)), fun ⟨w, hw⟩ ↦ by
      obtain ⟨j, hwj⟩ := (mem_singleton_ofFacetFinset_iff M w).mp hw
      have him : M j ∈ Finset.univ.image (fun i ↦ (H i).image f) := by
        rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp him
      obtain ⟨v, hvi, hfv⟩ := Finset.mem_image.mp (hi.symm ▸ hwj)
      exact ⟨⟨v, (mem_singleton_ofFacetFinset_iff H v).mpr ⟨i, hvi⟩⟩, Subtype.ext hfv⟩⟩
  let e : {v : V // ({v} : Finset V) ∈ PH} ≃ {w : W // ({w} : Finset W) ∈ PM} :=
    Equiv.ofBijective g hgbij
  refine spansShell_iff.mpr ⟨⟨e, fun σ ↦ ?_⟩⟩
  rw [mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex,
    mem_activeComplex_iff, mem_activeComplex_iff, mem_ofFacetFinset_iff, mem_ofFacetFinset_iff]
  simp only [Finset.map_nonempty, Finset.mem_image, Finset.mem_univ, true_and,
    exists_exists_eq_and]
  have hmap_eq : (σ.map e.toEmbedding).map (Function.Embedding.subtype _) =
      (σ.map (Function.Embedding.subtype _)).image f := by
    ext w; simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coe_subtype,
      Equiv.coe_toEmbedding]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨e v, ⟨v, hv, rfl⟩, rfl⟩
  rw [hmap_eq, Finset.map_eq_image]
  refine and_congr_right fun _ ↦ ⟨fun ⟨j, hsub⟩ ↦ ?_, fun ⟨i, hsub⟩ ↦ ?_⟩
  · have him : M j ∈ Finset.univ.image (fun i ↦ (H i).image f) := by
      rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp him
    exact ⟨i, (Finset.image_subset_image_iff hf).mp (hi.symm ▸ hsub)⟩
  · have him : (H i).image f ∈ Finset.univ.image M := by
      rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp him
    exact ⟨j, hj ▸ Finset.image_subset_image hsub⟩

/-- A bijection `e : V ≃ W` identifying the facet sets of `H` and `M` induces `SpansShell H M`. -/
theorem spansShell_of_equiv_image {k m : ℕ} {H : Fin k → Finset V} {M : Fin m → Finset W}
    (e : V ≃ W) (h : ∀ σ : Finset V, σ ∈ Finset.univ.image H ↔ σ.image e ∈ Finset.univ.image M) :
    SpansShell H M := by
  refine spansShell_of_injective_image e e.injective ?_
  ext τ; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · have hmem : H i ∈ Finset.univ.image H := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hme := (h (H i)).mp hmem
    obtain ⟨j, _, hj'⟩ := Finset.mem_image.mp hme
    exact ⟨j, hj'.trans hi⟩
  · have hpre : (M j).image e.symm ∈ Finset.univ.image H := by
      refine (h ((M j).image e.symm)).mpr ?_
      have heq : ((M j).image e.symm).image e = M j := by ext y; simp
      rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hpre
    refine ⟨i, ?_⟩
    rw [hi, Finset.image_image]; ext y; simp [hj]

/-- `SpansShell` is invariant under relabeling ambient vertex types by `e : V ≃ W`. -/
theorem spansShell_map_equiv {k : ℕ} (H : Fin k → Finset V) (e : V ≃ W) :
    SpansShell H (fun i ↦ (H i).image e) :=
  spansShell_of_injective_image e e.injective rfl

/-- `SpansShell` preserves the cardinality of the active vertex set `Finset.univ.biUnion H`. -/
theorem card_biUnion_eq_of_spansShell {k m : ℕ} {H : Fin k → Finset V} {M : Fin m → Finset W}
    (h : SpansShell H M) :
    (Finset.univ.biUnion H).card = (Finset.univ.biUnion M).card := by
  obtain ⟨e⟩ := spansShell_iff.mp h
  refine Finset.card_bij
    (fun v hv ↦ (e ⟨v, (mem_singleton_ofFacetFinset_iff H v).mpr (by
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv; exact ⟨i, hvi⟩)⟩).1)
    ?_ (fun _ _ _ _ hvw ↦ congrArg Subtype.val (EquivLike.injective e (Subtype.ext hvw))) ?_
  · intro v hv
    obtain ⟨j, hj⟩ := (mem_singleton_ofFacetFinset_iff M _).mp
      (e ⟨v, (mem_singleton_ofFacetFinset_iff H v).mpr (by
        obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv; exact ⟨i, hvi⟩)⟩).2
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
  · intro w hw
    have hwM : ({w} : Finset W) ∈ ofFacetFinset (Finset.univ.image M) :=
      (mem_singleton_ofFacetFinset_iff M w).mpr (by
        obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hw; exact ⟨j, hwj⟩)
    obtain ⟨i, hi⟩ := (mem_singleton_ofFacetFinset_iff H _).mp (e.symm ⟨w, hwM⟩).2
    refine ⟨(e.symm ⟨w, hwM⟩).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨w, hwM⟩)

private lemma card_image_le_of_spansShell {A B : Type*} [DecidableEq A] [DecidableEq B]
    {p q d : ℕ} (hd : 0 < d) (X : Fin p → Finset A) (Y : Fin q → Finset B)
    (hXc : ∀ i, (X i).card = d) (hYc : ∀ j, (Y j).card = d)
    (φ : SimplicialEquiv
      (activeComplex (ofFacetFinset (Finset.univ.image X))).toPreAbstractSimplicialComplex
      (activeComplex (ofFacetFinset (Finset.univ.image Y))).toPreAbstractSimplicialComplex) :
    (Finset.univ.image X).card ≤ (Finset.univ.image Y).card := by
  classical
  let PX := ofFacetFinset (Finset.univ.image X)
  let P_act : A → Prop := fun v ↦ ({v} : Finset A) ∈ PX
  let mapFace : Finset A → Finset B := fun σ ↦ ((σ.subtype P_act).image φ).image Subtype.val
  have hsub_val : ∀ (i : Fin p), ((X i).subtype P_act).image Subtype.val = X i := fun i ↦ by
    ext v; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨(mem_singleton_ofFacetFinset_iff X v).mpr ⟨i, hv⟩, hv⟩⟩
  have hmap_mem : ∀ σ ∈ Finset.univ.image X, mapFace σ ∈ Finset.univ.image Y := by
    rintro σ hσ; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hσ
    let S := (X i).subtype P_act
    have hS_act : S ∈ activeComplex PX := mem_activeComplex_iff.mpr (mem_ofFacetFinset_iff.mpr
      ⟨by
        have hne : (X i).Nonempty := Finset.card_pos.mp (by rw [hXc i]; exact hd)
        obtain ⟨v, hv⟩ := hne
        exact ⟨v, Finset.mem_map.mpr ⟨⟨v, (mem_singleton_ofFacetFinset_iff X v).mpr ⟨i, hv⟩⟩,
          Finset.mem_subtype.mpr hv, rfl⟩⟩,
       X i, Finset.mem_image_of_mem _ (Finset.mem_univ i), fun z hz ↦ by
         obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz; exact Finset.mem_subtype.mp hu⟩)
    obtain ⟨_, F, hF, hsub⟩ := mem_ofFacetFinset_iff.mp (mem_activeComplex_iff.mp
      ((φ.image_mem_iff S).mpr (mem_toPreAbstractSimplicialComplex.mpr hS_act)))
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
    have hsub' : mapFace (X i) ⊆ Y j := fun w hw ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact hsub (Finset.mem_map_of_mem _ hu)
    have hcard_S : S.card = d := by
      rw [← Finset.card_image_of_injective S Subtype.val_injective, hsub_val i, hXc i]
    have hcard_f : (mapFace (X i)).card = d := by
      dsimp only [mapFace]
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ (EquivLike.injective φ), hcard_S]
    rw [Finset.eq_of_subset_of_card_le hsub' (by rw [hcard_f, hYc j])]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hmap_inj : Set.InjOn mapFace (Finset.univ.image X : Set (Finset A)) := by
    intro σ₁ hσ₁ σ₂ hσ₂ heq
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hσ₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hσ₂
    have hS : (X i₁).subtype P_act = (X i₂).subtype P_act :=
      Finset.image_injective (EquivLike.injective φ)
        (Finset.image_injective Subtype.val_injective heq)
    rw [← hsub_val i₁, ← hsub_val i₂, hS]
  exact Finset.card_le_card_of_injOn mapFace hmap_mem hmap_inj

/-- `SpansShell` preserves the number of distinct `d`-element facets when all facets of `H` and `M`
have positive cardinality `d`. -/
theorem card_image_eq_of_spansShell {k m d : ℕ} (hd : 0 < d)
    {H : Fin k → Finset V} {M : Fin m → Finset W}
    (hHc : ∀ i : Fin k, (H i).card = d) (hMc : ∀ j : Fin m, (M j).card = d)
    (h : SpansShell H M) :
    (Finset.univ.image H).card = (Finset.univ.image M).card := by
  obtain ⟨e⟩ := spansShell_iff.mp h
  exact le_antisymm (card_image_le_of_spansShell hd H M hHc hMc e)
    (card_image_le_of_spansShell hd M H hMc hHc e.symm)

/-- `SpansShell` is invariant under permuting facet indices by `σ : Equiv.Perm (Fin k)`. -/
theorem spansShell_comp_perm {k : ℕ} (H : Fin k → Finset V) (σ : Equiv.Perm (Fin k)) :
    SpansShell H (H ∘ σ) := by
  have himg : Finset.univ.image (H ∘ σ) = Finset.univ.image H := by
    ext τ; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
  rw [spansShell_iff, himg]; exact ⟨SimplicialEquiv.refl _⟩

/-- Relabeling vertices by `e : V ≃ W` preserves `IsLinealShellFacets`. -/
theorem isLinealShellFacets_map_equiv {n k : ℕ} {H : Fin k → Finset V}
    (hH : IsLinealShellFacets n k H) (e : V ≃ W) :
    IsLinealShellFacets n k (fun i ↦ (H i).image e) := by
  rcases isLinealShellFacets_iff.mp hH with ⟨hn, hk, hinj, hcard, hinter⟩
  refine isLinealShellFacets_iff.mpr
    ⟨hn, hk, fun i j hij ↦ hinj (Finset.image_injective e.injective hij),
      fun i ↦ by rw [Finset.card_image_of_injective _ e.injective, hcard i], fun i j hij ↦ ?_⟩
  rw [← Finset.image_inter _ _ e.injective, Finset.card_image_of_injective _ e.injective, hinter]
  exact hij

/-- Relabeling vertices by `e : V ≃ W` preserves `IsCyclicShellFacets`. -/
theorem isCyclicShellFacets_map_equiv {n k : ℕ} {H : Fin k → Finset V}
    (hH : IsCyclicShellFacets n k H) (e : V ≃ W) :
    IsCyclicShellFacets n k (fun i ↦ (H i).image e) := by
  rcases isCyclicShellFacets_iff.mp hH with ⟨hn, hk, hinj, hcard, hinter⟩
  refine isCyclicShellFacets_iff.mpr
    ⟨hn, hk, fun i j hij ↦ hinj (Finset.image_injective e.injective hij),
      fun i ↦ by rw [Finset.card_image_of_injective _ e.injective, hcard i], fun i j hij ↦ ?_⟩
  rw [← Finset.image_inter _ _ e.injective, Finset.card_image_of_injective _ e.injective, hinter]
  exact hij

/-- Reversing the facet order preserves `IsLinealShellFacets`. -/
theorem isLinealShellFacets_rev {n k : ℕ} {H : Fin k → Finset V}
    (hH : IsLinealShellFacets n k H) :
    IsLinealShellFacets n k (H ∘ Fin.rev) := by
  rcases isLinealShellFacets_iff.mp hH with ⟨hn, hk, hinj, hcard, hinter⟩
  refine isLinealShellFacets_iff.mpr
    ⟨hn, hk, hinj.comp Fin.rev_injective, fun i ↦ hcard (Fin.rev i), fun i j hij ↦ ?_⟩
  have hrev : (Fin.rev j).1 < (Fin.rev i).1 := by simp only [Fin.val_rev]; omega
  rw [Function.comp_apply, Function.comp_apply, Finset.inter_comm, hinter _ _ hrev]
  have hcond : (Fin.rev i).1 = (Fin.rev j).1 + 1 ↔ j.1 = i.1 + 1 := by simp [Fin.val_rev]; omega
  simp only [hcond]

end SpansShellAPI

/-! ### 2. Verification of canonical 2D and 3D shell models -/

section CanonicalModels

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [hab, hac, hbc]

private lemma card_quad_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem, card_triple_of_ne hbc hbd hcd]; simp [hab, hac, had]

private lemma injective_of_inter_lt_card {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hcard : ∀ i, (H i).card = 3)
    (hinter : ∀ i j : Fin k, i.1 < j.1 → (H i ∩ H j).card < 3) :
    Function.Injective H := by
  intro i j hij; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hc := hinter i j hlt; rw [hij, Finset.inter_self, hcard j] at hc; omega
  · have hc := hinter j i hgt; rw [hij, Finset.inter_self, hcard j] at hc; omega

/-- `facets2LW k` is a $2$-lineal shell facet sequence for every $k \ge 2$. -/
theorem isLinealShellFacets_facets2LW {k : ℕ} (hk : 2 ≤ k) :
    IsLinealShellFacets 2 k (facets2LW k) := by
  have hcard : ∀ i : Fin k, (facets2LW k i).card = 3 := fun i ↦
    card_triple_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega)
  have hinter : ∀ i j : Fin k, i.1 < j.1 →
      (facets2LW k i ∩ facets2LW k j).card = if j.1 = i.1 + 1 then 2 else 1 := by
    intro i j hij
    split_ifs with hji
    · have heq : facets2LW k i ∩ facets2LW k j = {⟨i.1 + 1, by omega⟩, ⟨k + 1, by omega⟩} := by
        ext x; simp only [facets2LW_apply, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [heq, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · have heq : facets2LW k i ∩ facets2LW k j = {⟨k + 1, by omega⟩} := by
        ext x; simp only [facets2LW_apply, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [heq, Finset.card_singleton]
  refine isLinealShellFacets_iff.mpr
    ⟨le_rfl, hk, injective_of_inter_lt_card hcard fun i j hij ↦ ?_, hcard, hinter⟩
  rw [hinter i j hij]; split_ifs <;> omega

private lemma mem_facets2CW_iff {k : ℕ} (hk : 0 < k) (i : Fin k) (x : Fin (k + 1)) :
    x ∈ facets2CW k i ↔
      x.1 = i.1 ∨ x.1 = (if i.1 + 1 = k then 0 else i.1 + 1) ∨ x.1 = k := by
  simp only [facets2CW_apply hk, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  split_ifs with h
  · simp [h]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- `facets2CW k` is a $2$-cyclic shell facet sequence for every $k \ge 3$. -/
theorem isCyclicShellFacets_facets2CW {k : ℕ} (hk : 3 ≤ k) :
    IsCyclicShellFacets 2 k (facets2CW k) := by
  have hk0 : 0 < k := by omega
  have hcard : ∀ i : Fin k, (facets2CW k i).card = 3 := by
    intro i; simp only [facets2CW_apply hk0]
    refine card_triple_of_ne ?_ (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; have := Nat.mod_lt (i.1 + 1) hk0; omega)
    simp only [ne_eq, Fin.ext_iff]
    by_cases h : i.1 + 1 = k
    · simp [h]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hinter : ∀ i j : Fin k, i.1 < j.1 →
      (facets2CW k i ∩ facets2CW k j).card =
        if j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = k - 1) then 2 else 1 := by
    intro i j hij
    split_ifs with hcond
    · rcases hcond with hji | ⟨hi0, hjk⟩
      · have heq : facets2CW k i ∩ facets2CW k j = {⟨j.1, by omega⟩, ⟨k, by omega⟩} := by
          ext x; simp only [Finset.mem_inter, mem_facets2CW_iff hk0, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; split_ifs <;> omega
        rw [heq, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
      · have heq : facets2CW k i ∩ facets2CW k j = {⟨0, by omega⟩, ⟨k, by omega⟩} := by
          ext x; simp only [Finset.mem_inter, mem_facets2CW_iff hk0, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; split_ifs <;> omega
        rw [heq, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · have heq : facets2CW k i ∩ facets2CW k j = {⟨k, by omega⟩} := by
        ext x; simp only [Finset.mem_inter, mem_facets2CW_iff hk0, Finset.mem_singleton,
          Fin.ext_iff]; split_ifs <;> omega
      rw [heq, Finset.card_singleton]
  refine isCyclicShellFacets_iff.mpr
    ⟨le_rfl, hk, injective_of_inter_lt_card hcard fun i j hij ↦ ?_, hcard, hinter⟩
  rw [hinter i j hij]; split_ifs <;> omega

/-- `facetsLE4` is a $2$-lineal shell facet sequence. -/
theorem isLinealShellFacets_facetsLE4 : IsLinealShellFacets 2 4 facetsLE4 := by
  rw [isLinealShellFacets_def]; decide

/-- `facetsLE5` is a $2$-lineal shell facet sequence. -/
theorem isLinealShellFacets_facetsLE5 : IsLinealShellFacets 2 5 facetsLE5 := by
  rw [isLinealShellFacets_def]; decide

/-- Cyclic shift of `facetsLE6` placing $\{v, d, b\} = \{0, 6, 2\}$ first so consecutive facets
intersect in $2$ vertices. -/
@[expose] def facetsLE6Ordered : Fin 6 → Finset (Fin 7) :=
  fun i ↦ facetsLE6 ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by omega)⟩

/-- `facetsLE6Ordered` is a $2$-lineal shell facet sequence. -/
theorem isLinealShellFacets_facetsLE6Ordered : IsLinealShellFacets 2 6 facetsLE6Ordered := by
  rw [isLinealShellFacets_def]; decide

/-- `facetsLE6Ordered` spans the same shell as `facetsLE6`. -/
theorem spansShell_facetsLE6Ordered : SpansShell facetsLE6Ordered facetsLE6 := by
  let σ : Equiv.Perm (Fin 6) :=
    { toFun := fun i ↦ ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by omega)⟩
      invFun := fun i ↦ ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  exact spansShell_symm (spansShell_comp_perm facetsLE6 σ)

/-- `facetsCE5` is a $2$-cyclic shell facet sequence. -/
theorem isCyclicShellFacets_facetsCE5 : IsCyclicShellFacets 2 5 facetsCE5 := by
  rw [isCyclicShellFacets_def]; decide

/-- `facetsCE6` is a $2$-cyclic shell facet sequence. -/
theorem isCyclicShellFacets_facetsCE6 : IsCyclicShellFacets 2 6 facetsCE6 := by
  rw [isCyclicShellFacets_def]; decide

/-- `facetsLS5` is a $3$-lineal shell facet sequence. -/
theorem isLinealShellFacets_facetsLS5 : IsLinealShellFacets 3 5 facetsLS5 := by
  rw [isLinealShellFacets_def]; decide

/-- `facetsLF6` is a $3$-lineal shell facet sequence. -/
theorem isLinealShellFacets_facetsLF6 : IsLinealShellFacets 3 6 facetsLF6 := by
  rw [isLinealShellFacets_def]; decide

/-- `facetsLF7` is a $3$-lineal shell facet sequence. -/
theorem isLinealShellFacets_facetsLF7 : IsLinealShellFacets 3 7 facetsLF7 := by
  rw [isLinealShellFacets_def]; decide

/-- `facetsLF8` is a $3$-lineal shell facet sequence. -/
theorem isLinealShellFacets_facetsLF8 : IsLinealShellFacets 3 8 facetsLF8 := by
  rw [isLinealShellFacets_def]; decide

/-- `facetsCS6` is a $3$-cyclic shell facet sequence. -/
theorem isCyclicShellFacets_facetsCS6 : IsCyclicShellFacets 3 6 facetsCS6 := by
  rw [isCyclicShellFacets_def]; decide

/-- `facetsCF8` is a $3$-cyclic shell facet sequence. -/
theorem isCyclicShellFacets_facetsCF8 : IsCyclicShellFacets 3 8 facetsCF8 := by
  rw [isCyclicShellFacets_def]; decide

end CanonicalModels

/-! ### 3. Classification of 2-lineal shells (Theorem 3.5) -/

section Classification2Lineal

/-- A facet family `H` on `V` realizes a canonical model `M` on `Fin m` if there is an injective
vertex embedding `f : Fin m → V` identifying every facet `H i` with `(M i).image f`. -/
def RealizesModel {V : Type*} [DecidableEq V] {k m : ℕ}
    (H : Fin k → Finset V) (M : Fin k → Finset (Fin m)) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧ ∀ i : Fin k, H i = (M i).image f

/-- Characterization of `RealizesModel H M`. -/
theorem realizesModel_iff {V : Type*} [DecidableEq V] {k m : ℕ}
    {H : Fin k → Finset V} {M : Fin k → Finset (Fin m)} :
    RealizesModel H M ↔
      ∃ f : Fin m → V, Function.Injective f ∧ ∀ i : Fin k, H i = (M i).image f := by
  rfl

/-- A model realization `RealizesModel H M` induces `SpansShell H M`. -/
theorem spansShell_of_realizesModel {V : Type*} [DecidableEq V] {k m : ℕ}
    {H : Fin k → Finset V} {M : Fin k → Finset (Fin m)} (hreal : RealizesModel H M) :
    SpansShell H M := by
  obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp hreal
  exact spansShell_symm (spansShell_of_injective_image f hfinj (by simp only [← hfeq]))

/-- Cardinality of `T ∩ A.image f` pulled back along an injective embedding `f : Fin m → V`. -/
theorem card_inter_image_filter {V : Type*} [DecidableEq V] {m : ℕ}
    {f : Fin m → V} (hfinj : Function.Injective f) (T : Finset V) (A : Finset (Fin m)) :
    (T ∩ A.image f).card = ((Finset.univ.filter fun r : Fin m ↦ f r ∈ T) ∩ A).card := by
  have heq : T ∩ A.image f = ((Finset.univ.filter fun r : Fin m ↦ f r ∈ T) ∩ A).image f := by
    ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨hxT, r, hrA, hrx⟩ ↦ ⟨r, ⟨hrx ▸ hxT, hrA⟩, hrx⟩,
      fun ⟨r, ⟨hrT, hrA⟩, hrx⟩ ↦ ⟨hrx ▸ hrT, r, hrA, hrx⟩⟩
  rw [heq, Finset.card_image_of_injective _ hfinj]

/-- The preimage filter `{r : Fin m | f r ∈ T}` has cardinality at most `T.card` when `f` is
injective. -/
theorem card_filter_le {V : Type*} [DecidableEq V] {m : ℕ}
    {f : Fin m → V} (hfinj : Function.Injective f) (T : Finset V) :
    (Finset.univ.filter fun r : Fin m ↦ f r ∈ T).card ≤ T.card := by
  have hsub : (Finset.univ.filter fun r : Fin m ↦ f r ∈ T).image f ⊆ T := fun x hx ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hr).2
  rw [← Finset.card_image_of_injective _ hfinj]; exact Finset.card_le_card hsub

/-- Intersection of `T` with `Finset.univ.image f` equals the image of the preimage filter. -/
theorem inter_univ_image_eq {V : Type*} [DecidableEq V] {m : ℕ}
    (f : Fin m → V) (T : Finset V) :
    T ∩ Finset.univ.image f = (Finset.univ.filter fun r : Fin m ↦ f r ∈ T).image f := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨hxT, r, hrx⟩ ↦ ⟨r, hrx ▸ hxT, hrx⟩, fun ⟨r, hrT, hrx⟩ ↦ ⟨hrx ▸ hrT, r, hrx⟩⟩

/-- If `T` and `A` both have cardinality `3` and `{r | f r ∈ T} = A` for injective `f`, then
`T = A.image f`. -/
theorem subset_image_of_card_eq {V : Type*} [DecidableEq V] {m : ℕ}
    {f : Fin m → V} (hfinj : Function.Injective f) {T : Finset V} (hT : T.card = 3)
    {A : Finset (Fin m)} (hA : A.card = 3)
    (hsub : Finset.univ.filter (fun r : Fin m ↦ f r ∈ T) = A) : T = A.image f := by
  have himg_sub : A.image f ⊆ T := fun x hx ↦ by
    obtain ⟨r, hrA, rfl⟩ := Finset.mem_image.mp hx; rw [← hsub] at hrA
    exact (Finset.mem_filter.mp hrA).2
  refine (Finset.eq_of_subset_of_card_le himg_sub ?_).symm
  rw [Finset.card_image_of_injective _ hfinj, hA, hT]

/-- Translates the intersection cardinality `(H i.castSucc ∩ H (Fin.last k)).card = c` into the
preimage filter intersection cardinality `((filter (f · ∈ H (Fin.last k))) ∩ M i).card = c`. -/
theorem filter_inter_card_eq {k m : ℕ} {V : Type*} [DecidableEq V]
    {H : Fin (k + 1) → Finset V} {M : Fin k → Finset (Fin m)} {f : Fin m → V}
    (hfinj : Function.Injective f) (hfeq : ∀ i : Fin k, H i.castSucc = (M i).image f)
    {i : Fin k} {c : ℕ} (hc : (H i.castSucc ∩ H (Fin.last k)).card = c) :
    ((Finset.univ.filter fun r : Fin m ↦ f r ∈ H (Fin.last k)) ∩ M i).card = c := by
  rw [← card_inter_image_filter hfinj (H (Fin.last k)), ← hfeq i, Finset.inter_comm]; exact hc

/-- Closes an inductive `RealizesModel` step when the final facet `H (Fin.last k)` has preimage
filter `A` of cardinality `3` on the existing vertex set `Fin m`. -/
theorem realizesModel_close_of_filter {k m : ℕ} {V : Type*} [DecidableEq V]
    {H : Fin (k + 1) → Finset V} {M : Fin k → Finset (Fin m)} {M' : Fin (k + 1) → Finset (Fin m)}
    {f : Fin m → V} (hfinj : Function.Injective f)
    (hfeq : ∀ i : Fin k, H i.castSucc = (M i).image f) (hcard_last : (H (Fin.last k)).card = 3)
    {A : Finset (Fin m)} (hA : A.card = 3)
    (hfilter : Finset.univ.filter (fun r : Fin m ↦ f r ∈ H (Fin.last k)) = A)
    (hM'_init : ∀ i : Fin k, M' i.castSucc = M i) (hM'_last : M' (Fin.last k) = A) :
    RealizesModel H M' := by
  refine ⟨f, hfinj, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
  · rw [hM'_last]; exact subset_image_of_card_eq hfinj hcard_last hA hfilter
  · rw [hM'_init j, hfeq j]

/-- If `|(T ∩ {a, b, c})| = 2` and `c ∉ T`, then both `a ∈ T` and `b ∈ T`. -/
theorem pair_sub_of_inter_triple_eq_two {α : Type*} [DecidableEq α]
    {T : Finset α} {a b c : α} (hcard : (T ∩ {a, b, c}).card = 2) (hc : c ∉ T) :
    a ∈ T ∧ b ∈ T := by
  have hsub : T ∩ {a, b, c} ⊆ {a, b} := fun x hx ↦ by
    obtain ⟨hxT, hxF⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxF ⊢
    rcases hxF with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hc hxT)
  have heq : T ∩ {a, b, c} = {a, b} := Finset.eq_of_subset_of_card_le hsub
    (by rw [hcard]; exact (Finset.card_insert_le _ _).trans (by simp))
  exact ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self a {b})).1,
    (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1⟩

/-- A `3`-element set `T` intersecting `S` in `{x, y}` (`x ≠ y`) contains a unique new vertex
`w ∉ S` such that `T = {x, y, w}`. -/
theorem exists_new_vertex_of_inter_pair {V : Type*} [DecidableEq V]
    {T S : Finset V} (hT : T.card = 3) {x y : V} (hxy : x ≠ y) (hinter : T ∩ S = {x, y}) :
    ∃ w : V, w ∉ S ∧ T = {x, y, w} := by
  have hsub : ({x, y} : Finset V) ⊆ T := hinter ▸ Finset.inter_subset_left
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hsub, hT, Finset.card_pair hxy])
  have hwT : w ∈ T := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
  have hwnot : w ∉ ({x, y} : Finset V) :=
    (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
  refine ⟨w, fun hwS ↦ hwnot (hinter ▸ Finset.mem_inter.mpr ⟨hwT, hwS⟩), ?_⟩
  have hT_eq : T = insert w {x, y} := by
    rw [← Finset.singleton_union, ← hw, Finset.sdiff_union_of_subset hsub]
  rw [hT_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma isLinealShellFacets_init {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin (k + 1) → Finset V} (hH : IsLinealShellFacets 2 (k + 1) H) (hk : 2 ≤ k) :
    IsLinealShellFacets 2 k (fun i : Fin k ↦ H i.castSucc) := by
  rcases isLinealShellFacets_iff.mp hH with ⟨hn, _, hinj, hcard, hinter⟩
  refine isLinealShellFacets_iff.mpr
    ⟨hn, hk, hinj.comp (Fin.castSucc_injective _), fun i ↦ hcard i.castSucc,
      fun i j hij ↦ hinter i.castSucc j.castSucc hij⟩

private def OrderedModel2L {V : Type*} [DecidableEq V] (k : ℕ) (H : Fin k → Finset V) : Prop :=
  RealizesModel H (facets2LW k) ∨
    (∃ hk : k = 4, RealizesModel H (fun i : Fin k ↦ facetsLE4 ⟨i.1, by omega⟩)) ∨
    (∃ hk : k = 5,
      RealizesModel H (fun i : Fin k ↦ facetsLE5 ⟨i.1, by omega⟩) ∨
      RealizesModel H (fun i : Fin k ↦ (facetsLE5 ∘ Fin.rev) ⟨i.1, by omega⟩)) ∨
    (∃ hk : k = 6,
      RealizesModel H (fun i : Fin k ↦ facetsLE6Ordered ⟨i.1, by omega⟩) ∨
      RealizesModel H (fun i : Fin k ↦ (facetsLE6Ordered ∘ Fin.rev) ⟨i.1, by omega⟩))

private lemma base_2LW2 {V : Type*} [DecidableEq V] {H : Fin 2 → Finset V}
    (hH : IsLinealShellFacets 2 2 H) : RealizesModel H (facets2LW 2) := by
  rcases isLinealShellFacets_iff.mp hH with ⟨_, _, _, hcard, hinter⟩
  obtain ⟨v₁, t, hv₁t, h01_eq⟩ := Finset.card_eq_two.mp (by simpa using hinter 0 1 (by decide))
  have h0_sub : ({v₁, t} : Finset V) ⊆ H 0 := fun x hx ↦ (Finset.mem_inter.mp (h01_eq ▸ hx)).1
  have h1_sub : ({v₁, t} : Finset V) ⊆ H 1 := fun x hx ↦ (Finset.mem_inter.mp (h01_eq ▸ hx)).2
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset h0_sub, hcard 0, Finset.card_pair hv₁t])
  obtain ⟨v₂, hv₂⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset h1_sub, hcard 1, Finset.card_pair hv₁t])
  obtain ⟨hv₀H0, hv₀not⟩ := Finset.mem_sdiff.mp (hv₀ ▸ Finset.mem_singleton_self v₀)
  obtain ⟨hv₂H1, hv₂not⟩ := Finset.mem_sdiff.mp (hv₂ ▸ Finset.mem_singleton_self v₂)
  have hv₀2 : v₀ ≠ v₂ := fun h ↦ hv₀not (h01_eq ▸ Finset.mem_inter.mpr ⟨hv₀H0, h ▸ hv₂H1⟩)
  have hH0 : H 0 = {v₀, v₁, t} := by
    rw [← Finset.sdiff_union_of_subset h0_sub, hv₀, Finset.singleton_union]
  have hH1 : H 1 = {v₁, v₂, t} := by
    rw [← Finset.sdiff_union_of_subset h1_sub, hv₂, Finset.singleton_union]; ext x; simp; tauto
  let f : Fin 4 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => t
  refine ⟨f, fun a b hab ↦ ?_, fun i ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₀not hv₂not
    fin_cases a <;> fin_cases b <;> simp_all [f, hv₁t.symm, hv₀2.symm, Ne.symm hv₀not.1,
      Ne.symm hv₀not.2, Ne.symm hv₂not.1, Ne.symm hv₂not.2]
  · fin_cases i
    · change H 0 = _; rw [hH0]; ext x; simp [f]
    · change H 1 = _; rw [hH1]; ext x; simp [f]

private lemma pair_mem_of_inter_triple_notMem {α : Type*} [DecidableEq α] {T : Finset α}
    {a b c : α} (h : (T ∩ {a, b, c}).card = 2) (ha : a ∉ T) : b ∈ T ∧ c ∈ T := by
  have hsub : T ∩ {a, b, c} ⊆ {b, c} := fun x hx ↦ by
    obtain ⟨hxT, hx3⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢
    rcases hx3 with rfl | rfl | rfl
    · exact False.elim (ha hxT)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by have := Finset.card_le_two (a := b) (b := c); omega)
  exact ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self b {c})).1,
    (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).1⟩

private lemma notMem_of_inter_triple_one {α : Type*} [DecidableEq α] {T : Finset α}
    {a b c : α} (h : (T ∩ {a, b, c}).card = 1) (ha : a ∈ T) (hb : a ≠ b) : b ∉ T := by
  intro hbT
  have hc := Finset.card_le_card (show ({a, b} : Finset α) ⊆ T ∩ {a, b, c} from fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [ha, hbT])
  rw [Finset.card_pair hb, h] at hc; omega

private lemma inter_triple_perm132 {α : Type*} [DecidableEq α] {T : Finset α} {a b c : α} {k : ℕ}
    (h : (T ∩ {a, b, c}).card = k) : (T ∩ {a, c, b}).card = k := by
  rwa [show ({a, c, b} : Finset α) = {a, b, c} from by ext x; simp; tauto]

private lemma inter_triple_perm213 {α : Type*} [DecidableEq α] {T : Finset α} {a b c : α} {k : ℕ}
    (h : (T ∩ {a, b, c}).card = k) : (T ∩ {b, a, c}).card = k := by
  rwa [show ({b, a, c} : Finset α) = {a, b, c} from by ext x; simp; tauto]

private lemma le4_ext_candidate (T : Finset (Fin 5)) (hcard : T.card ≤ 3)
    (h3 : (T ∩ facetsLE4 3).card = 2) (h0 : (T ∩ facetsLE4 0).card = 1)
    (h1 : (T ∩ facetsLE4 1).card = 1) (h2 : (T ∩ facetsLE4 2).card = 1) :
    T = {0, 3} := by revert T; decide

private lemma le5_ext_impossible (T : Finset (Fin 6)) (hcard : T.card ≤ 3)
    (h4 : (T ∩ facetsLE5 4).card = 2) (h0 : (T ∩ facetsLE5 0).card = 1)
    (h1 : (T ∩ facetsLE5 1).card = 1) (h2 : (T ∩ facetsLE5 2).card = 1)
    (h3 : (T ∩ facetsLE5 3).card = 1) : False := by revert T; decide

private lemma le5_rev_ext_candidate (T : Finset (Fin 6)) (hcard : T.card ≤ 3)
    (h4 : (T ∩ (facetsLE5 ∘ Fin.rev) 4).card = 2) (h0 : (T ∩ (facetsLE5 ∘ Fin.rev) 0).card = 1)
    (h1 : (T ∩ (facetsLE5 ∘ Fin.rev) 1).card = 1) (h2 : (T ∩ (facetsLE5 ∘ Fin.rev) 2).card = 1)
    (h3 : (T ∩ (facetsLE5 ∘ Fin.rev) 3).card = 1) :
    T = {0, 2} := by revert T; decide

private lemma false_of_four_mem {α : Type*} [DecidableEq α] {T : Finset α} (hcard : T.card ≤ 3)
    {a b c d : α} (h4 : ({a, b, c, d} : Finset α).card = 4)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) : False := by
  have hle := Finset.card_le_card (show ({a, b, c, d} : Finset α) ⊆ T from fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  omega

private lemma inter_triple_empty_false {α : Type*} [DecidableEq α] {T : Finset α} {a b c : α}
    (h : (T ∩ {a, b, c}).card = 1) (ha : a ∉ T) (hb : b ∉ T) (hc : c ∉ T) : False := by
  have hle := Finset.card_le_card (show T ∩ {a, b, c} ⊆ ∅ from fun x hx ↦ by
    obtain ⟨hxT, hx3⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
    rcases hx3 with rfl | rfl | rfl <;> contradiction)
  rw [h, Finset.card_empty] at hle; omega

private lemma le6_ext_impossible (T : Finset (Fin 7))
    (h5 : (T ∩ {3, 0, 5}).card = 2) (h0 : (T ∩ {0, 6, 2}).card = 1)
    (h1 : (T ∩ {0, 1, 2}).card = 1) (h2 : (T ∩ {1, 2, 3}).card = 1)
    (h4 : (T ∩ {0, 4, 3}).card = 1) : False := by
  have h0n : (0 : Fin 7) ∉ T := fun h0T ↦ inter_triple_empty_false h2
    (notMem_of_inter_triple_one h1 h0T (by simp))
    (notMem_of_inter_triple_one (inter_triple_perm132 h0) h0T (by simp))
    (notMem_of_inter_triple_one (inter_triple_perm132 h4) h0T (by simp))
  have h3T : (3 : Fin 7) ∈ T :=
    (pair_mem_of_inter_triple_notMem (inter_triple_perm213 h5) h0n).1
  have h2_312 : (T ∩ {3, 1, 2}).card = 1 := inter_triple_perm213 (inter_triple_perm132 h2)
  exact inter_triple_empty_false h1 h0n
    (notMem_of_inter_triple_one h2_312 h3T (by simp))
    (notMem_of_inter_triple_one (inter_triple_perm132 h2_312) h3T (by simp))

private lemma le6_rev_ext_impossible (T : Finset (Fin 7))
    (h0 : (T ∩ {0, 6, 2}).card = 2) (h4 : (T ∩ {0, 4, 3}).card = 1)
    (h3 : (T ∩ {4, 2, 3}).card = 1) (h2 : (T ∩ {1, 2, 3}).card = 1)
    (h1 : (T ∩ {0, 1, 2}).card = 1) : False := by
  have h0n : (0 : Fin 7) ∉ T := fun h0T ↦ inter_triple_empty_false h2
    (notMem_of_inter_triple_one h1 h0T (by simp))
    (notMem_of_inter_triple_one (inter_triple_perm132 h1) h0T (by simp))
    (notMem_of_inter_triple_one (inter_triple_perm132 h4) h0T (by simp))
  have h2T : (2 : Fin 7) ∈ T := (pair_mem_of_inter_triple_notMem h0 h0n).2
  exact inter_triple_empty_false h4 h0n
    (notMem_of_inter_triple_one (inter_triple_perm213 h3) h2T (by simp))
    (notMem_of_inter_triple_one (inter_triple_perm132 (inter_triple_perm213 h2)) h2T (by simp))

private lemma extend_2LW_filter {k : ℕ} (hk : 2 ≤ k) (T : Finset (Fin (k + 2)))
    (hcard : T.card ≤ 3)
    (hlast : (T ∩ facets2LW k ⟨k - 1, by omega⟩).card = 2)
    (hprev : ∀ i : Fin k, i.1 < k - 1 → (T ∩ facets2LW k i).card = 1) :
    T = {⟨k, by omega⟩, ⟨k + 1, by omega⟩} ∨
      (k = 2 ∧ T = {⟨1, by omega⟩, ⟨2, by omega⟩}) ∨
      (k = 3 ∧ T = {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}) ∨
      (k = 4 ∧ T = {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨k, by omega⟩}) := by
  by_cases ht : (⟨k + 1, by omega⟩ : Fin (k + 2)) ∈ T
  · have hnot_le : ∀ r : ℕ, ∀ (hr : r ≤ k - 1), (⟨r, by omega⟩ : Fin (k + 2)) ∉ T := by
      intro r hr hvr
      rcases eq_or_lt_of_le hr with rfl | hlt
      · have h1 := hprev ⟨k - 2, by omega⟩ (by dsimp only; omega)
        have hsub : ({⟨k - 1, by omega⟩, ⟨k + 1, by omega⟩} : Finset (Fin (k + 2))) ⊆
            T ∩ facets2LW k ⟨k - 2, by omega⟩ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · refine Finset.mem_inter.mpr ⟨hvr, ?_⟩
            simp only [facets2LW_apply, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          · exact Finset.mem_inter.mpr ⟨ht, by simp⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (by simp [Fin.ext_iff]), h1] at hc; omega
      · have h1 := hprev ⟨r, by omega⟩ hlt
        have hsub : ({⟨r, by omega⟩, ⟨k + 1, by omega⟩} : Finset (Fin (k + 2))) ⊆
            T ∩ facets2LW k ⟨r, by omega⟩ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;>
            exact Finset.mem_inter.mpr ⟨by assumption, by simp⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (by simp [Fin.ext_iff]; omega), h1] at hc; omega
    have hvk : (⟨k, by omega⟩ : Fin (k + 2)) ∈ T := by
      by_contra hvk_not
      have hsub : T ∩ facets2LW k ⟨k - 1, by omega⟩ ⊆ {⟨k + 1, by omega⟩} := by
        intro x hx; obtain ⟨hxT, hxF⟩ := Finset.mem_inter.mp hx
        simp only [facets2LW_apply, Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl
        · exact False.elim (hnot_le (k - 1) le_rfl hxT)
        · have hxT' : (⟨k, by omega⟩ : Fin (k + 2)) ∈ T := by
            convert hxT using 1; ext; dsimp; omega
          exact False.elim (hvk_not hxT')
        · exact Finset.mem_singleton_self _
      have hc := Finset.card_le_card hsub; rw [hlast, Finset.card_singleton] at hc; omega
    left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hxT ↦ ?_, fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
    by_cases hxk : x.1 ≤ k - 1
    · exact False.elim (hnot_le x.1 hxk hxT)
    · by_cases hxk2 : x.1 = k
      · left; ext; exact hxk2
      · right; ext; simp; omega
  · have hlast' : (T ∩ {⟨k - 1, by omega⟩, ⟨k, by omega⟩, ⟨k + 1, by omega⟩}).card = 2 := by
      convert hlast using 3; simp only [facets2LW_apply, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hv_last := pair_sub_of_inter_triple_eq_two hlast' ht
    have hstep : ∀ i : ℕ, ∀ (hi : i < k - 1),
        ((⟨i, by omega⟩ : Fin (k + 2)) ∈ T ↔ (⟨i + 1, by omega⟩ : Fin (k + 2)) ∉ T) := by
      intro i hi; have h1 := hprev ⟨i, by omega⟩ hi
      have hinter : T ∩ facets2LW k ⟨i, by omega⟩ =
          T ∩ {⟨i, by omega⟩, ⟨i + 1, by omega⟩} := by
        ext x; simp only [facets2LW_apply, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨hxT, rfl | rfl | rfl⟩
          · exact ⟨hxT, Or.inl rfl⟩
          · exact ⟨hxT, Or.inr rfl⟩
          · exact False.elim (ht hxT)
        · rintro ⟨hxT, rfl | rfl⟩
          · exact ⟨hxT, Or.inl rfl⟩
          · exact ⟨hxT, Or.inr (Or.inl rfl)⟩
      rw [hinter] at h1
      by_cases hvi : (⟨i, by omega⟩ : Fin (k + 2)) ∈ T <;>
        by_cases hvi1 : (⟨i + 1, by omega⟩ : Fin (k + 2)) ∈ T
      · have hsub : ({⟨i, by omega⟩, ⟨i + 1, by omega⟩} : Finset (Fin (k + 2))) ⊆
            T ∩ {⟨i, by omega⟩, ⟨i + 1, by omega⟩} := by intro x hx; simp_all
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (by simp [Fin.ext_iff]), h1] at hc; omega
      · simp [hvi, hvi1]
      · simp [hvi, hvi1]
      · have heq : T ∩ {⟨i, by omega⟩, ⟨i + 1, by omega⟩} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro hxT (rfl | rfl) <;> contradiction
        rw [heq, Finset.card_empty] at h1; omega
    have hnot_km2 : (⟨k - 2, by omega⟩ : Fin (k + 2)) ∉ T := by
      have hs := (hstep (k - 2) (by omega)).not
      have hsucc : (⟨(k - 2) + 1, by omega⟩ : Fin (k + 2)) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hsucc] at hs; exact hs.mpr (not_not.mpr hv_last.1)
    by_cases hk2 : k = 2
    · right; left; refine ⟨hk2, ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      have hx_lt := x.2
      rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3) with h0 | h1 | h2 | h3
      · rw [show x = ⟨k - 2, by omega⟩ from Fin.ext (by dsimp only; omega)]
        simp [hnot_km2]; omega
      · rw [show x = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
        simp [hv_last.1]; omega
      · rw [show x = ⟨k, by omega⟩ from Fin.ext (by dsimp only; omega)]
        simp [hv_last.2]; omega
      · rw [show x = ⟨k + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
        simp [ht]; omega
    · have hkm3 : (⟨k - 3, by omega⟩ : Fin (k + 2)) ∈ T := by
        have hs := hstep (k - 3) (by omega)
        have hsucc : (⟨(k - 3) + 1, by omega⟩ : Fin (k + 2)) = ⟨k - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hsucc] at hs; exact hs.mpr hnot_km2
      by_cases hk3 : k = 3
      · right; right; left; refine ⟨hk3, ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        have hx_lt := x.2
        rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4) with
          h0 | h1 | h2 | h3 | h4
        · rw [show x = ⟨k - 3, by omega⟩ from Fin.ext (by dsimp only; omega)]
          simp [hkm3]; omega
        · rw [show x = ⟨k - 2, by omega⟩ from Fin.ext (by dsimp only; omega)]
          simp [hnot_km2]; omega
        · rw [show x = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
          simp [hv_last.1]; omega
        · rw [show x = ⟨k, by omega⟩ from Fin.ext (by dsimp only; omega)]
          simp [hv_last.2]; omega
        · rw [show x = ⟨k + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
          simp [ht]; omega
      · have hnot_km4 : (⟨k - 4, by omega⟩ : Fin (k + 2)) ∉ T := by
          have hs := (hstep (k - 4) (by omega)).not
          have hsucc : (⟨(k - 4) + 1, by omega⟩ : Fin (k + 2)) = ⟨k - 3, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hsucc] at hs; exact hs.mpr (not_not.mpr hkm3)
        by_cases hk4 : k = 4
        · right; right; right; refine ⟨hk4, ?_⟩
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          have hx_lt := x.2
          rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 5) with
            h0 | h1 | h2 | h3 | h4 | h5
          · rw [show x = ⟨k - 4, by omega⟩ from Fin.ext (by dsimp only; omega)]
            simp [hnot_km4]; omega
          · rw [show x = ⟨k - 3, by omega⟩ from Fin.ext (by dsimp only; omega)]
            simp [hkm3]; omega
          · rw [show x = ⟨k - 2, by omega⟩ from Fin.ext (by dsimp only; omega)]
            simp [hnot_km2]; omega
          · rw [show x = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
            simp [hv_last.1]; omega
          · rw [show x = ⟨k, by omega⟩ from Fin.ext (by dsimp only; omega)]
            simp [hv_last.2]
          · rw [show x = ⟨k + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
            simp [ht]; omega
        · have hkm5 : (⟨k - 5, by omega⟩ : Fin (k + 2)) ∈ T := by
            have hs := hstep (k - 5) (by omega)
            have hsucc : (⟨(k - 5) + 1, by omega⟩ : Fin (k + 2)) = ⟨k - 4, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hsucc] at hs; exact hs.mpr hnot_km4
          exact False.elim (false_of_four_mem hcard
            (card_quad_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
              (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
              (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega))
            hkm5 hkm3 hv_last.1 hv_last.2)

private lemma snoc_injective {n : ℕ} {V : Type*} {f : Fin n → V} (hf : Function.Injective f)
    {w : V} (hw : ∀ i, f i ≠ w) : Function.Injective (Fin.snoc f w) := by
  intro a b hab
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp_all [hf.eq_iff, Ne.symm (hw _)]

private lemma lin_filter_inter_eq {k m : ℕ} {V : Type*} [DecidableEq V]
    {H : Fin (k + 1) → Finset V} (hH : IsLinealShellFacets 2 (k + 1) H)
    {M : Fin k → Finset (Fin m)} {f : Fin m → V}
    (hfinj : Function.Injective f) (hfeq : ∀ i : Fin k, H i.castSucc = (M i).image f)
    (i : Fin k) {c : ℕ} (hc : (if k = i.1 + 1 then 2 else 1) = c) :
    ((Finset.univ.filter fun r : Fin m ↦ f r ∈ H (Fin.last k)) ∩ M i).card = c :=
  (filter_inter_card_eq hfinj hfeq (by
    have h := (isLinealShellFacets_iff.mp hH).2.2.2.2 i.castSucc (Fin.last k) (by simp)
    simp only [Fin.val_castSucc, Fin.val_last] at h; exact h)).trans hc

private lemma extend_2LW {V : Type*} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {H : Fin (k + 1) → Finset V} (hH : IsLinealShellFacets 2 (k + 1) H)
    (hinit : RealizesModel (fun i : Fin k ↦ H i.castSucc) (facets2LW k)) :
    OrderedModel2L (k + 1) H := by
  obtain ⟨f, hfinj, hfeq⟩ := hinit
  have hcard := (isLinealShellFacets_iff.mp hH).2.2.2.1
  let T := H (Fin.last k); let T₀ : Finset (Fin (k + 2)) := Finset.univ.filter fun r ↦ f r ∈ T
  have hT₀_last := lin_filter_inter_eq hH hfinj hfeq ⟨k - 1, by omega⟩
    (ite_eq_left_iff.mpr fun h ↦ False.elim (by dsimp only at h; omega))
  have hT₀_prev : ∀ i : Fin k, i.1 < k - 1 → (T₀ ∩ facets2LW k i).card = 1 := fun i hi ↦
    lin_filter_inter_eq hH hfinj hfeq i (ite_eq_right_iff.mpr fun h ↦ False.elim (by omega))
  rcases extend_2LW_filter hk T₀ (card_filter_le hfinj T |>.trans (hcard (Fin.last k)).le)
    hT₀_last hT₀_prev with hnew | ⟨rfl, hk2⟩ | ⟨rfl, hk3⟩ | ⟨rfl, hk4⟩
  · have hinter_S : T ∩ Finset.univ.image f = {f ⟨k, by omega⟩, f ⟨k + 1, by omega⟩} := by
      rw [inter_univ_image_eq]; change T₀.image f = _; rw [hnew]; simp
    obtain ⟨w, hw_not, hT_eq⟩ := exists_new_vertex_of_inter_pair (hcard (Fin.last k))
      (hfinj.ne (by simp [Fin.ext_iff])) hinter_S
    have hw_f : ∀ r : Fin (k + 2), f r ≠ w := fun r h ↦
      hw_not (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ r))
    let f' : Fin (k + 3) → V := fun r ↦
      if hr : r.1 ≤ k then f ⟨r.1, by omega⟩ else if r.1 = k + 1 then w else f ⟨k + 1, by omega⟩
    have hf'_le : ∀ r : ℕ, ∀ (hr : r ≤ k), f' ⟨r, by omega⟩ = f ⟨r, by omega⟩ := fun r hr ↦ by
      simp [f', hr]
    left; refine ⟨f', fun a b hab ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [f'] at hab; split_ifs at hab with ha1 ha2 hb1 hb2
      all_goals first
        | exact absurd hab (hw_f _) | exact absurd hab.symm (hw_f _)
        | (have := hfinj hab; simp only [Fin.ext_iff] at this; ext; omega) | (ext; omega)
    · by_cases hil : i.1 < k
      · have hcast : H i = H (⟨i.1, hil⟩ : Fin k).castSucc := rfl
        rw [hcast]; change (fun j : Fin k ↦ H j.castSucc) ⟨i.1, hil⟩ = _; rw [hfeq ⟨i.1, hil⟩]
        simp only [facets2LW_apply, Finset.image_insert, Finset.image_singleton,
          hf'_le i.1 (by omega), hf'_le (i.1 + 1) (by omega), f',
          show ¬(k + 1 + 1 ≤ k) by omega, ↓reduceDIte,
          show k + 1 + 1 ≠ k + 1 by omega, ↓reduceIte]
      · have hil_eq : i = Fin.last k := by ext; simp; omega
        rw [hil_eq, hT_eq]
        simp only [facets2LW_apply, Finset.image_insert, Finset.image_singleton, Fin.val_last,
          hf'_le k le_rfl, f', show ¬(k + 1 ≤ k) by omega, show ¬(k + 2 ≤ k) by omega, ↓reduceDIte,
          show k + 2 ≠ k + 1 by omega, ↓reduceIte]
        ext x; simp; tauto
  · have hinter_S : T ∩ Finset.univ.image f = {f 1, f 2} := by
      rw [inter_univ_image_eq]; change T₀.image f = _; rw [hk2]; ext x; simp
    obtain ⟨w, hw_not, hT_eq⟩ := exists_new_vertex_of_inter_pair (hcard (Fin.last 2))
      (hfinj.ne (by decide)) hinter_S
    have hw_f : ∀ r : Fin 4, f r ≠ w := fun r h ↦
      hw_not (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ r))
    let f' : Fin 5 → V := fun r ↦
      if r.1 = 0 then f 0 else if r.1 = 1 then f 3 else if r.1 = 2 then f 2
      else if r.1 = 3 then w else f 1
    left; refine ⟨f', fun a b hab ↦ ?_, fun i ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp only [f'] at hab
      all_goals first
        | rfl | exact absurd hab (hw_f _) | exact absurd hab.symm (hw_f _)
        | exact absurd (hfinj hab) (by decide)
    · fin_cases i <;> dsimp only
      · rw [show H ⟨0, by decide⟩ = (fun j : Fin 2 ↦ H j.castSucc) 0 from rfl, hfeq 0]
        ext x; simp [f']; tauto
      · rw [show H ⟨1, by decide⟩ = (fun j : Fin 2 ↦ H j.castSucc) 1 from rfl, hfeq 1]
        ext x; simp [f']; tauto
      · have h2_last : H ⟨2, by decide⟩ = H (Fin.last 2) := rfl
        rw [h2_last, hT_eq]; ext x; simp [f']; tauto
  · have hT_eq : T = ({0, 2, 3} : Finset (Fin 5)).image f :=
      subset_image_of_card_eq hfinj (hcard (Fin.last 3)) (by decide) hk3
    let σ : Fin 5 ↪ Fin 5 := ⟨![0, 1, 4, 2, 3], by decide⟩
    refine Or.inr (Or.inl ⟨rfl, f ∘ σ, hfinj.comp σ.injective,
      fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩)
    · change T = _; rw [hT_eq, ← Finset.image_image]; congr 1; decide
    · rw [show H j.castSucc = (fun i : Fin 3 ↦ H i.castSucc) j from rfl, hfeq j,
        ← Finset.image_image]; congr 1; simp only [Fin.val_castSucc]; revert j; decide
  · have hT_eq : T = ({1, 3, 4} : Finset (Fin 6)).image f :=
      subset_image_of_card_eq hfinj (hcard (Fin.last 4)) (by decide) hk4
    let σ : Fin 6 ↪ Fin 6 := ⟨![1, 4, 3, 5, 2, 0], by decide⟩
    refine Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨f ∘ σ, hfinj.comp σ.injective,
      fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩⟩))
    · change T = _; rw [hT_eq, ← Finset.image_image]; congr 1; decide
    · rw [show H j.castSucc = (fun i : Fin 4 ↦ H i.castSucc) j from rfl, hfeq j,
        ← Finset.image_image]; congr 1; simp only [Fin.val_castSucc]; revert j; decide

private lemma realizesModel_snoc_of_inter_pair {k m : ℕ} {V : Type*} [DecidableEq V]
    {H : Fin (k + 1) → Finset V} {M : Fin k → Finset (Fin m)}
    {M' : Fin (k + 1) → Finset (Fin (m + 1))} {f : Fin m → V} (hfinj : Function.Injective f)
    (hfeq : ∀ i : Fin k, H i.castSucc = (M i).image f)
    (hcard_last : (H (Fin.last k)).card = 3) {a b : Fin m} (hab : a ≠ b)
    (hinter_S : H (Fin.last k) ∩ Finset.univ.image f = {f a, f b})
    (hM'_init : ∀ i : Fin k, M' i.castSucc = (M i).map Fin.castSuccEmb)
    (hM'_last : M' (Fin.last k) = {a.castSucc, b.castSucc, Fin.last m}) :
    RealizesModel H M' := by
  obtain ⟨w, hw_not, hT_eq⟩ := exists_new_vertex_of_inter_pair hcard_last (hfinj.ne hab) hinter_S
  let f' : Fin (m + 1) → V := Fin.snoc f w
  refine ⟨f', snoc_injective hfinj fun i hi ↦
      hw_not (hi ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)),
    fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
  · rw [hT_eq, hM'_last]; ext x; simp [f']
  · rw [hfeq j, hM'_init j, Finset.map_eq_image, Finset.image_image]; simp [f']

private lemma extend_LE4 {V : Type*} [DecidableEq V]
    {H : Fin 5 → Finset V} (hH : IsLinealShellFacets 2 5 H)
    (hinit : RealizesModel (fun i : Fin 4 ↦ H i.castSucc) facetsLE4) :
    OrderedModel2L 5 H := by
  obtain ⟨f, hfinj, hfeq⟩ := hinit
  have hcard := (isLinealShellFacets_iff.mp hH).2.2.2.1
  have hT₀_eq : (Finset.univ.filter fun r : Fin 5 ↦ f r ∈ H 4) = {0, 3} :=
    le4_ext_candidate _ (card_filter_le hfinj _ |>.trans (hcard 4).le)
      (lin_filter_inter_eq hH hfinj hfeq 3 rfl) (lin_filter_inter_eq hH hfinj hfeq 0 rfl)
      (lin_filter_inter_eq hH hfinj hfeq 1 rfl) (lin_filter_inter_eq hH hfinj hfeq 2 rfl)
  exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (realizesModel_snoc_of_inter_pair hfinj hfeq
    (hcard (Fin.last 4)) (a := 0) (b := 3) (by decide)
    (by simp [inter_univ_image_eq, hT₀_eq]) (by decide) (by decide))⟩))

private lemma extend_LE5_false {V : Type*} [DecidableEq V]
    {H : Fin 6 → Finset V} (hH : IsLinealShellFacets 2 6 H)
    (hinit : RealizesModel (fun i : Fin 5 ↦ H i.castSucc) facetsLE5) : False := by
  obtain ⟨f, hfinj, hfeq⟩ := hinit
  have hcard5 : (H 5).card = 3 := (isLinealShellFacets_iff.mp hH).2.2.2.1 5
  exact le5_ext_impossible _ (card_filter_le hfinj _ |>.trans hcard5.le)
    (lin_filter_inter_eq hH hfinj hfeq 4 rfl) (lin_filter_inter_eq hH hfinj hfeq 0 rfl)
    (lin_filter_inter_eq hH hfinj hfeq 1 rfl) (lin_filter_inter_eq hH hfinj hfeq 2 rfl)
    (lin_filter_inter_eq hH hfinj hfeq 3 rfl)

private lemma extend_LE5_rev {V : Type*} [DecidableEq V]
    {H : Fin 6 → Finset V} (hH : IsLinealShellFacets 2 6 H)
    (hinit : RealizesModel (fun i : Fin 5 ↦ H i.castSucc) (facetsLE5 ∘ Fin.rev)) :
    OrderedModel2L 6 H := by
  obtain ⟨f, hfinj, hfeq⟩ := hinit
  have hcard := (isLinealShellFacets_iff.mp hH).2.2.2.1
  have hT₀_eq : (Finset.univ.filter fun r : Fin 6 ↦ f r ∈ H 5) = {0, 2} :=
    le5_rev_ext_candidate _ (card_filter_le hfinj _ |>.trans (hcard 5).le)
      (lin_filter_inter_eq hH hfinj hfeq 4 rfl) (lin_filter_inter_eq hH hfinj hfeq 0 rfl)
      (lin_filter_inter_eq hH hfinj hfeq 1 rfl) (lin_filter_inter_eq hH hfinj hfeq 2 rfl)
      (lin_filter_inter_eq hH hfinj hfeq 3 rfl)
  exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (realizesModel_snoc_of_inter_pair hfinj hfeq
    (hcard (Fin.last 5)) (a := 0) (b := 2) (by decide)
    (by simp [inter_univ_image_eq, hT₀_eq]) (by decide) (by decide))⟩))

private lemma lin_le6_inter {V : Type*} [DecidableEq V] {H : Fin 7 → Finset V}
    (hH : IsLinealShellFacets 2 7 H) {M : Fin 6 → Finset (Fin 7)} {f : Fin 7 → V}
    (hfinj : Function.Injective f) (hfeq : ∀ i : Fin 6, H i.castSucc = (M i).image f)
    (i : Fin 6) {S : Finset (Fin 7)} (hM : M i = S) {c : ℕ}
    (hc : (if 6 = i.1 + 1 then 2 else 1) = c) :
    ((Finset.univ.filter fun r : Fin 7 ↦ f r ∈ H 6) ∩ S).card = c :=
  hM ▸ lin_filter_inter_eq hH hfinj hfeq i hc

private lemma extend_LE6_false {V : Type*} [DecidableEq V]
    {H : Fin 7 → Finset V} (hH : IsLinealShellFacets 2 7 H)
    (hinit : RealizesModel (fun i : Fin 6 ↦ H i.castSucc) facetsLE6Ordered) : False := by
  obtain ⟨f, hfinj, hfeq⟩ := hinit; let c := lin_le6_inter hH hfinj hfeq
  exact le6_ext_impossible _ (c 5 (by decide) rfl) (c 0 (by decide) rfl)
    (c 1 (by decide) rfl) (c 2 (by decide) rfl) (c 4 (by decide) rfl)

private lemma extend_LE6_rev_false {V : Type*} [DecidableEq V]
    {H : Fin 7 → Finset V} (hH : IsLinealShellFacets 2 7 H)
    (hinit : RealizesModel (fun i : Fin 6 ↦ H i.castSucc) (facetsLE6Ordered ∘ Fin.rev)) :
    False := by
  obtain ⟨f, hfinj, hfeq⟩ := hinit; let c := lin_le6_inter hH hfinj hfeq
  exact le6_rev_ext_impossible _ (c 5 (by decide) rfl) (c 1 (by decide) rfl)
    (c 2 (by decide) rfl) (c 3 (by decide) rfl) (c 4 (by decide) rfl)

private theorem orderedModel2L_of_isLinealShellFacets {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} {H : Fin k → Finset V}, IsLinealShellFacets 2 k H → OrderedModel2L k H
  | 0, _, hH => by rcases isLinealShellFacets_iff.mp hH with ⟨_, hk, _⟩; omega
  | 1, _, hH => by rcases isLinealShellFacets_iff.mp hH with ⟨_, hk, _⟩; omega
  | 2, _, hH => Or.inl (base_2LW2 hH)
  | m + 3, H, hH => by
    have hm2 : 2 ≤ m + 2 := by omega
    have hinit := orderedModel2L_of_isLinealShellFacets (isLinealShellFacets_init hH hm2)
    rcases hinit with h2LW | ⟨hk4, hLE4⟩ | ⟨hk5, hLE5 | hLE5r⟩ | ⟨hk6, hLE6 | hLE6r⟩
    · exact extend_2LW hm2 hH h2LW
    · obtain rfl : m = 2 := by omega
      exact extend_LE4 hH hLE4
    · obtain rfl : m = 3 := by omega
      exact False.elim (extend_LE5_false hH hLE5)
    · obtain rfl : m = 3 := by omega
      exact extend_LE5_rev hH hLE5r
    · obtain rfl : m = 4 := by omega
      exact False.elim (extend_LE6_false hH hLE6)
    · obtain rfl : m = 4 := by omega
      exact False.elim (extend_LE6_rev_false hH hLE6r)

/-- Classification of $2$-lineal shells (Theorem 3.5 of Arocha–Fernández-Hidalgo): every $2$-lineal
shell is isomorphic to $2LW_k$, $LE_4$, $LE_5$, or $LE_6$. -/
theorem classification_twoLinealShell {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 2 k H) :
    SpansShell H (facets2LW k) ∨ SpansShell H facetsLE4 ∨
      SpansShell H facetsLE5 ∨ SpansShell H facetsLE6 := by
  rcases orderedModel2L_of_isLinealShellFacets hH with
    h2LW | ⟨rfl, hLE4⟩ | ⟨rfl, hLE5 | hLE5r⟩ | ⟨rfl, hLE6 | hLE6r⟩
  · exact Or.inl (spansShell_of_realizesModel h2LW)
  · exact Or.inr (Or.inl (spansShell_of_realizesModel hLE4))
  · exact Or.inr (Or.inr (Or.inl (spansShell_of_realizesModel hLE5)))
  · exact Or.inr (Or.inr (Or.inl (spansShell_trans (spansShell_of_realizesModel hLE5r)
      (spansShell_symm (spansShell_comp_perm facetsLE5 Fin.revPerm)))))
  · exact Or.inr (Or.inr (Or.inr (spansShell_trans (spansShell_of_realizesModel hLE6)
      spansShell_facetsLE6Ordered)))
  · exact Or.inr (Or.inr (Or.inr (spansShell_trans (spansShell_of_realizesModel hLE6r)
      (spansShell_trans (spansShell_symm (spansShell_comp_perm facetsLE6Ordered Fin.revPerm))
        spansShell_facetsLE6Ordered))))

end Classification2Lineal

/-! ### 4. Classification of 2-cyclic shells (Theorem 3.6) -/

section Classification2Cyclic

private lemma isLinealShellFacets_init_of_cyclic {V : Type*} [DecidableEq V] {m : ℕ}
    {H : Fin (m + 1) → Finset V} (hH : IsCyclicShellFacets 2 (m + 1) H) :
    IsLinealShellFacets 2 m (fun i : Fin m ↦ H i.castSucc) := by
  rcases isCyclicShellFacets_iff.mp hH with ⟨hn, hk, hinj, hcard, hinter⟩
  refine isLinealShellFacets_iff.mpr
    ⟨hn, by omega, hinj.comp (Fin.castSucc_injective _), fun i ↦ hcard i.castSucc,
      fun i j hij ↦ ?_⟩
  have hc := hinter i.castSucc j.castSucc hij; have hj : j.1 < m := j.2
  simp only [Fin.val_castSucc] at hc; split_ifs at hc ⊢ <;> omega

private lemma cyc_filter_inter_eq {m n : ℕ} {V : Type*} [DecidableEq V]
    {H : Fin (m + 1) → Finset V} (hH : IsCyclicShellFacets 2 (m + 1) H)
    {M : Fin m → Finset (Fin n)} {f : Fin n → V}
    (hfinj : Function.Injective f) (hfeq : ∀ i : Fin m, H i.castSucc = (M i).image f)
    (i : Fin m) {c : ℕ} (hc : (if m = i.1 + 1 ∨ i.1 = 0 then 2 else 1) = c) :
    ((Finset.univ.filter fun r : Fin n ↦ f r ∈ H (Fin.last m)) ∩ M i).card = c :=
  (filter_inter_card_eq hfinj hfeq (by
    have h := (isCyclicShellFacets_iff.mp hH).2.2.2.2 i.castSucc (Fin.last m) (by simp)
    simpa using h)).trans hc

private lemma vertex_in_init_of_cyclic {V : Type*} [DecidableEq V] {m : ℕ}
    {H : Fin (m + 1) → Finset V} (hH : IsCyclicShellFacets 2 (m + 1) H)
    (hno_book : ∀ i j l : Fin (m + 1), i ≠ j → j ≠ l → i ≠ l → (H i ∩ H j ∩ H l).card ≤ 1)
    {v : V} (hv : ∃ i : Fin (m + 1), v ∈ H i) : ∃ i : Fin m, v ∈ H i.castSucc := by
  rcases isCyclicShellFacets_iff.mp hH with ⟨_, hk, _, hcard, hinter⟩
  let A := H (Fin.last m) ∩ H ⟨0, by omega⟩; let B := H (Fin.last m) ∩ H ⟨m - 1, by omega⟩
  have hA : A.card = 2 := by
    have hc := hinter ⟨0, by omega⟩ (Fin.last m) (by simp; omega)
    dsimp only [A]; rw [Finset.inter_comm]; simp only [Fin.val_last] at hc
    rwa [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inr ⟨by simp, by omega⟩))] at hc
  have hB : B.card = 2 := by
    have hc := hinter ⟨m - 1, by omega⟩ (Fin.last m) (by simp; omega)
    dsimp only [B]; rw [Finset.inter_comm]; simp only [Fin.val_last] at hc
    rwa [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inl (by omega)))] at hc
  have hAB : (A ∩ B).card ≤ 1 :=
    (Finset.card_le_card fun x hx ↦ by
      simp only [A, B, Finset.mem_inter] at hx ⊢; exact ⟨⟨hx.1.2, hx.2.2⟩, hx.1.1⟩).trans
      (hno_book ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (Fin.last m)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega))
  have heq_last : A ∪ B = H (Fin.last m) := by
    have hu := Finset.card_union_add_card_inter A B
    exact Finset.eq_of_subset_of_card_le
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      (by rw [hcard (Fin.last m)]; omega)
  obtain ⟨i, hvi⟩ := hv
  by_cases hil : i.1 < m
  · exact ⟨⟨i.1, hil⟩, hvi⟩
  · have hil_eq : i = Fin.last m := by ext; simp; omega
    rw [hil_eq, ← heq_last, Finset.mem_union] at hvi
    rcases hvi with hv0 | hvm
    · exact ⟨⟨0, by omega⟩, (Finset.mem_inter.mp hv0).2⟩
    · exact ⟨⟨m - 1, by omega⟩, (Finset.mem_inter.mp hvm).2⟩

private lemma eq_triple_of_three_mem {α : Type*} [DecidableEq α] {T : Finset α} (hcard : T.card ≤ 3)
    {a b c : α} (h3 : ({a, b, c} : Finset α).card = 3)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) : T = {a, b, c} :=
  (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) (by omega)).symm

private lemma le4_cyc_candidate (T : Finset (Fin 5)) (hcard : T.card ≤ 3)
    (h3 : (T ∩ {0, 4, 3}).card = 2) (h0 : (T ∩ {0, 1, 2}).card = 2)
    (h1 : (T ∩ {3, 1, 2}).card = 1) (h2 : (T ∩ {3, 4, 2}).card = 1) :
    T = {0, 1, 4} := by
  have h0T : (0 : Fin 5) ∈ T := by
    by_contra h0n
    obtain ⟨h4, h3'⟩ := pair_mem_of_inter_triple_notMem h3 h0n
    obtain ⟨h1', h2'⟩ := pair_mem_of_inter_triple_notMem h0 h0n
    exact false_of_four_mem hcard (by decide) h1' h2' h3' h4
  have h3n : (3 : Fin 5) ∉ T := fun h3T ↦ by
    have h1n := notMem_of_inter_triple_one h1 h3T (by simp)
    have h2n := notMem_of_inter_triple_one (inter_triple_perm132 h2) h3T (by simp)
    have hc := Finset.card_le_card (show T ∩ {0, 1, 2} ⊆ {0} from fun x hx ↦ by
      obtain ⟨hxT, hx3⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢
      rcases hx3 with rfl | rfl | rfl <;> first | rfl | contradiction)
    rw [h0, Finset.card_singleton] at hc; omega
  have h4T : (4 : Fin 5) ∈ T :=
    (pair_mem_of_inter_triple_notMem (inter_triple_perm213 (inter_triple_perm132 h3)) h3n).2
  have h2n : (2 : Fin 5) ∉ T :=
    notMem_of_inter_triple_one (inter_triple_perm132 (inter_triple_perm213 h2)) h4T (by simp)
  have h1T : (1 : Fin 5) ∈ T :=
    (pair_mem_of_inter_triple_notMem (inter_triple_perm213 (inter_triple_perm132 h0)) h2n).2
  exact eq_triple_of_three_mem hcard (by decide) h0T h1T h4T

private lemma le5_cyc_candidate (T : Finset (Fin 6)) (hcard : T.card ≤ 3)
    (h4 : (T ∩ {3, 0, 5}).card = 2) (h0 : (T ∩ {0, 1, 2}).card = 2)
    (h2 : (T ∩ {4, 2, 3}).card = 1) (h3 : (T ∩ {0, 4, 3}).card = 1) :
    T = {0, 2, 5} := by
  have h0T : (0 : Fin 6) ∈ T := by
    by_contra h0n
    obtain ⟨h3', h5⟩ := pair_mem_of_inter_triple_notMem (inter_triple_perm213 h4) h0n
    obtain ⟨h1', h2'⟩ := pair_mem_of_inter_triple_notMem h0 h0n
    exact false_of_four_mem hcard (by decide) h1' h2' h3' h5
  have h4n : (4 : Fin 6) ∉ T := notMem_of_inter_triple_one h3 h0T (by simp)
  have h3n : (3 : Fin 6) ∉ T := notMem_of_inter_triple_one (inter_triple_perm132 h3) h0T (by simp)
  have h5T : (5 : Fin 6) ∈ T := (pair_mem_of_inter_triple_notMem h4 h3n).2
  have h2T : (2 : Fin 6) ∈ T := by by_contra h2n; exact inter_triple_empty_false h2 h4n h2n h3n
  exact eq_triple_of_three_mem hcard (by decide) h0T h2T h5T

private lemma le6_cyc_impossible (T : Finset (Fin 7)) (hcard : T.card ≤ 3)
    (h5 : (T ∩ {3, 0, 5}).card = 2) (h0 : (T ∩ {0, 6, 2}).card = 2)
    (h1 : (T ∩ {0, 1, 2}).card = 1) (h2 : (T ∩ {1, 2, 3}).card = 1)
    (h4 : (T ∩ {0, 4, 3}).card = 1) : False := by
  have h0T : (0 : Fin 7) ∈ T := by
    by_contra h0n
    obtain ⟨h3', h5'⟩ := pair_mem_of_inter_triple_notMem (inter_triple_perm213 h5) h0n
    obtain ⟨h6', h2'⟩ := pair_mem_of_inter_triple_notMem h0 h0n
    exact false_of_four_mem hcard (by decide) h2' h3' h5' h6'
  have h2n : (2 : Fin 7) ∉ T := notMem_of_inter_triple_one (inter_triple_perm132 h1) h0T (by simp)
  have h3n : (3 : Fin 7) ∉ T := notMem_of_inter_triple_one (inter_triple_perm132 h4) h0T (by simp)
  have h6T : (6 : Fin 7) ∈ T :=
    (pair_mem_of_inter_triple_notMem (inter_triple_perm213 (inter_triple_perm132 h0)) h2n).2
  have h5T : (5 : Fin 7) ∈ T := (pair_mem_of_inter_triple_notMem h5 h3n).2
  rw [eq_triple_of_three_mem hcard (by decide) h0T h5T h6T] at h2; exact absurd h2 (by decide)

private lemma close_2LW_filter {m : ℕ} (hm : 2 ≤ m) (T : Finset (Fin (m + 2)))
    (hcard : T.card ≤ 3)
    (hlast : (T ∩ facets2LW m ⟨m - 1, by omega⟩).card = 2)
    (hzero : (T ∩ facets2LW m ⟨0, by omega⟩).card = 2)
    (hmid : ∀ i : Fin m, 0 < i.1 → i.1 < m - 1 → (T ∩ facets2LW m i).card = 1) :
    T = {⟨m, by omega⟩, ⟨0, by omega⟩, ⟨m + 1, by omega⟩} ∨
      (m = 2 ∧ T = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}) ∨
      (m = 2 ∧ T = {⟨1, by omega⟩, ⟨3, by omega⟩}) := by
  by_cases hm2 : m = 2
  · subst hm2
    have hdec : ∀ S : Finset (Fin 4), S.card ≤ 3 → (S ∩ facets2LW 2 1).card = 2 →
        (S ∩ facets2LW 2 0).card = 2 → S = {2, 0, 3} ∨ S = {0, 1, 2} ∨ S = {1, 3} := by decide
    rcases hdec T hcard hlast hzero with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨rfl, h2⟩)
    · exact Or.inr (Or.inr ⟨rfl, h3⟩)
  · by_cases ht : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∈ T
    · have hmid_not :
          ∀ r : ℕ, ∀ (hr1 : 1 ≤ r) (hr2 : r ≤ m - 1), (⟨r, by omega⟩ : Fin (m + 2)) ∉ T := by
        intro r hr1 hr2 hvr
        let idx : Fin m := ⟨min r (m - 2), (min_le_right r (m - 2)).trans_lt (by omega)⟩
        have h1 := hmid idx (lt_min (by omega) (by omega))
          ((min_le_right r (m - 2)).trans_lt (by omega))
        have hsub : ({⟨r, by omega⟩, ⟨m + 1, by omega⟩} : Finset (Fin (m + 2))) ⊆
            T ∩ facets2LW m idx := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · refine Finset.mem_inter.mpr ⟨hvr, ?_⟩
            simp only [facets2LW_apply, idx, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          · exact Finset.mem_inter.mpr ⟨ht, by simp⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (by simp only [ne_eq, Fin.ext_iff]; omega), h1] at hc; omega
      have hv0 : (⟨0, by omega⟩ : Fin (m + 2)) ∈ T := by
        by_contra hv0_not
        have hc := Finset.card_le_card (show T ∩ facets2LW m ⟨0, by omega⟩ ⊆ {⟨m + 1, by omega⟩}
          from fun x hx ↦ by
            obtain ⟨hxT, hxF⟩ := Finset.mem_inter.mp hx
            simp only [facets2LW_apply, Finset.mem_insert, Finset.mem_singleton] at hxF
            rcases hxF with rfl | rfl | rfl
            · exact False.elim (hv0_not hxT)
            · exact False.elim (hmid_not 1 le_rfl (by omega) hxT)
            · exact Finset.mem_singleton_self _)
        rw [hzero, Finset.card_singleton] at hc; omega
      have hvm : (⟨m, by omega⟩ : Fin (m + 2)) ∈ T := by
        by_contra hvm_not
        have hc := Finset.card_le_card
          (show T ∩ facets2LW m ⟨m - 1, by omega⟩ ⊆ {⟨m + 1, by omega⟩} from fun x hx ↦ by
            obtain ⟨hxT, hxF⟩ := Finset.mem_inter.mp hx
            simp only [facets2LW_apply, Finset.mem_insert, Finset.mem_singleton] at hxF
            rcases hxF with rfl | rfl | rfl
            · exact False.elim (hmid_not (m - 1) (by omega) le_rfl hxT)
            · have hxT' : (⟨m, by omega⟩ : Fin (m + 2)) ∈ T := by
                convert hxT using 1; ext; dsimp; omega
              exact False.elim (hvm_not hxT')
            · exact Finset.mem_singleton_self _)
        rw [hlast, Finset.card_singleton] at hc; omega
      left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hxT ↦ ?_, fun hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption⟩
      by_cases hx0 : x.1 = 0
      · right; left; ext; exact hx0
      · by_cases hxm : x.1 ≤ m - 1
        · exact False.elim (hmid_not x.1 (by omega) hxm hxT)
        · by_cases hxm2 : x.1 = m
          · left; ext; exact hxm2
          · right; right; ext; simp; omega
    · have hlast' : (T ∩ {⟨m - 1, by omega⟩, ⟨m, by omega⟩, ⟨m + 1, by omega⟩}).card = 2 := by
        convert hlast using 3; simp only [facets2LW_apply, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have hv_zero := pair_sub_of_inter_triple_eq_two hzero ht
      have hv_last := pair_sub_of_inter_triple_eq_two hlast' ht
      exact False.elim (false_of_four_mem hcard
        (card_quad_of_ne (by simp) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega))
        hv_zero.1 hv_zero.2 hv_last.1 hv_last.2)

private lemma cyc_model_inter {m n : ℕ} {V : Type*} [DecidableEq V]
    {H : Fin (m + 1) → Finset V} (hH : IsCyclicShellFacets 2 (m + 1) H)
    {M : Fin m → Finset (Fin n)} {f : Fin n → V}
    (hfinj : Function.Injective f) (hfeq : ∀ i : Fin m, H i.castSucc = (M i).image f)
    (i : Fin m) {S : Finset (Fin n)} (hM : M i = S) {c : ℕ}
    (hc : (if m = i.1 + 1 ∨ i.1 = 0 then 2 else 1) = c) :
    ((Finset.univ.filter fun r : Fin n ↦ f r ∈ H (Fin.last m)) ∩ S).card = c :=
  hM ▸ cyc_filter_inter_eq hH hfinj hfeq i hc

/-- Classification of $2$-cyclic shells (Theorem 3.6 of Arocha–Fernández-Hidalgo): every
$2$-cyclic shell (without a $3$-page book edge when $k = 3$) is isomorphic to $2CW_k$, $CE_5$, or
$CE_6$. -/
theorem classification_twoCyclicShell {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsCyclicShellFacets 2 k H)
    (hno_book : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l → (H i ∩ H j ∩ H l).card ≤ 1) :
    SpansShell H (facets2CW k) ∨ SpansShell H facetsCE5 ∨ SpansShell H facetsCE6 := by
  have hk3 : 3 ≤ k := (isCyclicShellFacets_iff.mp hH).2.1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hinit_V : ∀ {v : V}, (∃ i : Fin (m + 1), v ∈ H i) → ∃ i : Fin m, v ∈ H i.castSucc :=
    vertex_in_init_of_cyclic hH hno_book
  have hinit_mod := orderedModel2L_of_isLinealShellFacets (isLinealShellFacets_init_of_cyclic hH)
  have hcard := (isCyclicShellFacets_iff.mp hH).2.2.2.1
  rcases hinit_mod with
    ⟨f, hfinj, (hfeq : ∀ i : Fin m, H i.castSucc = _)⟩ |
    ⟨hm4, f, hfinj, (hfeq : ∀ i : Fin m, H i.castSucc = _)⟩ |
    ⟨hm5, ⟨f, hfinj, (hfeq : ∀ i : Fin m, H i.castSucc = _)⟩ |
      ⟨f, hfinj, (hfeq : ∀ i : Fin m, H i.castSucc = _)⟩⟩ |
    ⟨hm6, ⟨f, hfinj, (hfeq : ∀ i : Fin m, H i.castSucc = _)⟩ |
      ⟨f, hfinj, (hfeq : ∀ i : Fin m, H i.castSucc = _)⟩⟩
  · have hT₀_last := cyc_filter_inter_eq (M := facets2LW m) hH hfinj hfeq ⟨m - 1, by omega⟩
      (ite_eq_left_iff.mpr fun h ↦ False.elim (by dsimp only at h; omega))
    have hT₀_zero := cyc_filter_inter_eq (M := facets2LW m) hH hfinj hfeq ⟨0, by omega⟩
      (ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inr rfl)))
    have hT₀_mid : ∀ i : Fin m, 0 < i.1 → i.1 < m - 1 →
        ((Finset.univ.filter fun r : Fin (m + 2) ↦ f r ∈ H (Fin.last m)) ∩
          facets2LW m i).card = 1 := fun i hi0 him ↦
      cyc_filter_inter_eq (M := facets2LW m) hH hfinj hfeq i
        (ite_eq_right_iff.mpr fun h ↦ False.elim (by omega))
    rcases close_2LW_filter hm2 _ (card_filter_le hfinj _ |>.trans (hcard (Fin.last m)).le)
      hT₀_last hT₀_zero hT₀_mid with hcyc | ⟨rfl, hbook⟩ | ⟨rfl, htet⟩
    · have hT_eq : H (Fin.last m) = ({⟨m, by omega⟩, ⟨0, by omega⟩, ⟨m + 1, by omega⟩} :
          Finset (Fin (m + 2))).image f :=
        subset_image_of_card_eq hfinj (hcard (Fin.last m))
          (card_triple_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff])) hcyc
      left; refine spansShell_of_realizesModel ⟨f, hfinj, fun i ↦ ?_⟩
      by_cases hil : i.1 < m
      · have hcast : H i = H (⟨i.1, hil⟩ : Fin m).castSucc := rfl
        rw [hcast, hfeq ⟨i.1, hil⟩]; congr 1; ext x
        simp only [facets2LW_apply, facets2CW_apply (show 0 < m + 1 by omega),
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          Nat.mod_eq_of_lt (by omega : i.1 + 1 < m + 1)]
      · have hil_eq : i = Fin.last m := by ext; simp; omega
        rw [hil_eq, hT_eq]; congr 1; ext x
        simp only [facets2CW_apply (show 0 < m + 1 by omega), Fin.val_last,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Nat.mod_self]
    · left
      have hT_eq : H (Fin.last 2) = ({0, 1, 2} : Finset (Fin 4)).image f :=
        subset_image_of_card_eq hfinj (hcard (Fin.last 2)) (by decide) hbook
      let σ_idx : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      let σ_v : Fin 4 ↪ Fin 4 := ⟨![3, 0, 2, 1], by decide⟩
      refine spansShell_trans (spansShell_comp_perm H σ_idx)
        (spansShell_of_realizesModel ⟨f ∘ σ_v, hfinj.comp σ_v.injective, fun i ↦ ?_⟩)
      fin_cases i
      · change H 0 = _; have h0 := hfeq 0; change H 0 = _ at h0
        rw [h0, ← Finset.image_image]; congr 1; decide
      · change H (Fin.last 2) = _; rw [hT_eq, ← Finset.image_image]; congr 1; decide
      · change H 1 = _; have h1 := hfeq 1; change H 1 = _ at h1
        rw [h1, ← Finset.image_image]; congr 1; decide
    · exfalso
      have hsub : (H (Fin.last 2) ∩ Finset.univ.image f).card = 2 := by
        rw [card_inter_image_filter hfinj _, htet]
        exact (by decide : ({1, 3} ∩ Finset.univ : Finset (Fin 4)).card = 2)
      have hT_sub : H (Fin.last 2) ⊆ Finset.univ.image f := fun x hx ↦ by
        obtain ⟨i, hxi⟩ := hinit_V ⟨Fin.last 2, hx⟩; rw [hfeq i, Finset.mem_image] at hxi
        obtain ⟨r, _, rfl⟩ := hxi; exact Finset.mem_image_of_mem f (Finset.mem_univ r)
      rw [Finset.inter_eq_left.mpr hT_sub, hcard (Fin.last 2)] at hsub; omega
  · subst hm4; let c := cyc_model_inter hH hfinj hfeq
    have hT₀ := le4_cyc_candidate _ (card_filter_le hfinj _ |>.trans (hcard (Fin.last 4)).le)
      (c 3 (by decide) rfl) (c 0 (by decide) rfl) (c 1 (by decide) rfl) (c 2 (by decide) rfl)
    exact Or.inr (Or.inl (spansShell_of_realizesModel (realizesModel_close_of_filter hfinj hfeq
      (hcard (Fin.last 4)) (by decide) hT₀ (by decide) (by decide))))
  · subst hm5; let c := cyc_model_inter hH hfinj hfeq
    have hT₀ := le5_cyc_candidate _ (card_filter_le hfinj _ |>.trans (hcard (Fin.last 5)).le)
      (c 4 (by decide) rfl) (c 0 (by decide) rfl) (c 2 (by decide) rfl) (c 3 (by decide) rfl)
    exact Or.inr (Or.inr (spansShell_of_realizesModel (realizesModel_close_of_filter hfinj hfeq
      (hcard (Fin.last 5)) (by decide) hT₀ (by decide) (by decide))))
  · subst hm5; let c := cyc_model_inter hH hfinj hfeq
    have hT₀ := le5_cyc_candidate _ (card_filter_le hfinj _ |>.trans (hcard (Fin.last 5)).le)
      (c 0 (by decide) rfl) (c 4 (by decide) rfl) (c 2 (by decide) rfl) (c 1 (by decide) rfl)
    let σ : Equiv.Perm (Fin 6) :=
      { toFun := ![4, 3, 2, 1, 0, 5], invFun := ![4, 3, 2, 1, 0, 5]
        left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
    exact Or.inr (Or.inr (spansShell_trans (spansShell_of_realizesModel
      (realizesModel_close_of_filter hfinj hfeq (hcard (Fin.last 5)) (by decide) hT₀
        (by decide) (by decide))) (spansShell_symm (spansShell_comp_perm facetsCE6 σ))))
  · subst hm6; let c := cyc_model_inter hH hfinj hfeq
    exact False.elim (le6_cyc_impossible _ (card_filter_le hfinj _ |>.trans (hcard (Fin.last 6)).le)
      (c 5 (by decide) rfl) (c 0 (by decide) rfl) (c 1 (by decide) rfl)
      (c 2 (by decide) rfl) (c 4 (by decide) rfl))
  · subst hm6; let c := cyc_model_inter hH hfinj hfeq
    exact False.elim (le6_cyc_impossible _ (card_filter_le hfinj _ |>.trans (hcard (Fin.last 6)).le)
      (c 0 (by decide) rfl) (c 5 (by decide) rfl) (c 4 (by decide) rfl)
      (c 3 (by decide) rfl) (c 1 (by decide) rfl))

/-- For $k \ge 4$, every $2$-cyclic shell is isomorphic to $2CW_k$, $CE_5$, or $CE_6$ with no extra
hypothesis. -/
theorem classification_twoCyclicShell_of_four_le {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsCyclicShellFacets 2 k H) (hk : 4 ≤ k) :
    SpansShell H (facets2CW k) ∨ SpansShell H facetsCE5 ∨ SpansShell H facetsCE6 := by
  refine classification_twoCyclicShell hH fun i j l hij hjl hil ↦ ?_
  by_contra hgt
  have hinter := (isCyclicShellFacets_iff.mp hH).2.2.2.2
  have h2 : ∀ a b : Fin k, a ≠ b → 2 ≤ (H a ∩ H b).card →
      b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 = k - 1) ∨ (b.1 = 0 ∧ a.1 = k - 1) := by
    intro a b hab hc2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt'
    · have hc := hinter a b hlt; split_ifs at hc with hcond
      · rcases hcond with h1 | ⟨h2', h3'⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl ⟨h2', h3'⟩))
      · omega
    · have hc := hinter b a hgt'; rw [Finset.inter_comm] at hc; split_ifs at hc with hcond
      · rcases hcond with h1 | ⟨h2', h3'⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inr ⟨h2', h3'⟩))
      · omega
  have hij2 := h2 i j hij ((Finset.card_le_card (show H i ∩ H j ∩ H l ⊆ H i ∩ H j from
    fun x hx ↦ (Finset.mem_inter.mp hx).1)).trans' (by omega))
  have hjl2 := h2 j l hjl ((Finset.card_le_card (show H i ∩ H j ∩ H l ⊆ H j ∩ H l from
    fun x hx ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2,
      (Finset.mem_inter.mp hx).2⟩)).trans' (by omega))
  have hil2 := h2 i l hil ((Finset.card_le_card (show H i ∩ H j ∩ H l ⊆ H i ∩ H l from
    fun x hx ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
      (Finset.mem_inter.mp hx).2⟩)).trans' (by omega))
  have hi := i.2; have hj := j.2; have hl := l.2
  have hijv := Fin.val_ne_of_ne hij; have hjlv := Fin.val_ne_of_ne hjl
  have hilv := Fin.val_ne_of_ne hil; omega

/-- Three-page book of triangles on `Fin 5` sharing edge `{0, 1}`: a $2$-cyclic shell with
$k = 3$ facets falsifying the unguarded $2$-cyclic classification. -/
@[expose] def book2D : Fin 3 → Finset (Fin 5) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 1, 4}]

/-- The $2$-dimensional abstract simplicial complex on `Fin 5` spanned by `book2D`. -/
def complexBook2D : AbstractSimplicialComplex (Fin 5) where
  faces := (ofFacetFinset (Finset.univ.image book2D)).faces
  isRelLowerSet_faces := (ofFacetFinset (Finset.univ.image book2D)).isRelLowerSet_faces
  singleton_mem x := mem_ofFacetFinset_iff.mpr (by revert x; decide)

/-- `book2D` satisfies `IsCyclicShellFacets 2 3 book2D`. -/
theorem isCyclicShellFacets_book2D : IsCyclicShellFacets 2 3 book2D := by
  rw [isCyclicShellFacets_def]; decide

/-- `complexBook2D` is a genuine $2$-cyclic shell on `Fin 5`. -/
theorem isCyclicShell_complexBook2D : IsCyclicShell 2 complexBook2D 3 book2D :=
  isCyclicShell_iff.mpr ⟨isCyclicShellFacets_book2D, rfl⟩

/-- `book2D` covers all vertices of `Fin 5`. -/
theorem book2D_covers : ∀ v : Fin 5, ∃ i : Fin 3, v ∈ book2D i := by
  decide

/-- Counterexample showing `hno_book` is sharp at $k = 3$: `book2D` is not isomorphic to $2CW_3$,
$CE_5$, or $CE_6$. -/
theorem book2D_not_classification :
    ¬ (SpansShell book2D (facets2CW 3) ∨ SpansShell book2D facetsCE5 ∨
      SpansShell book2D facetsCE6) := by
  rintro (h | h | h)
  · have hc := card_biUnion_eq_of_spansShell h
    have h1 : (Finset.univ.biUnion book2D).card = 5 := by decide
    have h2 : (Finset.univ.biUnion (facets2CW 3)).card = 4 := by decide
    omega
  · have hc := card_image_eq_of_spansShell (d := 3) (by decide) (by decide) (by decide) h
    have h1 : (Finset.univ.image book2D).card = 3 := by decide
    have h2 : (Finset.univ.image facetsCE5).card = 5 := by decide
    omega
  · have hc := card_biUnion_eq_of_spansShell h
    have h1 : (Finset.univ.biUnion book2D).card = 5 := by decide
    have h2 : (Finset.univ.biUnion facetsCE6).card = 6 := by decide
    omega

end Classification2Cyclic

end Papers.arxiv_2102_13230
