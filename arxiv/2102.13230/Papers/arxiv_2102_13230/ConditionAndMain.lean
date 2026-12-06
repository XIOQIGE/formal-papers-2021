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
public import Papers.arxiv_2102_13230.Extension

import Papers.arxiv_2102_13230.ExcludeNonWheels
import Papers.arxiv_2102_13230.Shells2D
import Papers.arxiv_2102_13230.Shells3DCyclic
import Papers.arxiv_2102_13230.ThreeManifoldLinks

/-!
# Preservation of Cyclic Edge Wheels and Main Reconstruction Theorem

Formalizes Theorem 4.1, Lemma 4.9, and Theorem 1.6 of Arocha and Fernández-Hidalgo
(`arXiv:2102.13230`, `condition.tex` and `main.tex`):

- **Preservation of $3CW_k$ (`isCyclicShell_image_threeCW_of_isIntersectionPreserving`)**:
  Formalizes Theorem 4.1, proving that an intersection-preserving facet
  bijection maps every $3CW_k$ edge wheel to a $3CW_k$ shell.
- **Dimensionwise face bijections (`mapsSimplicesBijectively_of_isIntersectionPreserving`)**:
  Formalizes Lemma 4.9, proving that the canonical extension $F$ induces bijections
  $\Delta_i \to \Delta'_i$ for all $i \ge 1$.
- **Main Theorem 1.6 (`extendsToIso_of_isIntersectionPreserving`)**: Formalizes Theorem 1.6,
  showing that every intersection-preserving map between triangulations of closed
  $3$-manifolds extends to a simplicial isomorphism, together with a non-vacuity witness on
  `standardSuccSimplexBoundary 3` (`extendsToIso_id_standardSuccSimplexBoundary_three`).

## Source correspondence & errata

- `condition.tex` (Section 4, Theorem 4.1, Observation 4.2,
  Lemma 4.9).
- `main.tex` (Theorem 1.6).
- Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2102_13230

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
  PaperLib.PreAbstractSimplicialComplex TauCeti

/-! ### 1. Preservation of $3CW_k$ cyclic shells (Theorem 4.1) -/

section PreserveThreeCW

private lemma not_realizesModel_lift_of_not_orientable
    {V' : Type*} [DecidableEq V'] {K' : AbstractSimplicialComplex V'}
    (hK' : IsThreeManifoldTriangulation K') {k m : ℕ}
    (G : Fin k → SimplexOfDim K' 3) (M : Fin k → Finset (Fin m))
    (Lbase : AbstractSimplicialComplex (Fin m))
    (hLbase : Lbase.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image M))
    (hnon : ¬ Lbase.IsCombinatoriallyOrientable)
    (hreal : ∃ b' : Option (Fin m) → V', Function.Injective b' ∧
      ∀ i : Fin k, ∃ j : Fin k, (G j).1 = (liftFacets M i).image b') :
    False := by
  obtain ⟨b', hb'_inj, hex⟩ := hreal
  let Lk := PreAbstractSimplicialComplex.link K'.toPreAbstractSimplicialComplex {b' none}
  obtain ⟨o, halt, hcompat⟩ := isCombinatoriallyOrientable_iff_finset.mp
    (isSphereTriangulation_iff.mp (isSphereTriangulation_activeComplex_link hK' (b' none))).2.1
  have hlift_Lk : ∀ s : Finset (Fin m), s.Nonempty → s ∈ Lbase → s.image (b' ∘ some) ∈ Lk :=
    fun s hsne hsL ↦ by
      rw [← mem_toPreAbstractSimplicialComplex, hLbase, mem_ofFacetFinset_iff] at hsL
      obtain ⟨_, F, hF, hsubF⟩ := hsL; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨j, hj⟩ := hex i
      refine insert_mem_link_singleton (G j) (hsne.image _) (fun hv_in ↦ ?_)
        (Finset.insert_subset_iff.mpr
          ⟨hj ▸ Finset.mem_image_of_mem b' (by rw [liftFacets_apply]; simp), fun z hz ↦ ?_⟩)
      · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hv_in; cases hb'_inj hx
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [hj]; exact Finset.mem_image_of_mem b' (by rw [liftFacets_apply]; simp [hsubF hx])
  let g : Fin m → {w : V' // ({w} : Finset V') ∈ Lk} := fun x ↦
    ⟨b' (some x), by simpa using hlift_Lk {x} (Finset.singleton_nonempty x) (Lbase.singleton_mem x)⟩
  have hg_inj : Function.Injective g :=
    fun _ _ h ↦ Option.some.inj (hb'_inj (congrArg Subtype.val h))
  have htriple : ∀ a b c : Fin m, ({a, b, c} : Finset (Fin m)) ∈ Lbase →
      ({g a, g b, g c} : Finset {w : V' // ({w} : Finset V') ∈ Lk}) ∈ activeComplex Lk :=
    fun a b c habc ↦ by
      rw [mem_activeComplex_iff, Finset.map_eq_image]
      convert hlift_Lk {a, b, c} (Finset.insert_nonempty a _) habc using 1; ext z; simp [g]
  exact hnon (isCombinatoriallyOrientable_iff_finset.mpr ⟨fun a b c ↦ o (g a) (g b) (g c),
    fun a b c hab hbc hac hm ↦ halt _ _ _ (hg_inj.ne hab) (hg_inj.ne hbc) (hg_inj.ne hac)
      (htriple a b c hm),
    fun a b c d hab hac hbc had hbd hcd hm1 hm2 ↦ hcompat _ _ _ _ (hg_inj.ne hab) (hg_inj.ne hac)
      (hg_inj.ne hbc) (hg_inj.ne had) (hg_inj.ne hbd) (hg_inj.ne hcd)
      (htriple a b c hm1) (htriple a b d hm2)⟩)

private lemma realizesModel_image_threeCW_of_isIntersectionPreserving
    {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    {k : ℕ} (hk : 3 ≤ k) (H : Fin k → SimplexOfDim K 3)
    (hH_real : ∃ b : Fin (k + 2) → V, Function.Injective b ∧
      ∀ i : Fin k, ∃ j : Fin k, (H j).1 = (facets3CW k i).image b) :
    ∃ b' : Fin (k + 2) → V', Function.Injective b' ∧
      ∀ i : Fin k, ∃ j : Fin k, (f (H j)).1 = (facets3CW k i).image b' := by
  have hk0 : 0 < k := by omega
  obtain ⟨t, b, a, W, htb, _, ha_inj, ha_ne_t, ha_ne_b, hW_eq, hHW, _⟩ :=
    exists_wheel_of_realizesModel_threeCW hK hk H hH_real
  have hfbij := (isIntersectionPreserving_iff.mp hf).1
  have hfinter := (isIntersectionPreserving_iff.mp hf).2
  let G : Fin k → SimplexOfDim K' 3 := fun i ↦ f (W i)
  have hG_cyc : IsCyclicShellFacets 3 k (fun i ↦ (G i).1) := by
    refine isCyclicShellFacets_iff.mpr
      ⟨by omega, hk, fun i j hij ↦ wheel_facets_injective hk ha_inj ha_ne_t ha_ne_b hW_eq
        (hfbij.1 (Subtype.ext hij)), fun i ↦ (G i).2.2, fun i j hij ↦ ?_⟩
    have hW_dec : ∀ r : Fin k, (W r).1 = {t, b} ∪ (({r, cycNext hk0 r} : Finset (Fin k)).image a) :=
      fun r ↦ by
        rw [hW_eq r]; ext z
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
          exists_eq_or_imp, exists_eq_left]
        tauto
    rw [← hfinter (W i) (W j), hW_dec i, hW_dec j, ← Finset.union_inter_distrib_left,
      ← Finset.image_inter _ _ ha_inj, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
        fun z hz1 hz2 ↦ by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
          exact hz1.elim (ha_ne_t r) (ha_ne_b r)),
      Finset.card_pair htb, Finset.card_image_of_injective _ ha_inj, card_inter_fin_cycPair hk hij]
    split_ifs <;> omega
  have hG_cyc' := isCyclicShellFacets_iff.mp hG_cyc
  let P : V' → Prop := fun w ↦ ∃ i : Fin k, w ∈ (G i).1
  let G_sub : Fin k → Finset {w : V' // P w} := fun i ↦ (G i).1.subtype P
  have hG_img : ∀ r : Fin k, (G_sub r).image Subtype.val = (G r).1 := fun r ↦ by
    ext w
    simp only [G_sub, Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨⟨r, hw⟩, hw⟩⟩
  have hG_sub_cyc : IsCyclicShellFacets 3 k G_sub := isCyclicShellFacets_iff.mpr
    ⟨by omega, hk,
     fun i j hij ↦ hG_cyc'.2.2.1 (by dsimp only; rw [← hG_img i, ← hG_img j, hij]),
     fun i ↦ by rw [← Finset.card_image_of_injective _ Subtype.val_injective, hG_img, (G i).2.2],
     fun i j hij ↦ by
       rw [← Finset.card_image_of_injective _ Subtype.val_injective,
         Finset.image_inter _ _ Subtype.val_injective, hG_img, hG_img]
       exact hG_cyc'.2.2.2.2 i j hij⟩
  have hG_sub_cyc' := isCyclicShellFacets_iff.mp hG_sub_cyc
  have hno_book : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
      (G_sub i ∩ G_sub j ∩ G_sub l).card ≤ 2 := fun i j l hij hjl hil ↦ by
    by_contra hgt
    have hc_le3 : (G_sub i ∩ G_sub j ∩ G_sub l).card ≤ 3 := by
      refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt'
      · have hcard := hG_sub_cyc'.2.2.2.2 i j hlt
        split_ifs at hcard <;> omega
      · exact False.elim (hij (Fin.ext heq))
      · have hcard := hG_sub_cyc'.2.2.2.2 j i hgt'
        rw [Finset.inter_comm] at hcard
        split_ifs at hcard <;> omega
    have hc3 : (G_sub i ∩ G_sub j ∩ G_sub l).card = 3 :=
      le_antisymm hc_le3 (Nat.lt_of_not_ge hgt)
    let Y : Finset V' := (G_sub i ∩ G_sub j ∩ G_sub l).image Subtype.val
    have hY_sub : ∀ r : Fin k, G_sub i ∩ G_sub j ∩ G_sub l ⊆ G_sub r → Y ⊆ (G r).1 :=
      fun r hsub w hw ↦
        let ⟨_, hx, h⟩ := Finset.mem_image.mp hw; h ▸ Finset.mem_subtype.mp (hsub hx)
    have hYi : Y ⊆ (G i).1 := hY_sub i (Finset.inter_subset_left.trans Finset.inter_subset_left)
    have hY_dim : Y ∈ simplicesOfDim K' 2 := mem_simplicesOfDim_of_subset_facet (G i) hYi
      (by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hc3)
    rcases three_facets_of_triangle_eq hK' hY_dim hYi
      (hY_sub j (Finset.inter_subset_left.trans Finset.inter_subset_right))
      (hY_sub l Finset.inter_subset_right) with h1 | h2 | h3
    exacts [hij (hG_cyc'.2.2.1 (congrArg Subtype.val h1)),
      hil (hG_cyc'.2.2.1 (congrArg Subtype.val h2)), hjl (hG_cyc'.2.2.1 (congrArg Subtype.val h3))]
  have hex_real : ∀ {m : ℕ} {β : Type} [DecidableEq β] (M : Fin m → Finset β),
      Function.Injective M → (∀ r, (M r).card = 4) → (∀ q : β, ∃ r : Fin m, q ∈ M r) →
      SpansShell G_sub M →
      k = m ∧ ∃ b' : β → V', Function.Injective b' ∧
        ∀ r : Fin m, ∃ j : Fin k, (f (H j)).1 = (M r).image b' := by
    intro m β _ M hMinj hMc hMcov hspan
    have hcard_eq := card_image_eq_of_spansShell (by decide) hG_sub_cyc'.2.2.2.1 hMc hspan
    rw [Finset.card_image_of_injective _ hG_sub_cyc'.2.2.1,
      Finset.card_image_of_injective _ hMinj, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at hcard_eq
    obtain ⟨b₀, hb₀_inj, hb₀_eq⟩ := exists_model_facets_of_spansShell G_sub M
      hG_sub_cyc'.2.2.2.1 hMc hMcov hspan
    refine ⟨hcard_eq, fun q ↦ (b₀ q).1, fun _ _ h ↦ hb₀_inj (Subtype.ext h), fun r ↦ ?_⟩
    obtain ⟨s, hs⟩ := hb₀_eq r; obtain ⟨j, hj⟩ := hHW s
    exact ⟨j, by rw [hj, ← hG_img s, hs, Finset.image_image]; rfl⟩
  rcases classification_threeCyclicShell hG_sub_cyc hno_book with
    hcw | hce5 | hce6 | hcs6 | hcf8
  · exact (hex_real (facets3CW k) (facets3CW_injective hk)
      (card_facets3CW_eq_four (by omega)) (facets3CW_covers (by omega)) hcw).2
  · obtain ⟨rfl, hex⟩ := hex_real facets3CE5 (by decide) (by decide) (by decide) hce5
    exact False.elim (not_realizesModel_lift_of_not_orientable hK' (fun j ↦ f (H j))
      facetsCE5 complexCE5 complexCE5_toPreAbstractSimplicialComplex
      not_isCombinatoriallyOrientable_complexCE5 hex)
  · obtain ⟨rfl, hex⟩ := hex_real facets3CE6 (by decide) (by decide) (by decide) hce6
    exact False.elim (not_realizesModel_lift_of_not_orientable hK' (fun j ↦ f (H j))
      facetsCE6 complexCE6 complexCE6_toPreAbstractSimplicialComplex
      not_isCombinatoriallyOrientable_complexCE6 hex)
  · obtain ⟨rfl, hex⟩ := hex_real facetsCS6 (by decide) (by decide) (by decide) hcs6
    exact False.elim (not_realizesModel_CS6_of_realizesModel_threeCW hK hK' hf H hH_real hex)
  · obtain ⟨rfl, hex⟩ := hex_real facetsCF8 (by decide) (by decide) (by decide) hcf8
    exact False.elim (not_realizesModel_CF8_of_realizesModel_threeCW hK hK' hf H hH_real hex)

/-- **Theorem 4.1**: If $f : \Delta_3 \to \Delta'_3$ is an
intersection-preserving map between closed $3$-manifold triangulations and
$\{H_0, \dots, H_{k-1}\}$ spans $3CW_k$, then $\{f(H_0), \dots, f(H_{k-1})\}$ spans $3CW_k$. -/
theorem isCyclicShell_image_threeCW_of_isIntersectionPreserving
    {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    {k : ℕ} (hk : 3 ≤ k) (H : Fin k → SimplexOfDim K 3)
    (hspan : SpansShell (fun i ↦ (H i).1) (facets3CW k)) :
    SpansShell (fun i ↦ (f (H i)).1) (facets3CW k) := by
  have hk0 : 0 < k := by omega
  obtain ⟨b', hb'_inj, hb'_eq⟩ := realizesModel_image_threeCW_of_isIntersectionPreserving
    hK hK' hf hk H
    (exists_model_facets_of_spansShell (fun i ↦ (H i).1) (facets3CW k)
      (fun i ↦ (H i).2.2) (card_facets3CW_eq_four (by omega)) (facets3CW_covers hk0) hspan)
  exact spansShell_symm (spansShell_of_injective_image b' hb'_inj (Finset.eq_of_subset_of_card_le
    (fun _ hσ ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hσ; let ⟨j, hj⟩ := hb'_eq i
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.trans hi⟩)
    (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦
          facets3CW_injective hk (Finset.image_injective hb'_inj h)),
        Finset.card_univ, Fintype.card_fin]
        exact Finset.card_image_le.trans (by simp))))

end PreserveThreeCW

/-! ### 2. Dimensionwise face bijections and Main Theorem 1.6 -/

section MainTheorem

private lemma isIntersectionPreserving_surjInv {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f) :
    IsIntersectionPreserving K' K (Function.surjInv (isIntersectionPreserving_iff.mp hf).1.2) :=
  let hfbij := (isIntersectionPreserving_iff.mp hf).1
  let hfinter := (isIntersectionPreserving_iff.mp hf).2
  let g := Function.surjInv hfbij.2
  have hfg : Function.RightInverse g f := Function.rightInverse_surjInv hfbij.2
  isIntersectionPreserving_iff.mpr
    ⟨⟨fun X' Y' h ↦ by rw [← hfg X', ← hfg Y']; exact congrArg f h,
      fun X ↦ ⟨f X, hfbij.1 (hfg (f X))⟩⟩,
     fun X' Y' ↦ by rw [hfinter (g X') (g Y'), hfg X', hfg Y']⟩

private lemma surjInv_surjInv_eq {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f) :
    Function.surjInv
      (isIntersectionPreserving_iff.mp (isIntersectionPreserving_surjInv hf)).1.2 = f :=
  funext fun X ↦
    (Function.rightInverse_surjInv (isIntersectionPreserving_iff.mp hf).1.2 _).symm.trans
      (congrArg f (Function.rightInverse_surjInv
        (isIntersectionPreserving_iff.mp (isIntersectionPreserving_surjInv hf)).1.2 X))

private lemma facetExtension_mem_and_roundtrip_dim2
    {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    (Y : SimplexOfDim K 2) :
    facetExtension f Y.1 ∈ simplicesOfDim K' 2 ∧
      facetExtension (Function.surjInv (isIntersectionPreserving_iff.mp hf).1.2)
        (facetExtension f Y.1) = Y.1 := by
  have hfbij := (isIntersectionPreserving_iff.mp hf).1
  have hfinter := (isIntersectionPreserving_iff.mp hf).2
  let g := Function.surjInv hfbij.2
  have hgf : Function.LeftInverse g f := fun X ↦
    hfbij.1 (Function.rightInverse_surjInv hfbij.2 (f X))
  obtain ⟨X₁, hX₁, X₂, hX₂, hXne, hinter, hX_all⟩ :=
    exists_two_facets_of_triangle hK (mem_simplicesOfDim_iff.mpr Y.2)
  let F₁ : SimplexOfDim K 3 := ⟨X₁, mem_simplicesOfDim_iff.mp hX₁⟩
  let F₂ : SimplexOfDim K 3 := ⟨X₂, mem_simplicesOfDim_iff.mp hX₂⟩
  have hFY_eq : facetExtension f Y.1 = (f F₁).1 ∩ (f F₂).1 := by
    ext w; rw [mem_facetExtension_iff, Finset.mem_inter]
    refine ⟨fun hw ↦ ⟨hw F₁ (hinter ▸ Finset.inter_subset_left),
        hw F₂ (hinter ▸ Finset.inter_subset_right)⟩, fun ⟨hw₁, hw₂⟩ X hYX ↦ ?_⟩
    rcases hX_all X.1 (mem_simplicesOfDim_iff.mpr X.2) hYX with h1 | h2
    exacts [(show X = F₁ from Subtype.ext h1) ▸ hw₁, (show X = F₂ from Subtype.ext h2) ▸ hw₂]
  have hFY_dim : facetExtension f Y.1 ∈ simplicesOfDim K' 2 :=
    mem_simplicesOfDim_of_subset_facet (f F₁) (hFY_eq ▸ Finset.inter_subset_left)
      (by rw [hFY_eq, ← hfinter F₁ F₂]; dsimp [F₁, F₂]; rw [hinter, Y.2.2])
  refine ⟨hFY_dim, ?_⟩; ext z; rw [mem_facetExtension_iff]
  refine ⟨fun hz ↦ ?_, fun hz Z hsubZ ↦ ?_⟩
  · rw [← hinter, Finset.mem_inter]
    dsimp only [g] at hgf
    exact ⟨by have h1 := hz (f F₁) (hFY_eq ▸ Finset.inter_subset_left); rwa [hgf F₁] at h1,
      by have h2 := hz (f F₂) (hFY_eq ▸ Finset.inter_subset_right); rwa [hgf F₂] at h2⟩
  · rcases three_facets_of_triangle_eq hK' hFY_dim
      (by rwa [Function.rightInverse_surjInv hfbij.2 Z] : facetExtension f Y.1 ⊆ (f (g Z)).1)
      (hFY_eq ▸ Finset.inter_subset_left : facetExtension f Y.1 ⊆ (f F₁).1)
      (hFY_eq ▸ Finset.inter_subset_right : facetExtension f Y.1 ⊆ (f F₂).1) with h1 | h2 | h3
    exacts [((hfbij.1 h1) ▸ (hinter ▸ Finset.inter_subset_left : Y.1 ⊆ F₁.1)) hz,
      ((hfbij.1 h2) ▸ (hinter ▸ Finset.inter_subset_right : Y.1 ⊆ F₂.1)) hz,
      absurd (congrArg Subtype.val (hfbij.1 h3)) hXne]

private lemma facetExtension_mem_and_roundtrip_dim1
    {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    (E : SimplexOfDim K 1) :
    facetExtension f E.1 ∈ simplicesOfDim K' 1 ∧
      facetExtension (Function.surjInv (isIntersectionPreserving_iff.mp hf).1.2)
        (facetExtension f E.1) = E.1 := by
  have hfbij := (isIntersectionPreserving_iff.mp hf).1
  let g := Function.surjInv hfbij.2
  have hgf : Function.LeftInverse g f := fun X ↦
    hfbij.1 (Function.rightInverse_surjInv hfbij.2 (f X))
  obtain ⟨t, b, htb, hE_eq⟩ := Finset.card_eq_two.mp E.2.2
  obtain ⟨k, H, hk3, hH_inj, hH_all, -, hH_span⟩ := exists_threeCW_of_edge hK htb
    (mem_simplicesOfDim_iff.mpr ⟨hE_eq ▸ E.2.1, Finset.card_pair htb⟩)
  have hk0 : 0 < k := by omega
  have hG_span : SpansShell (fun i ↦ (f (H i)).1) (facets3CW k) :=
    isCyclicShell_image_threeCW_of_isIntersectionPreserving hK hK' hf hk3 H hH_span
  obtain ⟨t', b'', ht'b'', hedge', hsub_tb', hall_W', -⟩ :=
    exists_edge_of_spans_threeCW hK' hk3 (fun i ↦ f (H i)) hG_span
  have hFE_eq : facetExtension f E.1 = {t', b''} := by
    rw [hE_eq]; ext w; rw [mem_facetExtension_iff]
    refine ⟨fun hw ↦ ?_,
      fun hw X hsubX ↦ let ⟨i, hi⟩ := (hH_all X).mp hsubX; hi ▸ hsub_tb' i hw⟩
    by_contra hw_not
    have hall_w : ∀ i : Fin k, insert w ({t', b''} : Finset V') ⊆ (f (H i)).1 := fun i ↦
      Finset.insert_subset_iff.mpr ⟨hw (H i) ((hH_all (H i)).mpr ⟨i, rfl⟩), hsub_tb' i⟩
    have hY_dim : insert w ({t', b''} : Finset V') ∈ simplicesOfDim K' 2 :=
      mem_simplicesOfDim_of_subset_facet (f (H ⟨0, hk0⟩)) (hall_w ⟨0, hk0⟩)
        (by rw [Finset.card_insert_of_notMem hw_not, Finset.card_pair ht'b''])
    rcases three_facets_of_triangle_eq hK' hY_dim
      (hall_w ⟨0, hk0⟩) (hall_w ⟨1, by omega⟩) (hall_w ⟨2, by omega⟩) with h1 | h2 | h3
    all_goals exact absurd (congrArg Fin.val (hH_inj (hfbij.1 ‹_›))) (by simp)
  refine ⟨hFE_eq ▸ hedge', ?_⟩; rw [hFE_eq, hE_eq]; ext z; rw [mem_facetExtension_iff]
  refine ⟨fun hz ↦ ?_, fun hz X' hsubX' ↦ ?_⟩
  · by_contra hz_not
    have hall_z : ∀ i : Fin k, insert z ({t, b} : Finset V) ⊆ (H i).1 := fun i ↦
      Finset.insert_subset_iff.mpr
        ⟨hgf (H i) ▸ hz (f (H i)) (hsub_tb' i), (hH_all (H i)).mpr ⟨i, rfl⟩⟩
    have hY_dim : insert z ({t, b} : Finset V) ∈ simplicesOfDim K 2 :=
      mem_simplicesOfDim_of_subset_facet (H ⟨0, hk0⟩) (hall_z ⟨0, hk0⟩)
        (by rw [Finset.card_insert_of_notMem hz_not, Finset.card_pair htb])
    rcases three_facets_of_triangle_eq hK hY_dim
      (hall_z ⟨0, hk0⟩) (hall_z ⟨1, by omega⟩) (hall_z ⟨2, by omega⟩) with h1 | h2 | h3
    all_goals exact absurd (congrArg Fin.val (hH_inj ‹_›)) (by simp)
  · obtain ⟨i, hi⟩ := (hall_W' X').mp hsubX'
    have hX'_eq : g X' = H i := by rw [← hi, hgf]
    change z ∈ (g X').1; rw [hX'_eq]; exact (hH_all (H i)).mpr ⟨i, rfl⟩ hz

private lemma mapsSimplicesBijectively_of_roundtrip
    {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f) (d : ℕ)
    (hstep1 : ∀ S : SimplexOfDim K d,
      facetExtension f S.1 ∈ simplicesOfDim K' d ∧
        facetExtension (Function.surjInv (isIntersectionPreserving_iff.mp hf).1.2)
          (facetExtension f S.1) = S.1)
    (hstep2 : ∀ S' : SimplexOfDim K' d,
      facetExtension (Function.surjInv (isIntersectionPreserving_iff.mp hf).1.2) S'.1 ∈
          simplicesOfDim K d ∧
        facetExtension f
          (facetExtension (Function.surjInv (isIntersectionPreserving_iff.mp hf).1.2) S'.1) =
            S'.1) :
    MapsSimplicesBijectively f d :=
  (mapsSimplicesBijectively_iff f d).mpr
    ⟨fun S ↦ (hstep1 S).1, Function.bijective_iff_has_inverse.mpr
      ⟨fun S' ↦ ⟨facetExtension (Function.surjInv (isIntersectionPreserving_iff.mp hf).1.2) S'.1,
        mem_simplicesOfDim_iff.mp (hstep2 S').1⟩,
      fun S ↦ Subtype.ext (hstep1 S).2,
      fun S' ↦ Subtype.ext (hstep2 S').2⟩⟩

/-- **Lemma 4.9 (`mapsSimplicesBijectively_of_isIntersectionPreserving`)**: If
$f : \Delta_3 \to \Delta'_3$ is an intersection-preserving map between closed $3$-manifold
triangulations, then its canonical extension induces bijections $\Delta_i \to \Delta'_i$ for all
$i \ge 1$. -/
theorem mapsSimplicesBijectively_of_isIntersectionPreserving
    {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    {i : ℕ} (hi1 : 1 ≤ i) :
    MapsSimplicesBijectively f i := by
  by_cases hi3 : i ≤ 3
  · let g := Function.surjInv (isIntersectionPreserving_iff.mp hf).1.2
    have hg : IsIntersectionPreserving K' K g := isIntersectionPreserving_surjInv hf
    have hfg : Function.surjInv (isIntersectionPreserving_iff.mp hg).1.2 = f :=
      surjInv_surjInv_eq hf
    have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · exact mapsSimplicesBijectively_of_roundtrip hf 1
        (facetExtension_mem_and_roundtrip_dim1 hK hK' hf)
        (fun S' ↦ by
          obtain ⟨h1, h2⟩ := facetExtension_mem_and_roundtrip_dim1 hK' hK hg S'
          rw [hfg] at h2; exact ⟨h1, h2⟩)
    · exact mapsSimplicesBijectively_of_roundtrip hf 2
        (facetExtension_mem_and_roundtrip_dim2 hK hK' hf)
        (fun S' ↦ by
          obtain ⟨h1, h2⟩ := facetExtension_mem_and_roundtrip_dim2 hK' hK hg S'
          rw [hfg] at h2; exact ⟨h1, h2⟩)
    · refine (mapsSimplicesBijectively_iff f 3).mpr
        ⟨fun X ↦ by rw [facetExtension_facet_eq]; exact mem_simplicesOfDim_iff.mpr (f X).2, by
        have heq :
            (fun X : SimplexOfDim K 3 ↦
              (⟨facetExtension f X.1,
                by rw [facetExtension_facet_eq]; exact (f X).2⟩ :
                SimplexOfDim K' 3)) = f :=
          funext fun X ↦ Subtype.ext (facetExtension_facet_eq f X)
        rw [heq]; exact (isIntersectionPreserving_iff.mp hf).1⟩
  · have hK_empty : IsEmpty (SimplexOfDim K i) := ⟨fun X ↦ by
      have hle := (isThreeManifoldTriangulation_iff.mp hK).1.card_le X.2.1
      have hcard := X.2.2
      omega⟩
    have hK'_empty : IsEmpty (SimplexOfDim K' i) := ⟨fun X' ↦ by
      have hle := (isThreeManifoldTriangulation_iff.mp hK').1.card_le X'.2.1
      have hcard := X'.2.2
      omega⟩
    exact (mapsSimplicesBijectively_iff f i).mpr
      ⟨fun X ↦ (hK_empty.false X).elim,
      Function.bijective_iff_has_inverse.mpr
        ⟨fun X' ↦ (hK'_empty.false X').elim,
         fun X ↦ (hK_empty.false X).elim,
         fun X' ↦ (hK'_empty.false X').elim⟩⟩

/-- **Main Theorem 1.6 (`extendsToIso_of_isIntersectionPreserving`)**: Every
intersection-preserving map $f : \Delta_3 \to \Delta'_3$ between triangulations of closed
$3$-manifolds extends to a simplicial isomorphism $\varphi : K \simeq K'$. -/
theorem extendsToIso_of_isIntersectionPreserving
    {V V' : Type*} [Finite V] [DecidableEq V] [Finite V'] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f) :
    ExtendsToIso f := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype V' := Fintype.ofFinite V'
  let g := Function.surjInv (isIntersectionPreserving_iff.mp hf).1.2
  have hg : IsIntersectionPreserving K' K g := isIntersectionPreserving_surjInv hf
  exact extendsToIso_of_singleton_facetExtension hK hK' (isIntersectionPreserving_iff.mp hf).1
    (fun v ↦ card_facetExtension_singleton_eq_one_of_bijective_faces hK hK' hf
      (mapsSimplicesBijectively_of_isIntersectionPreserving hK hK' hf (by omega))
      (mapsSimplicesBijectively_of_isIntersectionPreserving hK hK' hf (by omega))
      (mapsSimplicesBijectively_of_isIntersectionPreserving hK hK' hf (by omega)) v)
    (fun v' ↦ card_facetExtension_singleton_eq_one_of_bijective_faces hK' hK hg
      (mapsSimplicesBijectively_of_isIntersectionPreserving hK' hK hg (by omega))
      (mapsSimplicesBijectively_of_isIntersectionPreserving hK' hK hg (by omega))
      (mapsSimplicesBijectively_of_isIntersectionPreserving hK' hK hg (by omega)) v')

/-- Non-vacuity witness for Theorem 1.6 (`extendsToIso_of_isIntersectionPreserving`) on the
$5$-vertex boundary triangulation of the $3$-sphere (`standardSuccSimplexBoundary 3`). -/
theorem extendsToIso_id_standardSuccSimplexBoundary_three :
    ExtendsToIso (id : SimplexOfDim (standardSuccSimplexBoundary 3) 3 →
      SimplexOfDim (standardSuccSimplexBoundary 3) 3) :=
  extendsToIso_of_isIntersectionPreserving
    isThreeManifoldTriangulation_standardSuccSimplexBoundary_three
    isThreeManifoldTriangulation_standardSuccSimplexBoundary_three
    (isIntersectionPreserving_iff.mpr ⟨Function.bijective_id, fun _ _ ↦ rfl⟩)

end MainTheorem

end Papers.arxiv_2102_13230
