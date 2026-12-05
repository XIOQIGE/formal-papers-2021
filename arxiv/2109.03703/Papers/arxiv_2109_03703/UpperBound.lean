module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Bulavka, Martin Tancer, Mykhaylo
   Tyomkyn, "Weak Saturation of Multipartite Hypergraphs", arXiv:2109.03703v1,
   https://arxiv.org/abs/2109.03703v1, DOI: https://doi.org/10.1007/s00493-023-00049-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03703.Defs

import Mathlib.Tactic.FinCases

/-!
# Upper Bound for Directed Multipartite Weak Saturation

This module formalizes Section 2 (`sec:upper`, Lemma `l:gubound`) of `arXiv:2109.03703` under
standard Lean axioms:

1. **Rainbow missing family `Σ`**: `rainbowMissing q n R` consists of all vertex subsets `S`
   disjoint from `R` with `#S ≤ q` and at most one vertex in each part, with exact cardinality
   `#(rainbowMissing q n R) = powersetCardLeSum q fun i ↦ n i - r i` when `R` has fiber sizes `r`.
2. **Upper-bound hypergraph `G = K^q_n \ λ(Σ)`**: `upperSatGraph q n R lam`, injectivity of every
   valid assignment `λ` via `λ(S) \ R = S`, and exact edge count
   `elemSymSum q n - powersetCardLeSum q fun i ↦ n i - r i`.
3. **Explicit edge extension**: `pickInFiber` and `extendEdge q n R S`, producing an edge in
   `(partiteComplete q n).induce (R ∪ S)` containing `S` whenever `q ≤ d` and `∀ i, 1 ≤ r i`.
4. **Layered weak saturation (Lemma `l:gubound`)**: `layerGraph`, showing that every valid choice
   of `λ` yields a directed weakly `K^q_r`-saturated hypergraph `upperSatGraph q n R lam`, and
   concluding `wsatDirected_le_upper`.
5. **Concrete witness**: non-vacuity verification on `d = 3, q = 2, n = ![2, 2, 2], r = ![1, 2, 2]`.

## Main declarations

- `Papers.arxiv_2109_03703.rainbowMissing`, `card_rainbowMissing`
- `Papers.arxiv_2109_03703.upperSatGraph`, `injOn_lam_rainbowMissing`, `card_edges_upperSatGraph`
- `Papers.arxiv_2109_03703.pickInFiber`, `extendEdge`, `extendEdge_spec`
- `Papers.arxiv_2109_03703.layerGraph`, `isDirectedWeaklySaturated_upperSatGraph`
- `Papers.arxiv_2109_03703.wsatDirected_le_upper`
- `Papers.arxiv_2109_03703.exists_upperBound_witness`

## Source correspondence

- `main.tex` (`arXiv:2109.03703`, Section 2, lines 352–395):
  - Rainbow family `Σ` (lines 355–358): `rainbowMissing`, `card_rainbowMissing`.
  - Candidate hypergraph `G = K^q_n \ ⋃_{S ∈ Σ} λ(S)` and edge count (lines 359–366):
    `upperSatGraph`, `injOn_lam_rainbowMissing`, `card_edges_upperSatGraph`.
  - Existence of valid `λ(S) ∈ K^q_n[R ∪ S]` with `S ⊆ λ(S)` (lines 359–360):
    `extendEdge`, `extendEdge_spec`.
  - Lemma `l:gubound` and layered saturation `G_k` (lines 370–395): `layerGraph`,
    `isDirectedWeaklySaturated_upperSatGraph`, `wsatDirected_le_upper`.
-/

@[expose] public section

namespace Papers.arxiv_2109_03703

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. The Rainbow Missing Family `Σ` -/

section RainbowMissing

/-- The rainbow family `Σ = {S ⊆ N \ R | |S| ≤ q ∧ ∀ i, |S ∩ N_i| ≤ 1}` of vertex subsets outside
`R` of size at most `q` meeting each part in at most one vertex (`arXiv:2109.03703`, Section 2). -/
def rainbowMissing (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n)) :
    Finset (Finset (PartiteVertex n)) :=
  (univ \ R).powerset.filter fun S ↦ #S ≤ q ∧ ∀ i : Fin d, #(S.filter fun v ↦ v.1 = i) ≤ 1

/-- Definitional unfolding of `rainbowMissing`. -/
lemma rainbowMissing_def (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n)) :
    rainbowMissing q n R =
      (univ \ R).powerset.filter fun S ↦
        #S ≤ q ∧ ∀ i : Fin d, #(S.filter fun v ↦ v.1 = i) ≤ 1 := rfl

/-- Membership characterization of `rainbowMissing q n R`. -/
@[simp, grind =]
lemma mem_rainbowMissing_iff {q d : ℕ} {n : Fin d → ℕ} {R S : Finset (PartiteVertex n)} :
    S ∈ rainbowMissing q n R ↔
      Disjoint S R ∧ #S ≤ q ∧ ∀ i : Fin d, #(S.filter fun v ↦ v.1 = i) ≤ 1 := by
  simp only [rainbowMissing, mem_filter, mem_powerset, subset_sdiff, subset_univ, true_and]

/-- Injectivity characterization of `rainbowMissing q n R`: `S ∈ Σ` iff `S` is disjoint from `R`,
has cardinality at most `q`, and `Sigma.fst` is injective on `S`. -/
lemma mem_rainbowMissing_iff_injOn {q d : ℕ} {n : Fin d → ℕ} {R S : Finset (PartiteVertex n)} :
    S ∈ rainbowMissing q n R ↔
      Disjoint S R ∧ #S ≤ q ∧ Set.InjOn Sigma.fst (S : Set (PartiteVertex n)) := by
  rw [mem_rainbowMissing_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hcard u hu v hv hEq ↦ ?_, ?_⟩
  · exact card_le_one.mp (hcard u.1) u (mem_filter.mpr ⟨hu, rfl⟩)
      v (mem_filter.mpr ⟨hv, hEq.symm⟩)
  · intro hinj i
    refine card_le_one.mpr fun u hu v hv ↦ ?_
    rcases mem_filter.mp hu with ⟨huS, hiu⟩
    rcases mem_filter.mp hv with ⟨hvS, hiv⟩
    exact hinj huS hvS (hiu.trans hiv.symm)

/-- The empty subset always belongs to `rainbowMissing q n R`. -/
lemma empty_mem_rainbowMissing {q d : ℕ} {n : Fin d → ℕ} {R : Finset (PartiteVertex n)} :
    (∅ : Finset (PartiteVertex n)) ∈ rainbowMissing q n R := by
  simp

/-- Removing `R` from any hyperedge of `partiteComplete q n` yields a member of
`rainbowMissing q n R`. -/
lemma sdiff_mem_rainbowMissing_of_mem_edges {q d : ℕ} {n : Fin d → ℕ}
    {R T : Finset (PartiteVertex n)} (hT : T ∈ (partiteComplete q n).edges) :
    T \ R ∈ rainbowMissing q n R := by
  rcases mem_edges_partiteComplete_iff.mp hT with ⟨hcard, hfib⟩
  refine mem_rainbowMissing_iff.mpr ⟨sdiff_disjoint, (card_le_card sdiff_subset).trans hcard.le,
    fun i ↦ (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hfib i)⟩

private lemma card_fiber_univ {d : ℕ} (n : Fin d → ℕ) (i : Fin d) :
    #((univ : Finset (PartiteVertex n)).filter fun v ↦ v.1 = i) = n i := by
  rw [← Fintype.card_fin (n i)]
  refine (card_bij (fun (j : Fin (n i)) _ ↦ (⟨i, j⟩ : PartiteVertex n))
    (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, rfl⟩)
    (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    (fun v hv ↦ by
      rcases v with ⟨k, j⟩
      have hki : k = i := (mem_filter.mp hv).2
      subst hki
      exact ⟨j, mem_univ j, rfl⟩)).symm

private lemma card_fiber_sdiff_of_hasFiberSizes {d : ℕ} {n r : Fin d → ℕ}
    {R : Finset (PartiteVertex n)} (hR : HasFiberSizes n R r) (i : Fin d) :
    #((univ \ R).filter fun v ↦ v.1 = i) = n i - r i := by
  have heq : (univ \ R).filter (fun v ↦ v.1 = i) =
      (univ.filter fun v ↦ v.1 = i) \ (R.filter fun v ↦ v.1 = i) := by
    ext v; simp only [mem_filter, mem_sdiff, mem_univ, true_and]
    exact ⟨fun ⟨hvR, hvi⟩ ↦ ⟨hvi, fun h ↦ hvR h.1⟩,
      fun ⟨hvi, hnot⟩ ↦ ⟨fun hvR ↦ hnot ⟨hvR, hvi⟩, hvi⟩⟩
  rw [heq, card_sdiff_of_subset (filter_subset_filter _ (subset_univ R)), card_fiber_univ, hR i]

/-- Exact cardinality of `rainbowMissing q n R` when `R` has fiber sizes `r`:
`#Σ = ∑_{|I| ≤ q} ∏_{i ∈ I} (n_i - r_i)` (`arXiv:2109.03703`, Section 2). -/
theorem card_rainbowMissing {q d : ℕ} {n r : Fin d → ℕ} {R : Finset (PartiteVertex n)}
    (hR : HasFiberSizes n R r) :
    #(rainbowMissing q n R) = powersetCardLeSum q fun i ↦ n i - r i := by
  rw [powersetCardLeSum_def]
  have hmaps : ∀ S ∈ rainbowMissing q n R,
      S.image Sigma.fst ∈ (univ : Finset (Fin d)).powerset.filter fun I ↦ #I ≤ q := by
    intro S hS
    rcases mem_rainbowMissing_iff_injOn.mp hS with ⟨_, hcard, hinj⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    rwa [card_image_of_injOn hinj]
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun I hI ↦ ?_
  have hIcard : #I ≤ q := (mem_filter.mp hI).2
  let P := Fintype.piFinset fun i : I ↦ (univ \ R).filter fun v ↦ v.1 = i.1
  have hPcard : #P = ∏ i ∈ I, (n i - r i) := by
    rw [Fintype.card_piFinset,
      prod_coe_sort I (fun i ↦ #((univ \ R).filter fun v ↦ v.1 = i))]
    exact prod_congr rfl fun i _ ↦ card_fiber_sdiff_of_hasFiberSizes hR i
  rw [← hPcard]
  refine (card_bij (fun (f : (i : I) → PartiteVertex n) _ ↦ (univ : Finset I).image f)
    ?_ ?_ ?_).symm
  · intro f hf
    have hfmem : ∀ i : I, f i ∈ univ \ R ∧ (f i).1 = i.1 := fun i ↦
      mem_filter.mp (Fintype.mem_piFinset.mp hf i)
    have hfinj : Function.Injective f := fun i j hEq ↦ Subtype.ext <| by
      rw [← (hfmem i).2, ← (hfmem j).2, hEq]
    have himg_fst : ((univ : Finset I).image f).image Sigma.fst = I := by
      ext x
      simp only [image_image, mem_image, mem_univ, true_and, Function.comp_apply]
      refine ⟨?_, fun hx ↦ ⟨⟨x, hx⟩, (hfmem ⟨x, hx⟩).2⟩⟩
      rintro ⟨i, rfl⟩
      rw [(hfmem i).2]
      exact i.2
    refine mem_filter.mpr ⟨mem_rainbowMissing_iff_injOn.mpr ⟨?_, ?_, ?_⟩, himg_fst⟩
    · rw [disjoint_left]
      intro v hv
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      exact (mem_sdiff.mp (hfmem i).1).2
    · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      exact hIcard
    · intro u hu v hv hEq
      rcases mem_image.mp hu with ⟨i, _, rfl⟩
      rcases mem_image.mp hv with ⟨j, _, rfl⟩
      have hij : i = j := Subtype.ext (by rw [← (hfmem i).2, ← (hfmem j).2, hEq])
      rw [hij]
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hf₁fst : ∀ i : I, (f₁ i).1 = i.1 := fun i ↦
      (mem_filter.mp (Fintype.mem_piFinset.mp hf₁ i)).2
    have hf₂fst : ∀ i : I, (f₂ i).1 = i.1 := fun i ↦
      (mem_filter.mp (Fintype.mem_piFinset.mp hf₂ i)).2
    funext i
    have hmem : f₁ i ∈ (univ : Finset I).image f₂ := by
      rw [← hEq]; exact mem_image_of_mem f₁ (mem_univ i)
    rcases mem_image.mp hmem with ⟨j, _, hj⟩
    have hij : j = i := Subtype.ext (by rw [← hf₂fst j, ← hf₁fst i, hj])
    exact (hij ▸ hj).symm
  · intro S hS
    rcases mem_filter.mp hS with ⟨hSmem, himgI⟩
    rcases mem_rainbowMissing_iff_injOn.mp hSmem with ⟨hdisj, _, hinj⟩
    have hex : ∀ i : I, ∃ v ∈ S, v.1 = i.1 := fun i ↦
      mem_image.mp (himgI.symm ▸ i.2)
    classical
    let f : (i : I) → PartiteVertex n := fun i ↦ (hex i).choose
    have hf_mem : ∀ i : I, f i ∈ S := fun i ↦ (hex i).choose_spec.1
    have hf_fst : ∀ i : I, (f i).1 = i.1 := fun i ↦ (hex i).choose_spec.2
    refine ⟨f, Fintype.mem_piFinset.mpr fun i ↦ mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdisj (hf_mem i)⟩, hf_fst i⟩, ?_⟩
    ext v
    simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hf_mem i, fun hv ↦ ?_⟩
    have hvI : v.1 ∈ I := himgI ▸ mem_image_of_mem Sigma.fst hv
    exact ⟨⟨v.1, hvI⟩, hinj (hf_mem ⟨v.1, hvI⟩) hv (hf_fst ⟨v.1, hvI⟩)⟩

end RainbowMissing

/-! ### 2. The Upper-Bound Hypergraph `G = K^q_n \ λ(Σ)` and Edge Count -/

section UpperSatGraph

/-- The upper-bound candidate `q`-uniform hypergraph `G = K^q_n \ {λ(S) | S ∈ Σ}`
(`arXiv:2109.03703`, Section 2). -/
def upperSatGraph (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n))
    (lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)) :
    UniformHypergraph q (PartiteVertex n) where
  edges := (partiteComplete q n).edges \ ((rainbowMissing q n R).image lam)
  edge_card e he := (partiteComplete q n).edge_card e (mem_sdiff.mp he).1

/-- Definitional edge set of `upperSatGraph`. -/
lemma upperSatGraph_edges_eq (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n))
    (lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)) :
    (upperSatGraph q n R lam).edges =
      (partiteComplete q n).edges \ ((rainbowMissing q n R).image lam) := rfl

/-- `upperSatGraph q n R lam` is a subhypergraph of `partiteComplete q n`. -/
lemma upperSatGraph_edges_subset (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n))
    (lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)) :
    (upperSatGraph q n R lam).edges ⊆ (partiteComplete q n).edges :=
  sdiff_subset

/-- Membership characterization for edges of `upperSatGraph`. -/
@[simp, grind =]
lemma mem_upperSatGraph_edges_iff {q d : ℕ} {n : Fin d → ℕ} {R : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)} {e : Finset (PartiteVertex n)} :
    e ∈ (upperSatGraph q n R lam).edges ↔
      e ∈ (partiteComplete q n).edges ∧ e ∉ (rainbowMissing q n R).image lam :=
  mem_sdiff

/-- For any valid extension `λ(S) ∈ K^q_n[R ∪ S]` with `S ⊆ λ(S)` and `S ∈ Σ`, removing `R`
recovers `S`: `λ(S) \ R = S`. -/
lemma sdiff_lam_eq {q d : ℕ} {n : Fin d → ℕ} {R S : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)}
    (hS : S ∈ rainbowMissing q n R)
    (hlam : lam S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧ S ⊆ lam S) :
    lam S \ R = S := by
  have hdisj : Disjoint S R := (mem_rainbowMissing_iff.mp hS).1
  have hsub : lam S ⊆ R ∪ S := (mem_induce_edges_iff.mp hlam.1).2
  ext v
  simp only [mem_sdiff]
  refine ⟨fun ⟨hv, hvR⟩ ↦ (mem_union.mp (hsub hv)).resolve_left hvR,
    fun hvS ↦ ⟨hlam.2 hvS, disjoint_left.mp hdisj hvS⟩⟩

/-- Any valid assignment `λ` is injective on `rainbowMissing q n R` (`arXiv:2109.03703`,
Section 2, line 360). -/
theorem injOn_lam_rainbowMissing {q d : ℕ} {n : Fin d → ℕ} {R : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)}
    (hlam : ∀ S ∈ rainbowMissing q n R,
      lam S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧ S ⊆ lam S) :
    (rainbowMissing q n R : Set (Finset (PartiteVertex n))).InjOn lam := by
  intro S₁ hS₁ S₂ hS₂ hEq
  rw [← sdiff_lam_eq hS₁ (hlam S₁ hS₁), ← sdiff_lam_eq hS₂ (hlam S₂ hS₂), hEq]

/-- The image of `rainbowMissing q n R` under a valid `λ` is a subset of
`(partiteComplete q n).edges`. -/
lemma image_lam_subset_edges {q d : ℕ} {n : Fin d → ℕ} {R : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)}
    (hlam : ∀ S ∈ rainbowMissing q n R,
      lam S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧ S ⊆ lam S) :
    (rainbowMissing q n R).image lam ⊆ (partiteComplete q n).edges := by
  intro e he
  rcases mem_image.mp he with ⟨S, hS, rfl⟩
  exact (mem_induce_edges_iff.mp (hlam S hS).1).1

/-- Exact edge count of `upperSatGraph q n R lam` for any valid assignment `λ`
(`arXiv:2109.03703`, Section 2, lines 363–366). -/
theorem card_edges_upperSatGraph {q d : ℕ} {n r : Fin d → ℕ} {R : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)}
    (hR : HasFiberSizes n R r)
    (hlam : ∀ S ∈ rainbowMissing q n R,
      lam S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧ S ⊆ lam S) :
    #(upperSatGraph q n R lam).edges = elemSymSum q n - powersetCardLeSum q fun i ↦ n i - r i := by
  rw [upperSatGraph_edges_eq, card_sdiff_of_subset (image_lam_subset_edges hlam),
    card_edges_partiteComplete_eq_elemSymSum,
    card_image_of_injOn (injOn_lam_rainbowMissing hlam), card_rainbowMissing hR]

end UpperSatGraph

/-! ### 3. Explicit Edge Extension `λ(S)` -/

section ExtendEdge

/-- Deterministically picks the least vertex in `R ∩ N_i` as a singleton finset, or `∅` if
`R ∩ N_i` is empty. -/
def pickInFiber {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n)) (i : Fin d) :
    Finset (PartiteVertex n) :=
  let F : Finset (Fin (n i)) := univ.filter fun j ↦ (⟨i, j⟩ : PartiteVertex n) ∈ R
  if h : F.Nonempty then {⟨i, F.min' h⟩} else ∅

/-- Every vertex selected by `pickInFiber n R i` lies in `R` and has part index `i`. -/
lemma mem_pickInFiber_props {d : ℕ} {n : Fin d → ℕ} {R : Finset (PartiteVertex n)} {i : Fin d}
    {v : PartiteVertex n} (hv : v ∈ pickInFiber n R i) :
    v ∈ R ∧ v.1 = i := by
  unfold pickInFiber at hv
  dsimp only at hv
  split_ifs at hv with h
  · rcases mem_singleton.mp hv with rfl
    exact ⟨(mem_filter.mp (min'_mem _ h)).2, rfl⟩
  · exact absurd hv (notMem_empty v)

/-- `pickInFiber n R i` has cardinality at most `1`. -/
lemma card_pickInFiber_le_one {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n)) (i : Fin d) :
    #(pickInFiber n R i) ≤ 1 := by
  unfold pickInFiber
  dsimp only
  split_ifs <;> simp

/-- When `R ∩ N_i` is nonempty (`1 ≤ #(R.filter (·.1 = i))`), `pickInFiber n R i` has cardinality
exactly `1`. -/
lemma card_pickInFiber_of_pos {d : ℕ} {n : Fin d → ℕ} {R : Finset (PartiteVertex n)} {i : Fin d}
    (hpos : 1 ≤ #(R.filter fun v ↦ v.1 = i)) :
    #(pickInFiber n R i) = 1 := by
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  rcases mem_filter.mp hv with ⟨hvR, hvi⟩
  rcases v with ⟨k, j⟩
  dsimp only at hvi
  subst hvi
  unfold pickInFiber
  dsimp only
  split_ifs with hne
  · exact card_singleton _
  · exact absurd ⟨j, mem_filter.mpr ⟨mem_univ j, hvR⟩⟩ hne

/-- Explicit choice of a `q`-edge `λ(S) ∈ K^q_n[R ∪ S]` extending `S ∈ Σ`: take `q - #S`
additional parts from `univ \ S.image Sigma.fst` in increasing order and pick one vertex from
`R ∩ N_i` in each of those parts. -/
def extendEdge (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R S : Finset (PartiteVertex n)) :
    Finset (PartiteVertex n) :=
  let extraParts : Finset (Fin d) :=
    (((univ : Finset (Fin d)) \ S.image Sigma.fst).sort (· ≤ ·) |>.take (q - #S)).toFinset
  S ∪ extraParts.biUnion (pickInFiber n R)

/-- Definitional unfolding of `extendEdge`. -/
lemma extendEdge_def (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R S : Finset (PartiteVertex n)) :
    extendEdge q n R S =
      S ∪ ((((univ : Finset (Fin d)) \ S.image Sigma.fst).sort (· ≤ ·) |>.take (q - #S)).toFinset
        |>.biUnion (pickInFiber n R)) := rfl

/-- `S` is always a subset of `extendEdge q n R S`. -/
lemma subset_extendEdge (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R S : Finset (PartiteVertex n)) :
    S ⊆ extendEdge q n R S :=
  subset_union_left

/-- Whenever `q ≤ d`, `R` has fiber sizes `r` with `∀ i, 1 ≤ r i`, and `S ∈ rainbowMissing q n R`,
`extendEdge q n R S` is a valid hyperedge of `(partiteComplete q n).induce (R ∪ S)` containing
`S`. -/
theorem extendEdge_spec {q d : ℕ} {n r : Fin d → ℕ} {R S : Finset (PartiteVertex n)}
    (hq : q ≤ d) (hR : HasFiberSizes n R r) (hr : ∀ i, 1 ≤ r i)
    (hS : S ∈ rainbowMissing q n R) :
    extendEdge q n R S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧
      S ⊆ extendEdge q n R S := by
  refine ⟨?_, subset_extendEdge q n R S⟩
  rcases mem_rainbowMissing_iff_injOn.mp hS with ⟨_, hScard, hSinj⟩
  let L : List (Fin d) :=
    ((univ : Finset (Fin d)) \ S.image Sigma.fst).sort (· ≤ ·) |>.take (q - #S)
  let extraParts : Finset (Fin d) := L.toFinset
  let added : Finset (PartiteVertex n) := extraParts.biUnion (pickInFiber n R)
  change S ∪ added ∈ ((partiteComplete q n).induce (R ∪ S)).edges
  have hextra_sub : extraParts ⊆ (univ : Finset (Fin d)) \ S.image Sigma.fst := by
    intro i hi
    exact (mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
  have hL_nodup : L.Nodup :=
    (((univ : Finset (Fin d)) \ S.image Sigma.fst).sort_nodup (· ≤ ·)).sublist
      (List.take_sublist _ _)
  have hSimg_card : #(S.image Sigma.fst) = #S := card_image_of_injOn hSinj
  have hcompl_card : #((univ : Finset (Fin d)) \ S.image Sigma.fst) = d - #S := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSimg_card]
  have hL_len : L.length = q - #S := by
    refine List.length_take_of_le ?_
    rw [length_sort, hcompl_card]
    omega
  have hextra_card : #extraParts = q - #S := by
    rw [List.toFinset_card_of_nodup hL_nodup, hL_len]
  have hadded_props : ∀ v ∈ added, v ∈ R ∧ v.1 ∈ extraParts := by
    intro v hv
    rcases mem_biUnion.mp hv with ⟨i, hi, hvp⟩
    rcases mem_pickInFiber_props hvp with ⟨hvR, hvi⟩
    exact ⟨hvR, hvi ▸ hi⟩
  have hdisj : Disjoint S added := by
    rw [disjoint_left]
    intro v hvS hvA
    exact (mem_sdiff.mp (hextra_sub (hadded_props v hvA).2)).2 (mem_image_of_mem Sigma.fst hvS)
  have hpw : (extraParts : Set (Fin d)).PairwiseDisjoint (pickInFiber n R) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((mem_pickInFiber_props hvi).2.symm.trans (mem_pickInFiber_props hvj).2)
  have hadded_card : #added = q - #S := by
    rw [card_biUnion hpw, sum_congr rfl (fun i _ ↦ card_pickInFiber_of_pos (hR i ▸ hr i)),
      sum_const, smul_eq_mul, mul_one, hextra_card]
  refine mem_induce_edges_iff.mpr ⟨mem_edges_partiteComplete_iff_injOn.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [card_union_of_disjoint hdisj, hadded_card]
    omega
  · intro u hu v hv huv
    rcases mem_union.mp hu with huS | huA <;> rcases mem_union.mp hv with hvS | hvA
    · exact hSinj huS hvS huv
    · exact absurd (mem_image_of_mem Sigma.fst huS)
        (huv ▸ (mem_sdiff.mp (hextra_sub (hadded_props v hvA).2)).2)
    · exact absurd (mem_image_of_mem Sigma.fst hvS)
        (huv.symm ▸ (mem_sdiff.mp (hextra_sub (hadded_props u huA).2)).2)
    · rcases mem_biUnion.mp huA with ⟨i, _, hui⟩
      rcases mem_biUnion.mp hvA with ⟨j, _, hvj⟩
      have hij : i = j :=
        (mem_pickInFiber_props hui).2.symm.trans (huv.trans (mem_pickInFiber_props hvj).2)
      subst hij
      exact card_le_one.mp (card_pickInFiber_le_one n R i) u hui v hvj
  · intro v hv
    rcases mem_union.mp hv with hvS | hvA
    · exact mem_union_right R hvS
    · exact mem_union_left S (hadded_props v hvA).1

end ExtendEdge

/-! ### 4. Layered Saturation and Lemma `l:gubound` -/

section LayeredSaturation

/-- The `k`-th layered hypergraph `G_k = G ∪ {T ∈ K^q_n | |T \ R| ≤ k}` used in the proof of
Lemma `l:gubound` (`arXiv:2109.03703`, Section 2, line 379). -/
def layerGraph (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n))
    (lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)) (k : ℕ) :
    UniformHypergraph q (PartiteVertex n) where
  edges := (upperSatGraph q n R lam).edges ∪
    ((partiteComplete q n).edges.filter fun T ↦ #(T \ R) ≤ k)
  edge_card e he := (mem_union.mp he).elim
    ((upperSatGraph q n R lam).edge_card e)
    (fun h ↦ (partiteComplete q n).edge_card e (mem_filter.mp h).1)

/-- Definitional edge set of `layerGraph`. -/
lemma layerGraph_edges_eq (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n))
    (lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)) (k : ℕ) :
    (layerGraph q n R lam k).edges =
      (upperSatGraph q n R lam).edges ∪
        ((partiteComplete q n).edges.filter fun T ↦ #(T \ R) ≤ k) := rfl

/-- Every layered hypergraph is a subhypergraph of `partiteComplete q n`. -/
lemma layerGraph_edges_subset (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n))
    (lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)) (k : ℕ) :
    (layerGraph q n R lam k).edges ⊆ (partiteComplete q n).edges :=
  union_subset (upperSatGraph_edges_subset q n R lam) (filter_subset _ _)

/-- `upperSatGraph q n R lam` is contained in every `layerGraph q n R lam k`. -/
lemma upperSatGraph_edges_subset_layerGraph (q : ℕ) {d : ℕ} (n : Fin d → ℕ)
    (R : Finset (PartiteVertex n))
    (lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)) (k : ℕ) :
    (upperSatGraph q n R lam).edges ⊆ (layerGraph q n R lam k).edges :=
  subset_union_left

/-- Monotonicity of `layerGraph` in the layer index `k`. -/
lemma layerGraph_edges_mono {q d : ℕ} {n : Fin d → ℕ} {R : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (layerGraph q n R lam k₁).edges ⊆ (layerGraph q n R lam k₂).edges := by
  intro T hT
  rcases mem_union.mp hT with hTG | hTfilt
  · exact mem_union_left _ hTG
  · rcases mem_filter.mp hTfilt with ⟨hTK, hTle⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hTK, hTle.trans hk⟩)

/-- At level `k = q`, `layerGraph q n R lam q` coincides with `partiteComplete q n`. -/
lemma layerGraph_top (q : ℕ) {d : ℕ} (n : Fin d → ℕ) (R : Finset (PartiteVertex n))
    (lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)) :
    layerGraph q n R lam q = partiteComplete q n := by
  refine UniformHypergraph.ext (Subset.antisymm (layerGraph_edges_subset q n R lam q) fun T hT ↦ ?_)
  refine mem_union_right _ (mem_filter.mpr ⟨hT, ?_⟩)
  exact (card_le_card sdiff_subset).trans ((partiteComplete q n).edge_card T hT).le

private lemma eq_lam_of_notMem_upperSatGraph {q d : ℕ} {n : Fin d → ℕ}
    {R T : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)}
    (hlam : ∀ S ∈ rainbowMissing q n R,
      lam S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧ S ⊆ lam S)
    (hTK : T ∈ (partiteComplete q n).edges) (hTnotG : T ∉ (upperSatGraph q n R lam).edges) :
    T = lam (T \ R) := by
  have himg : T ∈ (rainbowMissing q n R).image lam := by
    by_contra hnot
    exact hTnotG (mem_upperSatGraph_edges_iff.mpr ⟨hTK, hnot⟩)
  rcases mem_image.mp himg with ⟨S, hS, rfl⟩
  rw [sdiff_lam_eq hS (hlam S hS)]

/-- Base layer `G = G_{-1} → G_0`: the sole possible missing edge in `G_0` is `λ(∅) ⊆ R`, whose
addition completes `(partiteComplete q n).induce R`. -/
theorem isDirectedSaturatedBetween_layerGraph_zero {q d : ℕ} {n r : Fin d → ℕ}
    {R : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)}
    (hR : HasFiberSizes n R r)
    (hlam : ∀ S ∈ rainbowMissing q n R,
      lam S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧ S ⊆ lam S) :
    IsDirectedSaturatedBetween q n r (layerGraph q n R lam 0) (upperSatGraph q n R lam) := by
  refine isDirectedSaturatedBetween_of_forall_canAdd_induced
    (upperSatGraph_edges_subset_layerGraph q n R lam 0) fun T hT ↦ ?_
  rcases mem_sdiff.mp hT with ⟨hT0, hTnotG⟩
  have hTfilt : T ∈ (partiteComplete q n).edges.filter fun E ↦ #(E \ R) ≤ 0 :=
    (mem_union.mp hT0).resolve_left hTnotG
  rcases mem_filter.mp hTfilt with ⟨hTK, hTcard⟩
  have hTsdiff : T \ R = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hTcard)
  have hTsub : T ⊆ R := sdiff_eq_empty_iff_subset.mp hTsdiff
  have hTlam : T = lam ∅ := hTsdiff ▸ eq_lam_of_notMem_upperSatGraph hlam hTK hTnotG
  refine ⟨R, hR, mem_induce_edges_iff.mpr ⟨hTK, hTsub⟩, fun E hE ↦ ?_⟩
  rcases mem_induce_edges_iff.mp hE with ⟨hEK, hER⟩
  by_cases hEG : E ∈ (upperSatGraph q n R lam).edges
  · exact mem_insert_of_mem hEG
  · have hEsdiff : E \ R = ∅ := sdiff_eq_empty_iff_subset.mpr hER
    have hElam : E = lam ∅ := hEsdiff ▸ eq_lam_of_notMem_upperSatGraph hlam hEK hEG
    exact mem_insert.mpr (Or.inl (hElam.trans hTlam.symm))

/-- Inductive layer step `G_k → G_{k+1}`: every missing edge `T ∈ G_{k+1} \ G_k` has
`S := T \ R ∈ Σ` of size `k + 1` and `T = λ(S)`; replacing one vertex of `R ∩ N_i` by the unique
vertex of `S ∩ N_i` for each `i ∈ S.image Sigma.fst` yields `R' ⊆ R ∪ S` with fiber sizes `r`
whose induced `K^q_r` contains `T` and has all other edges already in `G_k`. -/
theorem isDirectedSaturatedBetween_layerGraph_succ {q d : ℕ} {n r : Fin d → ℕ}
    {R : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)}
    (hR : HasFiberSizes n R r) (hr : ∀ i, 1 ≤ r i)
    (hlam : ∀ S ∈ rainbowMissing q n R,
      lam S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧ S ⊆ lam S) (k : ℕ) :
    IsDirectedSaturatedBetween q n r (layerGraph q n R lam (k + 1)) (layerGraph q n R lam k) := by
  refine isDirectedSaturatedBetween_of_forall_canAdd_induced
    (layerGraph_edges_mono (Nat.le_succ k)) fun T hT ↦ ?_
  rcases mem_sdiff.mp hT with ⟨hTk1, hTk⟩
  have hTnotG : T ∉ (upperSatGraph q n R lam).edges := fun hG ↦
    hTk (upperSatGraph_edges_subset_layerGraph q n R lam k hG)
  have hTfilt : T ∈ (partiteComplete q n).edges.filter fun E ↦ #(E \ R) ≤ k + 1 :=
    (mem_union.mp hTk1).resolve_left hTnotG
  rcases mem_filter.mp hTfilt with ⟨hTK, hTle⟩
  have hTnotle : ¬ #(T \ R) ≤ k := fun hle ↦
    hTk (mem_union_right _ (mem_filter.mpr ⟨hTK, hle⟩))
  let S : Finset (PartiteVertex n) := T \ R
  have hScard : #S = k + 1 := by dsimp [S]; omega
  have hS : S ∈ rainbowMissing q n R := sdiff_mem_rainbowMissing_of_mem_edges hTK
  have hTlam : T = lam S := eq_lam_of_notMem_upperSatGraph hlam hTK hTnotG
  let removed : Finset (PartiteVertex n) := (S.image Sigma.fst).biUnion (pickInFiber n R)
  let R' : Finset (PartiteVertex n) := (R \ removed) ∪ S
  have hrem_sub : removed ⊆ R := by
    intro v hv
    rcases mem_biUnion.mp hv with ⟨i, _, hvi⟩
    exact (mem_pickInFiber_props hvi).1
  have hrem_fst : ∀ v ∈ removed, v.1 ∈ S.image Sigma.fst := by
    intro v hv
    rcases mem_biUnion.mp hv with ⟨i, hi, hvi⟩
    exact (mem_pickInFiber_props hvi).2 ▸ hi
  have hR'_fib : HasFiberSizes n R' r := by
    intro i
    have hpart : R'.filter (fun v ↦ v.1 = i) =
        ((R.filter fun v ↦ v.1 = i) \ (removed.filter fun v ↦ v.1 = i)) ∪
          (S.filter fun v ↦ v.1 = i) := by
      ext v
      simp only [R', mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨⟨hvR, hvrem⟩ | hvS, hvi⟩
        · exact Or.inl ⟨⟨hvR, hvi⟩, fun h ↦ hvrem h.1⟩
        · exact Or.inr ⟨hvS, hvi⟩
      · rintro (⟨⟨hvR, hvi⟩, hnot⟩ | ⟨hvS, hvi⟩)
        · exact ⟨Or.inl ⟨hvR, fun hrem ↦ hnot ⟨hrem, hvi⟩⟩, hvi⟩
        · exact ⟨Or.inr hvS, hvi⟩
    have hdisj : Disjoint
        ((R.filter fun v ↦ v.1 = i) \ (removed.filter fun v ↦ v.1 = i))
        (S.filter fun v ↦ v.1 = i) := by
      rw [disjoint_left]
      intro v hv₁ hv₂
      exact disjoint_left.mp (mem_rainbowMissing_iff.mp hS).1 (mem_filter.mp hv₂).1
        (mem_filter.mp (mem_sdiff.mp hv₁).1).1
    rw [hpart, card_union_of_disjoint hdisj,
      card_sdiff_of_subset (filter_subset_filter _ hrem_sub), hR i]
    by_cases hi : i ∈ S.image Sigma.fst
    · have hrem_eq : removed.filter (fun v ↦ v.1 = i) = pickInFiber n R i := by
        ext v
        simp only [mem_filter]
        refine ⟨fun ⟨hvrem, hvi⟩ ↦ ?_, fun hvp ↦ ?_⟩
        · rcases mem_biUnion.mp hvrem with ⟨j, _, hvj⟩
          have hji : j = i := (mem_pickInFiber_props hvj).2.symm.trans hvi
          exact hji ▸ hvj
        · exact ⟨mem_biUnion.mpr ⟨i, hi, hvp⟩, (mem_pickInFiber_props hvp).2⟩
      have hrem_card : #(removed.filter fun v ↦ v.1 = i) = 1 := by
        rw [hrem_eq]; exact card_pickInFiber_of_pos (hR i ▸ hr i)
      have hS_pos : 1 ≤ #(S.filter fun v ↦ v.1 = i) := by
        rcases mem_image.mp hi with ⟨s, hs, hsi⟩
        exact card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, hsi⟩⟩
      have hS_le : #(S.filter fun v ↦ v.1 = i) ≤ 1 := (mem_rainbowMissing_iff.mp hS).2.2 i
      have hri : 1 ≤ r i := hr i
      omega
    · have hrem_emp : removed.filter (fun v ↦ v.1 = i) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        rcases mem_filter.mp hv with ⟨hvrem, hvi⟩
        exact hi (hvi ▸ hrem_fst v hvrem)
      have hS_emp : S.filter (fun v ↦ v.1 = i) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        rcases mem_filter.mp hv with ⟨hvS, hvi⟩
        exact hi (hvi ▸ mem_image_of_mem Sigma.fst hvS)
      rw [hrem_emp, hS_emp, card_empty, Nat.sub_zero, Nat.add_zero]
  have hT_sub_R' : T ⊆ R' := by
    intro v hvT
    by_cases hvR : v ∈ R
    · refine mem_union_left S (mem_sdiff.mpr ⟨hvR, fun hvrem ↦ ?_⟩)
      rcases mem_image.mp (hrem_fst v hvrem) with ⟨s, hsS, hsv⟩
      rcases mem_sdiff.mp hsS with ⟨hsT, hsR⟩
      have hEq : s = v := (mem_edges_partiteComplete_iff_injOn.mp hTK).2 hsT hvT hsv
      exact hsR (hEq ▸ hvR)
    · exact mem_union_right (R \ removed) (mem_sdiff.mpr ⟨hvT, hvR⟩)
  refine ⟨R', hR'_fib, mem_induce_edges_iff.mpr ⟨hTK, hT_sub_R'⟩, fun E hE ↦ ?_⟩
  rcases mem_induce_edges_iff.mp hE with ⟨hEK, hER'⟩
  by_cases hEle : #(E \ R) ≤ k
  · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hEK, hEle⟩))
  · have hEsdiff_sub : E \ R ⊆ S := by
      intro v hv
      rcases mem_sdiff.mp hv with ⟨hvE, hvR⟩
      rcases mem_union.mp (hER' hvE) with hvRrem | hvS
      · exact absurd (mem_sdiff.mp hvRrem).1 hvR
      · exact hvS
    have hEcard_le : #(E \ R) ≤ #S := card_le_card hEsdiff_sub
    have hEsdiff : E \ R = S := eq_of_subset_of_card_le hEsdiff_sub (by omega)
    by_cases hEG : E ∈ (upperSatGraph q n R lam).edges
    · exact mem_insert_of_mem (upperSatGraph_edges_subset_layerGraph q n R lam k hEG)
    · have hElam : E = lam S := hEsdiff ▸ eq_lam_of_notMem_upperSatGraph hlam hEK hEG
      exact mem_insert.mpr (Or.inl (hElam.trans hTlam.symm))

/-- By induction on `k`, `upperSatGraph q n R lam` is directed weakly `K^q_r`-saturated in every
layer `layerGraph q n R lam k`. -/
theorem isDirectedSaturatedBetween_layerGraph {q d : ℕ} {n r : Fin d → ℕ}
    {R : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)}
    (hR : HasFiberSizes n R r) (hr : ∀ i, 1 ≤ r i)
    (hlam : ∀ S ∈ rainbowMissing q n R,
      lam S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧ S ⊆ lam S) (k : ℕ) :
    IsDirectedSaturatedBetween q n r (layerGraph q n R lam k) (upperSatGraph q n R lam) := by
  induction k with
  | zero => exact isDirectedSaturatedBetween_layerGraph_zero hR hlam
  | succ k ih => exact (isDirectedSaturatedBetween_layerGraph_succ hR hr hlam k).trans ih

/-- **Lemma `l:gubound` (saturation part, `arXiv:2109.03703`, Section 2)**: for any valid choice
of `λ(S) ∈ K^q_n[R ∪ S]` with `S ⊆ λ(S)`, the hypergraph `upperSatGraph q n R lam` is directed
weakly `K^q_r`-saturated in `K^q_n`. -/
theorem isDirectedWeaklySaturated_upperSatGraph {q d : ℕ} {n r : Fin d → ℕ}
    {R : Finset (PartiteVertex n)}
    {lam : Finset (PartiteVertex n) → Finset (PartiteVertex n)}
    (hR : HasFiberSizes n R r) (hr : ∀ i, 1 ≤ r i)
    (hlam : ∀ S ∈ rainbowMissing q n R,
      lam S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧ S ⊆ lam S) :
    IsDirectedWeaklySaturated q n r (upperSatGraph q n R lam) := by
  have h := isDirectedSaturatedBetween_layerGraph hR hr hlam q
  rwa [layerGraph_top] at h

/-- **Lemma `l:gubound` (`arXiv:2109.03703`, Section 2)**: for all `q ≤ d` and `1 ≤ r_i ≤ n_i`,
`w(K^q_n, K^q_r) ≤ ∑_{|I| = q} ∏_{i ∈ I} n_i - ∑_{|I| ≤ q} ∏_{i ∈ I} (n_i - r_i)`. -/
theorem wsatDirected_le_upper {q d : ℕ} (hq : q ≤ d) (n r : Fin d → ℕ)
    (hr : ∀ i, 1 ≤ r i) (hrn : ∀ i, r i ≤ n i) :
    wsatDirected q n r ≤ elemSymSum q n - powersetCardLeSum q fun i ↦ n i - r i := by
  obtain ⟨R, hR⟩ := exists_hasFiberSizes hrn
  have hlam : ∀ S ∈ rainbowMissing q n R,
      extendEdge q n R S ∈ ((partiteComplete q n).induce (R ∪ S)).edges ∧
        S ⊆ extendEdge q n R S :=
    fun S hS ↦ extendEdge_spec hq hR hr hS
  have hws : IsDirectedWeaklySaturated q n r (upperSatGraph q n R (extendEdge q n R)) :=
    isDirectedWeaklySaturated_upperSatGraph hR hr hlam
  have hcard : #(upperSatGraph q n R (extendEdge q n R)).edges =
      elemSymSum q n - powersetCardLeSum q fun i ↦ n i - r i :=
    card_edges_upperSatGraph hR hlam
  exact hcard ▸ wsatDirected_le_of_isDirectedWeaklySaturated hws

end LayeredSaturation

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `d = 3, q = 2, n = ![2, 2, 2], r = ![1, 2, 2]`: the canonical
subset `R` with fiber sizes `r` yields `#(rainbowMissing 2 n R) = 2`, and
`G = upperSatGraph 2 n R (extendEdge 2 n R)` is a `10`-edge directed weakly `K^2_{1,2,2}`-saturated
subhypergraph of `K^2_{2,2,2}` (which has `12` edges), witnessing `wsatDirected 2 n r ≤ 10`. -/
theorem exists_upperBound_witness :
    let n : Fin 3 → ℕ := ![2, 2, 2]
    let r : Fin 3 → ℕ := ![1, 2, 2]
    let R : Finset (PartiteVertex n) := univ.filter fun v ↦ v.2.1 < r v.1
    let G : UniformHypergraph 2 (PartiteVertex n) := upperSatGraph 2 n R (extendEdge 2 n R)
    HasFiberSizes n R r ∧
      #(rainbowMissing 2 n R) = 2 ∧
      IsDirectedWeaklySaturated 2 n r G ∧
      #G.edges = 10 ∧
      wsatDirected 2 n r ≤ 10 := by
  intro n r R G
  have hq : (2 : ℕ) ≤ 3 := by decide
  have hr : ∀ i : Fin 3, 1 ≤ r i := fun i ↦ by fin_cases i <;> decide
  have hR : HasFiberSizes n R r := fun i ↦ by fin_cases i <;> decide
  have hlam : ∀ S ∈ rainbowMissing 2 n R,
      extendEdge 2 n R S ∈ ((partiteComplete 2 n).induce (R ∪ S)).edges ∧
        S ⊆ extendEdge 2 n R S :=
    fun S hS ↦ extendEdge_spec hq hR hr hS
  have helem : elemSymSum 2 n = 12 := by rw [elemSymSum_def]; decide
  have hpow : powersetCardLeSum 2 (fun i ↦ n i - r i) = 2 := by
    rw [powersetCardLeSum_def]; decide
  have hrain : #(rainbowMissing 2 n R) = 2 := by rw [card_rainbowMissing hR, hpow]
  have hws : IsDirectedWeaklySaturated 2 n r G :=
    isDirectedWeaklySaturated_upperSatGraph hR hr hlam
  have hGcard : #G.edges = 10 := by
    rw [card_edges_upperSatGraph hR hlam, helem, hpow]
  exact ⟨hR, hrain, hws, hGcard, hGcard ▸ wsatDirected_le_of_isDirectedWeaklySaturated hws⟩

end Witness

end Papers.arxiv_2109_03703
