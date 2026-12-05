module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Walsh, "A New Matroid Lift
   Construction and an Application to Group-Labeled Graphs", arXiv:2104.08257,
   https://arxiv.org/abs/2104.08257, DOI: https://doi.org/10.37236/10372. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Quotient
public import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Matroid Lift Construction from Circuit Matroids

Formalization of Section 1 and Section 3 of Zach Walsh, *A New Matroid Lift Construction and an
Application to Group-Labeled Graphs* (`arXiv:2104.08257`), constructing a rank-`N.rank` lift
`M^N` of a finite matroid `M` from a matroid `N` on `{C | M.IsCircuit C}` satisfying condition
`(*)`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_08257.IsPerfectCircuitSet`, `SatisfiesCircuitClosure`,
  `project_satisfiesCircuitClosure`: perfect circuit collections, condition `(*)`, and
  Proposition `project N`.
* `Papers.arxiv_2104_08257.findPerfect_of_isBase`, `exists_isBase_of_isPerfectCircuitSet`,
  `findPerfect_iff`: Lemma `find perfect`.
* `Papers.arxiv_2104_08257.liftIndepSet`, `liftMatroid`, `liftMatroid_rk_eq`,
  `liftMatroid_rank_eq`, `liftMatroid_isLift`: Theorems `construction` and `main`.
* `Papers.arxiv_2104_08257.brylawski_theorem`, `liftMatroid_eq_elementaryLift_of_rank_eq_one`,
  `linearClassMatroid`, `liftMatroid_linearClassMatroid_eq_elementaryLift`: Brylawski's
  elementary lift theorem and rank-`1` equivalence.
-/

public section

open Set Matroid

namespace Papers.arxiv_2104_08257

section PerfectCircuits

variable {α : Type*} {M : Matroid α} {𝒞' : Set (Set α)}

/-- A collection `𝒞'` of circuits of `M` is *perfect* if `𝒞'` and `⋃₀ 𝒞'` are finite,
`(⋃₀ 𝒞').ncard = M.rk (⋃₀ 𝒞') + 𝒞'.ncard`, and no member lies in the union of the others. -/
@[expose]
def IsPerfectCircuitSet (M : Matroid α) (𝒞' : Set (Set α)) : Prop :=
  (∀ C ∈ 𝒞', M.IsCircuit C) ∧ 𝒞'.Finite ∧ (⋃₀ 𝒞').Finite ∧
    (⋃₀ 𝒞').ncard = M.rk (⋃₀ 𝒞') + 𝒞'.ncard ∧ ∀ C ∈ 𝒞', ¬ (C ⊆ ⋃₀ (𝒞' \ {C}))

/-- Unfolded characterization of `IsPerfectCircuitSet`. -/
lemma isPerfectCircuitSet_iff (M : Matroid α) (𝒞' : Set (Set α)) :
    IsPerfectCircuitSet M 𝒞' ↔ (∀ C ∈ 𝒞', M.IsCircuit C) ∧ 𝒞'.Finite ∧ (⋃₀ 𝒞').Finite ∧
      (⋃₀ 𝒞').ncard = M.rk (⋃₀ 𝒞') + 𝒞'.ncard ∧ ∀ C ∈ 𝒞', ¬ (C ⊆ ⋃₀ (𝒞' \ {C})) := Iff.rfl

/-- Every member of a perfect circuit collection of `M` is a circuit of `M`. -/
lemma IsPerfectCircuitSet.isCircuit (h : IsPerfectCircuitSet M 𝒞') {C : Set α} (hC : C ∈ 𝒞') :
    M.IsCircuit C := h.1 C hC

/-- A perfect circuit collection is finite. -/
lemma IsPerfectCircuitSet.finite (h : IsPerfectCircuitSet M 𝒞') : 𝒞'.Finite := h.2.1

/-- The union of a perfect circuit collection is finite. -/
lemma IsPerfectCircuitSet.sUnion_finite (h : IsPerfectCircuitSet M 𝒞') : (⋃₀ 𝒞').Finite := h.2.2.1

/-- Additive nullity identity `(⋃₀ 𝒞').ncard = M.rk (⋃₀ 𝒞') + 𝒞'.ncard`. -/
lemma IsPerfectCircuitSet.sUnion_ncard_eq (h : IsPerfectCircuitSet M 𝒞') :
    (⋃₀ 𝒞').ncard = M.rk (⋃₀ 𝒞') + 𝒞'.ncard := h.2.2.2.1

/-- Natural-number subtraction form `(⋃₀ 𝒞').ncard - M.rk (⋃₀ 𝒞') = 𝒞'.ncard`. -/
lemma IsPerfectCircuitSet.ncard_sub_rk_eq (h : IsPerfectCircuitSet M 𝒞') :
    (⋃₀ 𝒞').ncard - M.rk (⋃₀ 𝒞') = 𝒞'.ncard := by have := h.sUnion_ncard_eq; omega

/-- No circuit in a perfect circuit collection is contained in the union of the others. -/
lemma IsPerfectCircuitSet.not_subset_sUnion_sdiff (h : IsPerfectCircuitSet M 𝒞') {C : Set α}
    (hC : C ∈ 𝒞') : ¬ (C ⊆ ⋃₀ (𝒞' \ {C})) := h.2.2.2.2 C hC

/-- Characterization of `IsPerfectCircuitSet` using natural-number subtraction. -/
theorem isPerfectCircuitSet_iff_ncard_sub_rk (M : Matroid α) (𝒞' : Set (Set α)) :
    IsPerfectCircuitSet M 𝒞' ↔ (∀ C ∈ 𝒞', M.IsCircuit C) ∧ 𝒞'.Finite ∧ (⋃₀ 𝒞').Finite ∧
      (⋃₀ 𝒞').ncard - M.rk (⋃₀ 𝒞') = 𝒞'.ncard ∧ ∀ C ∈ 𝒞', ¬ (C ⊆ ⋃₀ (𝒞' \ {C})) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hUfin ↦ and_congr_left fun _ ↦ ?_
  have hrk : M.rk (⋃₀ 𝒞') ≤ (⋃₀ 𝒞').ncard := rk_le_ncard hUfin; omega

/-- A perfect circuit collection of `M ↾ X` (`X ⊆ M.E`) is also perfect in `M`. -/
lemma IsPerfectCircuitSet.of_restrict {X : Set α} (hX : X ⊆ M.E)
    (h : IsPerfectCircuitSet (M ↾ X) 𝒞') : IsPerfectCircuitSet M 𝒞' := by
  have hcirc : ∀ C ∈ 𝒞', M.IsCircuit C ∧ C ⊆ X := fun C hC ↦
    (M.restrict_isCircuit_iff hX).mp (h.isCircuit hC)
  refine ⟨fun C hC ↦ (hcirc C hC).1, h.finite, h.sUnion_finite, ?_,
    fun _ hC ↦ h.not_subset_sUnion_sdiff hC⟩
  have heq := h.sUnion_ncard_eq
  rwa [M.restrict_rk_eq (sUnion_subset fun C hC ↦ (hcirc C hC).2)] at heq

/-- Condition `(*)` on a matroid `N` with `N.E = {C | M.IsCircuit C}`: every circuit `C'` of `M`
contained in the union of a perfect circuit collection `𝒞'` lies in `N.closure 𝒞'`. -/
@[expose]
def SatisfiesCircuitClosure {α : Type*} (M : Matroid α) (N : Matroid (Set α)) : Prop :=
  N.E = {C | M.IsCircuit C} ∧ ∀ ⦃𝒞' : Set (Set α)⦄, IsPerfectCircuitSet M 𝒞' →
    ∀ ⦃C' : Set α⦄, M.IsCircuit C' → C' ⊆ ⋃₀ 𝒞' → C' ∈ N.closure 𝒞'

/-- Unfolded characterization of `SatisfiesCircuitClosure`. -/
lemma satisfiesCircuitClosure_iff {α : Type*} (M : Matroid α) (N : Matroid (Set α)) :
    SatisfiesCircuitClosure M N ↔ N.E = {C | M.IsCircuit C} ∧
      ∀ ⦃𝒞' : Set (Set α)⦄, IsPerfectCircuitSet M 𝒞' →
        ∀ ⦃C' : Set α⦄, M.IsCircuit C' → C' ⊆ ⋃₀ 𝒞' → C' ∈ N.closure 𝒞' := Iff.rfl

/-- Ground-set identity `N.E = {C | M.IsCircuit C}`. -/
lemma SatisfiesCircuitClosure.ground_eq {N : Matroid (Set α)} (hN : SatisfiesCircuitClosure M N) :
    N.E = {C | M.IsCircuit C} := hN.1

/-- Closure membership consequence of `SatisfiesCircuitClosure`. -/
lemma SatisfiesCircuitClosure.mem_closure {N : Matroid (Set α)} (hN : SatisfiesCircuitClosure M N)
    (h𝒞' : IsPerfectCircuitSet M 𝒞') {C' : Set α} (hC' : M.IsCircuit C') (hsub : C' ⊆ ⋃₀ 𝒞') :
    C' ∈ N.closure 𝒞' := hN.2 h𝒞' hC' hsub

/-- When `M` is finite and `SatisfiesCircuitClosure M N`, `N` is finite. -/
lemma SatisfiesCircuitClosure.finite [M.Finite] {N : Matroid (Set α)}
    (hN : SatisfiesCircuitClosure M N) : N.Finite :=
  ⟨hN.ground_eq ▸ M.ground_finite.powerset.subset fun _ hC ↦ hC.subset_ground⟩

/-- **Proposition `project N`**: if `SatisfiesCircuitClosure M N` and `N'.IsQuotient N`, then
`SatisfiesCircuitClosure M N'`. -/
theorem project_satisfiesCircuitClosure {N N' : Matroid (Set α)}
    (hN : SatisfiesCircuitClosure M N) (hq : N'.IsQuotient N) :
    SatisfiesCircuitClosure M N' :=
  ⟨hq.ground_eq.trans hN.ground_eq, fun _ h𝒞' _ hC' hsub ↦
    hq.closure_subset _ (hN.mem_closure h𝒞' hC' hsub)⟩

end PerfectCircuits

section FindPerfect

variable {α : Type*} {M : Matroid α}

private lemma fundCircuit_eq_of_isCircuit_subset_insert {B C : Set α} {e : α}
    (hB : M.Indep B) (heB : e ∉ B) (hC : M.IsCircuit C) (hCsub : C ⊆ insert e B) :
    C = M.fundCircuit e B := by
  have heC : e ∈ C := by_contra fun he ↦ hC.not_indep (hB.subset fun z hz ↦
    (mem_insert_iff.mp (hCsub hz)).resolve_left fun hze ↦ he (hze ▸ hz))
  have hdiff : C \ {e} ⊆ B := fun z hz ↦ (mem_insert_iff.mp (hCsub hz.1)).resolve_left hz.2
  have hecl : e ∈ M.closure B :=
    M.closure_subset_closure hdiff (hC.mem_closure_sdiff_singleton_of_mem heC)
  by_contra hne
  obtain ⟨C₀, hC₀sub, hC₀⟩ := hC.elimination (hB.fundCircuit_isCircuit hecl heB) hne e
  refine hC₀.not_indep (hB.subset fun z hz ↦ ?_)
  rcases (hC₀sub hz).1 with hz1 | hz2
  · exact (mem_insert_iff.mp (hCsub hz1)).resolve_left (hC₀sub hz).2
  · exact (mem_insert_iff.mp (M.fundCircuit_subset_insert e B hz2)).resolve_left (hC₀sub hz).2

private lemma exists_transversal_of_isPerfectCircuitSet {𝒞' : Set (Set α)}
    (h𝒞' : IsPerfectCircuitSet M 𝒞') :
    ∃ (T : Set α) (t : 𝒞' → α), T = range t ∧ Function.Injective t ∧ T.ncard = 𝒞'.ncard ∧
      T ⊆ ⋃₀ 𝒞' ∧ ∀ C : 𝒞', t C ∈ C.1 ∧ C.1 \ {t C} ⊆ (⋃₀ 𝒞') \ T := by
  have hex : ∀ C : 𝒞', ∃ x, x ∈ C.1 ∧ x ∉ ⋃₀ (𝒞' \ {C.1}) := fun C ↦ by_contra fun hnot ↦
    h𝒞'.not_subset_sUnion_sdiff C.2 fun x hx ↦ by_contra fun hxU ↦ hnot ⟨x, hx, hxU⟩
  let t : 𝒞' → α := fun C ↦ (hex C).choose
  have ht_mem : ∀ C : 𝒞', t C ∈ C.1 := fun C ↦ (hex C).choose_spec.1
  have ht_not : ∀ C : 𝒞', t C ∉ ⋃₀ (𝒞' \ {C.1}) := fun C ↦ (hex C).choose_spec.2
  have hinj : Function.Injective t := fun C₁ C₂ heq ↦ by_contra fun hne ↦
    ht_not C₂ (heq ▸ mem_sUnion.mpr ⟨C₁.1, ⟨C₁.2, fun h ↦ hne (Subtype.ext h)⟩, ht_mem C₁⟩)
  have : Finite 𝒞' := h𝒞'.finite.to_subtype
  have hT_card : (range t).ncard = 𝒞'.ncard := by
    rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_coe_set_eq]
  refine ⟨range t, t, rfl, hinj, hT_card, ?_, fun C ↦ ⟨ht_mem C, fun x ⟨hxC, hxt⟩ ↦ ?_⟩⟩
  · rintro _ ⟨C, rfl⟩; exact mem_sUnion.mpr ⟨C.1, C.2, ht_mem C⟩
  · refine ⟨mem_sUnion.mpr ⟨C.1, C.2, hxC⟩, ?_⟩; rintro ⟨C', rfl⟩
    by_cases hCC' : C' = C
    · exact hxt (congrArg t hCC')
    · exact ht_not C' (mem_sUnion.mpr ⟨C.1, ⟨C.2, fun h ↦ hCC' (Subtype.ext h.symm)⟩, hxC⟩)

/-- **Lemma `find perfect` (forward)**: for finite `M` and a basis `B`,
`{M.fundCircuit e B | e ∈ M.E \ B}` is a perfect circuit collection of cardinality
`M.E.ncard - M.rank`. -/
theorem findPerfect_of_isBase [M.Finite] {B : Set α} (hB : M.IsBase B) :
    let 𝒞' : Set (Set α) := (fun e ↦ M.fundCircuit e B) '' (M.E \ B)
    IsPerfectCircuitSet M 𝒞' ∧ 𝒞'.ncard = M.E.ncard - M.rank ∧
      M.E.ncard = M.rank + 𝒞'.ncard := by
  intro 𝒞'
  have hmem_iff : ∀ {e x : α}, e ∈ M.E \ B → x ∈ M.E \ B →
      (x ∈ M.fundCircuit e B ↔ x = e) := fun _ hx ↦
    ⟨fun hm ↦ (mem_insert_iff.mp (M.fundCircuit_subset_insert _ B hm)).resolve_right hx.2,
      fun h ↦ h ▸ M.mem_fundCircuit _ B⟩
  have hinj : InjOn (fun e ↦ M.fundCircuit e B) (M.E \ B) := fun e₁ he₁ e₂ he₂ heq ↦ by
    dsimp only at heq; exact (hmem_iff he₂ he₁).mp (heq ▸ M.mem_fundCircuit e₁ B)
  have hB_card : B.ncard = M.rank := by
    rw [← rk_ground, ← hB.closure_eq, M.rk_closure_eq, hB.indep.rk_eq_ncard]
  have hEB_add := ncard_sdiff_add_ncard_of_subset hB.subset_ground M.ground_finite
  have hcirc : ∀ C ∈ 𝒞', M.IsCircuit C := by
    rintro _ ⟨e, he, rfl⟩; exact hB.fundCircuit_isCircuit he.1 he.2
  let U : Set α := ⋃₀ 𝒞'
  have hU_sub : U ⊆ M.E := sUnion_subset fun C hC ↦ (hcirc C hC).subset_ground
  have hU_fin : U.Finite := M.ground_finite.subset hU_sub
  have hU_sdiff : U \ B = M.E \ B := Subset.antisymm
    (fun x ⟨hxU, hxB⟩ ↦ by
      obtain ⟨_, ⟨e, he, rfl⟩, hxe⟩ := mem_sUnion.mp hxU
      exact (mem_insert_iff.mp (M.fundCircuit_subset_insert e B hxe)).resolve_right hxB ▸ he)
    (fun e he ↦ ⟨mem_sUnion.mpr ⟨M.fundCircuit e B, ⟨e, he, rfl⟩, M.mem_fundCircuit e B⟩, he.2⟩)
  have hbasis_UB : M.IsBasis (U ∩ B) U := by
    refine (hB.indep.inter_left U).isBasis_of_subset_of_subset_closure inter_subset_left
      fun x hxU ↦ ?_
    by_cases hxB : x ∈ B
    · exact M.mem_closure_of_mem' ⟨hxU, hxB⟩ (hU_sub hxU)
    · have hxEB : x ∈ M.E \ B := hU_sdiff ▸ ⟨hxU, hxB⟩
      have hCx_sub : M.fundCircuit x B ⊆ U := subset_sUnion_of_mem ⟨x, hxEB, rfl⟩
      have hdiff_sub : M.fundCircuit x B \ {x} ⊆ U ∩ B := fun z ⟨hzC, hzx⟩ ↦
        ⟨hCx_sub hzC, (mem_insert_iff.mp (M.fundCircuit_subset_insert x B hzC)).resolve_left hzx⟩
      exact M.closure_subset_closure hdiff_sub
        ((hB.fundCircuit_isCircuit hxEB.1 hxEB.2).mem_closure_sdiff_singleton_of_mem
          (M.mem_fundCircuit x B))
  have hU_card : U.ncard = M.rk U + 𝒞'.ncard := by
    have hpart := ncard_inter_add_ncard_sdiff_eq_ncard U B hU_fin
    rw [hU_sdiff, ← hinj.ncard_image, ← hbasis_UB.rk_eq_ncard] at hpart; exact hpart.symm
  refine ⟨⟨hcirc, M.ground_finite.sdiff.image _, hU_fin, hU_card, ?_⟩,
    by rw [hinj.ncard_image]; omega, by rw [hinj.ncard_image]; omega⟩
  rintro _ ⟨e, he, rfl⟩ hsub
  obtain ⟨_, ⟨⟨e₁, he₁, rfl⟩, hne⟩, heC₁⟩ := mem_sUnion.mp (hsub (M.mem_fundCircuit e B))
  exact hne (congrArg (fun z ↦ M.fundCircuit z B) ((hmem_iff he₁ he).mp heC₁).symm)

/-- **Lemma `find perfect` (converse)**: every perfect circuit collection `𝒞'` of finite `M` with
`M.E.ncard = M.rank + 𝒞'.ncard` is the set of fundamental circuits of some basis `B`. -/
theorem exists_isBase_of_isPerfectCircuitSet [M.Finite] {𝒞' : Set (Set α)}
    (h𝒞' : IsPerfectCircuitSet M 𝒞') (hcard : M.E.ncard = M.rank + 𝒞'.ncard) :
    ∃ B, M.IsBase B ∧ 𝒞' = (fun e ↦ M.fundCircuit e B) '' (M.E \ B) := by
  obtain ⟨_, t, rfl, _, hT_card, hT_subU, ht_prop⟩ := exists_transversal_of_isPerfectCircuitSet h𝒞'
  have hT_subE : range t ⊆ M.E :=
    hT_subU.trans (sUnion_subset fun C hC ↦ (h𝒞'.isCircuit hC).subset_ground)
  let B : Set α := M.E \ range t
  have hB_card : B.ncard = M.rank := by
    have hadd := ncard_sdiff_add_ncard_of_subset hT_subE M.ground_finite; dsimp only [B]; omega
  have hT_cl : range t ⊆ M.closure B := by
    rintro _ ⟨C, rfl⟩
    have hdiff : C.1 \ {t C} ⊆ B := fun x hx ↦
      ⟨(h𝒞'.isCircuit C.2).subset_ground hx.1, ((ht_prop C).2 hx).2⟩
    exact M.closure_subset_closure hdiff
      ((h𝒞'.isCircuit C.2).mem_closure_sdiff_singleton_of_mem (ht_prop C).1)
  have hB_span : M.Spanning B := ⟨Subset.antisymm (M.closure_subset_ground B) fun x hxE ↦
    by_cases (fun hxT : x ∈ range t ↦ hT_cl hxT) fun hxT ↦ M.mem_closure_of_mem' ⟨hxE, hxT⟩ hxE,
    sdiff_subset⟩
  have hB_ind : M.Indep B := by
    obtain ⟨J, hJ⟩ := M.exists_isBasis B
    have hrk_B : M.rk B = B.ncard := by
      rw [← M.rk_closure_eq B, hB_span.closure_eq, rk_ground, hB_card]
    exact (eq_of_subset_of_ncard_le hJ.subset
      (by rw [← hJ.rk_eq_ncard, hrk_B]) M.ground_finite.sdiff) ▸ hJ.indep
  have hC_eq : ∀ C : 𝒞', C.1 = M.fundCircuit (t C) B := fun C ↦
    fundCircuit_eq_of_isCircuit_subset_insert hB_ind (fun h ↦ h.2 ⟨C, rfl⟩)
      (h𝒞'.isCircuit C.2) fun x hxC ↦ by_cases (fun hxt : x = t C ↦ Or.inl hxt) fun hxt ↦
        Or.inr ⟨(h𝒞'.isCircuit C.2).subset_ground hxC, ((ht_prop C).2 ⟨hxC, hxt⟩).2⟩
  refine ⟨B, hB_ind.isBase_of_spanning hB_span, ?_⟩
  rw [sdiff_sdiff_eq_self hT_subE]
  exact Subset.antisymm (fun C hC ↦ ⟨t ⟨C, hC⟩, ⟨⟨C, hC⟩, rfl⟩, (hC_eq ⟨C, hC⟩).symm⟩)
    (by rintro _ ⟨_, ⟨C, rfl⟩, rfl⟩; dsimp only; rw [← hC_eq C]; exact C.2)

/-- Natural-number subtraction form of `exists_isBase_of_isPerfectCircuitSet`. -/
theorem exists_isBase_of_isPerfectCircuitSet_of_ncard_eq_sub [M.Finite] {𝒞' : Set (Set α)}
    (h𝒞' : IsPerfectCircuitSet M 𝒞') (hcard : 𝒞'.ncard = M.E.ncard - M.rank) :
    ∃ B, M.IsBase B ∧ 𝒞' = (fun e ↦ M.fundCircuit e B) '' (M.E \ B) := by
  have hrk : M.rank ≤ M.E.ncard := by rw [← rk_ground]; exact rk_le_ncard M.ground_finite
  exact exists_isBase_of_isPerfectCircuitSet h𝒞' (by omega)

/-- **Lemma `find perfect`**: for finite `M`, `𝒞'` is perfect of cardinality `M.E.ncard - M.rank`
if and only if `𝒞'` is the set of fundamental circuits of `M` for some basis `B`. -/
theorem findPerfect_iff [M.Finite] (𝒞' : Set (Set α)) :
    (IsPerfectCircuitSet M 𝒞' ∧ 𝒞'.ncard = M.E.ncard - M.rank) ↔
      ∃ B, M.IsBase B ∧ 𝒞' = (fun e ↦ M.fundCircuit e B) '' (M.E \ B) :=
  ⟨fun ⟨h𝒞', hcard⟩ ↦ exists_isBase_of_isPerfectCircuitSet_of_ncard_eq_sub h𝒞' hcard,
    fun ⟨_, hB, hEq⟩ ↦ hEq ▸ ⟨(findPerfect_of_isBase hB).1, (findPerfect_of_isBase hB).2.1⟩⟩

end FindPerfect

section LiftConstruction

variable {α : Type*} {M : Matroid α} {N : Matroid (Set α)}

private lemma restrict_rank_eq_rk (M : Matroid α) (X : Set α) : (M ↾ X).rank = M.rk X := by
  rw [← rk_ground, restrict_ground_eq, M.restrict_rk_eq Subset.rfl]

private lemma circuit_rk_eq_ncard_sub_one {C : Set α} (hC : M.IsCircuit C) :
    M.rk C = C.ncard - 1 := by
  obtain ⟨e, he⟩ := hC.nonempty
  rw [← M.rk_closure_eq C, ← hC.closure_sdiff_singleton_eq e, M.rk_closure_eq,
    (hC.sdiff_singleton_indep he).rk_eq_ncard, ncard_sdiff_singleton_of_mem he]

private lemma sdiff_singleton_ncard_add_one {S : Set α} {e : α} (he : e ∈ S) (hS : S.Finite) :
    (S \ {e}).ncard + 1 = S.ncard := by
  have h := ncard_insert_of_notMem (fun hm : e ∈ S \ {e} ↦ hm.2 rfl) hS.sdiff
  rw [insert_sdiff_singleton, insert_eq_of_mem he] at h; exact h.symm

private lemma restrict_isBase_rk_eq {X B : Set α} (hB : (M ↾ X).IsBase B) :
    M.rk X = B.ncard := by
  calc M.rk X = (M ↾ X).rk (M ↾ X).E := by rw [restrict_ground_eq, M.restrict_rk_eq Subset.rfl]
    _ = B.ncard := by rw [← hB.closure_eq, (M ↾ X).rk_closure_eq, hB.indep.rk_eq_ncard]

private lemma subset_closure_of_restrict_isBase {X B : Set α} (hX : X ⊆ M.E)
    (hB : (M ↾ X).IsBase B) : X ⊆ M.closure B := by
  have hcl := hB.spanning.closure_eq; have hBX : B ⊆ X := hB.subset_ground
  rw [M.restrict_closure_eq hBX hX, restrict_ground_eq] at hcl; exact fun z hz ↦ (hcl ▸ hz).1

/-- Candidate independent sets `ℐ` of `M^N` (Theorem `construction`): subsets `X ⊆ M.E` admitting
an `N`-independent collection `𝒞'` of `X.ncard - M.rk X` circuits of `M ↾ X`. -/
@[expose]
def liftIndepSet (M : Matroid α) (N : Matroid (Set α)) (X : Set α) : Prop :=
  X ⊆ M.E ∧ ∃ 𝒞' : Set (Set α),
    (∀ C ∈ 𝒞', (M ↾ X).IsCircuit C) ∧ N.Indep 𝒞' ∧ X.ncard = M.rk X + 𝒞'.ncard

/-- Unfolded characterization of `liftIndepSet`. -/
lemma liftIndepSet_iff (M : Matroid α) (N : Matroid (Set α)) (X : Set α) :
    liftIndepSet M N X ↔ X ⊆ M.E ∧ ∃ 𝒞' : Set (Set α),
      (∀ C ∈ 𝒞', (M ↾ X).IsCircuit C) ∧ N.Indep 𝒞' ∧ X.ncard = M.rk X + 𝒞'.ncard := Iff.rfl

/-- **Claim `perfects` (part 1)**: for finite `M`, `SatisfiesCircuitClosure M N`, `X ⊆ M.E`, and
a perfect collection `𝒞'` of `X.ncard - M.rk X` circuits of `M ↾ X`, every circuit of `M ↾ X`
lies in `N.closure 𝒞'`. -/
theorem circuits_subset_closure_of_isPerfectCircuitSet [M.Finite]
    (hN : SatisfiesCircuitClosure M N) {X : Set α} (hX : X ⊆ M.E) {𝒞' : Set (Set α)}
    (h𝒞' : IsPerfectCircuitSet (M ↾ X) 𝒞') (hcard : X.ncard = M.rk X + 𝒞'.ncard) :
    {C | (M ↾ X).IsCircuit C} ⊆ N.closure 𝒞' := by
  have hXfin : X.Finite := M.ground_finite.subset hX
  have h𝒞'_M : IsPerfectCircuitSet M 𝒞' := h𝒞'.of_restrict hX
  let U : Set α := ⋃₀ 𝒞'
  have hU_sub : U ⊆ X :=
    sUnion_subset fun C hC ↦ ((M.restrict_isCircuit_iff hX).mp (h𝒞'.isCircuit hC)).2
  have hU_card : U.ncard = M.rk U + 𝒞'.ncard := h𝒞'_M.sUnion_ncard_eq
  intro C hCX; obtain ⟨hCM, hCsubX⟩ := (M.restrict_isCircuit_iff hX).mp hCX
  suffices hCU : C ⊆ U from hN.mem_closure h𝒞'_M hCM hCU
  by_contra hnot_sub; obtain ⟨e, heC, heU⟩ := not_subset.mp hnot_sub
  let U' : Set α := C ∪ U; have hU'_sub : U' ⊆ X := union_subset hCsubX hU_sub
  have heU' : e ∈ U' := Or.inl heC
  have hU_sub_sdiff : U ⊆ U' \ {e} := fun z hz ↦ ⟨Or.inr hz, fun hze ↦ heU (hze ▸ hz)⟩
  have hCdiff_sub : C \ {e} ⊆ U' \ {e} := fun z hz ↦ ⟨Or.inl hz.1, hz.2⟩
  have he_cl : e ∈ M.closure (U' \ {e}) :=
    M.closure_subset_closure hCdiff_sub (hCM.mem_closure_sdiff_singleton_of_mem heC)
  have hrk_U' : M.rk U' = M.rk (U' \ {e}) := by
    have h :=
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set (U' \ {e})) (hX (hU'_sub heU'))).mp he_cl
    rwa [insert_sdiff_singleton, insert_eq_of_mem heU'] at h
  have hmono₁ := (isMatroidRankOn_rk M).le_add_ncard_sdiff hU_sub_sdiff
    (sdiff_subset.trans (hU'_sub.trans hX)) ((hXfin.subset hU'_sub).sdiff.sdiff)
  have hmono₂ := (isMatroidRankOn_rk M).le_add_ncard_sdiff hU'_sub hX hXfin.sdiff
  have hc₁ := ncard_sdiff_add_ncard_of_subset hU_sub_sdiff (hXfin.subset hU'_sub).sdiff
  have hc₂ := sdiff_singleton_ncard_add_one heU' (hXfin.subset hU'_sub)
  have hc₃ := ncard_sdiff_add_ncard_of_subset hU'_sub hXfin; omega

/-- **Claim `perfects` (part 2)**: if `liftIndepSet M N X` holds, then every perfect collection
`𝒞'` of `X.ncard - M.rk X` circuits of `M ↾ X` is independent in `N`. -/
theorem indep_of_isPerfectCircuitSet_of_liftIndepSet [M.Finite]
    (hN : SatisfiesCircuitClosure M N) {X : Set α} (hX : X ⊆ M.E) {𝒞' : Set (Set α)}
    (h𝒞' : IsPerfectCircuitSet (M ↾ X) 𝒞') (hcard : X.ncard = M.rk X + 𝒞'.ncard)
    (hXind : liftIndepSet M N X) : N.Indep 𝒞' := by
  have : N.Finite := hN.finite; obtain ⟨_, 𝒞₀, h𝒞₀_circ, h𝒞₀_ind, h𝒞₀_card⟩ := hXind
  have hcl : 𝒞₀ ⊆ N.closure 𝒞' :=
    (show 𝒞₀ ⊆ {C | (M ↾ X).IsCircuit C} from fun C hC ↦ h𝒞₀_circ C hC).trans
      (circuits_subset_closure_of_isPerfectCircuitSet hN hX h𝒞' hcard)
  have h𝒞'_E : 𝒞' ⊆ N.E := hN.ground_eq ▸ fun C hC ↦ (h𝒞'.of_restrict hX).isCircuit hC
  have hrk_le : 𝒞'.ncard ≤ N.rk 𝒞' := by
    calc 𝒞'.ncard = 𝒞₀.ncard := by omega
      _ = N.rk 𝒞₀ := h𝒞₀_ind.rk_eq_ncard.symm
      _ ≤ N.rk (N.closure 𝒞') := N.rk_mono hcl
      _ = N.rk 𝒞' := N.rk_closure_eq 𝒞'
  obtain ⟨𝒥, h𝒥⟩ := N.exists_isBasis 𝒞' h𝒞'_E
  exact (eq_of_subset_of_ncard_le h𝒥.subset
    (by rw [← h𝒥.rk_eq_ncard]; exact hrk_le) (N.ground_finite.subset h𝒞'_E)) ▸ h𝒥.indep

/-- The empty set satisfies `liftIndepSet M N ∅`. -/
lemma liftIndepSet_empty (M : Matroid α) (N : Matroid (Set α)) : liftIndepSet M N ∅ :=
  ⟨empty_subset M.E, ∅, fun _ h ↦ h.elim, N.empty_indep, by simp⟩

private lemma liftIndepSet.sdiff_singleton [M.Finite] (hN : SatisfiesCircuitClosure M N)
    {Y : Set α} (hY : liftIndepSet M N Y) {e : α} (heY : e ∈ Y) :
    liftIndepSet M N (Y \ {e}) := by
  obtain ⟨hYE, 𝒞₀, h𝒞₀_circ, h𝒞₀_ind, h𝒞₀_card⟩ := hY
  let X : Set α := Y \ {e}; have hXE : X ⊆ M.E := sdiff_subset.trans hYE
  have hYfin : Y.Finite := M.ground_finite.subset hYE
  have hY_ins : insert e X = Y := by rw [insert_sdiff_singleton, insert_eq_of_mem heY]
  have hY_card : X.ncard + 1 = Y.ncard := sdiff_singleton_ncard_add_one heY hYfin
  by_cases hecl : e ∈ M.closure X
  · obtain ⟨B, hB⟩ := (M ↾ X).exists_isBase; have hBX : B ⊆ X := hB.subset_ground
    have hXcl : X ⊆ M.closure B := subset_closure_of_restrict_isBase hXE hB
    have hB_spanY : (M ↾ Y).Spanning B := by
      refine ⟨Subset.antisymm ((M ↾ Y).closure_subset_ground B) fun z hz ↦ ?_,
        hBX.trans sdiff_subset⟩
      rw [restrict_ground_eq] at hz; rw [M.restrict_closure_eq (hBX.trans sdiff_subset) hYE]
      refine ⟨?_, hz⟩; rw [← hY_ins] at hz
      rcases hz with rfl | hzX
      · exact M.closure_subset_closure_of_subset_closure hXcl hecl
      · exact hXcl hzX
    have hBY : (M ↾ Y).IsBase B :=
      (M.restrict_indep_iff.mpr
        ⟨(M.restrict_indep_iff.mp hB.indep).1, hBX.trans sdiff_subset⟩).isBase_of_spanning hB_spanY
    have hrk_X := restrict_isBase_rk_eq hB; have hrk_Y := restrict_isBase_rk_eq hBY
    let 𝒞' : Set (Set α) := (fun e' ↦ (M ↾ Y).fundCircuit e' B) '' (Y \ B)
    have : (M ↾ Y).Finite := ⟨hYfin⟩; obtain ⟨h𝒞'_perf, _, h𝒞'_card⟩ := findPerfect_of_isBase hBY
    rw [restrict_ground_eq, restrict_rank_eq_rk] at h𝒞'_card; rw [restrict_ground_eq] at h𝒞'_perf
    have h𝒞'_ind : N.Indep 𝒞' := indep_of_isPerfectCircuitSet_of_liftIndepSet hN hYE h𝒞'_perf
      h𝒞'_card ⟨hYE, 𝒞₀, h𝒞₀_circ, h𝒞₀_ind, h𝒞₀_card⟩
    let Ce : Set α := (M ↾ Y).fundCircuit e B
    have hCe_mem : Ce ∈ 𝒞' := ⟨e, ⟨heY, fun heB ↦ (hBX heB).2 rfl⟩, rfl⟩
    refine ⟨hXE, 𝒞' \ {Ce}, ?_, h𝒞'_ind.subset sdiff_subset, ?_⟩
    · rintro _ ⟨⟨e', he', rfl⟩, hne⟩
      have he'X : e' ∈ X := ⟨he'.1, fun h ↦ hne (congrArg (fun z ↦ (M ↾ Y).fundCircuit z B) h)⟩
      rw [M.restrict_isCircuit_iff hXE]
      exact ⟨((M.restrict_isCircuit_iff hYE).mp (hBY.fundCircuit_isCircuit he'.1 he'.2)).1,
        ((M ↾ Y).fundCircuit_subset_insert e' B).trans (insert_subset he'X hBX)⟩
    · have := sdiff_singleton_ncard_add_one hCe_mem h𝒞'_perf.finite; dsimp only [𝒞', X] at *; omega
  · have hrk_Y : M.rk Y = M.rk X + 1 := by
      have h1 := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set X) (hYE heY)).not.mp hecl
      have h2 := rk_insert_le (M.isRkFinite_set X) e
      have h3 := M.rk_mono (subset_insert e X); rw [hY_ins] at h1 h2 h3; omega
    have hrk_X_le : M.rk X ≤ X.ncard := rk_le_ncard hYfin.sdiff
    refine ⟨hXE, 𝒞₀, fun C hC ↦ ?_, h𝒞₀_ind, ?_⟩
    · obtain ⟨hCM, hCY⟩ := (M.restrict_isCircuit_iff hYE).mp (h𝒞₀_circ C hC)
      have hdiff : C \ {e} ⊆ X := fun z hz ↦ ⟨hCY hz.1, hz.2⟩
      rw [M.restrict_isCircuit_iff hXE]; refine ⟨hCM, fun x hxC ↦ ⟨hCY hxC, fun hxe ↦ hecl ?_⟩⟩
      subst hxe; exact M.closure_subset_closure hdiff (hCM.mem_closure_sdiff_singleton_of_mem hxC)
    · dsimp only [X] at *; omega

/-- Hereditary (downward-closed) property of `liftIndepSet`. -/
theorem liftIndepSet.subset [M.Finite] (hN : SatisfiesCircuitClosure M N)
    {X Y : Set α} (hY : liftIndepSet M N Y) (hXY : X ⊆ Y) : liftIndepSet M N X := by
  have hDfin : (Y \ X).Finite := (M.ground_finite.subset hY.1).sdiff
  suffices h : ∀ D : Set α, D.Finite → ∀ ⦃Y' : Set α⦄, liftIndepSet M N Y' → D ⊆ Y' →
      liftIndepSet M N (Y' \ D) by
    simpa [sdiff_sdiff_eq_self hXY] using h (Y \ X) hDfin hY sdiff_subset
  intro D hD
  induction D, hD using Set.Finite.induction_on with
  | empty => intro Y' hY' _; simpa using hY'
  | @insert a s has _ ih =>
    intro Y' hY' haY'; have hstep := ih hY' ((subset_insert a s).trans haY')
    have hsdiff_eq : Y' \ insert a s = (Y' \ s) \ {a} := by
      ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
    rw [hsdiff_eq]; exact hstep.sdiff_singleton hN ⟨haY' (mem_insert a s), has⟩

/-- **Claim `axiom2`**: augmentation property for `liftIndepSet`. -/
theorem liftIndepSet_augment [M.Finite] (hN : SatisfiesCircuitClosure M N)
    {I₁ I₂ : Set α} (hI₁ : liftIndepSet M N I₁) (hI₂ : liftIndepSet M N I₂)
    (hlt : I₁.ncard < I₂.ncard) : ∃ e ∈ I₂ \ I₁, liftIndepSet M N (insert e I₁) := by
  have : N.Finite := hN.finite; by_contra! hno
  have hI₁E : I₁ ⊆ M.E := hI₁.1; have hI₂E : I₂ ⊆ M.E := hI₂.1
  have hI₁fin : I₁.Finite := M.ground_finite.subset hI₁E
  have hI₂_cl : I₂ ⊆ M.closure I₁ := by
    intro e heI₂; by_contra hecl
    have heI₁ : e ∉ I₁ := fun h ↦ hecl (M.mem_closure_of_mem' h (hI₁E h))
    have hinsE : insert e I₁ ⊆ M.E := insert_subset (hI₂E heI₂) hI₁E
    have hrk_ins : M.rk (insert e I₁) = M.rk I₁ + 1 := by
      have h1 := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set I₁) (hI₂E heI₂)).not.mp hecl
      have h2 := rk_insert_le (M.isRkFinite_set I₁) e
      have h3 := M.rk_mono (subset_insert e I₁); omega
    obtain ⟨_, 𝒞₁', h𝒞₁'_circ, h𝒞₁'_ind, h𝒞₁'_card⟩ := hI₁
    refine hno e ⟨heI₂, heI₁⟩ ⟨hinsE, 𝒞₁', fun C hC ↦ ?_, h𝒞₁'_ind, ?_⟩
    · obtain ⟨hCM, hCI₁⟩ := (M.restrict_isCircuit_iff hI₁E).mp (h𝒞₁'_circ C hC)
      exact (M.restrict_isCircuit_iff hinsE).mpr ⟨hCM, hCI₁.trans (subset_insert e I₁)⟩
    · rw [ncard_insert_of_notMem heI₁ hI₁fin]; omega
  have hU_sub : I₁ ∪ I₂ ⊆ M.E := union_subset hI₁E hI₂E
  have hU_cl : I₁ ∪ I₂ ⊆ M.closure I₁ := union_subset (M.subset_closure I₁ hI₁E) hI₂_cl
  have hrk_U : M.rk (I₁ ∪ I₂) = M.rk I₁ := le_antisymm
    ((M.rk_mono hU_cl).trans_eq (M.rk_closure_eq I₁)) (M.rk_mono subset_union_left)
  have hrk_I₂_le : M.rk I₂ ≤ M.rk I₁ := hrk_U ▸ M.rk_mono subset_union_right
  obtain ⟨B, hB⟩ := (M ↾ I₁).exists_isBase; have hBI₁ : B ⊆ I₁ := hB.subset_ground
  have hB_U : (M ↾ (I₁ ∪ I₂)).IsBase B := by
    refine (M.restrict_indep_iff.mpr
      ⟨(M.restrict_indep_iff.mp hB.indep).1, hBI₁.trans subset_union_left⟩).isBase_of_spanning ?_
    refine ⟨Subset.antisymm ((M ↾ (I₁ ∪ I₂)).closure_subset_ground B) fun z hz ↦ ?_,
      hBI₁.trans subset_union_left⟩
    rw [restrict_ground_eq] at hz; rw [M.restrict_closure_eq (hBI₁.trans subset_union_left) hU_sub]
    exact ⟨M.closure_subset_closure_of_subset_closure
      (subset_closure_of_restrict_isBase hI₁E hB) (hU_cl hz), hz⟩
  let Cfun : α → Set α := fun e ↦ (M ↾ (I₁ ∪ I₂)).fundCircuit e B
  let 𝒞₁ : Set (Set α) := Cfun '' (I₁ \ B); let 𝒞₂ : Set (Set α) := Cfun '' (I₂ \ I₁)
  have hCfun_eq : ∀ e ∈ I₁ \ B, (M ↾ I₁).fundCircuit e B = Cfun e := by
    intro e he; symm
    have hfcM := ((M.restrict_isCircuit_iff hU_sub).mp
      (hB_U.fundCircuit_isCircuit (subset_union_left he.1) he.2)).1
    have hfc_sub : Cfun e ⊆ insert e B := (M ↾ (I₁ ∪ I₂)).fundCircuit_subset_insert e B
    exact @fundCircuit_eq_of_isCircuit_subset_insert _ (M ↾ I₁) B (Cfun e) e hB.indep he.2
      ((M.restrict_isCircuit_iff hI₁E).mpr ⟨hfcM, hfc_sub.trans (insert_subset he.1 hBI₁)⟩) hfc_sub
  have h𝒞₁_eq : 𝒞₁ = (fun e ↦ (M ↾ I₁).fundCircuit e B) '' (I₁ \ B) := by
    ext C; simp only [𝒞₁, mem_image]
    exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, (hCfun_eq e he).trans h⟩,
      fun ⟨e, he, h⟩ ↦ ⟨e, he, (hCfun_eq e he).symm.trans h⟩⟩
  have hUnion_sdiff : (I₁ ∪ I₂) \ B = (I₁ \ B) ∪ (I₂ \ I₁) := by
    ext z; simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨hz, hzB⟩ ↦ hz.elim (fun h1 ↦ Or.inl ⟨h1, hzB⟩)
        (fun h2 ↦ by_cases (fun h1 : z ∈ I₁ ↦ Or.inl ⟨h1, hzB⟩) fun h1 ↦ Or.inr ⟨h2, h1⟩),
      fun h ↦ h.elim (fun ⟨h1, hzB⟩ ↦ ⟨Or.inl h1, hzB⟩)
        fun ⟨h2, h1⟩ ↦ ⟨Or.inr h2, fun hzB ↦ h1 (hBI₁ hzB)⟩⟩
  have h𝒞₁₂_eq : 𝒞₁ ∪ 𝒞₂ = Cfun '' ((I₁ ∪ I₂) \ B) := by rw [hUnion_sdiff, image_union]
  have : (M ↾ I₁).Finite := ⟨hI₁fin⟩
  have : (M ↾ (I₁ ∪ I₂)).Finite := ⟨hI₁fin.union (M.ground_finite.subset hI₂E)⟩
  obtain ⟨h𝒞₁_perf, _, h𝒞₁_card⟩ := findPerfect_of_isBase hB
  rw [restrict_ground_eq, restrict_rank_eq_rk, ← h𝒞₁_eq] at h𝒞₁_card
  rw [restrict_ground_eq, ← h𝒞₁_eq] at h𝒞₁_perf
  obtain ⟨h𝒞₁₂_perf, _, h𝒞₁₂_card⟩ := findPerfect_of_isBase hB_U
  rw [restrict_ground_eq, restrict_rank_eq_rk, ← h𝒞₁₂_eq] at h𝒞₁₂_card
  rw [restrict_ground_eq, ← h𝒞₁₂_eq] at h𝒞₁₂_perf
  have h𝒞₁_ind : N.Indep 𝒞₁ :=
    indep_of_isPerfectCircuitSet_of_liftIndepSet hN hI₁E h𝒞₁_perf h𝒞₁_card hI₁
  have hcl_I₂ : {C | (M ↾ I₂).IsCircuit C} ⊆ N.closure (𝒞₁ ∪ 𝒞₂) := by
    intro C hCI₂; obtain ⟨hCM, hCsubI₂⟩ := (M.restrict_isCircuit_iff hI₂E).mp hCI₂
    exact circuits_subset_closure_of_isPerfectCircuitSet hN hU_sub h𝒞₁₂_perf h𝒞₁₂_card
      ((M.restrict_isCircuit_iff hU_sub).mpr ⟨hCM, hCsubI₂.trans subset_union_right⟩)
  have h𝒞₂_cl : 𝒞₂ ⊆ N.closure 𝒞₁ := by
    rintro _ ⟨e, ⟨heI₂, heI₁⟩, rfl⟩; have heB : e ∉ B := fun heB ↦ heI₁ (hBI₁ heB)
    have hfcM : M.IsCircuit (Cfun e) :=
      ((M.restrict_isCircuit_iff hU_sub).mp (hB_U.fundCircuit_isCircuit (Or.inr heI₂) heB)).1
    have hfc_sub : Cfun e ⊆ insert e I₁ :=
      ((M ↾ (I₁ ∪ I₂)).fundCircuit_subset_insert e B).trans (insert_subset_insert hBI₁)
    have hnot_mem : Cfun e ∉ 𝒞₁ := by
      rintro ⟨e', he', heq⟩
      have he_mem : e ∈ (M ↾ I₁).fundCircuit e' B :=
        hCfun_eq e' he' ▸ heq ▸ (M ↾ (I₁ ∪ I₂)).mem_fundCircuit e B
      exact heI₁ (((M ↾ I₁).fundCircuit_subset_insert e' B).trans (insert_subset he'.1 hBI₁) he_mem)
    have hrk_ins : M.rk (insert e I₁) = M.rk I₁ :=
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set I₁) (hI₂E heI₂)).mp (hI₂_cl heI₂)
    have hnot_ind : ¬ N.Indep (insert (Cfun e) 𝒞₁) := by
      intro hins_ind
      refine hno e ⟨heI₂, heI₁⟩ ⟨insert_subset (hI₂E heI₂) hI₁E, insert (Cfun e) 𝒞₁, ?_,
        hins_ind, ?_⟩
      · rintro C (rfl | hC)
        · exact (M.restrict_isCircuit_iff (insert_subset (hI₂E heI₂) hI₁E)).mpr ⟨hfcM, hfc_sub⟩
        · obtain ⟨hCM', hCI₁'⟩ := (M.restrict_isCircuit_iff hI₁E).mp (h𝒞₁_perf.isCircuit hC)
          exact (M.restrict_isCircuit_iff (insert_subset (hI₂E heI₂) hI₁E)).mpr
            ⟨hCM', hCI₁'.trans (subset_insert e I₁)⟩
      · rw [ncard_insert_of_notMem heI₁ hI₁fin, ncard_insert_of_notMem hnot_mem h𝒞₁_perf.finite]
        omega
    have hCe_E : Cfun e ∈ N.E := hN.ground_eq ▸ hfcM
    exact by_contra fun hnotcl ↦
      (h𝒞₁_ind.insert_indep_iff_of_notMem hnot_mem).not.mp hnot_ind ⟨hCe_E, hnotcl⟩
  have hcl_eq : N.closure (𝒞₁ ∪ 𝒞₂) = N.closure 𝒞₁ :=
    Subset.antisymm (N.closure_subset_closure_of_subset_closure
      (union_subset (N.subset_closure 𝒞₁ h𝒞₁_ind.subset_ground) h𝒞₂_cl))
      (N.closure_subset_closure subset_union_left)
  obtain ⟨_, 𝒞₂', h𝒞₂'_circ, h𝒞₂'_ind, h𝒞₂'_card⟩ := hI₂
  have hcard_le : 𝒞₂'.ncard ≤ 𝒞₁.ncard := by
    calc 𝒞₂'.ncard = N.rk 𝒞₂' := h𝒞₂'_ind.rk_eq_ncard.symm
      _ ≤ N.rk (N.closure 𝒞₁) := N.rk_mono
        (hcl_eq ▸ (show 𝒞₂' ⊆ {C | (M ↾ I₂).IsCircuit C} from fun C hC ↦ h𝒞₂'_circ C hC).trans
          hcl_I₂)
      _ = N.rk 𝒞₁ := N.rk_closure_eq 𝒞₁
      _ = 𝒞₁.ncard := h𝒞₁_ind.rk_eq_ncard
  omega

/-- **The Lift Matroid `M^N` (Theorems `construction` and `main`)**: for finite `M` and `N` on
`{C | M.IsCircuit C}` satisfying `SatisfiesCircuitClosure M N`, `liftMatroid M N hN` is the finite
matroid on `M.E` with independent sets `liftIndepSet M N`. -/
@[expose]
noncomputable def liftMatroid (M : Matroid α) (N : Matroid (Set α)) [M.Finite]
    (hN : SatisfiesCircuitClosure M N) : Matroid α :=
  (IndepMatroid.ofFinite M.ground_finite (liftIndepSet M N)
    (liftIndepSet_empty M N) (fun {_ _} hY hXY ↦ hY.subset hN hXY)
    (fun {_ _} hI₁ hI₂ hlt ↦ by
      obtain ⟨e, he, h⟩ := liftIndepSet_augment hN hI₁ hI₂ hlt; exact ⟨e, he.1, he.2, h⟩)
    (fun _ hI ↦ hI.1)).matroid

/-- Ground set of `liftMatroid M N hN`. -/
@[simp, grind =]
theorem liftMatroid_ground [M.Finite] (hN : SatisfiesCircuitClosure M N) :
    (liftMatroid M N hN).E = M.E := rfl

/-- `liftMatroid M N hN` is finite whenever `M` is finite. -/
instance instFiniteLiftMatroid [M.Finite] (hN : SatisfiesCircuitClosure M N) :
    (liftMatroid M N hN).Finite := ⟨M.ground_finite⟩

/-- Independence characterization of `liftMatroid M N hN`. -/
@[simp, grind =]
theorem liftMatroid_indep_iff [M.Finite] (hN : SatisfiesCircuitClosure M N) {I : Set α} :
    (liftMatroid M N hN).Indep I ↔ liftIndepSet M N I := Iff.rfl

/-- **Subset-rank formula for `M^N` (Theorems `construction` and `main`)**: for every `X ⊆ M.E`,
`(liftMatroid M N hN).rk X = M.rk X + N.rk {C | (M ↾ X).IsCircuit C}`. -/
theorem liftMatroid_rk_eq [M.Finite] (hN : SatisfiesCircuitClosure M N) {X : Set α} (hX : X ⊆ M.E) :
    (liftMatroid M N hN).rk X = M.rk X + N.rk {C | (M ↾ X).IsCircuit C} := by
  have : N.Finite := hN.finite; have hXfin : X.Finite := M.ground_finite.subset hX
  have : (M ↾ X).Finite := ⟨hXfin⟩; let L := liftMatroid M N hN
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := L.exists_isBasis X (by rwa [liftMatroid_ground])
    have hIE : I ⊆ M.E := hI.subset.trans hX
    obtain ⟨_, 𝒞', h𝒞'_circ, h𝒞'_ind, h𝒞'_card⟩ := (liftMatroid_indep_iff hN).mp hI.indep
    have h𝒞'_sub : 𝒞' ⊆ {C | (M ↾ X).IsCircuit C} := fun C hC ↦ by
      obtain ⟨hCM, hCI⟩ := (M.restrict_isCircuit_iff hIE).mp (h𝒞'_circ C hC)
      exact (M.restrict_isCircuit_iff hX).mpr ⟨hCM, hCI.trans hI.subset⟩
    have hrk_I : M.rk I ≤ M.rk X := M.rk_mono hI.subset
    have hrk_𝒞' : 𝒞'.ncard ≤ N.rk {C | (M ↾ X).IsCircuit C} :=
      h𝒞'_ind.rk_eq_ncard ▸ N.rk_mono h𝒞'_sub
    rw [hI.rk_eq_ncard]; omega
  · obtain ⟨B, hB⟩ := (M ↾ X).exists_isBase; have hBX : B ⊆ X := hB.subset_ground
    have hrk_X := restrict_isBase_rk_eq hB
    let Cfun : α → Set α := fun e ↦ (M ↾ X).fundCircuit e B
    let 𝒞' : Set (Set α) := Cfun '' (X \ B)
    obtain ⟨h𝒞'_perf, _, h𝒞'_card⟩ := findPerfect_of_isBase hB
    rw [restrict_ground_eq, restrict_rank_eq_rk] at h𝒞'_card; rw [restrict_ground_eq] at h𝒞'_perf
    have hcl_X := circuits_subset_closure_of_isPerfectCircuitSet hN hX h𝒞'_perf h𝒞'_card
    have hrk_𝒞'_eq : N.rk 𝒞' = N.rk {C | (M ↾ X).IsCircuit C} :=
      le_antisymm (N.rk_mono fun C hC ↦ h𝒞'_perf.isCircuit hC)
        ((N.rk_mono hcl_X).trans_eq (N.rk_closure_eq 𝒞'))
    have h𝒞'_E : 𝒞' ⊆ N.E := hN.ground_eq ▸ fun C hC ↦ (h𝒞'_perf.of_restrict hX).isCircuit hC
    obtain ⟨𝒞'', h𝒞''⟩ := N.exists_isBasis 𝒞' h𝒞'_E
    let S : Set α := {e ∈ X \ B | Cfun e ∈ 𝒞''}
    have h𝒞''_eq : 𝒞'' = Cfun '' S := Subset.antisymm
      (fun C hC ↦ by obtain ⟨e, he, rfl⟩ := h𝒞''.subset hC; exact ⟨e, ⟨he, hC⟩, rfl⟩)
      (by rintro _ ⟨e, he, rfl⟩; exact he.2)
    have hinj_Cfun : InjOn Cfun (X \ B) := fun e₁ he₁ e₂ he₂ heq ↦ by
      have hm : e₁ ∈ Cfun e₂ := by rw [← heq]; exact (M ↾ X).mem_fundCircuit e₁ B
      exact (mem_insert_iff.mp ((M ↾ X).fundCircuit_subset_insert e₂ B hm)).resolve_right he₁.2
    have hS_sub : S ⊆ X \ B := fun _ h ↦ h.1
    have hS_card : S.ncard = 𝒞''.ncard := by
      have himg := (hinj_Cfun.mono hS_sub).ncard_image; rw [← h𝒞''_eq] at himg; exact himg.symm
    let I : Set α := B ∪ ⋃₀ 𝒞''
    have hIX : I ⊆ X := union_subset hBX (sUnion_subset fun C hC ↦
      ((M.restrict_isCircuit_iff hX).mp (h𝒞'_perf.isCircuit (h𝒞''.subset hC))).2)
    have hU''_sdiff : (⋃₀ 𝒞'') \ B = S := Subset.antisymm
      (fun x ⟨hxU, hxB⟩ ↦ by
        obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hxU; obtain ⟨e, heS, rfl⟩ := h𝒞''_eq ▸ hC
        exact (mem_insert_iff.mp ((M ↾ X).fundCircuit_subset_insert e B hxC)).resolve_right hxB ▸
          heS)
      (fun e he ↦ ⟨mem_sUnion.mpr ⟨Cfun e, h𝒞''_eq ▸ ⟨e, he, rfl⟩, (M ↾ X).mem_fundCircuit e B⟩,
        he.1.2⟩)
    have hI_sdiff : I \ B = S := by
      rw [← hU''_sdiff]; ext z; simp only [I, mem_sdiff, mem_union]; tauto
    have hI_card : I.ncard = M.rk X + 𝒞''.ncard := by
      have hpart := ncard_sdiff_add_ncard_of_subset (subset_union_left : B ⊆ I) (hXfin.subset hIX)
      rw [hI_sdiff, hS_card, ← hrk_X] at hpart; dsimp only [I]; omega
    have hrk_I : M.rk I = M.rk X := le_antisymm (M.rk_mono hIX)
      ((le_of_eq hrk_X).trans (((M.restrict_indep_iff.mp hB.indep).1).rk_eq_ncard.symm.trans_le
        (M.rk_mono subset_union_left)))
    have hI_ind : L.Indep I := by
      refine (liftMatroid_indep_iff hN).mpr ⟨hIX.trans hX, 𝒞'', fun C hC ↦ ?_, h𝒞''.indep, ?_⟩
      · obtain ⟨hCM, _⟩ := (M.restrict_isCircuit_iff hX).mp (h𝒞'_perf.isCircuit (h𝒞''.subset hC))
        exact (M.restrict_isCircuit_iff (hIX.trans hX)).mpr
          ⟨hCM, (subset_sUnion_of_mem hC).trans subset_union_right⟩
      · omega
    have h𝒞''_card := h𝒞''.rk_eq_ncard.symm.trans hrk_𝒞'_eq
    calc M.rk X + N.rk {C | (M ↾ X).IsCircuit C} = I.ncard := by omega
      _ = L.rk I := hI_ind.rk_eq_ncard.symm
      _ ≤ L.rk X := L.rk_mono hIX

/-- **Ambient rank formula for `M^N` (Theorems `construction` and `main`)**:
`(liftMatroid M N hN).rank = M.rank + N.rank`. -/
theorem liftMatroid_rank_eq [M.Finite] (hN : SatisfiesCircuitClosure M N) :
    (liftMatroid M N hN).rank = M.rank + N.rank := by
  rw [← rk_ground, liftMatroid_ground, liftMatroid_rk_eq hN Subset.rfl, rk_ground]
  have hcirc : {C | (M ↾ M.E).IsCircuit C} = N.E := by
    rw [M.restrict_ground_eq_self, hN.ground_eq]
  rw [hcirc, rk_ground]

/-- Every circuit of `liftMatroid M N hN` is a union of circuits of `M`. -/
theorem liftMatroid_isCircuit_exists_sUnion [M.Finite] (hN : SatisfiesCircuitClosure M N)
    {Y : Set α} (hY : (liftMatroid M N hN).IsCircuit Y) :
    ∃ 𝒞 : Set (Set α), (∀ C ∈ 𝒞, M.IsCircuit C) ∧ Y = ⋃₀ 𝒞 := by
  let L := liftMatroid M N hN; have hYE : Y ⊆ M.E := hY.subset_ground
  refine ⟨{C | M.IsCircuit C ∧ C ⊆ Y}, fun _ h ↦ h.1,
    Subset.antisymm (fun e heY ↦ ?_) (sUnion_subset fun _ h ↦ h.2)⟩
  by_contra hno
  have hcirc_eq : {C | (M ↾ (Y \ {e})).IsCircuit C} = {C | (M ↾ Y).IsCircuit C} := by
    ext C; simp only [mem_ofPred_eq]
    rw [M.restrict_isCircuit_iff (sdiff_subset.trans hYE), M.restrict_isCircuit_iff hYE]
    exact ⟨fun ⟨hCM, hCY'⟩ ↦ ⟨hCM, hCY'.trans sdiff_subset⟩, fun ⟨hCM, hCY⟩ ↦ ⟨hCM,
      fun z hzC ↦ ⟨hCY hzC, fun hze ↦ hno (mem_sUnion.mpr ⟨C, ⟨hCM, hCY⟩, hze ▸ hzC⟩)⟩⟩⟩
  have he_not_cl : e ∉ M.closure (Y \ {e}) := by
    intro hecl
    obtain ⟨C, hCsub, hCM, heC⟩ := exists_isCircuit_of_mem_closure hecl (fun h ↦ h.2 rfl)
    rw [insert_sdiff_singleton, insert_eq_of_mem heY] at hCsub
    exact hno (mem_sUnion.mpr ⟨C, ⟨hCM, hCsub⟩, heC⟩)
  have hrk_M_lt : M.rk (Y \ {e}) < M.rk Y := by
    have h1 :=
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set (Y \ {e})) (hYE heY)).not.mp he_not_cl
    have h2 := M.rk_mono (sdiff_subset : Y \ {e} ⊆ Y)
    rw [insert_sdiff_singleton, insert_eq_of_mem heY] at h1; omega
  have hrk_L_eq : L.rk (Y \ {e}) = L.rk Y := by
    rw [← L.rk_closure_eq (Y \ {e}), hY.closure_sdiff_singleton_eq e, L.rk_closure_eq]
  rw [liftMatroid_rk_eq hN (sdiff_subset.trans hYE), liftMatroid_rk_eq hN hYE, hcirc_eq] at hrk_L_eq
  omega

/-- **`liftMatroid M N hN` is a lift of `M` (Theorems `construction` and `main`)**: `M` is a
quotient of `liftMatroid M N hN`, i.e., `(liftMatroid M N hN).IsLift M`. -/
theorem liftMatroid_isLift [M.Finite] (hN : SatisfiesCircuitClosure M N) :
    (liftMatroid M N hN).IsLift M := by
  rw [Matroid.isLift_def, Matroid.isQuotient_iff_forall_isCircuit_sUnion]
  exact ⟨rfl, fun _ hY ↦ liftMatroid_isCircuit_exists_sUnion hN hY⟩

end LiftConstruction

section RankOneComparison

variable {α : Type*} {M : Matroid α}

/-- **Brylawski's Elementary Lift Theorem (`Theorem brylawski`)**: for any linear class `𝒞` of
circuits of a finite matroid `M`, `h𝒞.elementaryLift` is an elementary lift of `M` with subset
rank raising `M.rk X` by `1` precisely when `X` contains a circuit outside `𝒞`, and every
elementary lift of `M` arises in this way. -/
theorem brylawski_theorem (M : Matroid α) [M.Finite] :
    (∀ ⦃𝒞 : Set (Set α)⦄ (h𝒞 : M.IsLinearClass 𝒞),
      h𝒞.elementaryLift.IsElementaryLift M ∧
        ∀ ⦃X : Set α⦄, X ⊆ M.E →
          h𝒞.elementaryLift.rk X =
            by classical exact if ∀ C, M.IsCircuit C → C ⊆ X → C ∈ 𝒞 then M.rk X else M.rk X + 1) ∧
    ∀ (M' : Matroid α) [M'.Finite],
      M'.IsElementaryLift M ↔ ∃ 𝒞, ∃ h𝒞 : M.IsLinearClass 𝒞, M' = h𝒞.elementaryLift :=
  ⟨fun _ h𝒞 ↦ ⟨Matroid.elementaryLift_isElementaryLift h𝒞,
      fun _ hX ↦ Matroid.elementaryLift_rk_eq h𝒞 hX⟩,
    fun M' _ ↦ M'.isElementaryLift_iff_exists_isLinearClass M⟩

private lemma isPerfectCircuitSet_pair [M.Finite] {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁)
    (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) (hnull : (C₁ ∪ C₂).ncard - M.rk (C₁ ∪ C₂) = 2) :
    IsPerfectCircuitSet M {C₁, C₂} := by
  have hC₁fin : C₁.Finite := M.ground_finite.subset hC₁.subset_ground
  have hC₂fin : C₂.Finite := M.ground_finite.subset hC₂.subset_ground
  have hU_eq : ⋃₀ ({C₁, C₂} : Set (Set α)) = C₁ ∪ C₂ := sUnion_pair C₁ C₂
  refine ⟨?_, (finite_singleton C₂).insert C₁, hU_eq ▸ hC₁fin.union hC₂fin, ?_, ?_⟩
  · rintro D (hD₁ | hD₂)
    · exact hD₁ ▸ hC₁
    · exact hD₂ ▸ hC₂
  · rw [hU_eq, ncard_pair hne]
    have hle : M.rk (C₁ ∪ C₂) ≤ (C₁ ∪ C₂).ncard := rk_le_ncard (hC₁fin.union hC₂fin); omega
  · rintro D (hD₁ | hD₂) hsub
    · subst hD₁
      have hsdiff : ({D, C₂} : Set (Set α)) \ {D} = {C₂} := by
        ext Z; constructor
        · rintro ⟨hZ | hZ, h⟩
          · exact (h hZ).elim
          · exact hZ
        · rintro rfl; exact ⟨Or.inr rfl, hne.symm⟩
      rw [hsdiff, sUnion_singleton] at hsub; exact hne (hC₁.eq_of_subset_isCircuit hC₂ hsub)
    · subst hD₂
      have hsdiff : ({C₁, D} : Set (Set α)) \ {D} = {C₁} := by
        ext Z; constructor
        · rintro ⟨hZ | hZ, h⟩
          · exact hZ
          · exact (h hZ).elim
        · rintro rfl; exact ⟨Or.inl rfl, hne⟩
      rw [hsdiff, sUnion_singleton] at hsub; exact hne.symm (hC₂.eq_of_subset_isCircuit hC₁ hsub)

/-- When `SatisfiesCircuitClosure M N` and `N.rank ≤ 1`, `{C | M.IsCircuit C ∧ N.IsLoop C}` is a
linear class of `M`. -/
theorem isLinearClass_loops_of_rank_le_one [M.Finite] {N : Matroid (Set α)}
    (hN : SatisfiesCircuitClosure M N) (_hrk : N.rank ≤ 1) :
    M.IsLinearClass {C | M.IsCircuit C ∧ N.IsLoop C} := by
  have : N.Finite := hN.finite; rw [Matroid.isLinearClass_iff_ncard_sub_rk]
  refine ⟨fun _ h ↦ h.1, fun C₁ C₂ ⟨hC₁, hL₁⟩ ⟨hC₂, hL₂⟩ hnull C hCM hCsub ↦ ⟨hCM, ?_⟩⟩
  have hne : C₁ ≠ C₂ := by
    rintro rfl; rw [union_self] at hnull; have hrk₁ := circuit_rk_eq_ncard_sub_one hC₁
    have hpos : 1 ≤ C₁.ncard := hC₁.nonempty.ncard_pos (M.ground_finite.subset hC₁.subset_ground)
    omega
  have hC_cl : C ∈ N.closure {C₁, C₂} :=
    hN.mem_closure (isPerfectCircuitSet_pair hC₁ hC₂ hne hnull) hCM ((sUnion_pair C₁ C₂) ▸ hCsub)
  have hcl_empty : N.closure ({C₁, C₂} : Set (Set α)) = N.closure ∅ := Subset.antisymm
    (N.closure_subset_closure_of_subset_closure (by
      rintro D (hD₁ | hD₂)
      · exact hD₁ ▸ hL₁.mem_closure ∅
      · exact hD₂ ▸ hL₂.mem_closure ∅))
    (N.closure_subset_closure (empty_subset _))
  rw [hcl_empty] at hC_cl; exact ((N.isLoop_tfae C).out 2 1).mp hC_cl

/-- Rank-`1` specialization of `isLinearClass_loops_of_rank_le_one`. -/
theorem isLinearClass_loops_of_rank_eq_one [M.Finite] {N : Matroid (Set α)}
    (hN : SatisfiesCircuitClosure M N) (hrk : N.rank = 1) :
    M.IsLinearClass {C | M.IsCircuit C ∧ N.IsLoop C} :=
  isLinearClass_loops_of_rank_le_one hN hrk.le

/-- When `SatisfiesCircuitClosure M N` and `N.rank ≤ 1`, `liftMatroid M N hN` coincides with
Brylawski's elementary lift for `{C | M.IsCircuit C ∧ N.IsLoop C}`. -/
theorem liftMatroid_eq_elementaryLift_of_rank_le_one [M.Finite] {N : Matroid (Set α)}
    (hN : SatisfiesCircuitClosure M N) (hrk : N.rank ≤ 1) :
    liftMatroid M N hN = (isLinearClass_loops_of_rank_le_one hN hrk).elementaryLift := by
  classical
  have : N.Finite := hN.finite; let h𝒞 := isLinearClass_loops_of_rank_le_one hN hrk
  have hrk_eq : ∀ X ⊆ M.E, (liftMatroid M N hN).rk X = h𝒞.elementaryLift.rk X := by
    intro X hX; rw [liftMatroid_rk_eq hN hX, Matroid.elementaryLift_rk_eq h𝒞 hX]
    by_cases hall : ∀ C, M.IsCircuit C → C ⊆ X → C ∈ {C | M.IsCircuit C ∧ N.IsLoop C}
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hall hn]
      have hsub_cl : {C | (M ↾ X).IsCircuit C} ⊆ N.closure ∅ := fun C hC ↦ by
        obtain ⟨hCM, hCX⟩ := (M.restrict_isCircuit_iff hX).mp hC
        exact (hall C hCM hCX).2.mem_closure ∅
      have hrk₀ : N.rk {C | (M ↾ X).IsCircuit C} = 0 := Nat.eq_zero_of_le_zero
        ((N.rk_mono hsub_cl).trans_eq ((N.rk_closure_eq ∅).trans N.rk_empty))
      omega
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hall]
      push Not at hall; obtain ⟨C₀, hC₀M, hC₀X, hnot_mem⟩ := hall
      have hnonloop : N.IsNonloop C₀ :=
        (N.isLoop_or_isNonloop C₀ (hN.ground_eq ▸ hC₀M)).resolve_left fun hL ↦ hnot_mem ⟨hC₀M, hL⟩
      have hrk₁ : 1 ≤ N.rk {C | (M ↾ X).IsCircuit C} := by
        have hmem : {C₀} ⊆ {C | (M ↾ X).IsCircuit C} :=
          singleton_subset_iff.mpr ((M.restrict_isCircuit_iff hX).mpr ⟨hC₀M, hC₀X⟩)
        calc 1 = ({C₀} : Set (Set α)).ncard := (ncard_singleton C₀).symm
          _ = N.rk {C₀} := hnonloop.indep.rk_eq_ncard.symm
          _ ≤ N.rk {C | (M ↾ X).IsCircuit C} := N.rk_mono hmem
      have hrk_le : N.rk {C | (M ↾ X).IsCircuit C} ≤ 1 := (N.rk_le_rank _).trans hrk; omega
  refine ext_indep rfl fun I (hIE : I ⊆ M.E) ↦ ?_
  have hIfin : I.Finite := M.ground_finite.subset hIE
  have h_iff : ∀ (K : Matroid α) [K.Finite], K.E = M.E → (K.Indep I ↔ K.rk I = I.ncard) :=
    fun K _ hKE ↦ ⟨Indep.rk_eq_ncard, fun heq ↦ by
      obtain ⟨J, hJ⟩ := K.exists_isBasis I (hKE ▸ hIE)
      exact (eq_of_subset_of_ncard_le hJ.subset (by rw [← hJ.rk_eq_ncard, heq]) hIfin) ▸ hJ.indep⟩
  rw [h_iff (liftMatroid M N hN) rfl, h_iff h𝒞.elementaryLift rfl, hrk_eq I hIE]

/-- Rank-`1` specialization of `liftMatroid_eq_elementaryLift_of_rank_le_one`. -/
theorem liftMatroid_eq_elementaryLift_of_rank_eq_one [M.Finite] {N : Matroid (Set α)}
    (hN : SatisfiesCircuitClosure M N) (hrk : N.rank = 1) :
    liftMatroid M N hN = (isLinearClass_loops_of_rank_eq_one hN hrk).elementaryLift :=
  liftMatroid_eq_elementaryLift_of_rank_le_one hN hrk.le

/-- The rank-`≤ 1` matroid on `{C | M.IsCircuit C}` whose loops are `𝒞 ∩ {C | M.IsCircuit C}`. -/
@[expose]
noncomputable def linearClassMatroid (M : Matroid α) [M.Finite] (𝒞 : Set (Set α)) :
    Matroid (Set α) :=
  ofSubmodularRank (E := {C | M.IsCircuit C})
    (M.ground_finite.powerset.subset fun _ hC ↦ hC.subset_ground)
    (fun 𝒮 ↦ by classical exact if 𝒮 ⊆ 𝒞 then 0 else 1) (by
      classical
      refine ⟨by simp, fun 𝒮 _ C _ ↦ ?_, fun 𝒮₁ _ 𝒮₂ _ ↦ ?_⟩
      · dsimp only; split_ifs with h1 h2 h2
        · exact ⟨le_rfl, Nat.zero_le 1⟩
        · exact ⟨Nat.zero_le 1, le_rfl⟩
        · exact absurd ((subset_insert C 𝒮).trans h2) h1
        · exact ⟨le_rfl, Nat.le_succ 1⟩
      · dsimp only; by_cases h1 : 𝒮₁ ⊆ 𝒞 <;> by_cases h2 : 𝒮₂ ⊆ 𝒞
        · simp [h1, h2, union_subset h1 h2, inter_subset_left.trans h1]
        · simp only [h1, h2, inter_subset_left.trans h1, ↓reduceIte]; split_ifs <;> omega
        · simp only [h1, h2, inter_subset_right.trans h2, ↓reduceIte]; split_ifs <;> omega
        · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega)

/-- Ground set of `linearClassMatroid M 𝒞`. -/
@[simp, grind =]
lemma linearClassMatroid_ground (M : Matroid α) [M.Finite] (𝒞 : Set (Set α)) :
    (linearClassMatroid M 𝒞).E = {C | M.IsCircuit C} := rfl

/-- `linearClassMatroid M 𝒞` is finite when `M` is finite. -/
instance instFiniteLinearClassMatroid (M : Matroid α) [M.Finite] (𝒞 : Set (Set α)) :
    (linearClassMatroid M 𝒞).Finite :=
  ⟨M.ground_finite.powerset.subset fun _ hC ↦ hC.subset_ground⟩

private lemma linearClassMatroid_rk_eq (M : Matroid α) [M.Finite] (𝒞 : Set (Set α))
    {𝒮 : Set (Set α)} (h𝒮 : 𝒮 ⊆ {C | M.IsCircuit C}) :
    (linearClassMatroid M 𝒞).rk 𝒮 = by classical exact if 𝒮 ⊆ 𝒞 then 0 else 1 :=
  ofSubmodularRank_rk_eq h𝒮

/-- `linearClassMatroid M 𝒞` has rank at most `1`. -/
theorem linearClassMatroid_rank_le_one (M : Matroid α) [M.Finite] (𝒞 : Set (Set α)) :
    (linearClassMatroid M 𝒞).rank ≤ 1 := by
  classical
  rw [← rk_ground, linearClassMatroid_ground, linearClassMatroid_rk_eq M 𝒞 Subset.rfl]
  split_ifs <;> omega

/-- A circuit `C` of `M` is a loop of `linearClassMatroid M 𝒞` if and only if `C ∈ 𝒞`. -/
theorem linearClassMatroid_isLoop_iff (M : Matroid α) [M.Finite] (𝒞 : Set (Set α))
    {C : Set α} (hC : M.IsCircuit C) :
    (linearClassMatroid M 𝒞).IsLoop C ↔ C ∈ 𝒞 := by
  classical
  have hind_iff : (linearClassMatroid M 𝒞).Indep {C} ↔ C ∉ 𝒞 := by
    rw [linearClassMatroid, ofSubmodularRank_indep_iff,
      and_iff_right (singleton_subset_iff.mpr hC), ncard_singleton]
    simp only [singleton_subset_iff]; split_ifs with hmem <;> simp [hmem]
  have hloop_not_indep : (linearClassMatroid M 𝒞).IsLoop C ↔ ¬ (linearClassMatroid M 𝒞).Indep {C} :=
    ⟨fun hL hind ↦ hL.not_indep_of_mem (mem_singleton C) hind, fun hnot ↦
      ((linearClassMatroid M 𝒞).isLoop_or_isNonloop C hC).resolve_right fun hnl ↦ hnot hnl.indep⟩
  rw [hloop_not_indep, hind_iff, not_not]

/-- Converse rank-`1` correspondence: for any linear class `𝒞` of `M`, `linearClassMatroid M 𝒞`
satisfies `SatisfiesCircuitClosure M (linearClassMatroid M 𝒞)`. -/
theorem linearClassMatroid_satisfiesCircuitClosure [M.Finite] {𝒞 : Set (Set α)}
    (h𝒞 : M.IsLinearClass 𝒞) :
    SatisfiesCircuitClosure M (linearClassMatroid M 𝒞) := by
  classical
  refine ⟨rfl, fun 𝒞' h𝒞' C' hCM hC'sub ↦ ?_⟩
  have h𝒞'_E : 𝒞' ⊆ (linearClassMatroid M 𝒞).E := fun C hC ↦ h𝒞'.isCircuit hC
  have hC'E : C' ∈ (linearClassMatroid M 𝒞).E := hCM
  rw [(linearClassMatroid M 𝒞).mem_closure_iff_rk_insert_eq
      ((linearClassMatroid M 𝒞).isRkFinite_set 𝒞') hC'E,
    linearClassMatroid_rk_eq M 𝒞 (insert_subset hC'E h𝒞'_E),
    linearClassMatroid_rk_eq M 𝒞 h𝒞'_E]
  by_cases hsub𝒞 : 𝒞' ⊆ 𝒞
  · suffices hC'𝒞 : C' ∈ 𝒞 by simp [hsub𝒞, insert_subset hC'𝒞 hsub𝒞]
    let M' := h𝒞.elementaryLift
    have hq : M.IsQuotient M' := (Matroid.elementaryLift_isElementaryLift h𝒞).isQuotient
    let U : Set α := ⋃₀ 𝒞'
    have hU_subE : U ⊆ M.E := sUnion_subset fun C hC ↦ (h𝒞'.isCircuit hC).subset_ground
    obtain ⟨_, t, rfl, _, hT_card, hT_subU, ht_prop⟩ :=
      exists_transversal_of_isPerfectCircuitSet h𝒞'
    have hT_clM' : range t ⊆ M'.closure (U \ range t) := by
      rintro _ ⟨C, rfl⟩
      have hCM'_C : M'.IsCircuit C.1 :=
        (Matroid.elementaryLift_isCircuit_iff_of_isCircuit h𝒞 (h𝒞'.isCircuit C.2)).mpr (hsub𝒞 C.2)
      exact M'.closure_subset_closure (ht_prop C).2
        (hCM'_C.mem_closure_sdiff_singleton_of_mem (ht_prop C).1)
    have hU_clM' : U ⊆ M'.closure (U \ range t) := fun x hxU ↦
      by_cases (fun hxT : x ∈ range t ↦ hT_clM' hxT) fun hxT ↦
        M'.mem_closure_of_mem' ⟨hxU, hxT⟩ (hU_subE hxU)
    have hrk_M'U : M'.rk U ≤ M.rk U := by
      have h1 : M'.rk U ≤ (U \ range t).ncard :=
        ((M'.rk_mono hU_clM').trans_eq (M'.rk_closure_eq _)).trans
          (rk_le_ncard h𝒞'.sUnion_finite.sdiff)
      have h2 := ncard_sdiff_add_ncard_of_subset hT_subU h𝒞'.sUnion_finite
      have h3 := h𝒞'.sUnion_ncard_eq; dsimp only [U] at *; omega
    have hq_sub := hq.rk_sub_le hC'sub; have hM_mono : M.rk C' ≤ M.rk U := M.rk_mono hC'sub
    have hM'_mono : M'.rk C' ≤ M'.rk U := M'.rk_mono hC'sub
    have hrk_M'C' : M'.rk C' ≤ M.rk C' := by dsimp only [U] at *; omega
    have hC'_not_indep : ¬ M'.Indep C' := by
      intro hind; have hrk_MC' := circuit_rk_eq_ncard_sub_one hCM
      have hpos : 1 ≤ C'.ncard := hCM.nonempty.ncard_pos (M.ground_finite.subset hCM.subset_ground)
      have := hind.rk_eq_ncard; omega
    have hC'M' : C' ⊆ M'.E := hCM.subset_ground
    obtain ⟨C₀, hC₀C', hC₀⟩ :=
      ((M'.not_indep_iff hC'M').mp hC'_not_indep).exists_isCircuit_subset
    obtain ⟨𝒟, h𝒟, rfl⟩ := (Matroid.isQuotient_iff_forall_isCircuit_sUnion.mp hq).2 C₀ hC₀
    obtain ⟨_, ⟨D, hD𝒟, _⟩⟩ := hC₀.nonempty
    have hD_eq : D = C' :=
      (h𝒟 D hD𝒟).eq_of_subset_isCircuit hCM ((subset_sUnion_of_mem hD𝒟).trans hC₀C')
    have hC₀_eq : ⋃₀ 𝒟 = C' := Subset.antisymm hC₀C' (hD_eq ▸ subset_sUnion_of_mem hD𝒟)
    exact (Matroid.elementaryLift_isCircuit_iff_of_isCircuit h𝒞 hCM).mp (hC₀_eq ▸ hC₀)
  · have hnot_ins : ¬ (insert C' 𝒞' ⊆ 𝒞) := fun h ↦ hsub𝒞 ((subset_insert C' 𝒞').trans h)
    simp [hsub𝒞, hnot_ins]

/-- For any linear class `𝒞` of a finite matroid `M`, `liftMatroid M (linearClassMatroid M 𝒞)`
equals Brylawski's elementary lift `h𝒞.elementaryLift`. -/
theorem liftMatroid_linearClassMatroid_eq_elementaryLift [M.Finite] {𝒞 : Set (Set α)}
    (h𝒞 : M.IsLinearClass 𝒞) :
    liftMatroid M (linearClassMatroid M 𝒞) (linearClassMatroid_satisfiesCircuitClosure h𝒞) =
      h𝒞.elementaryLift := by
  have heq_𝒞 : {C | M.IsCircuit C ∧ (linearClassMatroid M 𝒞).IsLoop C} = 𝒞 := by
    ext C; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hC, hL⟩ ↦ (linearClassMatroid_isLoop_iff M 𝒞 hC).mp hL,
      fun hC ↦ ⟨h𝒞.isCircuit hC, (linearClassMatroid_isLoop_iff M 𝒞 (h𝒞.isCircuit hC)).mpr hC⟩⟩
  have heq := liftMatroid_eq_elementaryLift_of_rank_le_one
    (linearClassMatroid_satisfiesCircuitClosure h𝒞) (linearClassMatroid_rank_le_one M 𝒞)
  convert heq using 2; exact heq_𝒞.symm

/-- When `SatisfiesCircuitClosure M N` and `N.rank ≤ 1`, a circuit `C` of `M` remains a circuit
of `liftMatroid M N hN` if and only if `C` is a loop of `N`. -/
theorem liftMatroid_isCircuit_iff_isLoop_of_isCircuit [M.Finite] {N : Matroid (Set α)}
    (hN : SatisfiesCircuitClosure M N) (hrk : N.rank ≤ 1) {C : Set α} (hC : M.IsCircuit C) :
    (liftMatroid M N hN).IsCircuit C ↔ N.IsLoop C := by
  rw [liftMatroid_eq_elementaryLift_of_rank_le_one hN hrk,
    Matroid.elementaryLift_isCircuit_iff_of_isCircuit
      (isLinearClass_loops_of_rank_le_one hN hrk) hC]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hC, h⟩⟩

end RankOneComparison

end Papers.arxiv_2104_08257
