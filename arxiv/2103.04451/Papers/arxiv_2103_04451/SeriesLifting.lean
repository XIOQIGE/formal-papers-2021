module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Crespelle, Matthieu Latapy, Thi
   Ha Duong Phan, "On the Termination of Some Biclique Operators on Multipartite Graphs",
   arXiv:2103.04451v1, https://arxiv.org/abs/2103.04451v1, DOI:
   https://doi.org/10.1016/j.dam.2015.02.006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04451.CliqueIntersections
public import Papers.arxiv_2103_04451.FactorOperators

/-!
# Base Bipartite Family, Vertex-Clique Bridge, and Series Lifting

Develops the base bipartite incidence family of a finite ordered `2`-partite graph `H`, its
bijection bridge to `vertexCliqueIncidence G`, and canonical step embeddings and lifting maps
across `factorSeries cleanFactorCandidates H`.

## Main declarations

- `PartZero`, `PartOne`, `baseFamily`, `partZeroVertexCliqueEquiv`, `partOneVertexCliqueEquiv`,
  `nonSimpleFamilyIntersVertexCliqueEquiv`, `strictMonoNonSimpleVertexCliqueEquiv`,
  `strictChainNonSimpleVertexCliqueEquiv`.
- `exists_prev_of_factorSeries_succ_eq_some`, `cleanSeriesStepIso`, `cleanSeriesStepEmbed`,
  `cleanSeriesLift`, `cleanSeriesEmbedBase`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  Series infrastructure supporting Lemma 2, Definition 10, Remark 3, and Theorem 1.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

section BaseFamily

/-! ### 1. Base bipartite family and vertex-clique-incidence bridge -/

/-- The bottom vertex part `V₀` of an ordered `2`-partite graph `H`. -/
abbrev PartZero {W₀ : Type u} (H : OrderedPartiteGraph W₀ 2) : Type u := { u : W₀ // u ∈ H.part 0 }

/-- The upper vertex part `V₁` of an ordered `2`-partite graph `H`. -/
abbrev PartOne {W₀ : Type u} (H : OrderedPartiteGraph W₀ 2) : Type u := { y : W₀ // y ∈ H.part 1 }

/-- Finiteness of `PartZero H` inherited from `[Fintype W₀]`. -/
noncomputable instance instFintypePartZero {W₀ : Type u} [Fintype W₀]
    (H : OrderedPartiteGraph W₀ 2) : Fintype (PartZero H) := by
  classical exact inferInstanceAs (Fintype { u : W₀ // u ∈ H.part 0 })

/-- Nonemptiness of `PartZero H` from `H.part_nonempty 0`. -/
instance instNonemptyPartZero {W₀ : Type u} (H : OrderedPartiteGraph W₀ 2) :
    Nonempty (PartZero H) := (H.part_nonempty 0).to_subtype

/-- Finiteness of `PartOne H` inherited from `[Fintype W₀]`. -/
noncomputable instance instFintypePartOne {W₀ : Type u} [Fintype W₀]
    (H : OrderedPartiteGraph W₀ 2) : Fintype (PartOne H) := by
  classical exact inferInstanceAs (Fintype { y : W₀ // y ∈ H.part 1 })

/-- Nonemptiness of `PartOne H` from `H.part_nonempty 1`. -/
instance instNonemptyPartOne {W₀ : Type u} (H : OrderedPartiteGraph W₀ 2) :
    Nonempty (PartOne H) := (H.part_nonempty 1).to_subtype

/-- The set family sending each vertex `y ∈ V₁` of `H` to its neighbourhood in `V₀`. -/
noncomputable def baseFamily {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2) :
    PartOne H → Finset (PartZero H) := fun y ↦ by
  classical exact Finset.univ.filter fun u : PartZero H ↦ H.graph.Adj y.1 u.1

theorem baseFamily_def {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)
    (y : PartOne H) [DecidablePred fun u : PartZero H ↦ H.graph.Adj y.1 u.1] :
    baseFamily H y = Finset.univ.filter fun u : PartZero H ↦ H.graph.Adj y.1 u.1 := by
  classical rw [baseFamily]; ext u; simp

@[simp, grind =] theorem mem_baseFamily {W₀ : Type u} [Fintype W₀]
    {H : OrderedPartiteGraph W₀ 2} {y : PartOne H} {u : PartZero H} :
    u ∈ baseFamily H y ↔ H.graph.Adj y.1 u.1 := by classical simp [baseFamily_def]

section FamilyEquivTransport

private lemma finsetInter_map_of_equiv {V₀ V₁ W₀ W₁ : Type*} [Fintype V₀] [Fintype W₀]
    (e₀ : V₀ ≃ W₀) (e₁ : V₁ ≃ W₁) {F : V₁ → Finset V₀} {F' : W₁ → Finset W₀}
    (hF : ∀ y u, u ∈ F y ↔ e₀ u ∈ F' (e₁ y)) (P : Finset V₁) :
    (finsetInter F P).map e₀.toEmbedding = finsetInter F' (P.map e₁.toEmbedding) := by
  ext w; rw [Finset.mem_map_equiv, mem_finsetInter, mem_finsetInter]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun y _ ↦ by simpa using hF y (e₀.symm w)

private lemma mem_familyClosure_map_iff_of_equiv {V₀ V₁ W₀ W₁ : Type*}
    [Fintype V₀] [Fintype V₁] [Fintype W₀] [Fintype W₁]
    (e₀ : V₀ ≃ W₀) (e₁ : V₁ ≃ W₁) {F : V₁ → Finset V₀} {F' : W₁ → Finset W₀}
    (hF : ∀ y u, u ∈ F y ↔ e₀ u ∈ F' (e₁ y)) (O : Finset V₀) :
    O.map e₀.toEmbedding ∈ familyClosure F' ↔ O ∈ familyClosure F := by
  simp only [mem_familyClosure_iff]; constructor
  · rintro ⟨P', hP'⟩; refine ⟨P'.map e₁.symm.toEmbedding, Finset.map_injective e₀.toEmbedding ?_⟩
    rw [finsetInter_map_of_equiv e₀ e₁ hF, hP']
    exact congrArg (finsetInter F') (by ext y'; simp [Finset.mem_map_equiv])
  · rintro ⟨P, rfl⟩; exact ⟨P.map e₁.toEmbedding, finsetInter_map_of_equiv e₀ e₁ hF P⟩

private lemma containing_map_of_equiv {V₀ V₁ W₀ W₁ : Type*} [Fintype V₁] [Fintype W₁]
    (e₀ : V₀ ≃ W₀) (e₁ : V₁ ≃ W₁) {F : V₁ → Finset V₀} {F' : W₁ → Finset W₀}
    (hF : ∀ y u, u ∈ F y ↔ e₀ u ∈ F' (e₁ y)) (O : Finset V₀) :
    containing F' (O.map e₀.toEmbedding) = (containing F O).map e₁.toEmbedding := by
  ext y'; rw [Finset.mem_map_equiv, mem_containing_iff, mem_containing_iff, Finset.subset_iff,
    Finset.subset_iff]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun u _ ↦ by simpa using (hF (e₁.symm y') u).symm

private lemma mem_nonSimpleFamilyInters_map_iff_of_equiv {V₀ V₁ W₀ W₁ : Type*}
    [Fintype V₀] [Fintype V₁] [Fintype W₀] [Fintype W₁]
    (e₀ : V₀ ≃ W₀) (e₁ : V₁ ≃ W₁) {F : V₁ → Finset V₀} {F' : W₁ → Finset W₀}
    (hF : ∀ y u, u ∈ F y ↔ e₀ u ∈ F' (e₁ y)) (O : Finset V₀) :
    O.map e₀.toEmbedding ∈ nonSimpleFamilyInters F' ↔ O ∈ nonSimpleFamilyInters F := by
  simp only [mem_nonSimpleFamilyInters_iff, mem_familyClosure_map_iff_of_equiv e₀ e₁ hF,
    containing_map_of_equiv e₀ e₁ hF, Finset.card_map]

end FamilyEquivTransport

section VertexCliqueBridge

variable {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)

/-- Canonical equivalence between the bottom part `PartZero (vertexCliqueIncidence G)` and `V`. -/
def partZeroVertexCliqueEquiv : PartZero (vertexCliqueIncidence G) ≃ V where
  toFun u := match h : u.1 with | .inl v => v | .inr _ => absurd (h ▸ u.2) (by simp)
  invFun v := ⟨Sum.inl v, by simp⟩
  left_inv u := by rcases u with ⟨_ | _, hx⟩ <;> [rfl; exact absurd hx (by simp)]
  right_inv _ := rfl

@[simp] theorem partZeroVertexCliqueEquiv_apply_inl (v : V)
    (hv : Sum.inl v ∈ (vertexCliqueIncidence G).part 0) :
    partZeroVertexCliqueEquiv G ⟨Sum.inl v, hv⟩ = v := rfl

theorem partZeroVertexCliqueEquiv_symm_apply (v : V) :
    (partZeroVertexCliqueEquiv G).symm v = ⟨Sum.inl v, by simp⟩ := rfl

@[simp] theorem coe_partZeroVertexCliqueEquiv_symm (u : PartZero (vertexCliqueIncidence G)) :
    Sum.inl (partZeroVertexCliqueEquiv G u) = u.1 := by
  rcases u with ⟨_ | _, hx⟩ <;> [rfl; exact absurd hx (by simp)]

/-- Canonical equivalence between `PartOne (vertexCliqueIncidence G)` and the maximal cliques
of `G`. -/
def partOneVertexCliqueEquiv :
    PartOne (vertexCliqueIncidence G) ≃ { C : Finset V // C ∈ G.maximalCliquesFinset } where
  toFun y := match h : y.1 with | .inr C => C | .inl _ => absurd (h ▸ y.2) (by simp)
  invFun C := ⟨Sum.inr C, by simp⟩
  left_inv y := by rcases y with ⟨_ | _, hx⟩ <;> [exact absurd hx (by simp); rfl]
  right_inv _ := rfl

@[simp] theorem partOneVertexCliqueEquiv_apply_inr
    (C : { C : Finset V // C ∈ G.maximalCliquesFinset })
    (hC : Sum.inr C ∈ (vertexCliqueIncidence G).part 1) :
    partOneVertexCliqueEquiv G ⟨Sum.inr C, hC⟩ = C := rfl

theorem partOneVertexCliqueEquiv_symm_apply (C : { C : Finset V // C ∈ G.maximalCliquesFinset }) :
    (partOneVertexCliqueEquiv G).symm C = ⟨Sum.inr C, by simp⟩ := rfl

@[simp] theorem coe_partOneVertexCliqueEquiv_symm (y : PartOne (vertexCliqueIncidence G)) :
    Sum.inr (partOneVertexCliqueEquiv G y) = y.1 := by
  rcases y with ⟨_ | _, hx⟩ <;> [exact absurd hx (by simp); rfl]

/-- Membership in `baseFamily (vertexCliqueIncidence G)` matches membership in `cliqueInterFun G`.
-/
theorem mem_baseFamily_vertexCliqueIncidence_iff (y : PartOne (vertexCliqueIncidence G))
    (u : PartZero (vertexCliqueIncidence G)) :
    u ∈ baseFamily (vertexCliqueIncidence G) y ↔
      partZeroVertexCliqueEquiv G u ∈ cliqueInterFun G (partOneVertexCliqueEquiv G y) := by
  rw [mem_baseFamily, ← coe_partOneVertexCliqueEquiv_symm G y,
    ← coe_partZeroVertexCliqueEquiv_symm G u, vertexCliqueIncidence_adj_inr_inl,
    cliqueInterFun_apply]

/-- Non-simple intersections of `baseFamily (vertexCliqueIncidence G)` correspond via `Finset.map`
to `nonSimpleCliqueInters G`. -/
theorem mem_nonSimpleFamilyInters_baseFamily_vertexCliqueIncidence_iff
    (O : Finset (PartZero (vertexCliqueIncidence G))) :
    O.map (partZeroVertexCliqueEquiv G).toEmbedding ∈ nonSimpleCliqueInters G ↔
      O ∈ nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G)) := by
  rw [nonSimpleCliqueInters_def]
  exact mem_nonSimpleFamilyInters_map_iff_of_equiv (partZeroVertexCliqueEquiv G)
    (partOneVertexCliqueEquiv G) (mem_baseFamily_vertexCliqueIncidence_iff G) O

/-- Canonical bijection from `nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G))` onto
`nonSimpleCliqueInters G`. -/
noncomputable def nonSimpleFamilyIntersVertexCliqueEquiv :
    { O : Finset (PartZero (vertexCliqueIncidence G)) //
        O ∈ nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G)) } ≃
      { O : Finset V // O ∈ nonSimpleCliqueInters G } where
  toFun O := ⟨O.1.map (partZeroVertexCliqueEquiv G).toEmbedding,
    (mem_nonSimpleFamilyInters_baseFamily_vertexCliqueIncidence_iff G O.1).mpr O.2⟩
  invFun O := ⟨O.1.map (partZeroVertexCliqueEquiv G).symm.toEmbedding, by
    rw [← mem_nonSimpleFamilyInters_baseFamily_vertexCliqueIncidence_iff G]
    convert O.2 using 1; ext v; simp [Finset.mem_map_equiv]⟩
  left_inv O := Subtype.ext (by ext u; simp [Finset.mem_map_equiv])
  right_inv O := Subtype.ext (by ext v; simp [Finset.mem_map_equiv])

@[simp] theorem nonSimpleFamilyIntersVertexCliqueEquiv_apply
    (O : { O : Finset (PartZero (vertexCliqueIncidence G)) //
      O ∈ nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G)) }) :
    (nonSimpleFamilyIntersVertexCliqueEquiv G O).1 =
      O.1.map (partZeroVertexCliqueEquiv G).toEmbedding := rfl

@[simp] theorem nonSimpleFamilyIntersVertexCliqueEquiv_symm_apply
    (O : { O : Finset V // O ∈ nonSimpleCliqueInters G }) :
    ((nonSimpleFamilyIntersVertexCliqueEquiv G).symm O).1 =
      O.1.map (partZeroVertexCliqueEquiv G).symm.toEmbedding := rfl

theorem nonSimpleFamilyIntersVertexCliqueEquiv_subset_iff
    (O₁ O₂ : { O : Finset (PartZero (vertexCliqueIncidence G)) //
      O ∈ nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G)) }) :
    (nonSimpleFamilyIntersVertexCliqueEquiv G O₁).1 ⊆
        (nonSimpleFamilyIntersVertexCliqueEquiv G O₂).1 ↔ O₁.1 ⊆ O₂.1 := Finset.map_subset_map

theorem nonSimpleFamilyIntersVertexCliqueEquiv_ssubset_iff
    (O₁ O₂ : { O : Finset (PartZero (vertexCliqueIncidence G)) //
      O ∈ nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G)) }) :
    (nonSimpleFamilyIntersVertexCliqueEquiv G O₁).1 ⊂
        (nonSimpleFamilyIntersVertexCliqueEquiv G O₂).1 ↔ O₁.1 ⊂ O₂.1 := Finset.map_ssubset_map

/-- Canonical bijection between strictly monotone `Fin n`-indexed chains in
`nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G))` and those in
`nonSimpleCliqueInters G`. -/
noncomputable def strictMonoNonSimpleVertexCliqueEquiv (n : ℕ) :
    { c : Fin n → Finset (PartZero (vertexCliqueIncidence G)) //
        StrictMono c ∧ ∀ i, c i ∈ nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G)) } ≃
      { c : Fin n → Finset V // StrictMono c ∧ ∀ i, c i ∈ nonSimpleCliqueInters G } where
  toFun c := ⟨fun i ↦ (c.1 i).map (partZeroVertexCliqueEquiv G).toEmbedding,
    fun _ _ hij ↦ Finset.map_ssubset_map.mpr (c.2.1 hij),
    fun i ↦ (mem_nonSimpleFamilyInters_baseFamily_vertexCliqueIncidence_iff G _).mpr (c.2.2 i)⟩
  invFun c := ⟨fun i ↦ (c.1 i).map (partZeroVertexCliqueEquiv G).symm.toEmbedding,
    fun _ _ hij ↦ Finset.map_ssubset_map.mpr (c.2.1 hij),
    fun i ↦ by
      rw [← mem_nonSimpleFamilyInters_baseFamily_vertexCliqueIncidence_iff G]
      convert c.2.2 i using 1; ext v; simp [Finset.mem_map_equiv]⟩
  left_inv c := Subtype.ext (funext fun _ ↦ by ext u; simp [Finset.mem_map_equiv])
  right_inv c := Subtype.ext (funext fun _ ↦ by ext v; simp [Finset.mem_map_equiv])

/-- Canonical length-preserving bijection between strict `List`-chains in
`nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G))` and those in
`nonSimpleCliqueInters G`. -/
noncomputable def strictChainNonSimpleVertexCliqueEquiv :
    { L : List (Finset (PartZero (vertexCliqueIncidence G))) // L.IsChain (· ⊂ ·) ∧
        ∀ O ∈ L, O ∈ nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G)) } ≃
      { L : List (Finset V) // L.IsChain (· ⊂ ·) ∧ ∀ O ∈ L, O ∈ nonSimpleCliqueInters G } where
  toFun L := ⟨L.1.map (Finset.map (partZeroVertexCliqueEquiv G).toEmbedding),
    List.isChain_map_of_isChain _ (fun _ _ h ↦ Finset.map_ssubset_map.mpr h) L.2.1,
    fun _ hO ↦ let ⟨O₀, hO₀, h⟩ := List.mem_map.mp hO
      h ▸ (mem_nonSimpleFamilyInters_baseFamily_vertexCliqueIncidence_iff G O₀).mpr (L.2.2 O₀ hO₀)⟩
  invFun L := ⟨L.1.map (Finset.map (partZeroVertexCliqueEquiv G).symm.toEmbedding),
    List.isChain_map_of_isChain _ (fun _ _ h ↦ Finset.map_ssubset_map.mpr h) L.2.1,
    fun _ hO ↦ by
      obtain ⟨O₀, hO₀, rfl⟩ := List.mem_map.mp hO
      rw [← mem_nonSimpleFamilyInters_baseFamily_vertexCliqueIncidence_iff G]
      convert L.2.2 O₀ hO₀ using 1; ext v; simp [Finset.mem_map_equiv]⟩
  left_inv L := Subtype.ext (by
    dsimp only; rw [List.map_map]
    exact (List.map_congr_left fun _ _ ↦ by ext u; simp [Finset.mem_map_equiv]).trans
      (List.map_id L.1))
  right_inv L := Subtype.ext (by
    dsimp only; rw [List.map_map]
    exact (List.map_congr_left fun _ _ ↦ by ext v; simp [Finset.mem_map_equiv]).trans
      (List.map_id L.1))

@[simp] theorem length_strictChainNonSimpleVertexCliqueEquiv
    (L : { L : List (Finset (PartZero (vertexCliqueIncidence G))) // L.IsChain (· ⊂ ·) ∧
      ∀ O ∈ L, O ∈ nonSimpleFamilyInters (baseFamily (vertexCliqueIncidence G)) }) :
    (strictChainNonSimpleVertexCliqueEquiv G L).1.length = L.1.length := by
  simp [strictChainNonSimpleVertexCliqueEquiv]

end VertexCliqueBridge

end BaseFamily

section SeriesPrefix

/-! ### 2. Clean-factor series step extraction, canonical base embeddings, and lifting -/

section GenericSeries

variable {cand : ∀ {V : Type u} [Fintype V] {k : ℕ}, OrderedPartiteGraph V k → Set (Finset V)}
  {W₀ : Type u} [Fintype W₀] {H : OrderedPartiteGraph W₀ 2}

/-- Any step `k` at which `factorSeries cand H k` is `some P` satisfies `1 ≤ k`. -/
theorem one_le_of_factorSeries_eq_some {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cand H k = some P) : 1 ≤ k := by
  cases k with | zero => simp at hP | succ _ => exact Nat.succ_pos _

/-- If `factorSeries cand H (k + 1) = some Q` with `1 ≤ k`, then step `k` is also `some`. -/
theorem isSome_factorSeries_of_succ_eq_some {k : ℕ} (hk : 1 ≤ k) {Q : PartiteGraphAt (k + 2)}
    (hQ : factorSeries cand H (k + 1) = some Q) : (factorSeries cand H k).isSome := by
  cases k with
  | zero => omega
  | succ i =>
    rw [Option.isSome_iff_ne_none]; intro hnone
    rw [factorSeries_succ_succ_of_none (cand := cand) (H := H) (i := i) hnone] at hQ; simp at hQ

/-- If step `k` is `some` and `1 ≤ m ≤ k`, then step `m` is `some`. -/
theorem isSome_factorSeries_of_le {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hk : (factorSeries cand H k).isSome) : (factorSeries cand H m).isSome := by
  by_contra hnone; rw [Option.not_isSome_iff_eq_none] at hnone
  rw [factorSeries_eq_none_of_le (cand := cand) (H := H) hnone hm hmk] at hk; simp at hk

/-- Step `k` of `factorSeries` uniquely determines its graph when `some`. -/
theorem factorSeries_prev_unique {k : ℕ} {P P' : PartiteGraphAt (k + 1)}
    (hP : factorSeries cand H k = some P) (hP' : factorSeries cand H k = some P') : P = P' :=
  Option.some.inj (hP.symm.trans hP')

/-- If `factorSeries cand H k = some P` and `factorSeries cand H (k + 1) = some Q`, then
`maximalCandidates (cand P.graph)` is nonempty. -/
theorem nonempty_maximalCandidates_of_factorSeries_succ_eq_some {k : ℕ}
    {P : PartiteGraphAt (k + 1)} {Q : PartiteGraphAt (k + 2)}
    (hP : factorSeries cand H k = some P) (hQ : factorSeries cand H (k + 1) = some Q) :
    (maximalCandidates (cand P.graph)).Nonempty := by
  cases k with
  | zero => simp at hP
  | succ _ => by_contra hne; rw [factorSeries_succ_succ_of_not_nonempty hP hne] at hQ; simp at hQ

/-- If `factorSeries cand H k = some P` and `factorSeries cand H (k + 1) = some Q`, then `Q` is
the `factorise` extension of `P`. -/
theorem eq_factorise_of_factorSeries_succ_eq_some {k : ℕ} {P : PartiteGraphAt (k + 1)}
    {Q : PartiteGraphAt (k + 2)} (hP : factorSeries cand H k = some P)
    (hQ : factorSeries cand H (k + 1) = some Q)
    (hne : (maximalCandidates (cand P.graph)).Nonempty)
    [Fintype (P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates (cand P.graph) })] :
    Q = ⟨P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates (cand P.graph) },
      factorise P.graph (cand P.graph) hne⟩ := by
  cases k with
  | zero => simp at hP
  | succ _ => exact Option.some.inj (hQ.symm.trans (factorSeries_succ_succ_of_nonempty hP hne))

/-- Extract the unique predecessor `P`, candidate nonemptiness `hne`, and `factorise` equality from
`factorSeries cand H (k + 1) = some Q` (`1 ≤ k`). -/
theorem exists_prev_of_factorSeries_succ_eq_some {k : ℕ} (hk : 1 ≤ k)
    {Q : PartiteGraphAt (k + 2)} (hQ : factorSeries cand H (k + 1) = some Q) :
    ∃ (P : PartiteGraphAt (k + 1)) (hne : (maximalCandidates (cand P.graph)).Nonempty),
      factorSeries cand H k = some P ∧ (∀ P', factorSeries cand H k = some P' → P' = P) ∧
      ∀ [Fintype (P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates (cand P.graph) })],
        Q = ⟨P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates (cand P.graph) },
          factorise P.graph (cand P.graph) hne⟩ := by
  have hs := isSome_factorSeries_of_succ_eq_some hk hQ
  have hP : factorSeries cand H k = some ((factorSeries cand H k).get hs) :=
    (Option.some_get hs).symm
  have hne := nonempty_maximalCandidates_of_factorSeries_succ_eq_some hP hQ
  refine ⟨_, hne, hP, fun _ hP' ↦ factorSeries_prev_unique hP' hP, ?_⟩
  intro _; exact eq_factorise_of_factorSeries_succ_eq_some hP hQ hne

end GenericSeries

section CleanSeriesEmbeddings

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- Part-preserving isomorphism between the `factorise` extension of `P` and the next graph `Q`
in `factorSeries cleanFactorCandidates H`. -/
noncomputable def cleanSeriesStepIso {k : ℕ} {P : PartiteGraphAt (k + 1)}
    {Q : PartiteGraphAt (k + 2)} (hP : factorSeries cleanFactorCandidates H k = some P)
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q) :
    PartiteIso (factorise P.graph (cleanFactorCandidates P.graph)
      (nonempty_maximalCandidates_of_factorSeries_succ_eq_some hP hQ)) Q.graph := by
  classical
  have hne := nonempty_maximalCandidates_of_factorSeries_succ_eq_some hP hQ
  have hEq : (⟨P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates
      (cleanFactorCandidates P.graph) },
      factorise P.graph (cleanFactorCandidates P.graph) hne⟩ : PartiteGraphAt (k + 2)) = Q :=
    (eq_factorise_of_factorSeries_succ_eq_some hP hQ hne).symm
  have hV := congrArg PartiteGraphAt.Vertex hEq
  exact
    { toFun := cast hV, invFun := cast hV.symm
      left_inv := fun _ ↦ by cases hEq; simp
      right_inv := fun _ ↦ by cases hEq; simp
      map_rel_iff' := by cases hEq; simp
      map_part := fun _ _ ↦ by cases hEq; simp }

/-- One-step canonical vertex embedding `P.Vertex ↪ Q.Vertex` along `Sum.inl`. -/
noncomputable def cleanSeriesStepEmbed {k : ℕ} {P : PartiteGraphAt (k + 1)}
    {Q : PartiteGraphAt (k + 2)} (hP : factorSeries cleanFactorCandidates H k = some P)
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q) : P.Vertex ↪ Q.Vertex :=
  Function.Embedding.inl.trans (cleanSeriesStepIso H hP hQ).toEquiv.toEmbedding

theorem cleanSeriesStepEmbed_eq_inl_of_eq {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P)
    (hne : (maximalCandidates (cleanFactorCandidates P.graph)).Nonempty) [Fintype (P.Vertex ⊕
      { X : Finset P.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P.graph) })]
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some ⟨P.Vertex ⊕
      { X : Finset P.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P.graph) },
      factorise P.graph (cleanFactorCandidates P.graph) hne⟩)
    (v : P.Vertex) : cleanSeriesStepEmbed H hP hQ v = Sum.inl v := by
  change (cleanSeriesStepIso H hP hQ).toRelIso.toEquiv.toFun (Sum.inl v) = Sum.inl v
  dsimp [cleanSeriesStepIso]

@[simp] theorem cleanSeriesStepEmbed_adj_iff {k : ℕ} {P : PartiteGraphAt (k + 1)}
    {Q : PartiteGraphAt (k + 2)} (hP : factorSeries cleanFactorCandidates H k = some P)
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q) (u v : P.Vertex) :
    Q.graph.graph.Adj (cleanSeriesStepEmbed H hP hQ u) (cleanSeriesStepEmbed H hP hQ v) ↔
      P.graph.graph.Adj u v := by simp [cleanSeriesStepEmbed]

theorem cleanSeriesStepEmbed_mem_part_of_lt {k : ℕ} {P : PartiteGraphAt (k + 1)}
    {Q : PartiteGraphAt (k + 2)} (hP : factorSeries cleanFactorCandidates H k = some P)
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q) {j : ℕ} (hj : j < k + 1)
    (v : P.Vertex) : cleanSeriesStepEmbed H hP hQ v ∈ Q.graph.part ⟨j, Nat.lt_succ_of_lt hj⟩ ↔
      v ∈ P.graph.part ⟨j, hj⟩ := by
  change (cleanSeriesStepIso H hP hQ) (Sum.inl v) ∈ Q.graph.part (⟨j, hj⟩ : Fin (k + 1)).castSucc
    ↔ _
  rw [PartiteIso.map_part_iff, factorise_part_castSucc]; simp

theorem exists_cleanSeriesStepEmbed_of_mem_part_of_lt {k : ℕ} {P : PartiteGraphAt (k + 1)}
    {Q : PartiteGraphAt (k + 2)} (hP : factorSeries cleanFactorCandidates H k = some P)
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q) {j : ℕ} (hj : j < k + 1)
    {w : Q.Vertex} (hw : w ∈ Q.graph.part ⟨j, Nat.lt_succ_of_lt hj⟩) :
    ∃ v : P.Vertex, v ∈ P.graph.part ⟨j, hj⟩ ∧ cleanSeriesStepEmbed H hP hQ v = w := by
  let e := cleanSeriesStepIso H hP hQ
  have hmem : e.symm w ∈ (factorise P.graph (cleanFactorCandidates P.graph)
      (nonempty_maximalCandidates_of_factorSeries_succ_eq_some hP hQ)).part
      ⟨j, Nat.lt_succ_of_lt hj⟩ := by rw [← e.map_part_iff, e.apply_symm_apply]; exact hw
  rw [factorise_part_of_lt hj] at hmem; obtain ⟨v, hv, heqv⟩ := hmem
  exact ⟨v, hv, by simpa [cleanSeriesStepEmbed, e] using congrArg e heqv ▸ e.apply_symm_apply w⟩

theorem exists_stepIso_inr_of_mem_part_last {k : ℕ} {P : PartiteGraphAt (k + 1)}
    {Q : PartiteGraphAt (k + 2)} (hP : factorSeries cleanFactorCandidates H k = some P)
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q)
    {x : Q.Vertex} (hx : x ∈ Q.graph.part ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) :
    ∃ X : { X : Finset P.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P.graph) },
      x = cleanSeriesStepIso H hP hQ (Sum.inr X) := by
  let e := cleanSeriesStepIso H hP hQ
  have hmem : e.symm x ∈ (factorise P.graph (cleanFactorCandidates P.graph)
      (nonempty_maximalCandidates_of_factorSeries_succ_eq_some hP hQ)).part (Fin.last (k + 1)) := by
    rw [← e.map_part_iff, e.apply_symm_apply]; exact hx
  rw [factorise_part_last] at hmem; obtain ⟨X, hX⟩ := hmem
  exact ⟨X, by rw [← e.apply_symm_apply x, ← hX]⟩

@[simp] theorem stepIso_inr_adj_stepEmbed_iff {k : ℕ} {P : PartiteGraphAt (k + 1)}
    {Q : PartiteGraphAt (k + 2)} (hP : factorSeries cleanFactorCandidates H k = some P)
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q)
    (X : { X : Finset P.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P.graph) })
    (v : P.Vertex) : Q.graph.graph.Adj (cleanSeriesStepIso H hP hQ (Sum.inr X))
      (cleanSeriesStepEmbed H hP hQ v) ↔ v ∈ X.1 := by
  change Q.graph.graph.Adj (cleanSeriesStepIso H hP hQ (Sum.inr X))
      (cleanSeriesStepIso H hP hQ (Sum.inl v)) ↔ v ∈ X.1
  rw [(cleanSeriesStepIso H hP hQ).map_adj_iff, factorise_adj_inr_inl]

/-- Canonical vertex embedding `P.Vertex ↪ Q.Vertex` between any two steps `m ≤ k` of the
clean-factor series. -/
noncomputable def cleanSeriesLift :
    ∀ {m k : ℕ} {P : PartiteGraphAt (m + 1)} {Q : PartiteGraphAt (k + 1)},
      m ≤ k → factorSeries cleanFactorCandidates H m = some P →
      factorSeries cleanFactorCandidates H k = some Q → P.Vertex ↪ Q.Vertex
  | m, 0, _, _, hmk, hP, _ => by obtain rfl : m = 0 := Nat.le_zero.mp hmk; exact absurd hP (by simp)
  | m, k + 1, P, Q, hmk, hP, hQ =>
    if hEq : m = k + 1 then
      (Equiv.cast (by
        subst hEq; exact congrArg PartiteGraphAt.Vertex (Option.some.inj (hP.symm.trans hQ)))
        ).toEmbedding
    else
      let hmle : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hmk hEq)
      let hs := isSome_factorSeries_of_succ_eq_some
        ((one_le_of_factorSeries_eq_some hP).trans hmle) hQ
      (cleanSeriesLift hmle hP (Option.some_get hs).symm).trans
        (cleanSeriesStepEmbed H (Option.some_get hs).symm hQ)

@[simp] theorem cleanSeriesLift_self {m : ℕ} {P : PartiteGraphAt (m + 1)}
    (hP : factorSeries cleanFactorCandidates H m = some P) (v : P.Vertex) :
    cleanSeriesLift H le_rfl hP hP v = v := by
  cases m with | zero => simp at hP | succ _ => simp [cleanSeriesLift]

theorem cleanSeriesLift_succ_right {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {R : PartiteGraphAt (k + 1)} {Q : PartiteGraphAt (k + 2)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hR : factorSeries cleanFactorCandidates H k = some R)
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q) (v : P.Vertex) :
    cleanSeriesLift H (Nat.le_succ_of_le hmk) hP hQ v =
      cleanSeriesStepEmbed H hR hQ (cleanSeriesLift H hmk hP hR v) := by
  have hne : m ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hmk)
  simp only [cleanSeriesLift, hne, ↓reduceDIte, Function.Embedding.trans_apply]
  have hcongr : ∀ {R₁ R₂ : PartiteGraphAt (k + 1)} (h1 : m ≤ k) (h2 : m ≤ k)
      (hR₁ : factorSeries cleanFactorCandidates H k = some R₁)
      (hR₂ : factorSeries cleanFactorCandidates H k = some R₂), R₁ = R₂ →
      cleanSeriesStepEmbed H hR₁ hQ (cleanSeriesLift H h1 hP hR₁ v) =
        cleanSeriesStepEmbed H hR₂ hQ (cleanSeriesLift H h2 hP hR₂ v) := by
    intro _ _ _ _ _ _ heq; cases heq; rfl
  exact hcongr _ hmk _ hR (factorSeries_prev_unique (Option.some_get _).symm hR)

theorem cleanSeriesLift_succ {k : ℕ} {P : PartiteGraphAt (k + 1)} {Q : PartiteGraphAt (k + 2)}
    (hP : factorSeries cleanFactorCandidates H k = some P)
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q) (v : P.Vertex) :
    cleanSeriesLift H (Nat.le_succ k) hP hQ v = cleanSeriesStepEmbed H hP hQ v := by
  rw [cleanSeriesLift_succ_right H le_rfl hP hP hQ v, cleanSeriesLift_self]

theorem cleanSeriesLift_succ_eq_inl_of_eq {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P)
    (hne : (maximalCandidates (cleanFactorCandidates P.graph)).Nonempty) [Fintype (P.Vertex ⊕
      { X : Finset P.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P.graph) })]
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some ⟨P.Vertex ⊕
      { X : Finset P.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P.graph) },
      factorise P.graph (cleanFactorCandidates P.graph) hne⟩)
    (v : P.Vertex) : cleanSeriesLift H (Nat.le_succ k) hP hQ v = Sum.inl v := by
  rw [cleanSeriesLift_succ, cleanSeriesStepEmbed_eq_inl_of_eq]

private lemma series_prev_of_succ {k : ℕ} (hk : 1 ≤ k) {Q : PartiteGraphAt (k + 2)}
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q) :
    ∃ R, factorSeries cleanFactorCandidates H k = some R :=
  Option.isSome_iff_exists.mp (isSome_factorSeries_of_succ_eq_some hk hQ)

theorem cleanSeriesLift_trans {m n k : ℕ} {P : PartiteGraphAt (m + 1)}
    {R : PartiteGraphAt (n + 1)} {Q : PartiteGraphAt (k + 1)} (hmn : m ≤ n) (hnk : n ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hR : factorSeries cleanFactorCandidates H n = some R)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) (v : P.Vertex) :
    cleanSeriesLift H hnk hR hQ (cleanSeriesLift H hmn hP hR v) =
      cleanSeriesLift H (hmn.trans hnk) hP hQ v := by
  induction k, hnk using Nat.le_induction with
  | base => cases factorSeries_prev_unique hR hQ; rw [cleanSeriesLift_self]
  | succ k hnk ih =>
    obtain ⟨S, hS⟩ := series_prev_of_succ H ((one_le_of_factorSeries_eq_some hR).trans hnk) hQ
    rw [cleanSeriesLift_succ_right H hnk hR hS hQ,
      cleanSeriesLift_succ_right H (hmn.trans hnk) hP hS hQ, ih hS]

@[simp] theorem cleanSeriesLift_adj_iff {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) (u v : P.Vertex) :
    Q.graph.graph.Adj (cleanSeriesLift H hmk hP hQ u) (cleanSeriesLift H hmk hP hQ v) ↔
      P.graph.graph.Adj u v := by
  induction k, hmk using Nat.le_induction with
  | base => cases factorSeries_prev_unique hP hQ; simp
  | succ k hmk ih =>
    obtain ⟨R, hR⟩ := series_prev_of_succ H ((one_le_of_factorSeries_eq_some hP).trans hmk) hQ
    rw [cleanSeriesLift_succ_right H hmk hP hR hQ, cleanSeriesLift_succ_right H hmk hP hR hQ,
      cleanSeriesStepEmbed_adj_iff, ih hR]

theorem cleanSeriesLift_mem_part_iff {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) {j : ℕ} (hj : j < m + 1)
    (v : P.Vertex) :
    cleanSeriesLift H hmk hP hQ v ∈ Q.graph.part ⟨j, by omega⟩ ↔ v ∈ P.graph.part ⟨j, hj⟩ := by
  induction k, hmk using Nat.le_induction with
  | base => cases factorSeries_prev_unique hP hQ; simp
  | succ k hmk ih =>
    obtain ⟨R, hR⟩ := series_prev_of_succ H ((one_le_of_factorSeries_eq_some hP).trans hmk) hQ
    rw [cleanSeriesLift_succ_right H hmk hP hR hQ,
      cleanSeriesStepEmbed_mem_part_of_lt H hR hQ (by omega), ih hR]

theorem exists_cleanSeriesLift_of_mem_part {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) {j : ℕ} (hj : j < m + 1)
    {w : Q.Vertex} (hw : w ∈ Q.graph.part ⟨j, by omega⟩) :
    ∃ v : P.Vertex, v ∈ P.graph.part ⟨j, hj⟩ ∧ cleanSeriesLift H hmk hP hQ v = w := by
  induction k, hmk using Nat.le_induction with
  | base => cases factorSeries_prev_unique hP hQ; exact ⟨w, hw, cleanSeriesLift_self H hP w⟩
  | succ k hmk ih =>
    obtain ⟨R, hR⟩ := series_prev_of_succ H ((one_le_of_factorSeries_eq_some hP).trans hmk) hQ
    obtain ⟨r, hr, hrw⟩ := exists_cleanSeriesStepEmbed_of_mem_part_of_lt H hR hQ (by omega) hw
    obtain ⟨v, hv, hvr⟩ := ih hR hr
    exact ⟨v, hv, by rw [cleanSeriesLift_succ_right H hmk hP hR hQ, hvr, hrw]⟩

theorem cleanSeriesLift_map_levelNbrFinset {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) {j : ℕ} (hj : j < m + 1)
    (x : P.Vertex) : Q.graph.levelNbrFinset ⟨j, by omega⟩ (cleanSeriesLift H hmk hP hQ x) =
      (P.graph.levelNbrFinset ⟨j, hj⟩ x).map (cleanSeriesLift H hmk hP hQ) := by
  ext w; simp only [OrderedPartiteGraph.mem_levelNbrFinset, Finset.mem_map]; constructor
  · rintro ⟨hadj, hpart⟩
    obtain ⟨v, hv, rfl⟩ := exists_cleanSeriesLift_of_mem_part H hmk hP hQ hj hpart
    exact ⟨v, ⟨(cleanSeriesLift_adj_iff H hmk hP hQ x v).mp hadj, hv⟩, rfl⟩
  · rintro ⟨v, ⟨hadj, hv⟩, rfl⟩
    exact ⟨(cleanSeriesLift_adj_iff H hmk hP hQ x v).mpr hadj,
      (cleanSeriesLift_mem_part_iff H hmk hP hQ hj v).mpr hv⟩

theorem cleanSeriesLift_image_levelNbr {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) {j : ℕ} (hj : j < m + 1)
    (x : P.Vertex) : Q.graph.levelNbr ⟨j, by omega⟩ (cleanSeriesLift H hmk hP hQ x) =
      cleanSeriesLift H hmk hP hQ '' P.graph.levelNbr ⟨j, hj⟩ x := by
  rw [← OrderedPartiteGraph.coe_levelNbrFinset, cleanSeriesLift_map_levelNbrFinset H hmk hP hQ hj x,
    Finset.coe_map, OrderedPartiteGraph.coe_levelNbrFinset]

/-- Canonical embedding of the base vertex type `W₀` into `P.Vertex` at any step `k ≥ 1` of the
clean-factor series. -/
noncomputable def cleanSeriesEmbedBase {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) : W₀ ↪ P.Vertex :=
  cleanSeriesLift H (one_le_of_factorSeries_eq_some hP) factorSeries_one hP

@[simp] theorem cleanSeriesEmbedBase_one (u : W₀) :
    cleanSeriesEmbedBase H (factorSeries_one (cand := cleanFactorCandidates) (H := H)) u = u :=
  cleanSeriesLift_self H factorSeries_one u

@[simp] theorem cleanSeriesEmbedBase_adj_iff {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) (u v : W₀) :
    P.graph.graph.Adj (cleanSeriesEmbedBase H hP u) (cleanSeriesEmbedBase H hP v) ↔
      H.graph.Adj u v :=
  cleanSeriesLift_adj_iff H (one_le_of_factorSeries_eq_some hP) factorSeries_one hP u v

@[simp] theorem cleanSeriesEmbedBase_mem_part_zero_iff {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) (u : W₀) :
    cleanSeriesEmbedBase H hP u ∈ P.graph.part 0 ↔ u ∈ H.part 0 :=
  cleanSeriesLift_mem_part_iff H (one_le_of_factorSeries_eq_some hP) factorSeries_one hP
    (j := 0) (by omega) u

@[simp] theorem cleanSeriesEmbedBase_mem_part_one_iff {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {h1 : 1 < k + 1} (u : W₀) :
    cleanSeriesEmbedBase H hP u ∈ P.graph.part ⟨1, h1⟩ ↔ u ∈ H.part 1 :=
  cleanSeriesLift_mem_part_iff H (one_le_of_factorSeries_eq_some hP) factorSeries_one hP
    (j := 1) (by omega) u

theorem exists_cleanSeriesEmbedBase_of_mem_part_zero {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {w : P.Vertex}
    (hw : w ∈ P.graph.part ⟨0, Nat.succ_pos k⟩) :
    ∃ u : PartZero H, cleanSeriesEmbedBase H hP u.1 = w :=
  let ⟨u, hu, h⟩ := exists_cleanSeriesLift_of_mem_part H (one_le_of_factorSeries_eq_some hP)
    factorSeries_one hP (j := 0) (by omega) hw; ⟨⟨u, hu⟩, h⟩

theorem exists_cleanSeriesEmbedBase_of_mem_part_one {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {h1 : 1 < k + 1} {w : P.Vertex}
    (hw : w ∈ P.graph.part ⟨1, h1⟩) :
    ∃ y : PartOne H, cleanSeriesEmbedBase H hP y.1 = w :=
  let ⟨y, hy, h⟩ := exists_cleanSeriesLift_of_mem_part H (one_le_of_factorSeries_eq_some hP)
    factorSeries_one hP (j := 1) (by omega) hw; ⟨⟨y, hy⟩, h⟩

theorem cleanSeriesLift_comp_embedBase {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) (u : W₀) :
    cleanSeriesLift H hmk hP hQ (cleanSeriesEmbedBase H hP u) = cleanSeriesEmbedBase H hQ u :=
  cleanSeriesLift_trans H (one_le_of_factorSeries_eq_some hP) hmk factorSeries_one hP hQ u

theorem cleanSeriesEmbedBase_step {k : ℕ} {P : PartiteGraphAt (k + 1)}
    {Q : PartiteGraphAt (k + 2)} (hP : factorSeries cleanFactorCandidates H k = some P)
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some Q) (u : W₀) :
    cleanSeriesEmbedBase H hQ u = cleanSeriesStepEmbed H hP hQ (cleanSeriesEmbedBase H hP u) := by
  rw [← cleanSeriesLift_succ H hP hQ, cleanSeriesLift_comp_embedBase]

theorem cleanSeriesEmbedBase_succ_eq_inl_of_eq {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P)
    (hne : (maximalCandidates (cleanFactorCandidates P.graph)).Nonempty) [Fintype (P.Vertex ⊕
      { X : Finset P.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P.graph) })]
    (hQ : factorSeries cleanFactorCandidates H (k + 1) = some ⟨P.Vertex ⊕
      { X : Finset P.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P.graph) },
      factorise P.graph (cleanFactorCandidates P.graph) hne⟩)
    (u : W₀) : cleanSeriesEmbedBase H hQ u = Sum.inl (cleanSeriesEmbedBase H hP u) := by
  rw [cleanSeriesEmbedBase_step H hP hQ, cleanSeriesStepEmbed_eq_inl_of_eq]

end CleanSeriesEmbeddings

end SeriesPrefix

end Papers.arxiv_2103_04451
