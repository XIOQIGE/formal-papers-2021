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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree

/-!
# Clique Intersections and Closure Families

This module develops the intersection-closure lattice of a finite set family
`F : V₁ → Finset V₀` and its specialization to the maximal cliques of a finite simple graph `G`.

## Main declarations

- `finsetInter`, `familyClosure`, `containing`, `containingFamily`, `nonSimpleFamilyInters`.
- `cliqueInterFun`, `cliqueInterFun_nonempty`, `cliqueClosure`, `nonSimpleCliqueInters`,
  `maximalCliquesContaining`, `containingCliqueFamily`.
- `containing_anti`, `finsetInter_containing_eq`, `subset_finsetInter_containing`,
  `subset_of_containing_subset`, `eq_of_containing_eq`.
- `containing_union`, `containing_biUnion`, `subset_of_iInter_containing_eq`,
  `subset_of_iInter_containing_eq_fin`.
- `univ_mem_familyClosure`, `inter_mem_familyClosure`, `iInter_mem_familyClosure`,
  `inter_mem_containingFamily`, `iInter_mem_containingFamily`,
  `containing_finsetInter_eq_of_mem_containingFamily`,
  `existsUnique_mem_familyClosure_containing_eq`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  - Definition 8 (lines 428–430): `finsetInter`, `familyClosure`,
    `nonSimpleFamilyInters`, `mem_nonSimpleFamilyInters_def`, `mem_nonSimpleFamilyInters_iff`,
    `cliqueClosure`, `nonSimpleCliqueInters`.
  - Definition 9 (lines 432–437): `containing`, `containingFamily`,
    `maximalCliquesContaining`, `containingCliqueFamily`.
  - Remark 1 (lines 443–449): `containing_anti`, `finsetInter_containing_eq`,
    `subset_finsetInter_containing`, `subset_of_containing_subset`, `eq_of_containing_eq`.
  - Remark 2 (lines 451–463): `containing_union`, `containing_biUnion`,
    `subset_of_iInter_containing_eq`, `subset_of_iInter_containing_eq_fin`.
  - Lemma 1 intersection closure (lines 465–473): `univ_mem_familyClosure`,
    `inter_mem_familyClosure`, `iInter_mem_familyClosure`, `inter_mem_containingFamily`,
    `iInter_mem_containingFamily`, `containing_finsetInter_eq_of_mem_containingFamily`,
    `existsUnique_mem_familyClosure_containing_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

section FamilyClosure

variable {V₀ V₁ : Type*}

/-! ### Finite set-family intersection closure and containing sets -/

/-- The intersection of all sets `F y` for `y ∈ P`, with the empty intersection equal to
`Finset.univ`. -/
noncomputable def finsetInter [Fintype V₀] (F : V₁ → Finset V₀) (P : Finset V₁) : Finset V₀ := by
  classical exact Finset.univ.filter fun v ↦ ∀ y ∈ P, v ∈ F y

/-- Unfolding identity for `finsetInter` with any decidability instance. -/
theorem finsetInter_def [Fintype V₀] (F : V₁ → Finset V₀) (P : Finset V₁)
    [DecidablePred fun v ↦ ∀ y ∈ P, v ∈ F y] :
    finsetInter F P = Finset.univ.filter fun v ↦ ∀ y ∈ P, v ∈ F y := by
  classical rw [finsetInter]; ext v; simp

@[simp, grind =]
theorem mem_finsetInter [Fintype V₀] {F : V₁ → Finset V₀} {P : Finset V₁} {v : V₀} :
    v ∈ finsetInter F P ↔ ∀ y ∈ P, v ∈ F y := by
  classical simp [finsetInter_def]

/-- The empty intersection in `V₀` is `Finset.univ`. -/
@[simp]
theorem finsetInter_empty [Fintype V₀] (F : V₁ → Finset V₀) :
    finsetInter F ∅ = Finset.univ := by
  ext v; simp

/-- A singleton intersection `finsetInter F {y}` equals `F y`. -/
@[simp]
theorem finsetInter_singleton [Fintype V₀] (F : V₁ → Finset V₀) (y : V₁) :
    finsetInter F {y} = F y := by
  ext v; simp

/-- Intersection over a union splits as the binary intersection. -/
theorem finsetInter_union [Fintype V₀] [DecidableEq V₀] [DecidableEq V₁]
    (F : V₁ → Finset V₀) (P Q : Finset V₁) :
    finsetInter F (P ∪ Q) = finsetInter F P ∩ finsetInter F Q := by
  ext v; simp [Finset.mem_union, Finset.mem_inter, or_imp, forall_and]

/-- `finsetInter F` is antitone with respect to inclusion on index finsets. -/
theorem finsetInter_anti [Fintype V₀] {F : V₁ → Finset V₀} {P Q : Finset V₁}
    (hPQ : P ⊆ Q) : finsetInter F Q ⊆ finsetInter F P :=
  fun _ hv ↦ mem_finsetInter.mpr fun y hy ↦ mem_finsetInter.mp hv y (hPQ hy)

/-- A subset `A` lies in `finsetInter F P` iff `A ⊆ F y` for every `y ∈ P`. -/
theorem subset_finsetInter_iff [Fintype V₀] {F : V₁ → Finset V₀} {A : Finset V₀}
    {P : Finset V₁} : A ⊆ finsetInter F P ↔ ∀ y ∈ P, A ⊆ F y :=
  ⟨fun hAP y hy _ hv ↦ mem_finsetInter.mp (hAP hv) y hy,
    fun h _ hv ↦ mem_finsetInter.mpr fun y hy ↦ h y hy hv⟩

/-- The intersection closure `O'` of a finite set family `F : V₁ → Finset V₀`, consisting of all
intersections `finsetInter F P` for `P : Finset V₁`. -/
noncomputable def familyClosure [Fintype V₀] [Fintype V₁] (F : V₁ → Finset V₀) :
    Finset (Finset V₀) := by
  classical exact Finset.univ.image (finsetInter F)

/-- Unfolding identity for `familyClosure` using any `DecidableEq V₀`. -/
theorem familyClosure_def [Fintype V₀] [Fintype V₁] [DecidableEq V₀] (F : V₁ → Finset V₀) :
    familyClosure F = Finset.univ.image (finsetInter F) := by
  classical rw [familyClosure]; ext O; simp

@[simp, grind =]
theorem mem_familyClosure_iff [Fintype V₀] [Fintype V₁] {F : V₁ → Finset V₀}
    {O : Finset V₀} : O ∈ familyClosure F ↔ ∃ P : Finset V₁, O = finsetInter F P := by
  classical simp [familyClosure_def, eq_comm]

/-- Every member `F y` of the family belongs to `familyClosure F`. -/
theorem apply_mem_familyClosure [Fintype V₀] [Fintype V₁] (F : V₁ → Finset V₀) (y : V₁) :
    F y ∈ familyClosure F :=
  mem_familyClosure_iff.mpr ⟨{y}, (finsetInter_singleton F y).symm⟩

/-- The set `K(A)` of indices `y : V₁` whose image `F y` contains `A`. -/
noncomputable def containing [Fintype V₁] (F : V₁ → Finset V₀) (A : Finset V₀) : Finset V₁ := by
  classical exact Finset.univ.filter fun y ↦ A ⊆ F y

/-- Unfolding identity for `containing` with any decidability instance. -/
theorem containing_def [Fintype V₁] (F : V₁ → Finset V₀) (A : Finset V₀)
    [DecidablePred fun y ↦ A ⊆ F y] :
    containing F A = Finset.univ.filter fun y ↦ A ⊆ F y := by
  classical rw [containing]; ext y; simp

@[simp, grind =]
theorem mem_containing_iff [Fintype V₁] {F : V₁ → Finset V₀} {A : Finset V₀} {y : V₁} :
    y ∈ containing F A ↔ A ⊆ F y := by
  classical simp [containing_def]

/-- Every index in `V₁` contains the empty finset. -/
@[simp]
theorem containing_empty [Fintype V₁] (F : V₁ → Finset V₀) :
    containing F ∅ = Finset.univ := by
  ext y; simp

/-- The family `C` of containing index sets `{containing F O | O ∈ familyClosure F}`. -/
noncomputable def containingFamily [Fintype V₀] [Fintype V₁] (F : V₁ → Finset V₀) :
    Finset (Finset V₁) := by
  classical exact (familyClosure F).image (containing F)

/-- Unfolding identity for `containingFamily` using any `DecidableEq V₁`. -/
theorem containingFamily_def [Fintype V₀] [Fintype V₁] [DecidableEq V₁] (F : V₁ → Finset V₀) :
    containingFamily F = (familyClosure F).image (containing F) := by
  classical rw [containingFamily]; ext S; simp

@[simp, grind =]
theorem mem_containingFamily_iff [Fintype V₀] [Fintype V₁] {F : V₁ → Finset V₀}
    {S : Finset V₁} :
    S ∈ containingFamily F ↔ ∃ O ∈ familyClosure F, containing F O = S := by
  classical simp [containingFamily_def]

/-- The non-simple intersections `O` of `F`: elements of `familyClosure F` of size at least `2`
obtained as the intersection of at least `2` distinct indices in `V₁`. -/
noncomputable def nonSimpleFamilyInters [Fintype V₀] [Fintype V₁] (F : V₁ → Finset V₀) :
    Finset (Finset V₀) := by
  classical
  exact (familyClosure F).filter fun O ↦
    2 ≤ O.card ∧ ∃ k ≥ 2, ∃ c : Fin k → V₁, Function.Injective c ∧
      O = Finset.univ.filter fun v ↦ ∀ i, v ∈ F (c i)

/-- Direct membership characterization of `nonSimpleFamilyInters` in terms of
injective `k`-tuples of indices (`k ≥ 2`). -/
theorem mem_nonSimpleFamilyInters_def [Fintype V₀] [Fintype V₁] [DecidableEq V₀]
    {F : V₁ → Finset V₀} {O : Finset V₀} :
    O ∈ nonSimpleFamilyInters F ↔
      O ∈ familyClosure F ∧ 2 ≤ O.card ∧
        ∃ k ≥ 2, ∃ c : Fin k → V₁, Function.Injective c ∧
          O = Finset.univ.filter fun v ↦ ∀ i, v ∈ F (c i) := by
  classical
  rw [nonSimpleFamilyInters, Finset.mem_filter]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun k ↦ and_congr_right fun _ ↦
      exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> ext v <;> simp [Finset.ext_iff.mp h v]

/-! ### Galois properties and containment laws -/

/-- `containing F` is antitone with respect to inclusion. -/
theorem containing_anti [Fintype V₁] {F : V₁ → Finset V₀} {A B : Finset V₀} (hAB : A ⊆ B) :
    containing F B ⊆ containing F A :=
  fun _ hy ↦ mem_containing_iff.mpr (hAB.trans (mem_containing_iff.mp hy))

/-- Every member `O ∈ familyClosure F` equals the intersection of all sets `F y` with
`y ∈ containing F O`. -/
theorem finsetInter_containing_eq [Fintype V₀] [Fintype V₁] {F : V₁ → Finset V₀}
    {O : Finset V₀} (hO : O ∈ familyClosure F) :
    finsetInter F (containing F O) = O := by
  obtain ⟨P, rfl⟩ := mem_familyClosure_iff.mp hO
  refine Finset.Subset.antisymm ?_ ?_
  · refine finsetInter_anti fun y hy ↦ mem_containing_iff.mpr ?_
    exact fun _ hv ↦ mem_finsetInter.mp hv y hy
  · exact subset_finsetInter_iff.mpr fun _ hy ↦ mem_containing_iff.mp hy

/-- Every finset `A` is contained in the closure `finsetInter F (containing F A)`. -/
theorem subset_finsetInter_containing [Fintype V₀] [Fintype V₁] {F : V₁ → Finset V₀}
    {A : Finset V₀} : A ⊆ finsetInter F (containing F A) :=
  subset_finsetInter_iff.mpr fun _ hy ↦ mem_containing_iff.mp hy

/-- If `O ∈ familyClosure F` and `containing F O ⊆ containing F A`, then `A ⊆ O`. -/
theorem subset_of_containing_subset [Fintype V₀] [Fintype V₁] {F : V₁ → Finset V₀}
    {A O : Finset V₀} (hO : O ∈ familyClosure F)
    (hsub : containing F O ⊆ containing F A) : A ⊆ O := by
  calc
    A ⊆ finsetInter F (containing F A) := subset_finsetInter_containing
    _ ⊆ finsetInter F (containing F O) := finsetInter_anti hsub
    _ = O := finsetInter_containing_eq hO

/-- Two members of `familyClosure F` with equal containing sets are equal. -/
theorem eq_of_containing_eq [Fintype V₀] [Fintype V₁] {F : V₁ → Finset V₀}
    {O₁ O₂ : Finset V₀} (hO₁ : O₁ ∈ familyClosure F) (hO₂ : O₂ ∈ familyClosure F)
    (heq : containing F O₁ = containing F O₂) : O₁ = O₂ := by
  rw [← finsetInter_containing_eq hO₁, ← finsetInter_containing_eq hO₂, heq]

/-- Cardinality characterization of `nonSimpleFamilyInters`: a closed set `O` lies in
`nonSimpleFamilyInters F` iff `2 ≤ O.card` and `2 ≤ (containing F O).card`. -/
@[simp, grind =]
theorem mem_nonSimpleFamilyInters_iff [Fintype V₀] [Fintype V₁] {F : V₁ → Finset V₀}
    {O : Finset V₀} :
    O ∈ nonSimpleFamilyInters F ↔
      O ∈ familyClosure F ∧ 2 ≤ O.card ∧ 2 ≤ (containing F O).card := by
  classical
  rw [mem_nonSimpleFamilyInters_def]
  refine and_congr_right fun hO ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, hk, c, hc, hOeq⟩
    have hsub : ∀ i : Fin k, c i ∈ containing F O := fun i ↦ mem_containing_iff.mpr fun v hv ↦ by
      rw [hOeq, Finset.mem_filter] at hv
      exact hv.2 i
    have hcard : k ≤ (containing F O).card := by
      have hinj : (Finset.univ : Finset (Fin k)).image c ⊆ containing F O := by
        intro y hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        exact hsub i
      calc
        k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
        _ = ((Finset.univ : Finset (Fin k)).image c).card :=
          (Finset.card_image_of_injective Finset.univ hc).symm
        _ ≤ (containing F O).card := Finset.card_le_card hinj
    exact hk.trans hcard
  · intro hK
    let e : Fin (containing F O).card ≃ containing F O := (Finset.equivFin (containing F O)).symm
    refine ⟨(containing F O).card, hK, fun i ↦ (e i).1, Subtype.val_injective.comp e.injective,
      ?_⟩
    ext v
    rw [Finset.mem_filter]
    constructor
    · intro hv
      refine ⟨Finset.mem_univ v, fun i ↦ ?_⟩
      exact (mem_containing_iff.mp (e i).2) hv
    · rintro ⟨-, hall⟩
      rw [← finsetInter_containing_eq hO, mem_finsetInter]
      intro y hy
      obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
      simpa [hi] using hall i

/-- `containing F` turns binary unions into binary intersections. -/
theorem containing_union [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (F : V₁ → Finset V₀) (A B : Finset V₀) :
    containing F (A ∪ B) = containing F A ∩ containing F B := by
  ext y; simp [Finset.union_subset_iff]

/-- `containing F` turns indexed unions `s.biUnion A` into filtered intersections of
`containing F (A i)`. -/
theorem containing_biUnion {ι : Type*} [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (F : V₁ → Finset V₀) (s : Finset ι) (A : ι → Finset V₀) :
    containing F (s.biUnion A) = Finset.univ.filter fun y ↦ ∀ i ∈ s, y ∈ containing F (A i) := by
  ext y; simp [Finset.biUnion_subset_iff_forall_subset]

/-- If `O ∈ familyClosure F` and `⋂ i ∈ s, containing F (A i) = containing F O`, then `A i ⊆ O`
for every `i ∈ s`. -/
theorem subset_of_iInter_containing_eq {ι : Type*} [Fintype V₀] [Fintype V₁]
    {F : V₁ → Finset V₀} {s : Finset ι} {A : ι → Finset V₀} {O : Finset V₀}
    (hO : O ∈ familyClosure F)
    (heq : finsetInter (fun i ↦ containing F (A i)) s = containing F O) :
    ∀ i ∈ s, A i ⊆ O := by
  intro i hi
  refine subset_of_containing_subset hO ?_
  intro y hy
  exact mem_finsetInter.mp (heq.symm ▸ hy) i hi

/-- `Fin n` specialization of `subset_of_iInter_containing_eq` (valid for all `n : ℕ`).
-/
theorem subset_of_iInter_containing_eq_fin {n : ℕ} [Fintype V₀] [Fintype V₁]
    {F : V₁ → Finset V₀} {A : Fin n → Finset V₀} {O : Finset V₀}
    (hO : O ∈ familyClosure F)
    (heq : finsetInter (fun i ↦ containing F (A i)) Finset.univ = containing F O) :
    ∀ i : Fin n, A i ⊆ O :=
  fun i ↦ subset_of_iInter_containing_eq hO heq i (Finset.mem_univ i)

/-! ### Intersection closure of `familyClosure` and `containingFamily` -/

/-- `Finset.univ` belongs to `familyClosure F` as the empty intersection. -/
theorem univ_mem_familyClosure [Fintype V₀] [Fintype V₁] (F : V₁ → Finset V₀) :
    Finset.univ ∈ familyClosure F :=
  mem_familyClosure_iff.mpr ⟨∅, (finsetInter_empty F).symm⟩

private lemma mem_familyClosure_of_finsetInter_containing_subset [Fintype V₀] [Fintype V₁]
    {F : V₁ → Finset V₀} {A : Finset V₀}
    (hsub : finsetInter F (containing F A) ⊆ A) : A ∈ familyClosure F :=
  mem_familyClosure_iff.mpr
    ⟨containing F A, Finset.Subset.antisymm subset_finsetInter_containing hsub⟩

/-- `familyClosure F` is closed under arbitrary finite intersections. -/
theorem iInter_mem_familyClosure {ι : Type*} [Fintype V₀] [Fintype V₁]
    {F : V₁ → Finset V₀} {s : Finset ι} {O : ι → Finset V₀}
    (hO : ∀ i ∈ s, O i ∈ familyClosure F) :
    finsetInter O s ∈ familyClosure F := by
  refine mem_familyClosure_of_finsetInter_containing_subset fun v hv ↦ ?_
  refine mem_finsetInter.mpr fun i hi ↦ ?_
  have hsub : finsetInter O s ⊆ O i := fun _ hx ↦ mem_finsetInter.mp hx i hi
  have hle := finsetInter_anti (F := F) (containing_anti (F := F) hsub)
  rw [finsetInter_containing_eq (hO i hi)] at hle
  exact hle hv

/-- `familyClosure F` is closed under binary intersections. -/
theorem inter_mem_familyClosure [Fintype V₀] [Fintype V₁] [DecidableEq V₀]
    {F : V₁ → Finset V₀} {O₁ O₂ : Finset V₀}
    (h₁ : O₁ ∈ familyClosure F) (h₂ : O₂ ∈ familyClosure F) :
    O₁ ∩ O₂ ∈ familyClosure F := by
  refine mem_familyClosure_of_finsetInter_containing_subset fun v hv ↦ ?_
  have hsub₁ : finsetInter F (containing F (O₁ ∩ O₂)) ⊆ O₁ :=
    (finsetInter_anti (containing_anti Finset.inter_subset_left)).trans
      (finsetInter_containing_eq h₁).subset
  have hsub₂ : finsetInter F (containing F (O₁ ∩ O₂)) ⊆ O₂ :=
    (finsetInter_anti (containing_anti Finset.inter_subset_right)).trans
      (finsetInter_containing_eq h₂).subset
  exact Finset.mem_inter.mpr ⟨hsub₁ hv, hsub₂ hv⟩

/-- `containingFamily F` is closed under arbitrary finite intersections. -/
theorem iInter_mem_containingFamily {ι : Type*} [Fintype V₀] [Fintype V₁]
    {F : V₁ → Finset V₀} {s : Finset ι} {S : ι → Finset V₁}
    (hS : ∀ i ∈ s, S i ∈ containingFamily F) :
    finsetInter S s ∈ containingFamily F := by
  refine mem_containingFamily_iff.mpr
    ⟨finsetInter F (finsetInter S s), mem_familyClosure_iff.mpr ⟨_, rfl⟩, ?_⟩
  ext y
  rw [mem_containing_iff, mem_finsetInter]
  constructor
  · intro hy i hi
    obtain ⟨Oᵢ, hOᵢ, hSᵢ⟩ := mem_containingFamily_iff.mp (hS i hi)
    have hsub : finsetInter S s ⊆ S i := fun _ hx ↦ mem_finsetInter.mp hx i hi
    have hOsub : Oᵢ ⊆ finsetInter F (finsetInter S s) := by
      rw [← finsetInter_containing_eq hOᵢ, hSᵢ]
      exact finsetInter_anti hsub
    rw [← hSᵢ, mem_containing_iff]
    exact hOsub.trans hy
  · intro hy v hv
    exact mem_finsetInter.mp hv y (mem_finsetInter.mpr hy)

/-- `containingFamily F` is closed under binary intersections. -/
theorem inter_mem_containingFamily [Fintype V₀] [Fintype V₁] [DecidableEq V₁]
    {F : V₁ → Finset V₀} {S₁ S₂ : Finset V₁}
    (h₁ : S₁ ∈ containingFamily F) (h₂ : S₂ ∈ containingFamily F) :
    S₁ ∩ S₂ ∈ containingFamily F := by
  refine mem_containingFamily_iff.mpr
    ⟨finsetInter F (S₁ ∩ S₂), mem_familyClosure_iff.mpr ⟨_, rfl⟩, ?_⟩
  ext y
  rw [mem_containing_iff, Finset.mem_inter]
  constructor
  · intro hy
    obtain ⟨O₁, hO₁, hS₁⟩ := mem_containingFamily_iff.mp h₁
    obtain ⟨O₂, hO₂, hS₂⟩ := mem_containingFamily_iff.mp h₂
    have hsub₁ : O₁ ⊆ finsetInter F (S₁ ∩ S₂) := by
      rw [← finsetInter_containing_eq hO₁, hS₁]
      exact finsetInter_anti Finset.inter_subset_left
    have hsub₂ : O₂ ⊆ finsetInter F (S₁ ∩ S₂) := by
      rw [← finsetInter_containing_eq hO₂, hS₂]
      exact finsetInter_anti Finset.inter_subset_right
    rw [← hS₁, ← hS₂, mem_containing_iff, mem_containing_iff]
    exact ⟨hsub₁.trans hy, hsub₂.trans hy⟩
  · intro hy v hv
    exact mem_finsetInter.mp hv y (Finset.mem_inter.mpr hy)

/-- For every `S ∈ containingFamily F`, the canonical preimage `finsetInter F S` has containing
set equal to `S`. -/
theorem containing_finsetInter_eq_of_mem_containingFamily [Fintype V₀] [Fintype V₁]
    {F : V₁ → Finset V₀} {S : Finset V₁} (hS : S ∈ containingFamily F) :
    containing F (finsetInter F S) = S := by
  obtain ⟨O, hO, rfl⟩ := mem_containingFamily_iff.mp hS
  rw [finsetInter_containing_eq hO]

/-- Every `S ∈ containingFamily F` has a unique preimage `O ∈ familyClosure F` with
`containing F O = S`, canonically given by `finsetInter F S`. -/
theorem existsUnique_mem_familyClosure_containing_eq [Fintype V₀] [Fintype V₁]
    {F : V₁ → Finset V₀} {S : Finset V₁} (hS : S ∈ containingFamily F) :
    ∃! O ∈ familyClosure F, containing F O = S := by
  refine ⟨finsetInter F S,
    ⟨mem_familyClosure_iff.mpr ⟨S, rfl⟩, containing_finsetInter_eq_of_mem_containingFamily hS⟩,
    fun O' ⟨hO', heq⟩ ↦ ?_⟩
  rw [← finsetInter_containing_eq hO', heq]

end FamilyClosure

section SimpleGraphSpecialization

variable {V : Type*} [Fintype V]

/-! ### Specialization to maximal cliques of a finite simple graph -/

/-- The family map sending each maximal clique of `G` (viewed as a subtype of `Finset V`) to
its underlying vertex finset. -/
def cliqueInterFun (G : SimpleGraph V) :
    { C : Finset V // C ∈ G.maximalCliquesFinset } → Finset V :=
  fun C ↦ C.1

@[simp]
theorem cliqueInterFun_apply (G : SimpleGraph V)
    (C : { C : Finset V // C ∈ G.maximalCliquesFinset }) :
    cliqueInterFun G C = C.1 := rfl

/-- When `V` is nonempty, `G` admits at least one inclusion-maximal clique. -/
theorem cliqueInterFun_nonempty [Nonempty V] (G : SimpleGraph V) :
    Nonempty { C : Finset V // C ∈ G.maximalCliquesFinset } := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨C, hC, -⟩ := G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp)
  exact ⟨⟨C, hC⟩⟩

/-- Canonical `Nonempty` instance on the type of inclusion-maximal cliques of a nonempty finite
graph `G`. -/
local instance instNonemptyMaximalClique [Nonempty V] (G : SimpleGraph V) :
    Nonempty { C : Finset V // C ∈ G.maximalCliquesFinset } :=
  cliqueInterFun_nonempty G

/-- The intersection closure `O'` of the maximal cliques of `G`. -/
noncomputable def cliqueClosure (G : SimpleGraph V) : Finset (Finset V) :=
  familyClosure (cliqueInterFun G)

/-- Unfolding identity for `cliqueClosure`. -/
theorem cliqueClosure_def (G : SimpleGraph V) :
    cliqueClosure G = familyClosure (cliqueInterFun G) := rfl

@[simp]
theorem mem_cliqueClosure_iff {G : SimpleGraph V} {O : Finset V} :
    O ∈ cliqueClosure G ↔ O ∈ familyClosure (cliqueInterFun G) := Iff.rfl

/-- The non-simple intersections `O` of the maximal cliques of `G`. -/
noncomputable def nonSimpleCliqueInters (G : SimpleGraph V) : Finset (Finset V) :=
  nonSimpleFamilyInters (cliqueInterFun G)

/-- Unfolding identity for `nonSimpleCliqueInters SimpleGraph`. -/
theorem nonSimpleCliqueInters_def (G : SimpleGraph V) :
    nonSimpleCliqueInters G = nonSimpleFamilyInters (cliqueInterFun G) := rfl

@[simp]
theorem mem_nonSimpleCliqueInters_iff {G : SimpleGraph V} {O : Finset V} :
    O ∈ nonSimpleCliqueInters G ↔ O ∈ nonSimpleFamilyInters (cliqueInterFun G) := Iff.rfl

/-- The finset `K(A)` of maximal cliques of `G` containing a vertex subset `A`. -/
noncomputable def maximalCliquesContaining (G : SimpleGraph V) (A : Finset V) :
    Finset { C : Finset V // C ∈ G.maximalCliquesFinset } :=
  containing (cliqueInterFun G) A

/-- Unfolding identity for `maximalCliquesContaining`. -/
theorem maximalCliquesContaining_def (G : SimpleGraph V) (A : Finset V) :
    maximalCliquesContaining G A = containing (cliqueInterFun G) A := rfl

@[simp]
theorem mem_maximalCliquesContaining_iff {G : SimpleGraph V} {A : Finset V}
    {C : { C : Finset V // C ∈ G.maximalCliquesFinset }} :
    C ∈ maximalCliquesContaining G A ↔ A ⊆ C.1 := by
  simp [maximalCliquesContaining_def]

/-- The family `C` of containing maximal-clique sets `{K(O) | O ∈ cliqueClosure G}`. -/
noncomputable def containingCliqueFamily (G : SimpleGraph V) :
    Finset (Finset { C : Finset V // C ∈ G.maximalCliquesFinset }) :=
  containingFamily (cliqueInterFun G)

/-- Unfolding identity for `containingCliqueFamily`. -/
theorem containingCliqueFamily_def (G : SimpleGraph V) :
    containingCliqueFamily G = containingFamily (cliqueInterFun G) := rfl

@[simp]
theorem mem_containingCliqueFamily_iff {G : SimpleGraph V}
    {S : Finset { C : Finset V // C ∈ G.maximalCliquesFinset }} :
    S ∈ containingCliqueFamily G ↔ S ∈ containingFamily (cliqueInterFun G) := Iff.rfl

/-- Lemma 1 (`\mathcal{O}'` empty intersection): `Finset.univ` belongs to `cliqueClosure G`. -/
theorem univ_mem_cliqueClosure (G : SimpleGraph V) : Finset.univ ∈ cliqueClosure G :=
  univ_mem_familyClosure (cliqueInterFun G)

/-- Lemma 1 (`\mathcal{O}'` binary intersection): `cliqueClosure G` is closed under binary
intersections. -/
theorem inter_mem_cliqueClosure [DecidableEq V] {G : SimpleGraph V} {O₁ O₂ : Finset V}
    (h₁ : O₁ ∈ cliqueClosure G) (h₂ : O₂ ∈ cliqueClosure G) :
    O₁ ∩ O₂ ∈ cliqueClosure G :=
  inter_mem_familyClosure h₁ h₂

/-- Lemma 1 (`\mathcal{O}'` finite intersection): `cliqueClosure G` is closed under arbitrary
finite intersections. -/
theorem iInter_mem_cliqueClosure {ι : Type*} {G : SimpleGraph V} {s : Finset ι}
    {O : ι → Finset V} (hO : ∀ i ∈ s, O i ∈ cliqueClosure G) :
    finsetInter O s ∈ cliqueClosure G :=
  iInter_mem_familyClosure hO

/-- Lemma 1 (`\mathcal{C}` binary intersection): `containingCliqueFamily G` is closed under
binary intersections. -/
theorem inter_mem_containingCliqueFamily [DecidableEq V] {G : SimpleGraph V}
    {S₁ S₂ : Finset { C : Finset V // C ∈ G.maximalCliquesFinset }}
    (h₁ : S₁ ∈ containingCliqueFamily G) (h₂ : S₂ ∈ containingCliqueFamily G) :
    S₁ ∩ S₂ ∈ containingCliqueFamily G :=
  inter_mem_containingFamily h₁ h₂

/-- Lemma 1 (`\mathcal{C}` finite intersection): `containingCliqueFamily G` is closed under
arbitrary finite intersections. -/
theorem iInter_mem_containingCliqueFamily {ι : Type*} {G : SimpleGraph V} {s : Finset ι}
    {S : ι → Finset { C : Finset V // C ∈ G.maximalCliquesFinset }}
    (hS : ∀ i ∈ s, S i ∈ containingCliqueFamily G) :
    finsetInter S s ∈ containingCliqueFamily G :=
  iInter_mem_containingFamily hS

end SimpleGraphSpecialization

end Papers.arxiv_2103_04451
