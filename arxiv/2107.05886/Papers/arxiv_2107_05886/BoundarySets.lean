module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05886.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Sets for Sparse Hypergraphs and Digraphs

Formalizes boundary sets, vertex degrees, the Unlabeled Boundary Lemma (`main.tex:1443–1487`),
Lemma `le:lotofboundaries2` (`r = 2`, `main.tex:1777–1812`), and Lemma `le:lotofboundaries`
(general `r ≥ 2`, `main.tex:1489–1590`) from Sections 4.3 and 4.5 of Albert Atserias and Víctor
Dalmau, *Promise Constraint Satisfaction and Width* (`arXiv:2107.05886`).
-/

public section

namespace Papers.arxiv_2107_05886

/-! ### Boundary Sets, Vertex Degrees, and Assumption A1 Consequences -/

/-- A subset `D ⊆ J.dom` is a boundary set of a substructure `J` with respect to `S` if `D` is
nonempty and every homomorphism from `J|_{J \ D}` to `S` extends to a homomorphism `J → S`
(`main.tex:1419–1421`). -/
@[expose] def IsBoundarySet {r n : ℕ} {D_S : Type*}
    (S : RelStructure (singleRelSig r) D_S)
    {I : RelStructure (singleRelSig r) (Fin n)} (J : Substructure I) (D : Set (Fin n)) : Prop :=
  D.Nonempty ∧ D ⊆ J.dom ∧
    ∀ h : Hom (J.restrictDom Dᶜ).toRelStructure S,
      ∃ h' : Hom J.toRelStructure S,
        ∀ (x : Fin n) (hx : x ∈ J.dom) (hxD : x ∉ D), h' ⟨x, hx⟩ = h ⟨x, hx, hxD⟩

/-- Finite set of tuples in a substructure `J` of an `r`-ary structure on `Fin n`. -/
noncomputable def tupleSet {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (J : Substructure I) : Finset (Fin r → Fin n) :=
  by classical exact (J.rel ()).toFinset

theorem mem_tupleSet {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    {J : Substructure I} {t : Fin r → Fin n} :
    t ∈ tupleSet J ↔ t ∈ J.rel () := by
  classical
  simp [tupleSet]

theorem card_tupleSet {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (J : Substructure I) : (tupleSet J).card = Nat.card (J.rel ()) := by
  classical
  rw [tupleSet, Set.toFinset_card, Nat.card_eq_fintype_card]

/-- Degree of a vertex `x` in `J`: the number of tuples of `J.rel ()` in which `x` appears
(`main.tex:1425–1426`). -/
noncomputable def vertexDegree {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (J : Substructure I) (x : Fin n) : ℕ := by
  classical
  exact ((tupleSet J).filter fun t ↦ x ∈ Finset.univ.image t).card

/-- Removing all vertices of degree `0` from `J` leaves a substructure `J₀` with the same tuples. -/
@[expose] noncomputable def stripIsolated {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (J : Substructure I) : Substructure I where
  dom := {x ∈ J.dom | 1 ≤ vertexDegree J x}
  rel := J.rel
  rel_subset := J.rel_subset
  rel_mem_dom := fun ⟨⟩ t ht i ↦ by
    classical
    refine ⟨J.rel_mem_dom () t ht i, ?_⟩
    rw [vertexDegree]
    refine Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨mem_tupleSet.mpr ht, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem stripIsolated_rel {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (J : Substructure I) : (stripIsolated J).rel () = J.rel () :=
  rfl

theorem stripIsolated_vertexDegree {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (J : Substructure I) (x : Fin n) :
    vertexDegree (stripIsolated J) x = vertexDegree J x := by
  classical
  simp only [vertexDegree]
  congr 1

/-- Every boundary set of `stripIsolated J` is also a boundary set of `J` (`main.tex:1497–1499`). -/
theorem isBoundarySet_of_stripIsolated {r n : ℕ} {D_S : Type*}
    {S : RelStructure (singleRelSig r) D_S}
    {I : RelStructure (singleRelSig r) (Fin n)} {J : Substructure I} {D : Set (Fin n)}
    (hD : IsBoundarySet S (stripIsolated J) D) : IsBoundarySet S J D := by
  classical
  rcases hD with ⟨hne, hsub, hext⟩
  have hsubJ : D ⊆ J.dom := fun x hx ↦ (hsub hx).1
  refine ⟨hne, hsubJ, fun h ↦ ?_⟩
  let h0 : Hom ((stripIsolated J).restrictDom Dᶜ).toRelStructure S :=
    { toFun := fun x ↦ h ⟨x.1, x.2.1.1, x.2.2⟩
      map_rel := fun ⟨⟩ t ht ↦ h.map_rel () (fun i ↦ ⟨(t i).1, (t i).2.1.1, (t i).2.2⟩) ht }
  obtain ⟨h0', hh0'⟩ := hext h0
  let φ : J.dom → D_S := fun x ↦
    if hx0 : x.1 ∈ (stripIsolated J).dom then h0' ⟨x.1, hx0⟩
    else h ⟨x.1, x.2, fun hxD ↦ hx0 (hsub hxD)⟩
  refine ⟨⟨φ, fun ⟨⟩ t ht ↦ ?_⟩, ?_⟩
  · have ht0 : (fun i ↦ (⟨(t i).1, (stripIsolated J).rel_mem_dom () (Subtype.val ∘ t) ht i⟩ :
        (stripIsolated J).dom)) ∈ (stripIsolated J).toRelStructure.rel () := ht
    have hmem := h0'.map_rel () _ ht0
    convert hmem using 1
    ext i
    have hi0 : (t i).1 ∈ (stripIsolated J).dom :=
      (stripIsolated J).rel_mem_dom () (Subtype.val ∘ t) ht i
    change φ (t i) = h0' ⟨(t i).1, hi0⟩
    simp [φ, hi0]
  · intro x hx hxD
    change φ ⟨x, hx⟩ = h ⟨x, hx, hxD⟩
    dsimp only [φ]
    split_ifs with hx0
    · exact hh0' x hx0 hxD
    · rfl

/-- Consequence of Assumption A1: every single-coordinate projection of `R^S` is all of `D_S`
(`main.tex:1457`). -/
theorem unary_proj_surj_of_A1 {r : ℕ} {D_S : Type*}
    {S : RelStructure (singleRelSig r) D_S} (hr : 2 ≤ r)
    (hA1 : ∀ U ∈ binaryProjs (S.rel ()), ∀ V ∈ binaryProjs (S.rel ()), relComp U V = Set.univ)
    (i₀ : Fin r) (a : D_S) :
    ∃ t ∈ S.rel (), t i₀ = a := by
  let j₀ : Fin r := if i₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i₀ ≠ j₀ := by
    intro heq
    have hval := congrArg Fin.val heq
    by_cases h0 : i₀.1 = 0
    · simp only [j₀, h0, ite_true] at hval; omega
    · simp only [j₀, h0, ite_false] at hval
  have hU : binaryProj (S.rel ()) i₀ j₀ ∈ binaryProjs (S.rel ()) := ⟨i₀, j₀, hij, rfl⟩
  have hV : binaryProj (S.rel ()) j₀ i₀ ∈ binaryProjs (S.rel ()) := ⟨j₀, i₀, hij.symm, rfl⟩
  have hcomp := hA1 _ hU _ hV
  have hmem : (a, a) ∈ relComp (binaryProj (S.rel ()) i₀ j₀) (binaryProj (S.rel ()) j₀ i₀) := by
    rw [hcomp]; trivial
  rcases hmem with ⟨c, ⟨t, ht, hti, _⟩, _⟩
  exact ⟨t, ht, hti⟩

/-- Consequence of Assumption A1: for any distinct coordinate pairs `(i₁, k₁)` and `(k₂, i₂)` and
any values `a₁, a₂ : D_S`, there exist `t₁, t₂ ∈ R^S` with `t₁ i₁ = a₁`, `t₂ i₂ = a₂`, and
`t₁ k₁ = t₂ k₂` (`main.tex:1476`). -/
theorem binary_comp_of_A1 {r : ℕ} {D_S : Type*}
    {S : RelStructure (singleRelSig r) D_S}
    (hA1 : ∀ U ∈ binaryProjs (S.rel ()), ∀ V ∈ binaryProjs (S.rel ()), relComp U V = Set.univ)
    {i₁ k₁ k₂ i₂ : Fin r} (h1 : i₁ ≠ k₁) (h2 : k₂ ≠ i₂) (a₁ a₂ : D_S) :
    ∃ t₁ ∈ S.rel (), ∃ t₂ ∈ S.rel (), t₁ i₁ = a₁ ∧ t₂ i₂ = a₂ ∧ t₁ k₁ = t₂ k₂ := by
  have hU : binaryProj (S.rel ()) i₁ k₁ ∈ binaryProjs (S.rel ()) := ⟨i₁, k₁, h1, rfl⟩
  have hV : binaryProj (S.rel ()) k₂ i₂ ∈ binaryProjs (S.rel ()) := ⟨k₂, i₂, h2, rfl⟩
  have hcomp := hA1 _ hU _ hV
  have hmem : (a₁, a₂) ∈ relComp (binaryProj (S.rel ()) i₁ k₁) (binaryProj (S.rel ()) k₂ i₂) := by
    rw [hcomp]; trivial
  rcases hmem with ⟨c, ⟨t₁, ht₁, h1i, h1k⟩, ⟨t₂, ht₂, h2k, h2i⟩⟩
  exact ⟨t₁, ht₁, t₂, ht₂, h1i, h2i, h1k.trans h2k.symm⟩

/-! ### Type-(1) and Type-(2) Boundary Sets and the Unlabeled Boundary Lemma -/

/-- A subset `D ⊆ Fin n` is a type-(1) boundary candidate in `J` (`main.tex:1426–1430`) if
`|D| = r - 1`, every vertex in `D` has degree `1` in `J`, and some tuple `t ∈ J` contains `D`. -/
@[expose] def IsType1Boundary {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (J : Substructure I) (D : Finset (Fin n)) : Prop :=
  D.card = r - 1 ∧ (∀ x ∈ D, vertexDegree J x = 1) ∧
    ∃ t ∈ tupleSet J, D ⊆ Finset.univ.image t

/-- A subset `D ⊆ Fin n` is a type-(2) boundary candidate in `J` (`main.tex:1430–1439`) if
`D = {z} ∪ X₁ ∪ X₂` with `deg(z) = 2`, distinct witness tuples `t₁ ≠ t₂` containing `z`, and
`(r - 2)`-element degree-`1` subsets `X₁ ⊆ img(t₁)` and `X₂ ⊆ img(t₂)`. -/
@[expose] def IsType2Boundary {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (J : Substructure I) (D : Finset (Fin n)) : Prop :=
  ∃ (z : Fin n) (t₁ t₂ : Fin r → Fin n) (X₁ X₂ : Finset (Fin n)),
    t₁ ∈ tupleSet J ∧ t₂ ∈ tupleSet J ∧ t₁ ≠ t₂ ∧
    vertexDegree J z = 2 ∧
    z ∈ Finset.univ.image t₁ ∧ z ∈ Finset.univ.image t₂ ∧
    X₁.card = r - 2 ∧ X₂.card = r - 2 ∧
    (∀ x ∈ X₁, vertexDegree J x = 1) ∧ (∀ y ∈ X₂, vertexDegree J y = 1) ∧
    X₁ ⊆ Finset.univ.image t₁ ∧ X₂ ⊆ Finset.univ.image t₂ ∧
    D = insert z (X₁ ∪ X₂)

/-- If `x` has degree `1` in `J` and appears in `t₀ ∈ tupleSet J`, then `t₀` is the unique tuple
of `J` containing `x`. -/
private theorem eq_of_degree_one {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    {J : Substructure I} {x : Fin n} {t₀ t : Fin r → Fin n}
    (hdeg : vertexDegree J x = 1)
    (ht₀ : t₀ ∈ tupleSet J) (hx₀ : x ∈ Finset.univ.image t₀)
    (ht : t ∈ tupleSet J) (hx : x ∈ Finset.univ.image t) : t = t₀ := by
  classical
  have hmem₀ : t₀ ∈ (tupleSet J).filter fun s ↦ x ∈ Finset.univ.image s :=
    Finset.mem_filter.mpr ⟨ht₀, hx₀⟩
  have hmem : t ∈ (tupleSet J).filter fun s ↦ x ∈ Finset.univ.image s :=
    Finset.mem_filter.mpr ⟨ht, hx⟩
  rcases Finset.card_eq_one.mp hdeg with ⟨u, hu⟩
  have h1 : t₀ = u := Finset.mem_singleton.mp (hu ▸ hmem₀)
  have h2 : t = u := Finset.mem_singleton.mp (hu ▸ hmem)
  exact h2.trans h1.symm

/-- If `z` has degree `2` in `J` and appears in distinct `t₁, t₂ ∈ tupleSet J`, then every tuple
of `J` containing `z` equals `t₁` or `t₂`. -/
private theorem eq_or_eq_of_degree_two {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    {J : Substructure I} {z : Fin n} {t₁ t₂ t : Fin r → Fin n}
    (hdeg : vertexDegree J z = 2) (hne : t₁ ≠ t₂)
    (ht₁ : t₁ ∈ tupleSet J) (hz₁ : z ∈ Finset.univ.image t₁)
    (ht₂ : t₂ ∈ tupleSet J) (hz₂ : z ∈ Finset.univ.image t₂)
    (ht : t ∈ tupleSet J) (hz : z ∈ Finset.univ.image t) : t = t₁ ∨ t = t₂ := by
  classical
  let F := (tupleSet J).filter fun s ↦ z ∈ Finset.univ.image s
  have hsub : ({t₁, t₂} : Finset (Fin r → Fin n)) ⊆ F := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs2
    · exact Finset.mem_filter.mpr ⟨ht₁, hz₁⟩
    · rw [Finset.mem_singleton.mp hs2]
      exact Finset.mem_filter.mpr ⟨ht₂, hz₂⟩
  have hcard : ({t₁, t₂} : Finset (Fin r → Fin n)).card = F.card := by
    rw [Finset.card_pair hne]
    exact hdeg.symm
  have heq : ({t₁, t₂} : Finset (Fin r → Fin n)) = F := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hmem : t ∈ ({t₁, t₂} : Finset (Fin r → Fin n)) := heq ▸ Finset.mem_filter.mpr ⟨ht, hz⟩
  simpa using hmem

/-- **Unlabeled Boundary Lemma, Type (1) (`main.tex:1443–1464`)**: Under Assumption A1 and tuple
injectivity, every type-(1) subset `D` of `J` is a boundary set of `J`. -/
theorem boundarySet_of_type1 {r n : ℕ} {D_S : Type*}
    {S : RelStructure (singleRelSig r) D_S}
    {I : RelStructure (singleRelSig r) (Fin n)}
    (hr : 2 ≤ r)
    (hA1 : ∀ U ∈ binaryProjs (S.rel ()), ∀ V ∈ binaryProjs (S.rel ()), relComp U V = Set.univ)
    (hinj : ∀ t ∈ I.rel (), Function.Injective t)
    {J : Substructure I} {D : Finset (Fin n)}
    (h1 : IsType1Boundary J D) :
    IsBoundarySet S J (↑D : Set (Fin n)) := by
  classical
  rcases h1 with ⟨hDcard, hDdeg, t₀, ht₀, hDsub⟩
  have ht₀J : t₀ ∈ J.rel () := mem_tupleSet.mp ht₀
  have ht₀inj : Function.Injective t₀ := hinj t₀ (J.rel_subset () ht₀J)
  have hDne : (↑D : Set (Fin n)).Nonempty := by
    have hpos : 0 < D.card := by omega
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
    exact ⟨x, Finset.mem_coe.mpr hx⟩
  have hDdom : (↑D : Set (Fin n)) ⊆ J.dom := by
    intro x hx
    rcases Finset.mem_image.mp (hDsub (Finset.mem_coe.mp hx)) with ⟨i, _, rfl⟩
    exact J.rel_mem_dom () t₀ ht₀J i
  refine ⟨hDne, hDdom, fun h ↦ ?_⟩
  -- Find the unique coordinate `i₀` with `t₀ i₀ ∉ D`.
  have hcardImg : (Finset.univ.image t₀).card = r := by
    rw [Finset.card_image_of_injective _ ht₀inj, Finset.card_univ, Fintype.card_fin]
  have hdiff_ne : ((Finset.univ.image t₀) \ D).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset hDsub, hcardImg, hDcard]
    omega
  rcases hdiff_ne with ⟨u₀, hu₀⟩
  have hu₀Img : u₀ ∈ Finset.univ.image t₀ := (Finset.mem_sdiff.mp hu₀).1
  have hu₀NotD : u₀ ∉ D := (Finset.mem_sdiff.mp hu₀).2
  rcases Finset.mem_image.mp hu₀Img with ⟨i₀, _, hi₀⟩
  have hu₀dom : t₀ i₀ ∈ J.dom := J.rel_mem_dom () t₀ ht₀J i₀
  have hi₀NotD : t₀ i₀ ∉ (↑D : Set (Fin n)) := by simpa [hi₀] using hu₀NotD
  obtain ⟨a, haS, hai₀⟩ := unary_proj_surj_of_A1 hr hA1 i₀ (h ⟨t₀ i₀, hu₀dom, hi₀NotD⟩)
  let φ : J.dom → D_S := fun x ↦
    if hx : x.1 ∈ (↑D : Set (Fin n)) then
      a (Finset.mem_image.mp (hDsub (Finset.mem_coe.mp hx))).choose
    else h ⟨x.1, x.2, hx⟩
  have hφ_t₀ : ∀ i : Fin r, φ ⟨t₀ i, J.rel_mem_dom () t₀ ht₀J i⟩ = a i := by
    intro i
    dsimp only [φ]
    by_cases hxi : t₀ i ∈ (↑D : Set (Fin n))
    · simp only [hxi, dite_true]
      have hch := (Finset.mem_image.mp (hDsub (Finset.mem_coe.mp hxi))).choose_spec.2
      rw [ht₀inj hch]
    · simp only [hxi, dite_false]
      have hieq : i = i₀ := by
        have hdiff_card : ((Finset.univ.image t₀) \ D).card = 1 := by
          rw [Finset.card_sdiff_of_subset hDsub, hcardImg, hDcard]
          omega
        rcases Finset.card_eq_one.mp hdiff_card with ⟨w, hw⟩
        have hw1 : t₀ i = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr
          ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, by simpa using hxi⟩)
        have hw2 : t₀ i₀ = w := Finset.mem_singleton.mp (hw ▸ by simpa [hi₀] using hu₀)
        exact ht₀inj (hw1.trans hw2.symm)
      subst hieq
      exact hai₀.symm
  refine ⟨⟨φ, fun ⟨⟩ t ht ↦ ?_⟩, ?_⟩
  · by_cases hteq : Subtype.val ∘ t = t₀
    · have hcomp : φ ∘ t = a := by
        ext i
        have hti : t i = ⟨t₀ i, J.rel_mem_dom () t₀ ht₀J i⟩ := Subtype.ext (congrFun hteq i)
        simpa [Function.comp_apply, hti] using hφ_t₀ i
      rw [hcomp]
      exact haS
    · have hnotD : ∀ i, (t i).1 ∉ (↑D : Set (Fin n)) := fun i hi ↦ by
        have hdeg1 := hDdeg (t i).1 (Finset.mem_coe.mp hi)
        have hmem_t₀ : (t i).1 ∈ Finset.univ.image t₀ := hDsub (Finset.mem_coe.mp hi)
        have hmem_t : (t i).1 ∈ Finset.univ.image (Subtype.val ∘ t) :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        exact hteq (eq_of_degree_one hdeg1 ht₀ hmem_t₀ (mem_tupleSet.mpr ht) hmem_t)
      have htRes : (fun i ↦ (⟨(t i).1, (t i).2, hnotD i⟩ : (J.restrictDom (↑D)ᶜ).dom)) ∈
          (J.restrictDom (↑D)ᶜ).toRelStructure.rel () := ⟨ht, hnotD⟩
      have hmem := h.map_rel () _ htRes
      convert hmem using 1
      ext i
      change φ (t i) = h ⟨(t i).1, (t i).2, hnotD i⟩
      dsimp only [φ]
      simp only [hnotD i, dite_false]
  · intro x hx hxD
    change φ ⟨x, hx⟩ = h ⟨x, hx, hxD⟩
    dsimp only [φ]
    simp only [hxD, dite_false]

/-- **Unlabeled Boundary Lemma, Type (2) (`main.tex:1466–1487`)**: Under Assumption A1 and tuple
injectivity, every type-(2) subset `D` of `J` is a boundary set of `J`. -/
theorem boundarySet_of_type2 {r n : ℕ} {D_S : Type*}
    {S : RelStructure (singleRelSig r) D_S}
    {I : RelStructure (singleRelSig r) (Fin n)}
    (hA1 : ∀ U ∈ binaryProjs (S.rel ()), ∀ V ∈ binaryProjs (S.rel ()), relComp U V = Set.univ)
    (hinj : ∀ t ∈ I.rel (), Function.Injective t)
    {J : Substructure I} {D : Finset (Fin n)}
    (h2 : IsType2Boundary J D) :
    IsBoundarySet S J (↑D : Set (Fin n)) := by
  classical
  rcases h2 with ⟨z, t₁, t₂, X₁, X₂, ht₁, ht₂, htne, hzdeg, hz₁, hz₂, hX₁card, hX₂card,
    hX₁deg, hX₂deg, hX₁sub, hX₂sub, rfl⟩
  have ht₁J : t₁ ∈ J.rel () := mem_tupleSet.mp ht₁
  have ht₂J : t₂ ∈ J.rel () := mem_tupleSet.mp ht₂
  have ht₁inj : Function.Injective t₁ := hinj t₁ (J.rel_subset () ht₁J)
  have ht₂inj : Function.Injective t₂ := hinj t₂ (J.rel_subset () ht₂J)
  let Dset : Finset (Fin n) := insert z (X₁ ∪ X₂)
  have hDne : (↑Dset : Set (Fin n)).Nonempty := ⟨z, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
  have hDdom : (↑Dset : Set (Fin n)) ⊆ J.dom := by
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxU
    · rcases Finset.mem_image.mp hz₁ with ⟨i, _, rfl⟩
      exact J.rel_mem_dom () t₁ ht₁J i
    · rcases Finset.mem_union.mp hxU with hx1 | hx2
      · rcases Finset.mem_image.mp (hX₁sub hx1) with ⟨i, _, rfl⟩
        exact J.rel_mem_dom () t₁ ht₁J i
      · rcases Finset.mem_image.mp (hX₂sub hx2) with ⟨i, _, rfl⟩
        exact J.rel_mem_dom () t₂ ht₂J i
  -- `z ∉ X₁`, `z ∉ X₂`, `X₁ ∩ img(t₂) = ∅`, `X₂ ∩ img(t₁) = ∅`.
  have hzNotX₁ : z ∉ X₁ := fun h ↦ by have := hX₁deg z h; omega
  have hzNotX₂ : z ∉ X₂ := fun h ↦ by have := hX₂deg z h; omega
  have hX₁NotT₂ : ∀ x ∈ X₁, x ∉ Finset.univ.image t₂ := fun x hx hxt₂ ↦
    htne.symm (eq_of_degree_one (hX₁deg x hx) ht₁ (hX₁sub hx) ht₂ hxt₂)
  have hX₂NotT₁ : ∀ x ∈ X₂, x ∉ Finset.univ.image t₁ := fun x hx hxt₁ ↦
    htne (eq_of_degree_one (hX₂deg x hx) ht₂ (hX₂sub hx) ht₁ hxt₁)
  -- `Dset ∩ img(t₁) = insert z X₁` and `Dset ∩ img(t₂) = insert z X₂`, each of size `r - 1`.
  have hcap₁ : Dset ∩ Finset.univ.image t₁ = insert z X₁ := by
    ext x
    simp only [Dset, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hx1 | hx2, hxt₁⟩
      · exact Or.inl rfl
      · exact Or.inr hx1
      · exact False.elim (hX₂NotT₁ x hx2 hxt₁)
    · rintro (rfl | hx1)
      · exact ⟨Or.inl rfl, hz₁⟩
      · exact ⟨Or.inr (Or.inl hx1), hX₁sub hx1⟩
  have hcap₂ : Dset ∩ Finset.univ.image t₂ = insert z X₂ := by
    ext x
    simp only [Dset, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hx1 | hx2, hxt₂⟩
      · exact Or.inl rfl
      · exact False.elim (hX₁NotT₂ x hx1 hxt₂)
      · exact Or.inr hx2
    · rintro (rfl | hx2)
      · exact ⟨Or.inl rfl, hz₂⟩
      · exact ⟨Or.inr (Or.inr hx2), hX₂sub hx2⟩
  have hr2 : 2 ≤ r := by
    have hpos : 0 < (Finset.univ.image t₁).card := Finset.card_pos.mpr ⟨z, hz₁⟩
    rw [Finset.card_image_of_injective _ ht₁inj, Finset.card_univ, Fintype.card_fin] at hpos
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    have hcard1 : (Finset.univ.image t₁).card = 1 := by simp
    have hcard2 : (Finset.univ.image t₂).card = 1 := by simp
    have ht1eq : t₁ = fun _ ↦ z := by
      ext i
      rcases Finset.mem_image.mp hz₁ with ⟨j, _, hj⟩
      have : i = j := Subsingleton.elim i j
      rw [this, hj]
    have ht2eq : t₂ = fun _ ↦ z := by
      ext i
      rcases Finset.mem_image.mp hz₂ with ⟨j, _, hj⟩
      have : i = j := Subsingleton.elim i j
      rw [this, hj]
    exact htne (ht1eq.trans ht2eq.symm)
  have hcardImg₁ : (Finset.univ.image t₁).card = r := by
    rw [Finset.card_image_of_injective _ ht₁inj, Finset.card_univ, Fintype.card_fin]
  have hcardImg₂ : (Finset.univ.image t₂).card = r := by
    rw [Finset.card_image_of_injective _ ht₂inj, Finset.card_univ, Fintype.card_fin]
  have hdiff₁_card : ((Finset.univ.image t₁) \ Dset).card = 1 := by
    have hsub₁ : insert z X₁ ⊆ Finset.univ.image t₁ := Finset.insert_subset hz₁ hX₁sub
    have hEq : (Finset.univ.image t₁) \ Dset = (Finset.univ.image t₁) \ (insert z X₁) := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hx, hnot⟩
        exact ⟨hx, fun h ↦ hnot (Finset.mem_inter.mp (hcap₁.symm ▸ h)).1⟩
      · rintro ⟨hx, hnot⟩
        exact ⟨hx, fun h ↦ hnot (hcap₁ ▸ Finset.mem_inter.mpr ⟨h, hx⟩)⟩
    rw [hEq, Finset.card_sdiff_of_subset hsub₁, hcardImg₁, Finset.card_insert_of_notMem hzNotX₁,
      hX₁card]
    omega
  have hdiff₂_card : ((Finset.univ.image t₂) \ Dset).card = 1 := by
    have hsub₂ : insert z X₂ ⊆ Finset.univ.image t₂ := Finset.insert_subset hz₂ hX₂sub
    have hEq : (Finset.univ.image t₂) \ Dset = (Finset.univ.image t₂) \ (insert z X₂) := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hx, hnot⟩
        exact ⟨hx, fun h ↦ hnot (Finset.mem_inter.mp (hcap₂.symm ▸ h)).1⟩
      · rintro ⟨hx, hnot⟩
        exact ⟨hx, fun h ↦ hnot (hcap₂ ▸ Finset.mem_inter.mpr ⟨h, hx⟩)⟩
    rw [hEq, Finset.card_sdiff_of_subset hsub₂, hcardImg₂, Finset.card_insert_of_notMem hzNotX₂,
      hX₂card]
    omega
  refine ⟨hDne, hDdom, fun h ↦ ?_⟩
  rcases Finset.card_eq_one.mp hdiff₁_card with ⟨u₁, hu₁⟩
  rcases Finset.card_eq_one.mp hdiff₂_card with ⟨u₂, hu₂⟩
  have hu₁mem : u₁ ∈ (Finset.univ.image t₁) \ Dset := by rw [hu₁]; exact Finset.mem_singleton_self _
  have hu₂mem : u₂ ∈ (Finset.univ.image t₂) \ Dset := by rw [hu₂]; exact Finset.mem_singleton_self _
  rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hu₁mem).1 with ⟨i₁, _, hi₁⟩
  rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hu₂mem).1 with ⟨i₂, _, hi₂⟩
  rcases Finset.mem_image.mp hz₁ with ⟨k₁, _, hk₁⟩
  rcases Finset.mem_image.mp hz₂ with ⟨k₂, _, hk₂⟩
  have hi₁NotD : t₁ i₁ ∉ (↑Dset : Set (Fin n)) := by
    simpa [hi₁] using (Finset.mem_sdiff.mp hu₁mem).2
  have hi₂NotD : t₂ i₂ ∉ (↑Dset : Set (Fin n)) := by
    simpa [hi₂] using (Finset.mem_sdiff.mp hu₂mem).2
  have hik₁ : i₁ ≠ k₁ := fun heq ↦ hi₁NotD (by
    rw [heq, hk₁]; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hki₂ : k₂ ≠ i₂ := fun heq ↦ hi₂NotD (by
    rw [← heq, hk₂]; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  obtain ⟨a₁, ha₁S, a₂, ha₂S, ha₁i, ha₂i, ha₁₂k⟩ :=
    binary_comp_of_A1 hA1 hik₁ hki₂
      (h ⟨t₁ i₁, J.rel_mem_dom () t₁ ht₁J i₁, hi₁NotD⟩)
      (h ⟨t₂ i₂, J.rel_mem_dom () t₂ ht₂J i₂, hi₂NotD⟩)
  have hmem₂ : ∀ x : Fin n, x ∈ (↑Dset : Set (Fin n)) → x ∉ Finset.univ.image t₁ →
      x ∈ Finset.univ.image t₂ := by
    intro x hxD hx1
    have hmem : x ∈ insert z (X₁ ∪ X₂) := Finset.mem_coe.mp hxD
    rcases Finset.mem_insert.mp hmem with rfl | hxU
    · exact False.elim (hx1 hz₁)
    · rcases Finset.mem_union.mp hxU with hxX₁ | hxX₂
      · exact False.elim (hx1 (hX₁sub hxX₁))
      · exact hX₂sub hxX₂
  let φ : J.dom → D_S := fun x ↦
    if hxD : x.1 ∈ (↑Dset : Set (Fin n)) then
      if hx1 : x.1 ∈ Finset.univ.image t₁ then
        a₁ (Finset.mem_image.mp hx1).choose
      else
        a₂ (Finset.mem_image.mp (hmem₂ x.1 hxD hx1)).choose
    else h ⟨x.1, x.2, hxD⟩
  have hφ_t₁ : ∀ i : Fin r, φ ⟨t₁ i, J.rel_mem_dom () t₁ ht₁J i⟩ = a₁ i := by
    intro i
    dsimp only [φ]
    by_cases hxi : t₁ i ∈ (↑Dset : Set (Fin n))
    · have hxt₁ : t₁ i ∈ Finset.univ.image t₁ := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [hxi, hxt₁, dite_true]
      rw [ht₁inj (Finset.mem_image.mp hxt₁).choose_spec.2]
    · simp only [hxi, dite_false]
      have hieq : i = i₁ := by
        have hmem : t₁ i ∈ (Finset.univ.image t₁) \ Dset :=
          Finset.mem_sdiff.mpr
            ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, by simpa using hxi⟩
        rw [hu₁, Finset.mem_singleton] at hmem
        exact ht₁inj (hmem.trans hi₁.symm)
      subst hieq
      exact ha₁i.symm
  have hφ_t₂ : ∀ i : Fin r, φ ⟨t₂ i, J.rel_mem_dom () t₂ ht₂J i⟩ = a₂ i := by
    intro i
    dsimp only [φ]
    by_cases hxi : t₂ i ∈ (↑Dset : Set (Fin n))
    · simp only [hxi, dite_true]
      by_cases hxt₁ : t₂ i ∈ Finset.univ.image t₁
      · simp only [hxt₁, dite_true]
        -- `t₂ i ∈ Dset ∩ img(t₁) ∩ img(t₂) = {z}`.
        have htz : t₂ i = z := by
          have hm1 : t₂ i ∈ insert z X₁ := hcap₁ ▸ Finset.mem_inter.mpr
            ⟨Finset.mem_coe.mp hxi, hxt₁⟩
          rcases Finset.mem_insert.mp hm1 with h | hX1
          · exact h
          · exact False.elim
              (hX₁NotT₂ (t₂ i) hX1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        have hik2 : i = k₂ := ht₂inj (htz.trans hk₂.symm)
        have hch1 : (Finset.mem_image.mp hxt₁).choose = k₁ :=
          ht₁inj (((Finset.mem_image.mp hxt₁).choose_spec.2).trans (htz.trans hk₁.symm))
        rw [hch1, hik2]
        exact ha₁₂k
      · simp only [hxt₁, dite_false]
        exact congrArg a₂ (ht₂inj (Finset.mem_image.mp (hmem₂ (t₂ i) hxi hxt₁)).choose_spec.2)
    · simp only [hxi, dite_false]
      have hieq : i = i₂ := by
        have hmem : t₂ i ∈ (Finset.univ.image t₂) \ Dset :=
          Finset.mem_sdiff.mpr
            ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, by simpa using hxi⟩
        rw [hu₂, Finset.mem_singleton] at hmem
        exact ht₂inj (hmem.trans hi₂.symm)
      subst hieq
      exact ha₂i.symm
  refine ⟨⟨φ, fun ⟨⟩ t ht ↦ ?_⟩, ?_⟩
  · by_cases ht1eq : Subtype.val ∘ t = t₁
    · have hcomp : φ ∘ t = a₁ := by
        ext i
        have hti : t i = ⟨t₁ i, J.rel_mem_dom () t₁ ht₁J i⟩ := Subtype.ext (congrFun ht1eq i)
        simpa [Function.comp_apply, hti] using hφ_t₁ i
      rw [hcomp]
      exact ha₁S
    · by_cases ht2eq : Subtype.val ∘ t = t₂
      · have hcomp : φ ∘ t = a₂ := by
          ext i
          have hti : t i = ⟨t₂ i, J.rel_mem_dom () t₂ ht₂J i⟩ := Subtype.ext (congrFun ht2eq i)
          simpa [Function.comp_apply, hti] using hφ_t₂ i
        rw [hcomp]
        exact ha₂S
      · have hnotD : ∀ i, (t i).1 ∉ (↑Dset : Set (Fin n)) := fun i hi ↦ by
          have hmem_t : (t i).1 ∈ Finset.univ.image (Subtype.val ∘ t) :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with heqz | hxU
          · rw [heqz] at hmem_t
            rcases eq_or_eq_of_degree_two hzdeg htne ht₁ hz₁ ht₂ hz₂ (mem_tupleSet.mpr ht) hmem_t
              with h | h
            · exact ht1eq h
            · exact ht2eq h
          · rcases Finset.mem_union.mp hxU with hx1 | hx2
            · exact ht1eq (eq_of_degree_one (hX₁deg _ hx1) ht₁ (hX₁sub hx1)
                (mem_tupleSet.mpr ht) hmem_t)
            · exact ht2eq (eq_of_degree_one (hX₂deg _ hx2) ht₂ (hX₂sub hx2)
                (mem_tupleSet.mpr ht) hmem_t)
        have htRes : (fun i ↦ (⟨(t i).1, (t i).2, hnotD i⟩ : (J.restrictDom (↑Dset)ᶜ).dom)) ∈
            (J.restrictDom (↑Dset)ᶜ).toRelStructure.rel () := ⟨ht, hnotD⟩
        have hmem := h.map_rel () _ htRes
        convert hmem using 1
        ext i
        change φ (t i) = h ⟨(t i).1, (t i).2, hnotD i⟩
        dsimp only [φ]
        simp only [hnotD i, dite_false]
  · intro x hx hxD
    change φ ⟨x, hx⟩ = h ⟨x, hx, hxD⟩
    have hxD' : x ∉ (↑Dset : Set (Fin n)) := hxD
    dsimp only [φ]
    rw [dite_eq_right_of_eq_false (eq_false hxD')]

/-! ### Double-Counting Identities for Degrees and Sum of Degree Reciprocals (`sdr`) -/

/-- Sum of vertex degrees over all vertices of `J` equals `r * |tupleSet J|` when every tuple in
`I` is injective. -/
private theorem sum_vertexDegree_eq {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (hinj : ∀ t ∈ I.rel (), Function.Injective t) (J : Substructure I) :
    ∑ x ∈ (by classical exact J.dom.toFinset), vertexDegree J x = r * (tupleSet J).card := by
  classical
  calc
    ∑ x ∈ J.dom.toFinset, vertexDegree J x
        = ∑ x ∈ J.dom.toFinset, ∑ t ∈ tupleSet J, if x ∈ Finset.univ.image t then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [vertexDegree, Finset.card_filter]
    _ = ∑ t ∈ tupleSet J, ∑ x ∈ J.dom.toFinset, if x ∈ Finset.univ.image t then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ t ∈ tupleSet J, r := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hsub : Finset.univ.image t ⊆ J.dom.toFinset := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact Set.mem_toFinset.mpr (J.rel_mem_dom () t (mem_tupleSet.mp ht) i)
          have hfilt : (J.dom.toFinset.filter fun x ↦ x ∈ Finset.univ.image t) =
              Finset.univ.image t := by
            ext x
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hx ↦ hsub hx
          rw [← Finset.card_filter, hfilt,
            Finset.card_image_of_injective _ (hinj t (J.rel_subset () (mem_tupleSet.mp ht))),
            Finset.card_univ, Fintype.card_fin]
    _ = r * (tupleSet J).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Sum of degree reciprocals `sdr(t) = ∑_{x ∈ img(t)} 1 / deg_J(x)` (`main.tex:1508`). -/
private noncomputable def sdr {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (J : Substructure I) (t : Fin r → Fin n) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.image t, (1 : ℝ) / (vertexDegree J x : ℝ)

/-- If `J` has no vertices of degree `0`, then `∑_{t ∈ tupleSet J} sdr(t) = |J.dom|`
(`main.tex:1512–1513`). -/
private theorem sum_sdr_eq_card_dom {r n : ℕ} {I : RelStructure (singleRelSig r) (Fin n)}
    (J : Substructure I) (hno0 : ∀ x ∈ J.dom, 1 ≤ vertexDegree J x) :
    ∑ t ∈ tupleSet J, sdr J t = (Nat.card J.dom : ℝ) := by
  classical
  have h1 : ∑ t ∈ tupleSet J, sdr J t =
      ∑ x ∈ J.dom.toFinset,
        ∑ t ∈ tupleSet J,
          if x ∈ Finset.univ.image t then (1 : ℝ) / (vertexDegree J x : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hsub : Finset.univ.image t ⊆ J.dom.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Set.mem_toFinset.mpr (J.rel_mem_dom () t (mem_tupleSet.mp ht) i)
    dsimp only [sdr]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨hsub hx, hx⟩, fun hx ↦ hx.2⟩
  rw [h1]
  have h2 : ∑ x ∈ J.dom.toFinset,
      (∑ t ∈ tupleSet J, if x ∈ Finset.univ.image t then (1 : ℝ) / (vertexDegree J x : ℝ) else 0) =
      ∑ _x ∈ J.dom.toFinset, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hdeg_pos : (0 : ℝ) < (vertexDegree J x : ℝ) := by
      exact_mod_cast hno0 x (Set.mem_toFinset.mp hx)
    change (vertexDegree J x : ℝ) * (1 / (vertexDegree J x : ℝ)) = 1
    exact mul_one_div_cancel hdeg_pos.ne'
  rw [h2, Finset.sum_const, nsmul_eq_mul, mul_one, Set.toFinset_card, Nat.card_eq_fintype_card]

/-! ### Lemma `le:lotofboundaries2` (`r = 2`) and Lemma `le:lotofboundaries` (general `r ≥ 2`) -/

/-- **Lemma `le:lotofboundaries2` (`main.tex:1777–1812`)**: For `r = 2`, `0 < δ < 1/2`, and
`δ' = (1 - 2δ) / (6(1 + δ))`, if every substructure `J'` of `I` with `≤ c` tuples satisfies
`|J'| ≥ m / (1 + δ)`, then every substructure `J` with `m ≤ c` tuples has at least `δ' m`
pairwise disjoint boundary sets (in fact at least `2 δ' m` singleton boundary sets). -/
theorem lot_of_boundaries_digraph {n : ℕ} {D_S : Type*}
    {S : RelStructure (singleRelSig 2) D_S}
    {I : RelStructure (singleRelSig 2) (Fin n)}
    (hA1 : ∀ U ∈ binaryProjs (S.rel ()), ∀ V ∈ binaryProjs (S.rel ()), relComp U V = Set.univ)
    (hinj : ∀ t ∈ I.rel (), Function.Injective t)
    {δ c : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hexp : ∀ J' : Substructure I, (Nat.card (J'.rel ()) : ℝ) ≤ c →
      (Nat.card (J'.rel ()) : ℝ) / (1 + δ) ≤ (Nat.card J'.dom : ℝ))
    (J : Substructure I) (hmc : (Nat.card (J.rel ()) : ℝ) ≤ c) :
    ∃ 𝒟 : Finset (Finset (Fin n)),
      (∀ D ∈ 𝒟, IsBoundarySet S J (↑D : Set (Fin n))) ∧
      (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → Disjoint D₁ D₂) ∧
      ((1 - 2 * δ) / (6 * (1 + δ))) * (Nat.card (J.rel ()) : ℝ) ≤ (𝒟.card : ℝ) := by
  classical
  let J₀ := stripIsolated J
  have hm_eq : Nat.card (J₀.rel ()) = Nat.card (J.rel ()) := rfl
  have hmc0 : (Nat.card (J₀.rel ()) : ℝ) ≤ c := hm_eq ▸ hmc
  have hv_ge : (Nat.card (J₀.rel ()) : ℝ) / (1 + δ) ≤ (Nat.card J₀.dom : ℝ) := hexp J₀ hmc0
  -- Collect all vertices in `J₀` of degree `1` or `2`.
  let V₀ : Finset (Fin n) := J₀.dom.toFinset
  let A : Finset (Fin n) := V₀.filter fun x ↦ vertexDegree J₀ x ≤ 2
  let B : Finset (Fin n) := V₀.filter fun x ↦ ¬ vertexDegree J₀ x ≤ 2
  have hAB : A.card + B.card = V₀.card :=
    Finset.card_filter_add_card_filter_not (s := V₀) (fun x ↦ vertexDegree J₀ x ≤ 2)
  have hV₀card : V₀.card = Nat.card J₀.dom := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  have hsum_deg : ∑ x ∈ V₀, vertexDegree J₀ x = 2 * Nat.card (J₀.rel ()) := by
    rw [← card_tupleSet J₀]
    exact sum_vertexDegree_eq hinj J₀
  have hB_bound : 3 * B.card ≤ 2 * Nat.card (J₀.rel ()) := by
    calc
      3 * B.card = ∑ _x ∈ B, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ B, vertexDegree J₀ x := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have := (Finset.mem_filter.mp hx).2
            omega
      _ ≤ ∑ x ∈ V₀, vertexDegree J₀ x :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * Nat.card (J₀.rel ()) := hsum_deg
  have hA_bound : ((1 - 2 * δ) / (6 * (1 + δ))) * (Nat.card (J.rel ()) : ℝ) ≤ (A.card : ℝ) := by
    have h1δ : 0 < 1 + δ := by linarith
    have hAB_R : (A.card : ℝ) + (B.card : ℝ) = (Nat.card J₀.dom : ℝ) := by
      exact_mod_cast hAB.trans hV₀card
    have hB_R : 3 * (B.card : ℝ) ≤ 2 * (Nat.card (J₀.rel ()) : ℝ) := by exact_mod_cast hB_bound
    have hm0 : (0 : ℝ) ≤ (Nat.card (J₀.rel ()) : ℝ) := Nat.cast_nonneg _
    have h1 : (Nat.card (J₀.rel ()) : ℝ) * (1 - 2 * δ) / (3 * (1 + δ)) ≤ (A.card : ℝ) := by
      have heq : (Nat.card (J₀.rel ()) : ℝ) / (1 + δ) - 2 / 3 * (Nat.card (J₀.rel ()) : ℝ) =
          (Nat.card (J₀.rel ()) : ℝ) * (1 - 2 * δ) / (3 * (1 + δ)) := by
        field_simp [h1δ.ne']
        ring
      linarith
    have h2 : ((1 - 2 * δ) / (6 * (1 + δ))) * (Nat.card (J₀.rel ()) : ℝ) ≤
        (Nat.card (J₀.rel ()) : ℝ) * (1 - 2 * δ) / (3 * (1 + δ)) := by
      have hnonneg : 0 ≤ (Nat.card (J₀.rel ()) : ℝ) * (1 - 2 * δ) :=
        mul_nonneg hm0 (by linarith)
      have heq1 : ((1 - 2 * δ) / (6 * (1 + δ))) * (Nat.card (J₀.rel ()) : ℝ) =
          ((Nat.card (J₀.rel ()) : ℝ) * (1 - 2 * δ)) / (6 * (1 + δ)) := by ring
      rw [heq1]
      exact div_le_div_of_nonneg_left hnonneg (by positivity) (by linarith)
    exact h2.trans h1
  -- Each `x ∈ A` gives a singleton boundary set `{x}` of `J₀` (hence of `J`).
  let 𝒟 : Finset (Finset (Fin n)) := A.image fun x ↦ ({x} : Finset (Fin n))
  have h𝒟card : 𝒟.card = A.card := by
    refine Finset.card_image_of_injective A fun x y hxy ↦ ?_
    exact Finset.singleton_injective hxy
  refine ⟨𝒟, ?_, ?_, by rw [h𝒟card]; exact hA_bound⟩
  · intro D hD
    rcases Finset.mem_image.mp hD with ⟨x, hxA, rfl⟩
    have hxV₀ : x ∈ J₀.dom := Set.mem_toFinset.mp (Finset.mem_filter.mp hxA).1
    have hxdeg_ge : 1 ≤ vertexDegree J₀ x := by
      rw [stripIsolated_vertexDegree]
      exact hxV₀.2
    have hxdeg_le : vertexDegree J₀ x ≤ 2 := (Finset.mem_filter.mp hxA).2
    apply isBoundarySet_of_stripIsolated
    rcases (show vertexDegree J₀ x = 1 ∨ vertexDegree J₀ x = 2 by omega) with hdeg1 | hdeg2
    · -- Degree 1 ⇒ type (1) boundary set `{x}`.
      have hne : ((tupleSet J₀).filter fun t ↦ x ∈ Finset.univ.image t).Nonempty :=
        Finset.card_pos.mp (by rw [← vertexDegree]; omega)
      rcases hne with ⟨t₀, ht₀⟩
      refine boundarySet_of_type1 le_rfl hA1 hinj ?_
      refine ⟨by simp, fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact hdeg1,
        t₀, (Finset.mem_filter.mp ht₀).1,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ht₀).2⟩
    · -- Degree 2 ⇒ type (2) boundary set `{x}` (with `X₁ = X₂ = ∅`).
      rcases Finset.card_eq_two.mp hdeg2 with ⟨t₁, t₂, htne, hpair⟩
      have ht₁mem : t₁ ∈ (tupleSet J₀).filter fun t ↦ x ∈ Finset.univ.image t := by
        rw [hpair]; simp
      have ht₂mem : t₂ ∈ (tupleSet J₀).filter fun t ↦ x ∈ Finset.univ.image t := by
        rw [hpair]; simp
      refine boundarySet_of_type2 hA1 hinj ?_
      refine ⟨x, t₁, t₂, ∅, ∅, (Finset.mem_filter.mp ht₁mem).1, (Finset.mem_filter.mp ht₂mem).1,
        htne, hdeg2, (Finset.mem_filter.mp ht₁mem).2, (Finset.mem_filter.mp ht₂mem).2,
        rfl, rfl, by simp, by simp, Finset.empty_subset _, Finset.empty_subset _, by simp⟩
  · intro D₁ hD₁ D₂ hD₂ hne
    rcases Finset.mem_image.mp hD₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hD₂ with ⟨x₂, _, rfl⟩
    have hxne : x₁ ≠ x₂ := fun h ↦ hne (by rw [h])
    simp [hxne]

/-- **Lemma `le:lotofboundaries` (`main.tex:1489–1590`)**: For `r ≥ 2` and
`0 < δ ≤ 1 / ((r + 1)(3r + 1))` (Condition C1), if every substructure `J'` of `I` with `≤ c`
tuples satisfies `|J'| ≥ (r - 1) m / (1 + δ)`, then every substructure `J` with `m ≤ c` tuples
has at least `δ m` pairwise disjoint boundary sets. -/
theorem lot_of_boundaries {r n : ℕ} {D_S : Type*}
    {S : RelStructure (singleRelSig r) D_S}
    {I : RelStructure (singleRelSig r) (Fin n)}
    (hr : 2 ≤ r)
    (hA1 : ∀ U ∈ binaryProjs (S.rel ()), ∀ V ∈ binaryProjs (S.rel ()), relComp U V = Set.univ)
    (hinj : ∀ t ∈ I.rel (), Function.Injective t)
    {δ c : ℝ} (hδ0 : 0 < δ) (hC1 : δ ≤ 1 / (((r + 1 : ℕ) : ℝ) * ((3 * r + 1 : ℕ) : ℝ)))
    (hexp : ∀ J' : Substructure I, (Nat.card (J'.rel ()) : ℝ) ≤ c →
      ((r - 1 : ℕ) : ℝ) * (Nat.card (J'.rel ()) : ℝ) / (1 + δ) ≤ (Nat.card J'.dom : ℝ))
    (J : Substructure I) (hmc : (Nat.card (J.rel ()) : ℝ) ≤ c) :
    ∃ 𝒟 : Finset (Finset (Fin n)),
      (∀ D ∈ 𝒟, IsBoundarySet S J (↑D : Set (Fin n))) ∧
      (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → Disjoint D₁ D₂) ∧
      δ * (Nat.card (J.rel ()) : ℝ) ≤ (𝒟.card : ℝ) := by
  classical
  -- Case `r = 2`: dispatch directly to `lot_of_boundaries_digraph` since `δ ≤ 1/21 ≤ δ'`.
  by_cases hr2 : r = 2
  · subst hr2
    have hδle21 : δ ≤ 1 / 21 := by
      have h1 : (((2 + 1 : ℕ) : ℝ) * ((3 * 2 + 1 : ℕ) : ℝ)) = 21 := by norm_num
      rwa [h1] at hC1
    have hexp2 : ∀ J' : Substructure I, (Nat.card (J'.rel ()) : ℝ) ≤ c →
        (Nat.card (J'.rel ()) : ℝ) / (1 + δ) ≤ (Nat.card J'.dom : ℝ) := fun J' hJ' ↦ by
      simpa using hexp J' hJ'
    obtain ⟨𝒟, h𝒟b, h𝒟d, h𝒟c⟩ :=
      lot_of_boundaries_digraph hA1 hinj hδ0 (by linarith) hexp2 J hmc
    refine ⟨𝒟, h𝒟b, h𝒟d, le_trans ?_ h𝒟c⟩
    have hδ_le_δ' : δ ≤ (1 - 2 * δ) / (6 * (1 + δ)) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 6 * (1 + δ))]
      nlinarith
    exact mul_le_mul_of_nonneg_right hδ_le_δ' (Nat.cast_nonneg _)
  -- Case `r ≥ 3`.
  have hr3 : 3 ≤ r := by omega
  let J₀ := stripIsolated J
  have hm_eq : Nat.card (J₀.rel ()) = Nat.card (J.rel ()) := rfl
  have hmc0 : (Nat.card (J₀.rel ()) : ℝ) ≤ c := hm_eq ▸ hmc
  have hno0 : ∀ x ∈ J₀.dom, 1 ≤ vertexDegree J₀ x := fun x hx ↦ by
    rw [stripIsolated_vertexDegree]; exact hx.2
  let T : Finset (Fin r → Fin n) := tupleSet J₀
  have hTcard : T.card = Nat.card (J.rel ()) := by
    rw [card_tupleSet, hm_eq]
  rcases Nat.eq_zero_or_pos T.card with hT0 | hTpos
  · refine ⟨∅, by simp, by simp, ?_⟩
    rw [← hTcard, hT0, Nat.cast_zero, mul_zero]
    simp
  -- Pick a maximum-cardinality pairwise-disjoint family `𝒟` of type-(1) and type-(2) sets in `J₀`.
  let isCand (D : Finset (Fin n)) : Prop := IsType1Boundary J₀ D ∨ IsType2Boundary J₀ D
  let allFams : Finset (Finset (Finset (Fin n))) :=
    (Finset.univ : Finset (Finset (Finset (Fin n)))).filter fun 𝒟 ↦
      (∀ D ∈ 𝒟, isCand D) ∧ (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → Disjoint D₁ D₂)
  have hemp_mem : (∅ : Finset (Finset (Fin n))) ∈ allFams := by
    simp [allFams]
  obtain ⟨𝒟, h𝒟mem, h𝒟max⟩ := Finset.exists_max_image allFams Finset.card ⟨∅, hemp_mem⟩
  have h𝒟cand : ∀ D ∈ 𝒟, isCand D := (Finset.mem_filter.mp h𝒟mem).2.1
  have h𝒟disj : ∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → Disjoint D₁ D₂ := (Finset.mem_filter.mp h𝒟mem).2.2
  have h𝒟bnd : ∀ D ∈ 𝒟, IsBoundarySet S J (↑D : Set (Fin n)) := fun D hD ↦
    isBoundarySet_of_stripIsolated ((h𝒟cand D hD).elim
      (boundarySet_of_type1 hr hA1 hinj) (boundarySet_of_type2 hA1 hinj))
  refine ⟨𝒟, h𝒟bnd, h𝒟disj, ?_⟩
  -- Assume towards a contradiction that `|𝒟| < δ m`.
  by_contra hlt
  push Not at hlt
  rw [← hTcard] at hlt
  have hTposR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
  have himg_card : ∀ t ∈ T, (Finset.univ.image t).card = r := fun t ht ↦ by
    rw [Finset.card_image_of_injective _ (hinj t (J₀.rel_subset () (mem_tupleSet.mp ht))),
      Finset.card_univ, Fintype.card_fin]
  -- Assign to each `D ∈ 𝒟` its witness tuple set `W(D) ⊆ T` (size 1 for type 1, size 2 for type 2).
  have hW_exists : ∀ D ∈ 𝒟, ∃ W : Finset (Fin r → Fin n),
      W ⊆ T ∧ (W.card = 1 ∨ W.card = 2) ∧
      (∀ t ∈ W, ((Finset.univ.image t) ∩ D).card = r - 1) ∧
      (∀ x ∈ D, ∃ t ∈ W, x ∈ Finset.univ.image t) ∧
      (∀ t ∈ W, ∀ x ∈ (Finset.univ.image t) ∩ D,
        vertexDegree J₀ x = 1 ∨
          (vertexDegree J₀ x = 2 ∧ ∀ s ∈ T, x ∈ Finset.univ.image s → s ∈ W)) ∧
      (∑ t ∈ W, sdr J₀ t ≤ ((r - 1 : ℕ) : ℝ) * (W.card : ℝ) + 1) := by
    intro D hD
    rcases h𝒟cand D hD with h1 | h2
    · rcases h1 with ⟨hDcard, hDdeg, t₀, ht₀, hDsub⟩
      refine ⟨{t₀}, Finset.singleton_subset_iff.mpr ht₀, Or.inl (Finset.card_singleton _), ?_, ?_,
        ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_singleton.mp ht, Finset.inter_eq_right.mpr hDsub]
        exact hDcard
      · intro x hx
        exact ⟨t₀, Finset.mem_singleton_self _, hDsub hx⟩
      · intro t ht x hx
        exact Or.inl (hDdeg x (Finset.mem_inter.mp hx).2)
      · rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one]
        have hsdr : sdr J₀ t₀ ≤ (r : ℝ) := by
          calc
            sdr J₀ t₀ ≤ ∑ _x ∈ Finset.univ.image t₀, (1 : ℝ) := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hxdom : x ∈ J₀.dom := by
                rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
                exact J₀.rel_mem_dom () t₀ (mem_tupleSet.mp ht₀) i
              have hd1 : (1 : ℝ) ≤ (vertexDegree J₀ x : ℝ) := by exact_mod_cast hno0 x hxdom
              exact div_le_one_of_le₀ hd1 (by positivity)
            _ = (r : ℝ) := by rw [Finset.sum_const, himg_card t₀ ht₀, nsmul_eq_mul, mul_one]
        have hr_eq : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
          have : (r - 1) + 1 = r := by omega
          exact_mod_cast this
        linarith
    · rcases h2 with ⟨z, t₁, t₂, X₁, X₂, ht₁, ht₂, htne, hzdeg, hz₁, hz₂, hX₁card, hX₂card,
        hX₁deg, hX₂deg, hX₁sub, hX₂sub, rfl⟩
      have hzNotX₁ : z ∉ X₁ := fun h ↦ by have := hX₁deg z h; omega
      have hzNotX₂ : z ∉ X₂ := fun h ↦ by have := hX₂deg z h; omega
      have hX₁NotT₂ : ∀ x ∈ X₁, x ∉ Finset.univ.image t₂ := fun x hx hxt₂ ↦
        htne.symm (eq_of_degree_one (hX₁deg x hx) ht₁ (hX₁sub hx) ht₂ hxt₂)
      have hX₂NotT₁ : ∀ x ∈ X₂, x ∉ Finset.univ.image t₁ := fun x hx hxt₁ ↦
        htne (eq_of_degree_one (hX₂deg x hx) ht₂ (hX₂sub hx) ht₁ hxt₁)
      refine ⟨{t₁, t₂}, Finset.insert_subset ht₁ (Finset.singleton_subset_iff.mpr ht₂),
        Or.inr (Finset.card_pair htne), ?_, ?_, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht2'
        · have hcap : (Finset.univ.image t) ∩ insert z (X₁ ∪ X₂) = insert z X₁ := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨hxt₁, rfl | hx1 | hx2⟩
              · exact Or.inl rfl
              · exact Or.inr hx1
              · exact False.elim (hX₂NotT₁ x hx2 hxt₁)
            · rintro (rfl | hx1)
              · exact ⟨hz₁, Or.inl rfl⟩
              · exact ⟨hX₁sub hx1, Or.inr (Or.inl hx1)⟩
          rw [hcap, Finset.card_insert_of_notMem hzNotX₁, hX₁card]
          omega
        · rw [Finset.mem_singleton.mp ht2']
          have hcap : (Finset.univ.image t₂) ∩ insert z (X₁ ∪ X₂) = insert z X₂ := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨hxt₂, rfl | hx1 | hx2⟩
              · exact Or.inl rfl
              · exact False.elim (hX₁NotT₂ x hx1 hxt₂)
              · exact Or.inr hx2
            · rintro (rfl | hx2)
              · exact ⟨hz₂, Or.inl rfl⟩
              · exact ⟨hX₂sub hx2, Or.inr (Or.inr hx2)⟩
          rw [hcap, Finset.card_insert_of_notMem hzNotX₂, hX₂card]
          omega
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact ⟨t₁, Finset.mem_insert_self _ _, hz₁⟩
        · rcases Finset.mem_union.mp hxU with hx1 | hx2
          · exact ⟨t₁, Finset.mem_insert_self _ _, hX₁sub hx1⟩
          · exact ⟨t₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hX₂sub hx2⟩
      · intro t _ x hx
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | hxU
        · refine Or.inr ⟨hzdeg, fun s hs hzs ↦ ?_⟩
          rcases eq_or_eq_of_degree_two hzdeg htne ht₁ hz₁ ht₂ hz₂ hs hzs with rfl | rfl <;> simp
        · rcases Finset.mem_union.mp hxU with hx1 | hx2
          · exact Or.inl (hX₁deg x hx1)
          · exact Or.inl (hX₂deg x hx2)
      · rw [Finset.sum_pair htne, Finset.card_pair htne]
        have hsdr_le : ∀ t ∈ T, z ∈ Finset.univ.image t → sdr J₀ t ≤ (r : ℝ) - 1 / 2 := by
          intro t ht hzt
          dsimp only [sdr]
          rw [← Finset.add_sum_erase _ _ hzt, hzdeg]
          have herase : ∑ x ∈ (Finset.univ.image t).erase z, (1 : ℝ) / (vertexDegree J₀ x : ℝ) ≤
              (r : ℝ) - 1 := by
            calc
              ∑ x ∈ (Finset.univ.image t).erase z, (1 : ℝ) / (vertexDegree J₀ x : ℝ)
                  ≤ ∑ _x ∈ (Finset.univ.image t).erase z, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun x hx ↦ ?_
                    have hxdom : x ∈ J₀.dom := by
                      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hx) with ⟨i, _, rfl⟩
                      exact J₀.rel_mem_dom () t (mem_tupleSet.mp ht) i
                    have hd1 : (1 : ℝ) ≤ (vertexDegree J₀ x : ℝ) := by exact_mod_cast hno0 x hxdom
                    exact div_le_one_of_le₀ hd1 (by positivity)
              _ = (((Finset.univ.image t).erase z).card : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              _ = (r : ℝ) - 1 := by
                    rw [Finset.card_erase_of_mem hzt, himg_card t ht, Nat.cast_sub (by omega)]
                    simp
          have hhalf : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
          rw [hhalf]
          linarith
        have h1 := hsdr_le t₁ ht₁ hz₁
        have h2 := hsdr_le t₂ ht₂ hz₂
        have hr_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hr_eq]
        norm_num
        linarith
  choose W hWsub hWcard hWcap hWcov hWdeg hWsdr using hW_exists
  -- Witness sets `W D` for distinct `D₁ ≠ D₂ ∈ 𝒟` are pairwise disjoint (`r ≥ 3 ⇒ 2(r-1) > r`).
  have hWdisj : ∀ D₁ (h₁ : D₁ ∈ 𝒟) D₂ (h₂ : D₂ ∈ 𝒟), D₁ ≠ D₂ →
      Disjoint (W D₁ h₁) (W D₂ h₂) := by
    intro D₁ h₁ D₂ h₂ hne
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have hdisjD := h𝒟disj D₁ h₁ D₂ h₂ hne
    have hdisjInt : Disjoint ((Finset.univ.image t) ∩ D₁) ((Finset.univ.image t) ∩ D₂) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjD
    have hsubImg : ((Finset.univ.image t) ∩ D₁) ∪ ((Finset.univ.image t) ∩ D₂) ⊆
        Finset.univ.image t :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hle := Finset.card_le_card hsubImg
    rw [Finset.card_union_of_disjoint hdisjInt, hWcap D₁ h₁ t ht₁, hWcap D₂ h₂ t ht₂,
      himg_card t (hWsub D₁ h₁ ht₁)] at hle
    omega
  -- Partition `T` into `C₁, C₂, C₃`.
  let C₁ : Finset (Fin r → Fin n) := 𝒟.attach.biUnion fun D ↦ W D.1 D.2
  have hC₁sub : C₁ ⊆ T := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨D, _, htD⟩
    exact hWsub D.1 D.2 htD
  let C₂ : Finset (Fin r → Fin n) := (T \ C₁).filter fun t ↦ (r : ℝ) - 4 / 3 < sdr J₀ t
  let C₃ : Finset (Fin r → Fin n) := (T \ C₁).filter fun t ↦ ¬ (r : ℝ) - 4 / 3 < sdr J₀ t
  have hC₁card : C₁.card ≤ 2 * 𝒟.card := by
    calc
      C₁.card ≤ ∑ D ∈ 𝒟.attach, (W D.1 D.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _D ∈ 𝒟.attach, 2 := Finset.sum_le_sum fun D _ ↦ by
            rcases hWcard D.1 D.2 with h | h <;> omega
      _ = 2 * 𝒟.card := by simp [mul_comm]
  have hC₁_sdr : ∑ t ∈ C₁, sdr J₀ t ≤ ((r - 1 : ℕ) : ℝ) * (C₁.card : ℝ) + (𝒟.card : ℝ) := by
    have hpw : Set.PairwiseDisjoint (↑𝒟.attach : Set _) (fun D : {x // x ∈ 𝒟} ↦ W D.1 D.2) := by
      intro D₁ _ D₂ _ hne
      exact hWdisj D₁.1 D₁.2 D₂.1 D₂.2 (fun h ↦ hne (Subtype.ext h))
    have hcard_eq : C₁.card = ∑ D ∈ 𝒟.attach, (W D.1 D.2).card :=
      Finset.card_biUnion hpw
    have hsum_eq : ∑ t ∈ C₁, sdr J₀ t = ∑ D ∈ 𝒟.attach, ∑ t ∈ W D.1 D.2, sdr J₀ t :=
      Finset.sum_biUnion hpw
    rw [hsum_eq, hcard_eq, Nat.cast_sum, Finset.mul_sum]
    calc
      ∑ D ∈ 𝒟.attach, ∑ t ∈ W D.1 D.2, sdr J₀ t
          ≤ ∑ D ∈ 𝒟.attach, (((r - 1 : ℕ) : ℝ) * ((W D.1 D.2).card : ℝ) + 1) :=
            Finset.sum_le_sum fun D _ ↦ hWsdr D.1 D.2
      _ = (∑ D ∈ 𝒟.attach, ((r - 1 : ℕ) : ℝ) * ((W D.1 D.2).card : ℝ)) + (𝒟.card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
              mul_one]
  -- Claim A: Every `t ∈ T \ C₁` has at least `2` vertices of degree `≥ 2` (else maximal `𝒟` fails).
  have hnotC₁_deg2 : ∀ t ∈ T \ C₁,
      2 ≤ ((Finset.univ.image t).filter fun x ↦ 2 ≤ vertexDegree J₀ x).card := by
    intro t ht
    have htT : t ∈ T := (Finset.mem_sdiff.mp ht).1
    have htNotC₁ : t ∉ C₁ := (Finset.mem_sdiff.mp ht).2
    by_contra hlt2
    push Not at hlt2
    let deg1s := (Finset.univ.image t).filter fun x ↦ vertexDegree J₀ x = 1
    let degGe2 := (Finset.univ.image t).filter fun x ↦ 2 ≤ vertexDegree J₀ x
    have hdeg_split : deg1s.card + degGe2.card = r := by
      have hcompl : deg1s = (Finset.univ.image t).filter fun x ↦ ¬ 2 ≤ vertexDegree J₀ x := by
        ext x
        simp only [deg1s, Finset.mem_filter, and_congr_right_iff]
        intro hx
        have hxdom : x ∈ J₀.dom := by
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact J₀.rel_mem_dom () t (mem_tupleSet.mp htT) i
        have := hno0 x hxdom
        omega
      rw [hcompl, add_comm, Finset.card_filter_add_card_filter_not, himg_card t htT]
    have hlt2' : degGe2.card < 2 := hlt2
    have hdeg1_ge : r - 1 ≤ deg1s.card := by omega
    obtain ⟨Dnew, hDnew_sub, hDnew_card⟩ := Finset.exists_subset_card_eq hdeg1_ge
    have hDnew_cand : isCand Dnew := Or.inl ⟨hDnew_card,
      fun x hx ↦ (Finset.mem_filter.mp (hDnew_sub hx)).2,
      t, htT, hDnew_sub.trans (Finset.filter_subset _ _)⟩
    have hDnew_disj : ∀ D' ∈ 𝒟, Disjoint Dnew D' := by
      intro D' hD'
      rw [Finset.disjoint_left]
      intro x hxNew hxD'
      have hxdeg1 : vertexDegree J₀ x = 1 := (Finset.mem_filter.mp (hDnew_sub hxNew)).2
      obtain ⟨s, hsW, hxs⟩ := hWcov D' hD' x hxD'
      have hts : t = s := eq_of_degree_one hxdeg1 (hWsub D' hD' hsW) hxs htT
        ((Finset.filter_subset _ _) (hDnew_sub hxNew))
      exact htNotC₁ (Finset.mem_biUnion.mpr ⟨⟨D', hD'⟩, Finset.mem_attach _ _, hts ▸ hsW⟩)
    have hDnew_notMem : Dnew ∉ 𝒟 := fun hmem ↦ by
      have hne : Dnew.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      exact Finset.disjoint_left.mp (hDnew_disj Dnew hmem) hx hx
    have hins_mem : insert Dnew 𝒟 ∈ allFams := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro D' hD'
        rcases Finset.mem_insert.mp hD' with rfl | hD'𝒟
        · exact hDnew_cand
        · exact h𝒟cand D' hD'𝒟
      · intro D₁ hD₁ D₂ hD₂ hne
        rcases Finset.mem_insert.mp hD₁ with rfl | hD₁' <;>
          rcases Finset.mem_insert.mp hD₂ with rfl | hD₂'
        · exact False.elim (hne rfl)
        · exact hDnew_disj D₂ hD₂'
        · exact (hDnew_disj D₁ hD₁').symm
        · exact h𝒟disj D₁ hD₁' D₂ hD₂' hne
    have hcard_le := h𝒟max (insert Dnew 𝒟) hins_mem
    rw [Finset.card_insert_of_notMem hDnew_notMem] at hcard_le
    omega
  -- Hence every `t ∈ T \ C₁` satisfies `sdr J₀ t ≤ r - 1`.
  have hnotC₁_sdr : ∀ t ∈ T \ C₁, sdr J₀ t ≤ ((r - 1 : ℕ) : ℝ) := by
    intro t ht
    have htT : t ∈ T := (Finset.mem_sdiff.mp ht).1
    let degGe2 := (Finset.univ.image t).filter fun x ↦ 2 ≤ vertexDegree J₀ x
    let degLt2 := (Finset.univ.image t).filter fun x ↦ ¬ 2 ≤ vertexDegree J₀ x
    have hsplit : sdr J₀ t =
        (∑ x ∈ degGe2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)) +
        (∑ x ∈ degLt2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)) := by
      dsimp only [sdr, degGe2, degLt2]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 : ∑ x ∈ degGe2, (1 : ℝ) / (vertexDegree J₀ x : ℝ) ≤ (degGe2.card : ℝ) * (1 / 2) := by
      calc
        ∑ x ∈ degGe2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)
            ≤ ∑ _x ∈ degGe2, ((1 : ℝ) / 2) := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have h2 : (2 : ℝ) ≤ (vertexDegree J₀ x : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp hx).2
              exact one_div_le_one_div_of_le (by norm_num) h2
        _ = (degGe2.card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ degLt2, (1 : ℝ) / (vertexDegree J₀ x : ℝ) ≤ (degLt2.card : ℝ) := by
      calc
        ∑ x ∈ degLt2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)
            ≤ ∑ _x ∈ degLt2, (1 : ℝ) := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hxdom : x ∈ J₀.dom := by
                rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨i, _, rfl⟩
                exact J₀.rel_mem_dom () t (mem_tupleSet.mp htT) i
              have hd1 : (1 : ℝ) ≤ (vertexDegree J₀ x : ℝ) := by exact_mod_cast hno0 x hxdom
              exact div_le_one_of_le₀ hd1 (by positivity)
        _ = (degLt2.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_sum : (degGe2.card : ℝ) + (degLt2.card : ℝ) = (r : ℝ) := by
      have hnat := Finset.card_filter_add_card_filter_not (s := Finset.univ.image t)
        (fun x ↦ 2 ≤ vertexDegree J₀ x)
      rw [himg_card t htT] at hnat
      exact_mod_cast hnat
    have hge2 : (2 : ℝ) ≤ (degGe2.card : ℝ) := by exact_mod_cast hnotC₁_deg2 t ht
    have hr_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hsplit, hr_eq]
    linarith
  -- Claim B: `|C₃| ≤ 3 r δ |T|`.
  have hpart_card : C₁.card + C₂.card + C₃.card = T.card := by
    have h23 : C₂.card + C₃.card = (T \ C₁).card :=
      Finset.card_filter_add_card_filter_not (s := T \ C₁) (fun t ↦ (r : ℝ) - 4 / 3 < sdr J₀ t)
    have h123 : C₁.card + (T \ C₁).card = T.card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hC₁sub]
    omega
  have hC₃_bound : (C₃.card : ℝ) ≤ 3 * (r : ℝ) * δ * (T.card : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hv_eq : (Nat.card J₀.dom : ℝ) =
        (∑ t ∈ C₁, sdr J₀ t) + (∑ t ∈ C₂, sdr J₀ t) + (∑ t ∈ C₃, sdr J₀ t) := by
      rw [← sum_sdr_eq_card_dom J₀ hno0]
      have hs1 : ∑ t ∈ T, sdr J₀ t = (∑ t ∈ T \ C₁, sdr J₀ t) + ∑ t ∈ C₁, sdr J₀ t :=
        (Finset.sum_sdiff hC₁sub).symm
      have hs2 : ∑ t ∈ T \ C₁, sdr J₀ t = (∑ t ∈ C₂, sdr J₀ t) + ∑ t ∈ C₃, sdr J₀ t :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      linarith
    have hC₂_sdr : ∑ t ∈ C₂, sdr J₀ t ≤ ((r - 1 : ℕ) : ℝ) * (C₂.card : ℝ) := by
      calc
        ∑ t ∈ C₂, sdr J₀ t ≤ ∑ _t ∈ C₂, ((r - 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun t ht ↦ hnotC₁_sdr t (Finset.mem_filter.mp ht).1
        _ = ((r - 1 : ℕ) : ℝ) * (C₂.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hC₃_sdr : ∑ t ∈ C₃, sdr J₀ t ≤ (((r - 1 : ℕ) : ℝ) - 1 / 3) * (C₃.card : ℝ) := by
      have hr_eq : ((r - 1 : ℕ) : ℝ) - 1 / 3 = (r : ℝ) - 4 / 3 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hr_eq]
      calc
        ∑ t ∈ C₃, sdr J₀ t ≤ ∑ _t ∈ C₃, ((r : ℝ) - 4 / 3) :=
          Finset.sum_le_sum fun t ht ↦ le_of_not_gt (Finset.mem_filter.mp ht).2
        _ = ((r : ℝ) - 4 / 3) * (C₃.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hpart_R : (C₁.card : ℝ) + (C₂.card : ℝ) + (C₃.card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast hpart_card
    have hv_upper : (Nat.card J₀.dom : ℝ) < ((r - 1 : ℕ) : ℝ) * (T.card : ℝ) * (1 - δ) := by
      have hr_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hsum_le : (Nat.card J₀.dom : ℝ) ≤
          ((r - 1 : ℕ) : ℝ) * (T.card : ℝ) + (𝒟.card : ℝ) - (1 / 3) * (C₃.card : ℝ) := by
        nlinarith
      rw [hr_eq] at hsum_le ⊢
      nlinarith
    have hv_lower : ((r - 1 : ℕ) : ℝ) * (T.card : ℝ) / (1 + δ) ≤ (Nat.card J₀.dom : ℝ) := by
      rw [hTcard, ← hm_eq]
      exact hexp J₀ hmc0
    have h1δ : 0 < 1 + δ := by linarith
    have hr1pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r - 1 by omega)
    have hlt_both : ((r - 1 : ℕ) : ℝ) * (T.card : ℝ) / (1 + δ) <
        ((r - 1 : ℕ) : ℝ) * (T.card : ℝ) * (1 - δ) := lt_of_le_of_lt hv_lower hv_upper
    have hmul := (div_lt_iff₀ h1δ).mp hlt_both
    have hpos_coeff : 0 < ((r - 1 : ℕ) : ℝ) * (T.card : ℝ) := mul_pos hr1pos hTposR
    have hsq : (1 - δ) * (1 + δ) < 1 := by nlinarith
    have hlt_one : ((r - 1 : ℕ) : ℝ) * (T.card : ℝ) * ((1 - δ) * (1 + δ)) <
        ((r - 1 : ℕ) : ℝ) * (T.card : ℝ) := by
      simpa using mul_lt_mul_of_pos_left hsq hpos_coeff
    linarith [show ((r - 1 : ℕ) : ℝ) * (T.card : ℝ) * (1 - δ) * (1 + δ) =
      ((r - 1 : ℕ) : ℝ) * (T.card : ℝ) * ((1 - δ) * (1 + δ)) by ring]
  -- Claim C: Every `t ∈ C₂` has at least `r - 2` vertices of degree `1` and at least `1` vertex of
  -- degree `2`.
  have hC₂_struct : ∀ t ∈ C₂,
      r - 2 ≤ ((Finset.univ.image t).filter fun x ↦ vertexDegree J₀ x = 1).card ∧
      ∃ z ∈ Finset.univ.image t, vertexDegree J₀ z = 2 := by
    intro t ht
    have htDiff : t ∈ T \ C₁ := (Finset.mem_filter.mp ht).1
    have htT : t ∈ T := (Finset.mem_sdiff.mp htDiff).1
    have hsdr_gt : (r : ℝ) - 4 / 3 < sdr J₀ t := (Finset.mem_filter.mp ht).2
    let degGe2 := (Finset.univ.image t).filter fun x ↦ 2 ≤ vertexDegree J₀ x
    let degLt2 := (Finset.univ.image t).filter fun x ↦ ¬ 2 ≤ vertexDegree J₀ x
    have hge2_le2 : degGe2.card ≤ 2 := by
      by_contra hgt2
      push Not at hgt2
      have hsplit : sdr J₀ t =
          (∑ x ∈ degGe2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)) +
          (∑ x ∈ degLt2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)) := by
        dsimp only [sdr, degGe2, degLt2]
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have h1 : ∑ x ∈ degGe2, (1 : ℝ) / (vertexDegree J₀ x : ℝ) ≤ (degGe2.card : ℝ) * (1 / 2) := by
        calc
          ∑ x ∈ degGe2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)
              ≤ ∑ _x ∈ degGe2, ((1 : ℝ) / 2) := Finset.sum_le_sum fun x hx ↦
                one_div_le_one_div_of_le (by norm_num)
                  (by exact_mod_cast (Finset.mem_filter.mp hx).2)
          _ = (degGe2.card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ x ∈ degLt2, (1 : ℝ) / (vertexDegree J₀ x : ℝ) ≤ (degLt2.card : ℝ) := by
        calc
          ∑ x ∈ degLt2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)
              ≤ ∑ _x ∈ degLt2, (1 : ℝ) := Finset.sum_le_sum fun x hx ↦ by
                have hxdom : x ∈ J₀.dom := by
                  rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨i, _, rfl⟩
                  exact J₀.rel_mem_dom () t (mem_tupleSet.mp htT) i
                exact div_le_one_of_le₀ (by exact_mod_cast hno0 x hxdom) (by positivity)
          _ = (degLt2.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_c : (degGe2.card : ℝ) + (degLt2.card : ℝ) = (r : ℝ) := by
        have hnat := Finset.card_filter_add_card_filter_not (s := Finset.univ.image t)
          (fun x ↦ 2 ≤ vertexDegree J₀ x)
        rw [himg_card t htT] at hnat
        exact_mod_cast hnat
      have h3 : (3 : ℝ) ≤ (degGe2.card : ℝ) := by exact_mod_cast hgt2
      linarith
    have hge2_eq2 : degGe2.card = 2 := le_antisymm hge2_le2 (hnotC₁_deg2 t htDiff)
    have hdeg1_eq : ((Finset.univ.image t).filter fun x ↦ vertexDegree J₀ x = 1) = degLt2 := by
      ext x
      simp only [degLt2, Finset.mem_filter, and_congr_right_iff]
      intro hx
      have hxdom : x ∈ J₀.dom := by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact J₀.rel_mem_dom () t (mem_tupleSet.mp htT) i
      have := hno0 x hxdom
      omega
    have hsum_nat : degGe2.card + degLt2.card = r := by
      have hnat := Finset.card_filter_add_card_filter_not (s := Finset.univ.image t)
        (fun x ↦ 2 ≤ vertexDegree J₀ x)
      rwa [himg_card t htT] at hnat
    refine ⟨by rw [hdeg1_eq]; omega, ?_⟩
    by_contra hno2
    push Not at hno2
    have hall3 : ∀ x ∈ degGe2, 3 ≤ vertexDegree J₀ x := fun x hx ↦ by
      have hge := (Finset.mem_filter.mp hx).2
      have hne := hno2 x (Finset.mem_filter.mp hx).1
      omega
    have hsplit : sdr J₀ t =
        (∑ x ∈ degGe2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)) +
        (∑ x ∈ degLt2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)) := by
      dsimp only [sdr, degGe2, degLt2]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 : ∑ x ∈ degGe2, (1 : ℝ) / (vertexDegree J₀ x : ℝ) ≤ (degGe2.card : ℝ) * (1 / 3) := by
      calc
        ∑ x ∈ degGe2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)
            ≤ ∑ _x ∈ degGe2, ((1 : ℝ) / 3) := Finset.sum_le_sum fun x hx ↦
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hall3 x hx)
        _ = (degGe2.card : ℝ) * (1 / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ degLt2, (1 : ℝ) / (vertexDegree J₀ x : ℝ) ≤ (degLt2.card : ℝ) := by
      calc
        ∑ x ∈ degLt2, (1 : ℝ) / (vertexDegree J₀ x : ℝ)
            ≤ ∑ _x ∈ degLt2, (1 : ℝ) := Finset.sum_le_sum fun x hx ↦ by
              have hxdom : x ∈ J₀.dom := by
                rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨i, _, rfl⟩
                exact J₀.rel_mem_dom () t (mem_tupleSet.mp htT) i
              exact div_le_one_of_le₀ (by exact_mod_cast hno0 x hxdom) (by positivity)
        _ = (degLt2.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_R : (degGe2.card : ℝ) + (degLt2.card : ℝ) = (r : ℝ) := by exact_mod_cast hsum_nat
    have h2R : (degGe2.card : ℝ) = 2 := by exact_mod_cast hge2_eq2
    linarith
  -- Claim D: No two distinct `t₁, t₂ ∈ C₂` share a vertex `z` of degree `2`.
  have hC₂_no_shared : ∀ t₁ ∈ C₂, ∀ t₂ ∈ C₂, t₁ ≠ t₂ →
      ∀ z ∈ Finset.univ.image t₁, z ∈ Finset.univ.image t₂ → vertexDegree J₀ z ≠ 2 := by
    intro t₁ ht₁ t₂ ht₂ hne z hz₁ hz₂ hzdeg
    have ht₁Diff : t₁ ∈ T \ C₁ := (Finset.mem_filter.mp ht₁).1
    have ht₂Diff : t₂ ∈ T \ C₁ := (Finset.mem_filter.mp ht₂).1
    have ht₁T : t₁ ∈ T := (Finset.mem_sdiff.mp ht₁Diff).1
    have ht₂T : t₂ ∈ T := (Finset.mem_sdiff.mp ht₂Diff).1
    have ht₁NotC₁ : t₁ ∉ C₁ := (Finset.mem_sdiff.mp ht₁Diff).2
    have ht₂NotC₁ : t₂ ∉ C₁ := (Finset.mem_sdiff.mp ht₂Diff).2
    obtain ⟨X₁, hX₁sub, hX₁card⟩ := Finset.exists_subset_card_eq (hC₂_struct t₁ ht₁).1
    obtain ⟨X₂, hX₂sub, hX₂card⟩ := Finset.exists_subset_card_eq (hC₂_struct t₂ ht₂).1
    let Dnew := insert z (X₁ ∪ X₂)
    have hDnew_cand : isCand Dnew := Or.inr ⟨z, t₁, t₂, X₁, X₂, ht₁T, ht₂T, hne, hzdeg, hz₁, hz₂,
      hX₁card, hX₂card,
      fun x hx ↦ (Finset.mem_filter.mp (hX₁sub hx)).2,
      fun y hy ↦ (Finset.mem_filter.mp (hX₂sub hy)).2,
      hX₁sub.trans (Finset.filter_subset _ _),
      hX₂sub.trans (Finset.filter_subset _ _), rfl⟩
    have hDnew_disj : ∀ D' ∈ 𝒟, Disjoint Dnew D' := by
      intro D' hD'
      rw [Finset.disjoint_left]
      intro x hxNew hxD'
      obtain ⟨s, hsW, hxs⟩ := hWcov D' hD' x hxD'
      have hsC₁ : s ∈ C₁ := Finset.mem_biUnion.mpr ⟨⟨D', hD'⟩, Finset.mem_attach _ _, hsW⟩
      rcases Finset.mem_insert.mp hxNew with rfl | hxU
      · rcases eq_or_eq_of_degree_two hzdeg hne ht₁T hz₁ ht₂T hz₂ (hWsub D' hD' hsW) hxs
          with rfl | rfl
        · exact ht₁NotC₁ hsC₁
        · exact ht₂NotC₁ hsC₁
      · rcases Finset.mem_union.mp hxU with hx1 | hx2
        · have hdeg1 := (Finset.mem_filter.mp (hX₁sub hx1)).2
          have hts := eq_of_degree_one hdeg1 (hWsub D' hD' hsW) hxs ht₁T
            ((Finset.filter_subset _ _) (hX₁sub hx1))
          exact ht₁NotC₁ (hts ▸ hsC₁)
        · have hdeg1 := (Finset.mem_filter.mp (hX₂sub hx2)).2
          have hts := eq_of_degree_one hdeg1 (hWsub D' hD' hsW) hxs ht₂T
            ((Finset.filter_subset _ _) (hX₂sub hx2))
          exact ht₂NotC₁ (hts ▸ hsC₁)
    have hDnew_notMem : Dnew ∉ 𝒟 := fun hmem ↦
      Finset.disjoint_left.mp (hDnew_disj Dnew hmem) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_self _ _)
    have hins_mem : insert Dnew 𝒟 ∈ allFams := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro D' hD'
        rcases Finset.mem_insert.mp hD' with rfl | hD'𝒟
        · exact hDnew_cand
        · exact h𝒟cand D' hD'𝒟
      · intro D₁ hD₁ D₂ hD₂ hneD
        rcases Finset.mem_insert.mp hD₁ with rfl | hD₁' <;>
          rcases Finset.mem_insert.mp hD₂ with rfl | hD₂'
        · exact False.elim (hneD rfl)
        · exact hDnew_disj D₂ hD₂'
        · exact (hDnew_disj D₁ hD₁').symm
        · exact h𝒟disj D₁ hD₁' D₂ hD₂' hneD
    have hcard_le := h𝒟max (insert Dnew 𝒟) hins_mem
    rw [Finset.card_insert_of_notMem hDnew_notMem] at hcard_le
    omega
  -- Claim E: Map each `t ∈ C₂` injectively to its degree-2 vertex `z(t)`, which appears in a
  -- non-`D'` slot of some `s ∈ C₁` OR in some `s ∈ C₃`.
  have hC₂_match : ∀ t ∈ C₂, ∃ z : Fin n, z ∈ Finset.univ.image t ∧ vertexDegree J₀ z = 2 ∧
      ((∃ D : {x // x ∈ 𝒟}, ∃ s ∈ W D.1 D.2, z ∈ (Finset.univ.image s) \ D.1) ∨
        ∃ s ∈ C₃, z ∈ Finset.univ.image s) := by
    intro t ht
    obtain ⟨z, hzt, hzdeg⟩ := (hC₂_struct t ht).2
    have htDiff : t ∈ T \ C₁ := (Finset.mem_filter.mp ht).1
    have htT : t ∈ T := (Finset.mem_sdiff.mp htDiff).1
    rcases Finset.card_eq_two.mp hzdeg with ⟨s₁, s₂, hsne, hpair⟩
    have htmem : t ∈ ({s₁, s₂} : Finset (Fin r → Fin n)) :=
      hpair ▸ Finset.mem_filter.mpr ⟨htT, hzt⟩
    obtain ⟨s, hsT, hzs, hst⟩ : ∃ s ∈ T, z ∈ Finset.univ.image s ∧ s ≠ t := by
      rcases Finset.mem_insert.mp htmem with rfl | ht2'
      · have hs₂mem : s₂ ∈ T.filter fun u ↦ z ∈ Finset.univ.image u := by rw [hpair]; simp
        exact ⟨s₂, (Finset.mem_filter.mp hs₂mem).1, (Finset.mem_filter.mp hs₂mem).2, hsne.symm⟩
      · rw [Finset.mem_singleton.mp ht2']
        have hs₁mem : s₁ ∈ T.filter fun u ↦ z ∈ Finset.univ.image u := by rw [hpair]; simp
        exact ⟨s₁, (Finset.mem_filter.mp hs₁mem).1, (Finset.mem_filter.mp hs₁mem).2, hsne⟩
    refine ⟨z, hzt, hzdeg, ?_⟩
    by_cases hsC₁ : s ∈ C₁
    · left
      rcases Finset.mem_biUnion.mp hsC₁ with ⟨D, _, hsW⟩
      refine ⟨D, s, hsW, Finset.mem_sdiff.mpr ⟨hzs, ?_⟩⟩
      intro hzD
      have hdeg := hWdeg D.1 D.2 s hsW z (Finset.mem_inter.mpr ⟨hzs, hzD⟩)
      rcases hdeg with hd1 | ⟨_, hall⟩
      · omega
      · have htW : t ∈ W D.1 D.2 := hall t htT hzt
        exact (Finset.mem_sdiff.mp htDiff).2
          (Finset.mem_biUnion.mpr ⟨D, Finset.mem_attach _ _, htW⟩)
    · right
      have hsDiff : s ∈ T \ C₁ := Finset.mem_sdiff.mpr ⟨hsT, hsC₁⟩
      have hsNotC₂ : s ∉ C₂ := fun hsC₂ ↦ hC₂_no_shared t ht s hsC₂ hst.symm z hzt hzs hzdeg
      have hsC₃ : s ∈ C₃ :=
        Finset.mem_filter.mpr ⟨hsDiff, fun hgt ↦ hsNotC₂ (Finset.mem_filter.mpr ⟨hsDiff, hgt⟩)⟩
      exact ⟨s, hsC₃, hzs⟩
  choose zOf hzOf_mem hzOf_deg hzOf_hit using hC₂_match
  -- The map `t ↦ zOf t` is injective on `C₂` by Claim D!
  let Z₁ : Finset (Fin n) :=
    𝒟.attach.biUnion fun D ↦ (W D.1 D.2).biUnion fun s ↦ (Finset.univ.image s) \ D.1
  let Z₃ : Finset (Fin n) := C₃.biUnion fun s ↦ Finset.univ.image s
  have hC₂_le_Z : C₂.card ≤ (Z₁ ∪ Z₃).card := by
    have hcard_le : C₂.attach.card ≤ (Z₁ ∪ Z₃).card := by
      refine Finset.card_le_card_of_injOn (fun t ↦ zOf t.1 t.2) ?_ ?_
      · intro t _
        simp only [Finset.mem_coe, Finset.mem_union]
        rcases hzOf_hit t.1 t.2 with ⟨D, s, hsW, hzs⟩ | ⟨s, hsC₃, hzs⟩
        · exact Or.inl (Finset.mem_biUnion.mpr
            ⟨D, Finset.mem_attach _ _, Finset.mem_biUnion.mpr ⟨s, hsW, hzs⟩⟩)
        · exact Or.inr (Finset.mem_biUnion.mpr ⟨s, hsC₃, hzs⟩)
      · intro t₁ _ t₂ _ heq
        dsimp only at heq
        apply Subtype.ext
        by_contra hne
        exact hC₂_no_shared t₁.1 t₁.2 t₂.1 t₂.2 hne (zOf t₁.1 t₁.2)
          (hzOf_mem t₁.1 t₁.2) (heq ▸ hzOf_mem t₂.1 t₂.2) (hzOf_deg t₁.1 t₁.2)
    simpa using hcard_le
  have hZ₁_le : Z₁.card ≤ 2 * 𝒟.card := by
    calc
      Z₁.card ≤ ∑ D ∈ 𝒟.attach, ((W D.1 D.2).biUnion fun s ↦ (Finset.univ.image s) \ D.1).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ D ∈ 𝒟.attach, ∑ s ∈ W D.1 D.2, ((Finset.univ.image s) \ D.1).card :=
        Finset.sum_le_sum fun D _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ D ∈ 𝒟.attach, ∑ _s ∈ W D.1 D.2, 1 := by
        refine Finset.sum_le_sum fun D _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
        have hsd : ((Finset.univ.image s) \ D.1).card = 1 := by
          have hadd := Finset.card_sdiff_add_card_inter (Finset.univ.image s) D.1
          rw [himg_card s (hWsub D.1 D.2 hs), hWcap D.1 D.2 s hs] at hadd
          omega
        exact hsd.le
      _ ≤ ∑ _D ∈ 𝒟.attach, 2 := by
        refine Finset.sum_le_sum fun D _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        rcases hWcard D.1 D.2 with h | h <;> omega
      _ = 2 * 𝒟.card := by simp [mul_comm]
  have hZ₃_le : Z₃.card ≤ r * C₃.card := by
    calc
      Z₃.card ≤ ∑ s ∈ C₃, (Finset.univ.image s).card := Finset.card_biUnion_le
      _ = ∑ _s ∈ C₃, r := Finset.sum_congr rfl fun s hs ↦
            himg_card s (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).1
      _ = r * C₃.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hC₂_upper : C₂.card ≤ 2 * 𝒟.card + r * C₃.card :=
    hC₂_le_Z.trans ((Finset.card_union_le Z₁ Z₃).trans (Nat.add_le_add hZ₁_le hZ₃_le))
  -- Combine upper and lower bounds on `|C₂|` to contradict Condition C1 for `r ≥ 3`.
  have hC₂_upper_R : (C₂.card : ℝ) ≤ 2 * (𝒟.card : ℝ) + (r : ℝ) * (C₃.card : ℝ) := by
    exact_mod_cast hC₂_upper
  have hC₁_R : (C₁.card : ℝ) ≤ 2 * (𝒟.card : ℝ) := by exact_mod_cast hC₁card
  have hpart_R : (C₁.card : ℝ) + (C₂.card : ℝ) + (C₃.card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast hpart_card
  have hr3R : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
  have hC1_mul : (((r + 1 : ℕ) : ℝ) * ((3 * r + 1 : ℕ) : ℝ)) * δ ≤ 1 := by
    have hden_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) * ((3 * r + 1 : ℕ) : ℝ) := by positivity
    linarith [(le_div_iff₀ hden_pos).mp hC1]
  have hC1_poly : (3 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 1) * δ ≤ 1 := by
    have heq : ((r + 1 : ℕ) : ℝ) * ((3 * r + 1 : ℕ) : ℝ) = 3 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 1 := by
      push_cast; ring
    rwa [heq] at hC1_mul
  have hT_lt : (T.card : ℝ) < (4 * δ + ((r : ℝ) + 1) * (3 * (r : ℝ) * δ)) * (T.card : ℝ) := by
    have hstep1 : (T.card : ℝ) ≤ 4 * (𝒟.card : ℝ) + ((r : ℝ) + 1) * (C₃.card : ℝ) := by linarith
    have hstep2 : 4 * (𝒟.card : ℝ) < 4 * (δ * (T.card : ℝ)) := by linarith
    have hstep3 : ((r : ℝ) + 1) * (C₃.card : ℝ) ≤
        ((r : ℝ) + 1) * (3 * (r : ℝ) * δ * (T.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hC₃_bound (by linarith)
    linarith
  have h1_lt : 1 < 4 * δ + ((r : ℝ) + 1) * (3 * (r : ℝ) * δ) := by
    by_contra hle1
    push Not at hle1
    have hmul := mul_le_mul_of_nonneg_right hle1 hTposR.le
    linarith
  have hdiff_nonneg : 0 ≤ ((r : ℝ) - 3) * δ := mul_nonneg (by linarith) hδ0.le
  have hcoeff : 4 * δ + ((r : ℝ) + 1) * (3 * (r : ℝ) * δ) + ((r : ℝ) - 3) * δ =
      (3 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 1) * δ := by ring
  linarith

end Papers.arxiv_2107_05886
