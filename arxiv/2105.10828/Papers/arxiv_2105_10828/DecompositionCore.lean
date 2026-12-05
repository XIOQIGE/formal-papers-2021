module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoon H. Boode, "Three new decompositions
   of graphs based on a vertex-removing synchronised graph product", arXiv:2105.10828,
   https://arxiv.org/abs/2105.10828. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10828.Contractions
public import Papers.arxiv_2105_10828.Products

/-!
# Shared VRSP Elimination, Congruence, and Disjoint-Label Lemmas

This module collects reusable structural tools for the decomposition theorems in
`arXiv:2105.10828`:
- isomorphism congruences for `cartesianProd`, `intermProd`, `vrspIn`, and `vrsp`;
- disjoint-label collapse `intermProd = cartesianProd` and full survival under VRSP;
- finite acyclic closure principles proving `Disjoint W (vrspInSet H I)` and
  `Disjoint W (vrspSet H I)`;
- the exact boundary-walk characterization of surviving phantom components in finite acyclic
  isolated subgraphs under `vrsp`;
- quotient contraction `coordQuotient G f` along any coordinate projection `f : V → K`.

## Main declarations

- `cartesianProdCongr`, `intermProdCongr`, `vrspInCongr`, `vrspCongr`
- `intermProd_eq_cartesianProd_of_disjoint`, `vrspIn_of_disjoint_iso`, `vrsp_of_disjoint_iso`
- `vrspInSet_disjoint_of_inClosed`, `vrspSet_disjoint_of_outClosed`
- `vrspSet_disjoint_of_no_boundary_walk`, `path_subset_vrspSet`
- `isoVrspInOfSetEq`, `isoVrspOfSetEq`, `coordQuotient`

## Source correspondence

- `threenewgraphdecomposition.tex` (shared proof machinery for
  Theorems `\ref{theorem_1}`, `\ref{theorem_2}`, `\ref{theorem_5}`, `\ref{theorem_6}`, and
  `\ref{theorem_7}`).

## Formalization Notes

None in this shared proof-infrastructure module.
-/

@[expose] public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Congruence

universe u₁ u₂ u₃ u₄ v

/-- Product isomorphism on `cartesianProd` induced by component isomorphisms. -/
def cartesianProdCongr {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃} {W₂ : Type u₄} {L : Type v}
    {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) :
    Iso (cartesianProd H₁ H₂) (cartesianProd I₁ I₂) where
  toEquiv := Equiv.prodCongr φ.toEquiv ψ.toEquiv
  map_adj_iff p q l := by
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, cartesianProd_adj]
    rw [φ.map_adj_iff, ψ.map_adj_iff]
    simp [φ.toEquiv.injective.eq_iff, ψ.toEquiv.injective.eq_iff]

@[simp]
lemma cartesianProdCongr_apply {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃} {W₂ : Type u₄}
    {L : Type v} {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) (p : V₁ × V₂) :
    (cartesianProdCongr φ ψ).toEquiv p = (φ.toEquiv p.1, ψ.toEquiv p.2) := rfl

lemma Iso.mem_labels_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledDigraph V₁ L} {H : LabelledDigraph V₂ L} (φ : Iso G H) (l : L) :
    l ∈ H.labels ↔ l ∈ G.labels := by
  simp only [LabelledDigraph.mem_labels]
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨u, rfl⟩ := φ.toEquiv.surjective a
    obtain ⟨v, rfl⟩ := φ.toEquiv.surjective b
    exact ⟨u, v, (φ.map_adj_iff u v l).mp hab⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨φ.toEquiv u, φ.toEquiv v, (φ.map_adj_iff u v l).mpr huv⟩

lemma Iso.labels_eq {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledDigraph V₁ L} {H : LabelledDigraph V₂ L} (φ : Iso G H) :
    H.labels = G.labels :=
  Set.ext (φ.mem_labels_iff)

/-- Product isomorphism on `intermProd` induced by component isomorphisms. -/
def intermProdCongr {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃} {W₂ : Type u₄} {L : Type v}
    {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) :
    Iso (intermProd H₁ H₂) (intermProd I₁ I₂) where
  toEquiv := Equiv.prodCongr φ.toEquiv ψ.toEquiv
  map_adj_iff p q l := by
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, intermProd_adj]
    rw [φ.labels_eq, ψ.labels_eq, φ.map_adj_iff, ψ.map_adj_iff]
    simp [φ.toEquiv.injective.eq_iff, ψ.toEquiv.injective.eq_iff]

@[simp]
lemma intermProdCongr_apply {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃} {W₂ : Type u₄} {L : Type v}
    {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) (p : V₁ × V₂) :
    (intermProdCongr φ ψ).toEquiv p = (φ.toEquiv p.1, ψ.toEquiv p.2) := rfl

private lemma congr_hasEdge_cartesian_iff {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃}
    {W₂ : Type u₄} {L : Type v}
    {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) (p q : V₁ × V₂) :
    (cartesianProd I₁ I₂).HasEdge (φ.toEquiv p.1, ψ.toEquiv p.2)
        (φ.toEquiv q.1, ψ.toEquiv q.2) ↔
      (cartesianProd H₁ H₂).HasEdge p q := by
  simp only [LabelledDigraph.hasEdge_iff]
  exact exists_congr fun l ↦ (cartesianProdCongr φ ψ).map_adj_iff p q l

private lemma congr_hasEdge_interm_iff {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃}
    {W₂ : Type u₄} {L : Type v}
    {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) (p q : V₁ × V₂) :
    (intermProd I₁ I₂).HasEdge (φ.toEquiv p.1, ψ.toEquiv p.2)
        (φ.toEquiv q.1, ψ.toEquiv q.2) ↔
      (intermProd H₁ H₂).HasEdge p q := by
  simp only [LabelledDigraph.hasEdge_iff]
  exact exists_congr fun l ↦ (intermProdCongr φ ψ).map_adj_iff p q l

lemma congr_mem_vrspInSet_iff {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃} {W₂ : Type u₄}
    {L : Type v} {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) (p : V₁ × V₂) :
    (φ.toEquiv p.1, ψ.toEquiv p.2) ∈ vrspInSet I₁ I₂ ↔ p ∈ vrspInSet H₁ H₂ := by
  let e := Equiv.prodCongr φ.toEquiv ψ.toEquiv
  have he_eq : ∀ x : W₁ × W₂, (φ.toEquiv (e.symm x).1, ψ.toEquiv (e.symm x).2) = x := by
    intro x
    simp [e]
  have h1 : e '' vrspInSet H₁ H₂ ⊆ surviveStepIn I₁ I₂ (e '' vrspInSet H₁ H₂) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    obtain ⟨r', hr'⟩ := e.surjective r
    subst hr'
    have hq' := (vrspInSet_fixed H₁ H₂).symm ▸ hq
    have hbox : (cartesianProd H₁ H₂).HasEdge r' q :=
      (congr_hasEdge_cartesian_iff φ ψ r' q).mp hr
    obtain ⟨u, hu, huq⟩ := hq'.2 ⟨r', hbox⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, (congr_hasEdge_interm_iff φ ψ u q).mpr huq⟩
  have h2 : e.symm '' vrspInSet I₁ I₂ ⊆ surviveStepIn H₁ H₂ (e.symm '' vrspInSet I₁ I₂) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    have hq' := (vrspInSet_fixed I₁ I₂).symm ▸ hq
    have hbox : (cartesianProd I₁ I₂).HasEdge (e r) q := by
      have h := (congr_hasEdge_cartesian_iff φ ψ r (e.symm q)).mpr hr
      rwa [he_eq q] at h
    obtain ⟨u, hu, huq⟩ := hq'.2 ⟨e r, hbox⟩
    rw [← he_eq u, ← he_eq q] at huq
    exact ⟨e.symm u, ⟨u, hu, rfl⟩, (congr_hasEdge_interm_iff φ ψ (e.symm u) (e.symm q)).mp huq⟩
  constructor
  · intro hp
    exact (subset_vrspInSet h2) ⟨(φ.toEquiv p.1, ψ.toEquiv p.2), hp, by simp [e]⟩
  · intro hp
    exact (subset_vrspInSet h1) ⟨p, hp, rfl⟩

/-- Isomorphism congruence for `vrspIn`. -/
def vrspInCongr {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃} {W₂ : Type u₄} {L : Type v}
    {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) :
    Iso (vrspIn H₁ H₂) (vrspIn I₁ I₂) where
  toEquiv :=
    { toFun := fun p ↦ ⟨(φ.toEquiv p.1.1, ψ.toEquiv p.1.2),
        (congr_mem_vrspInSet_iff φ ψ p.1).mpr p.2⟩
      invFun := fun p ↦ ⟨(φ.toEquiv.symm p.1.1, ψ.toEquiv.symm p.1.2),
        (congr_mem_vrspInSet_iff φ ψ (φ.toEquiv.symm p.1.1, ψ.toEquiv.symm p.1.2)).mp
          (by simp)⟩
      left_inv := fun p ↦ Subtype.ext (by simp)
      right_inv := fun p ↦ Subtype.ext (by simp) }
  map_adj_iff p q l := (intermProdCongr φ ψ).map_adj_iff p.1 q.1 l

@[simp]
lemma vrspInCongr_apply {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃} {W₂ : Type u₄} {L : Type v}
    {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) (p : vrspInSet H₁ H₂) :
    ((vrspInCongr φ ψ).toEquiv p).1 = (φ.toEquiv p.1.1, ψ.toEquiv p.1.2) := rfl

lemma congr_mem_vrspSet_iff {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃} {W₂ : Type u₄}
    {L : Type v} {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) (p : V₁ × V₂) :
    (φ.toEquiv p.1, ψ.toEquiv p.2) ∈ vrspSet I₁ I₂ ↔ p ∈ vrspSet H₁ H₂ := by
  let e := Equiv.prodCongr φ.toEquiv ψ.toEquiv
  have he_eq : ∀ x : W₁ × W₂, (φ.toEquiv (e.symm x).1, ψ.toEquiv (e.symm x).2) = x := by
    intro x
    simp [e]
  have h1 : e '' vrspSet H₁ H₂ ⊆ surviveStep I₁ I₂ (e '' vrspSet H₁ H₂) := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' := (vrspSet_fixed H₁ H₂).symm ▸ hq
    refine ⟨⟨q, hq, rfl⟩, fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · obtain ⟨r', rfl⟩ := e.surjective r
      obtain ⟨u, hu, huq⟩ := hq'.2.1 ⟨r', (congr_hasEdge_cartesian_iff φ ψ r' q).mp hr⟩
      exact ⟨e u, ⟨u, hu, rfl⟩, (congr_hasEdge_interm_iff φ ψ u q).mpr huq⟩
    · obtain ⟨r', rfl⟩ := e.surjective r
      obtain ⟨u, hu, hqu⟩ := hq'.2.2 ⟨r', (congr_hasEdge_cartesian_iff φ ψ q r').mp hr⟩
      exact ⟨e u, ⟨u, hu, rfl⟩, (congr_hasEdge_interm_iff φ ψ q u).mpr hqu⟩
  have h2 : e.symm '' vrspSet I₁ I₂ ⊆ surviveStep H₁ H₂ (e.symm '' vrspSet I₁ I₂) := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' := (vrspSet_fixed I₁ I₂).symm ▸ hq
    refine ⟨⟨q, hq, rfl⟩, fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · have hbox : (cartesianProd I₁ I₂).HasEdge (e r) q := by
        have h := (congr_hasEdge_cartesian_iff φ ψ r (e.symm q)).mpr hr
        rwa [he_eq q] at h
      obtain ⟨u, hu, huq⟩ := hq'.2.1 ⟨e r, hbox⟩
      rw [← he_eq u, ← he_eq q] at huq
      exact ⟨e.symm u, ⟨u, hu, rfl⟩,
        (congr_hasEdge_interm_iff φ ψ (e.symm u) (e.symm q)).mp huq⟩
    · have hbox : (cartesianProd I₁ I₂).HasEdge q (e r) := by
        have h := (congr_hasEdge_cartesian_iff φ ψ (e.symm q) r).mpr hr
        rwa [he_eq q] at h
      obtain ⟨u, hu, hqu⟩ := hq'.2.2 ⟨e r, hbox⟩
      rw [← he_eq q, ← he_eq u] at hqu
      exact ⟨e.symm u, ⟨u, hu, rfl⟩,
        (congr_hasEdge_interm_iff φ ψ (e.symm q) (e.symm u)).mp hqu⟩
  constructor
  · intro hp
    exact (subset_vrspSet h2) ⟨(φ.toEquiv p.1, ψ.toEquiv p.2), hp, by simp [e]⟩
  · intro hp
    exact (subset_vrspSet h1) ⟨p, hp, rfl⟩

/-- Isomorphism congruence for `vrsp`. -/
def vrspCongr {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃} {W₂ : Type u₄} {L : Type v}
    {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) :
    Iso (vrsp H₁ H₂) (vrsp I₁ I₂) where
  toEquiv :=
    { toFun := fun p ↦ ⟨(φ.toEquiv p.1.1, ψ.toEquiv p.1.2),
        (congr_mem_vrspSet_iff φ ψ p.1).mpr p.2⟩
      invFun := fun p ↦ ⟨(φ.toEquiv.symm p.1.1, ψ.toEquiv.symm p.1.2),
        (congr_mem_vrspSet_iff φ ψ (φ.toEquiv.symm p.1.1, ψ.toEquiv.symm p.1.2)).mp
          (by simp)⟩
      left_inv := fun p ↦ Subtype.ext (by simp)
      right_inv := fun p ↦ Subtype.ext (by simp) }
  map_adj_iff p q l := (intermProdCongr φ ψ).map_adj_iff p.1 q.1 l

@[simp]
lemma vrspCongr_apply {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type u₃} {W₂ : Type u₄} {L : Type v}
    {H₁ : LabelledDigraph V₁ L} {H₂ : LabelledDigraph V₂ L}
    {I₁ : LabelledDigraph W₁ L} {I₂ : LabelledDigraph W₂ L}
    (φ : Iso H₁ I₁) (ψ : Iso H₂ I₂) (p : vrspSet H₁ H₂) :
    ((vrspCongr φ ψ).toEquiv p).1 = (φ.toEquiv p.1.1, ψ.toEquiv p.1.2) := rfl

end Congruence

section DisjointLabelsAndElimination

universe u₁ u₂ u₃ v

/-- When `H` and `I` share no arc labels, `intermProd H I` equals `cartesianProd H I`. -/
lemma intermProd_eq_cartesianProd_of_disjoint {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} (hdisj : Disjoint H.labels I.labels) :
    intermProd H I = cartesianProd H I := by
  ext p q l
  simp only [intermProd_adj, cartesianProd_adj]
  constructor
  · rintro (⟨h1, -, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact False.elim (hdisj.le_bot ⟨⟨p.1, q.1, h1⟩, ⟨p.2, q.2, h2⟩⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, fun hI ↦ hdisj.le_bot ⟨⟨p.1, q.1, h1⟩, hI⟩, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2, fun hH ↦ hdisj.le_bot ⟨hH, ⟨p.2, q.2, h2⟩⟩⟩)

/-- When `H` and `I` share no arc labels, no vertex is removed by `vrspIn`. -/
lemma vrspInSet_eq_univ_of_disjoint {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} (hdisj : Disjoint H.labels I.labels) :
    vrspInSet H I = Set.univ := by
  refine subset_antisymm (Set.subset_univ _) (subset_vrspInSet fun p _ ↦ ?_)
  refine ⟨Set.mem_univ _, fun ⟨q, hq⟩ ↦ ⟨q, Set.mem_univ _, ?_⟩⟩
  rwa [intermProd_eq_cartesianProd_of_disjoint hdisj]

/-- When `H` and `I` share no arc labels, no vertex is removed by `vrsp`. -/
lemma vrspSet_eq_univ_of_disjoint {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} (hdisj : Disjoint H.labels I.labels) :
    vrspSet H I = Set.univ := by
  refine subset_antisymm (Set.subset_univ _) (subset_vrspSet fun p _ ↦ ?_)
  have heq := intermProd_eq_cartesianProd_of_disjoint hdisj
  refine ⟨Set.mem_univ _, fun ⟨q, hq⟩ ↦ ⟨q, Set.mem_univ _, ?_⟩,
    fun ⟨q, hq⟩ ↦ ⟨q, Set.mem_univ _, ?_⟩⟩
  · rwa [heq]
  · rwa [heq]

/-- Under disjoint labels, `vrspIn H I` is canonically isomorphic to `cartesianProd H I`. -/
def vrspIn_of_disjoint_iso {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} (hdisj : Disjoint H.labels I.labels) :
    Iso (vrspIn H I) (cartesianProd H I) where
  toEquiv := Equiv.subtypeUnivEquiv fun p ↦
    (vrspInSet_eq_univ_of_disjoint hdisj).symm ▸ Set.mem_univ p
  map_adj_iff p q l := by
    simp only [Equiv.subtypeUnivEquiv_apply, vrspIn_adj]
    rw [intermProd_eq_cartesianProd_of_disjoint hdisj]

/-- Under disjoint labels, `vrsp H I` is canonically isomorphic to `cartesianProd H I`. -/
def vrsp_of_disjoint_iso {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} (hdisj : Disjoint H.labels I.labels) :
    Iso (vrsp H I) (cartesianProd H I) where
  toEquiv := Equiv.subtypeUnivEquiv fun p ↦
    (vrspSet_eq_univ_of_disjoint hdisj).symm ▸ Set.mem_univ p
  map_adj_iff p q l := by
    simp only [Equiv.subtypeUnivEquiv_apply, vrsp_adj]
    rw [intermProd_eq_cartesianProd_of_disjoint hdisj]

/-- An incoming edge in `intermProd H I` implies an incoming edge in `cartesianProd H I`. -/
lemma exists_cartesian_in_of_interm {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} {q p : V₁ × V₂}
    (h : (intermProd H I).HasEdge q p) : ∃ r, (cartesianProd H I).HasEdge r p := by
  obtain ⟨l, ⟨h1, -, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, _⟩⟩ := h
  · exact ⟨q, l, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨q, l, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨(q.1, p.2), l, Or.inl ⟨h1, rfl⟩⟩

/-- An outgoing edge in `intermProd H I` implies an outgoing edge in `cartesianProd H I`. -/
lemma exists_cartesian_out_of_interm {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} {p q : V₁ × V₂}
    (h : (intermProd H I).HasEdge p q) : ∃ r, (cartesianProd H I).HasEdge p r := by
  obtain ⟨l, ⟨h1, -, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, _⟩⟩ := h
  · exact ⟨q, l, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨q, l, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨(q.1, p.2), l, Or.inl ⟨h1, rfl⟩⟩

/-- Every finite nonempty induced subgraph of an acyclic `LabelledDigraph` has a source. -/
lemma exists_source_in_induce {α : Type u₁} {L : Type v} (G : LabelledDigraph α L)
    {W : Set α} [Finite W] (hne : W.Nonempty) (hacyc : (G.induce W).IsAcyclic) :
    ∃ w ∈ W, ∀ u ∈ W, ¬ G.HasEdge u w := by
  obtain ⟨x, hx⟩ := hne
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  obtain ⟨w, hw⟩ := Digraph.IsAcyclic.exists_isSource (h := hacyc)
  exact ⟨w.1, w.2, fun u hu ⟨l, hul⟩ ↦ hw ⟨u, hu⟩ ⟨l, hul⟩⟩

/-- Every finite nonempty induced subgraph of an acyclic `LabelledDigraph` has a sink. -/
lemma exists_sink_in_induce {α : Type u₁} {L : Type v} (G : LabelledDigraph α L)
    {W : Set α} [Finite W] (hne : W.Nonempty) (hacyc : (G.induce W).IsAcyclic) :
    ∃ w ∈ W, ∀ u ∈ W, ¬ G.HasEdge w u := by
  obtain ⟨x, hx⟩ := hne
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  obtain ⟨w, hw⟩ := Digraph.IsAcyclic.exists_isSink (h := hacyc)
  exact ⟨w.1, w.2, fun u hu ⟨l, hlu⟩ ↦ hw ⟨u, hu⟩ ⟨l, hlu⟩⟩

/-- Finite acyclic `in`-closed elimination: if `W` is finite, acyclic in `intermProd H I`,
every vertex in `W` has positive `cartesianProd` in-degree, and no arc of `intermProd H I`
enters `W` from `vrspInSet H I \ W`, then `Disjoint W (vrspInSet H I)`. -/
lemma vrspInSet_disjoint_of_inClosed {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} {W : Set (V₁ × V₂)}
    [Finite W] (hacyc : ((intermProd H I).induce W).IsAcyclic)
    (hbox : ∀ p ∈ W, ∃ q, (cartesianProd H I).HasEdge q p)
    (hclosed : ∀ p ∈ W, ∀ q ∈ vrspInSet H I, (intermProd H I).HasEdge q p → q ∈ W) :
    Disjoint W (vrspInSet H I) := by
  rw [Set.disjoint_left]
  intro w₀ hw₀_W hw₀_vrsp
  let S : Set (V₁ × V₂) := W ∩ vrspInSet H I
  have : Finite S := Set.Finite.to_subtype (Set.toFinite W |>.inter_of_left _)
  have hS_acyc : ((intermProd H I).induce S).IsAcyclic := by
    have hlift : ∀ {a b : S},
        TransGen ((intermProd H I).induce S).toDigraph.Adj a b →
        TransGen ((intermProd H I).induce W).toDigraph.Adj ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ := by
      intro a b hab
      induction hab with
      | single h => exact .single h
      | tail _ h ih => exact ih.tail h
    intro a ha
    exact hacyc ⟨a.1, a.2.1⟩ (hlift ha)
  obtain ⟨p, hp, hsrc⟩ :=
    exists_source_in_induce (intermProd H I) (W := S) ⟨w₀, hw₀_W, hw₀_vrsp⟩ hS_acyc
  have hp_fix := (vrspInSet_fixed H I).symm ▸ hp.2
  obtain ⟨q, hq_vrsp, hqp⟩ := hp_fix.2 (hbox p hp.1)
  exact hsrc q ⟨hclosed p hp.1 q hq_vrsp hqp, hq_vrsp⟩ hqp

/-- Symmetric finite acyclic `out`-closed elimination for `vrspSet`. -/
lemma vrspSet_disjoint_of_outClosed {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} {W : Set (V₁ × V₂)}
    [Finite W] (hacyc : ((intermProd H I).induce W).IsAcyclic)
    (hbox : ∀ p ∈ W, ∃ q, (cartesianProd H I).HasEdge p q)
    (hclosed : ∀ p ∈ W, ∀ q ∈ vrspSet H I, (intermProd H I).HasEdge p q → q ∈ W) :
    Disjoint W (vrspSet H I) := by
  rw [Set.disjoint_left]
  intro w₀ hw₀_W hw₀_vrsp
  let S : Set (V₁ × V₂) := W ∩ vrspSet H I
  have : Finite S := Set.Finite.to_subtype (Set.toFinite W |>.inter_of_left _)
  have hS_acyc : ((intermProd H I).induce S).IsAcyclic := by
    have hlift : ∀ {a b : S},
        TransGen ((intermProd H I).induce S).toDigraph.Adj a b →
        TransGen ((intermProd H I).induce W).toDigraph.Adj ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ := by
      intro a b hab
      induction hab with
      | single h => exact .single h
      | tail _ h ih => exact ih.tail h
    intro a ha
    exact hacyc ⟨a.1, a.2.1⟩ (hlift ha)
  obtain ⟨p, hp, hsnk⟩ :=
    exists_sink_in_induce (intermProd H I) (W := S) ⟨w₀, hw₀_W, hw₀_vrsp⟩ hS_acyc
  have hp_fix := (vrspSet_fixed H I).symm ▸ hp.2
  obtain ⟨q, hq_vrsp, hpq⟩ := hp_fix.2.2 (hbox p hp.1)
  exact hsnk q ⟨hclosed p hp.1 q hq_vrsp hpq, hq_vrsp⟩ hpq

/-- Exact phantom-component elimination for `vrsp`: if `P` is finite, acyclic in `intermProd H I`,
isolated from `vrspSet H I \ P`, and contains no `intermProd`-walk from a `0`-in-degree-Box
vertex to a `0`-out-degree-Box vertex, then `Disjoint P (vrspSet H I)`. -/
lemma vrspSet_disjoint_of_no_boundary_walk {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} {P : Set (V₁ × V₂)}
    [Finite P] (hacyc : ((intermProd H I).induce P).IsAcyclic)
    (hisol : ∀ p ∈ P, ∀ q ∈ vrspSet H I, q ∉ P →
      ¬ (intermProd H I).HasEdge q p ∧ ¬ (intermProd H I).HasEdge p q)
    (hnowalk : ∀ p₀ p₁ : P,
      (¬ ∃ r, (cartesianProd H I).HasEdge r p₀.1) →
      (¬ ∃ r, (cartesianProd H I).HasEdge p₁.1 r) →
      ¬ ReflTransGen ((intermProd H I).induce P).toDigraph.Adj p₀ p₁) :
    Disjoint P (vrspSet H I) := by
  rw [Set.disjoint_left]
  intro w hwP hwV
  let Anc : Set P := {x : P | x.1 ∈ vrspSet H I ∧
    ReflTransGen ((intermProd H I).induce P).toDigraph.Adj x ⟨w, hwP⟩}
  have : Finite Anc := Subtype.finite
  have hAnc_ne : Anc.Nonempty := ⟨⟨w, hwP⟩, hwV, .refl⟩
  have hAnc_acyc : (((intermProd H I).induce P).induce Anc).IsAcyclic := by
    have hle : (((intermProd H I).induce P).induce Anc).toDigraph ≤
        ((intermProd H I).induce P).toDigraph.induce Anc :=
      fun _ _ ⟨l, hl⟩ ↦ Digraph.induce_adj.mpr ⟨l, hl⟩
    exact (Digraph.IsAcyclic.induce hacyc Anc).anti hle
  obtain ⟨a₀, ha₀_mem, ha₀_src⟩ := exists_source_in_induce ((intermProd H I).induce P)
    hAnc_ne hAnc_acyc
  have ha₀_inBox : ¬ ∃ r, (cartesianProd H I).HasEdge r a₀.1 := by
    rintro hbox
    have ha₀_fix := (vrspSet_fixed H I).symm ▸ ha₀_mem.1
    obtain ⟨q, hq_vrsp, hqa⟩ := ha₀_fix.2.1 hbox
    have hqP : q ∈ P := by
      by_contra hnq
      exact (hisol a₀.1 a₀.2 q hq_vrsp hnq).1 hqa
    have hq_anc : (⟨q, hqP⟩ : P) ∈ Anc :=
      ⟨hq_vrsp, ReflTransGen.head hqa ha₀_mem.2⟩
    exact ha₀_src ⟨q, hqP⟩ hq_anc hqa
  let Desc : Set P := {x : P | x.1 ∈ vrspSet H I ∧
    ReflTransGen ((intermProd H I).induce P).toDigraph.Adj ⟨w, hwP⟩ x}
  have : Finite Desc := Subtype.finite
  have hDesc_ne : Desc.Nonempty := ⟨⟨w, hwP⟩, hwV, .refl⟩
  have hDesc_acyc : (((intermProd H I).induce P).induce Desc).IsAcyclic := by
    have hle : (((intermProd H I).induce P).induce Desc).toDigraph ≤
        ((intermProd H I).induce P).toDigraph.induce Desc :=
      fun _ _ ⟨l, hl⟩ ↦ Digraph.induce_adj.mpr ⟨l, hl⟩
    exact (Digraph.IsAcyclic.induce hacyc Desc).anti hle
  obtain ⟨a₁, ha₁_mem, ha₁_snk⟩ := exists_sink_in_induce ((intermProd H I).induce P)
    hDesc_ne hDesc_acyc
  have ha₁_outBox : ¬ ∃ r, (cartesianProd H I).HasEdge a₁.1 r := by
    rintro hbox
    have ha₁_fix := (vrspSet_fixed H I).symm ▸ ha₁_mem.1
    obtain ⟨q, hq_vrsp, haq⟩ := ha₁_fix.2.2 hbox
    have hqP : q ∈ P := by
      by_contra hnq
      exact (hisol a₁.1 a₁.2 q hq_vrsp hnq).2 haq
    have hq_desc : (⟨q, hqP⟩ : P) ∈ Desc :=
      ⟨hq_vrsp, ReflTransGen.tail ha₁_mem.2 haq⟩
    exact ha₁_snk ⟨q, hqP⟩ hq_desc haq
  exact hnowalk a₀ a₁ ha₀_inBox ha₁_outBox (ha₀_mem.2.trans ha₁_mem.2)

/-- Any finite directed path in `intermProd H I` from a `0`-in-degree-Box start to a
`0`-out-degree-Box end survives wholly in `vrspSet H I`. -/
lemma path_subset_vrspSet {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L} :
    ∀ (ps : List (V₁ × V₂)), ps ≠ [] →
      (∀ p₀, ps.head? = some p₀ → ¬ ∃ r, (cartesianProd H I).HasEdge r p₀) →
      (∀ p₁, ps.getLast? = some p₁ → ¬ ∃ r, (cartesianProd H I).HasEdge p₁ r) →
      (∀ k (hk : k + 1 < ps.length),
        (intermProd H I).HasEdge ps[k] ps[k + 1]) →
      ∀ p ∈ ps, p ∈ vrspSet H I := by
  intro ps hne hhead hlast hadj
  refine fun p hp ↦ subset_vrspSet (Z := {q | q ∈ ps}) ?_ hp
  intro q hq
  refine ⟨hq, fun hbox ↦ ?_, fun hbox ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    cases k with
    | zero =>
      exfalso
      apply hhead ps[0] (by cases ps with | nil => exact absurd rfl hne | cons a l => rfl)
      exact hbox
    | succ m =>
      have hm1 : m + 1 < ps.length := hk
      exact ⟨ps[m], List.getElem_mem _, hadj m hm1⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    by_cases hlt : k + 1 < ps.length
    · exact ⟨ps[k + 1], List.getElem_mem _, hadj k hlt⟩
    · exfalso
      have hkeq : k = ps.length - 1 := by omega
      apply hlast ps[k]
      · rw [List.getLast?_eq_getElem?]
        simp [hkeq]
      · exact hbox

/-- Construct an isomorphism `Iso G (vrspIn H I)` from a bijection `φ : V ≃ Z` once `vrspInSet`
is identified with `Z` and `φ` preserves/reflects adjacency into `intermProd H I`. -/
def isoVrspInOfSetEq {V : Type u₁} {V₁ : Type u₂} {V₂ : Type u₃} {L : Type v}
    {G : LabelledDigraph V L} {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L}
    {Z : Set (V₁ × V₂)} (hZ : vrspInSet H I = Z)
    (e : V ≃ Z) (hadj : ∀ u v l, (intermProd H I).Adj (e u).1 (e v).1 l ↔ G.Adj u v l) :
    Iso G (vrspIn H I) where
  toEquiv := e.trans
    { toFun := fun p ↦ ⟨p.1, hZ ▸ p.2⟩
      invFun := fun p ↦ ⟨p.1, hZ.symm ▸ p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_adj_iff u v l := hadj u v l

/-- Construct an isomorphism `Iso G (vrsp H I)` from a bijection `φ : V ≃ Z` once `vrspSet`
is identified with `Z` and `φ` preserves/reflects adjacency into `intermProd H I`. -/
def isoVrspOfSetEq {V : Type u₁} {V₁ : Type u₂} {V₂ : Type u₃} {L : Type v}
    {G : LabelledDigraph V L} {H : LabelledDigraph V₁ L} {I : LabelledDigraph V₂ L}
    {Z : Set (V₁ × V₂)} (hZ : vrspSet H I = Z)
    (e : V ≃ Z) (hadj : ∀ u v l, (intermProd H I).Adj (e u).1 (e v).1 l ↔ G.Adj u v l) :
    Iso G (vrsp H I) where
  toEquiv := e.trans
    { toFun := fun p ↦ ⟨p.1, hZ ▸ p.2⟩
      invFun := fun p ↦ ⟨p.1, hZ.symm ▸ p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_adj_iff u v l := hadj u v l

/-- Quotient of a `LabelledDigraph V L` along a coordinate projection `coord : V → K`, on vertex
type `Set.range coord`. -/
def coordQuotient {V : Type u₁} {K : Type u₂} {L : Type v}
    (G : LabelledDigraph V L) (coord : V → K) : LabelledDigraph (Set.range coord) L where
  Adj a b l := a ≠ b ∧ ∃ u v : V, coord u = a.1 ∧ coord v = b.1 ∧ G.Adj u v l

@[simp, grind =]
lemma coordQuotient_adj {V : Type u₁} {K : Type u₂} {L : Type v}
    (G : LabelledDigraph V L) (coord : V → K) (a b : Set.range coord) (l : L) :
    (coordQuotient G coord).Adj a b l ↔
      a ≠ b ∧ ∃ u v : V, coord u = a.1 ∧ coord v = b.1 ∧ G.Adj u v l :=
  Iff.rfl

end DisjointLabelsAndElimination

end Papers.arxiv_2105_10828
