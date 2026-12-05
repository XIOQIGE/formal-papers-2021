module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.Overlapping
public import Papers.arxiv_2111_08122.TrimDismantlable
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Fintype.Card

/-!
# Semidistrim Lattices, Independent Label Bijections, and Tight Orthogonal Pairs

This module formalizes Section 6 (Semidistrim Lattices) of Colin Defant and Nathan Williams,
*Semidistrim Lattices* (`arXiv:2111.08122v1`), proving natively under standard Lean axioms that
semidistributive lattices and trim lattices are semidistrim (Theorem 6.2), that dismantling
intervals of semidistrim lattices are semidistrim (Lemma 6.3), that $\mathcal{D}_L$ and
$\mathcal{U}_L$ are bijections onto $\mathrm{Ind}(G_L)$ (Theorem 6.4), and that
$(\mathcal{D}_L(x), \mathcal{U}_L(x))$ is always a tight orthogonal pair of $G_L$ (Theorem 6.6).

## Main declarations

- **Semidistrim lattices**: `IsSemidistrimLattice`, `isSemidistrimLattice_of_orderIso`,
  `isSemidistrimLattice_orderDual_iff`, `isSemidistrimLattice_of_isSemidistributive`,
  `isSemidistrimLattice_of_isTrimLattice`, `IsSemidistrimLattice.dismantling_intervals`.
- **Independent-set bijections and tight orthogonal pairs**: `downLabelsIndepEquiv`,
  `upLabelsIndepEquiv`, `IsOrthogonalPair`, `IsTightOrthogonalPair`,
  `IsSemidistrimLattice.isTightOrthogonalPair_downLabels_upLabels`,
  `IsSemidistrimLattice.downLabels_upLabels_injective`.

## Source correspondence

- Definition 6.1: `IsSemidistrimLattice`.
- Theorem 6.2: `isSemidistrimLattice_of_isSemidistributive`,
  `isSemidistrimLattice_of_isTrimLattice`.
- Lemma 6.3:
  `IsSemidistrimLattice.dismantling_intervals`.
- Theorem 6.4: `IsSemidistrimLattice.downLabels_bijective`,
  `IsSemidistrimLattice.upLabels_bijective`, `downLabelsIndepEquiv`, `upLabelsIndepEquiv`.
- Theorem 6.6: `IsOrthogonalPair`, `IsTightOrthogonalPair`,
  `IsSemidistrimLattice.isTightOrthogonalPair_downLabels_upLabels`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2111_08122

/-! ### 1. Semidistrim Lattices and Theorem 6.2 (Section 6) -/

section SemidistrimDef

/-- Definition 6.1 (`def:semidistrim2`): a finite bounded lattice `L` is **semidistrim** if it is
compatibly dismantlable and for every $x \in L$, both $\mathcal{D}_L(x)$ and $\mathcal{U}_L(x)$ are
independent sets in the Galois graph $G_L$ (equivalently, in its underlying undirected graph
`galoisSimpleGraph`). -/
def IsSemidistrimLattice (L : Type u) [Lattice L] [BoundedOrder L] [Finite L] : Prop :=
  ∃ hCD : IsCompatiblyDismantlable L,
    ∀ x : L,
      (galoisSimpleGraph hCD.isUniquelyPairedLattice).IsIndepSet
          (downLabels hCD.isOverlappingLattice x) ∧
        (galoisSimpleGraph hCD.isUniquelyPairedLattice).IsIndepSet
          (upLabels hCD.isOverlappingLattice x)

theorem isSemidistrimLattice_def (L : Type u) [Lattice L] [BoundedOrder L] [Finite L] :
    IsSemidistrimLattice L ↔
      ∃ hCD : IsCompatiblyDismantlable L,
        ∀ x : L,
          (galoisSimpleGraph hCD.isUniquelyPairedLattice).IsIndepSet
              (downLabels hCD.isOverlappingLattice x) ∧
            (galoisSimpleGraph hCD.isUniquelyPairedLattice).IsIndepSet
              (upLabels hCD.isOverlappingLattice x) := by
  rfl

theorem IsSemidistrimLattice.isCompatiblyDismantlable {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (h : IsSemidistrimLattice L) : IsCompatiblyDismantlable L :=
  h.choose

theorem IsSemidistrimLattice.isUniquelyPairedLattice {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (h : IsSemidistrimLattice L) : IsUniquelyPairedLattice L :=
  h.isCompatiblyDismantlable.isUniquelyPairedLattice

theorem IsSemidistrimLattice.isOverlappingLattice {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (h : IsSemidistrimLattice L) : IsOverlappingLattice h.isUniquelyPairedLattice :=
  h.isCompatiblyDismantlable.isOverlappingLattice

theorem IsSemidistrimLattice.downLabels_isIndepSet {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (h : IsSemidistrimLattice L) (x : L) :
    (galoisSimpleGraph h.isUniquelyPairedLattice).IsIndepSet
      (downLabels h.isOverlappingLattice x) :=
  (h.choose_spec x).1

theorem IsSemidistrimLattice.upLabels_isIndepSet {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (h : IsSemidistrimLattice L) (x : L) :
    (galoisSimpleGraph h.isUniquelyPairedLattice).IsIndepSet
      (upLabels h.isOverlappingLattice x) :=
  (h.choose_spec x).2

theorem isSemidistrimLattice_of_subsingleton {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [Subsingleton L] : IsSemidistrimLattice L := by
  refine ⟨.subsingleton L, fun x ↦ ⟨?_, ?_⟩⟩
  · intro j _
    exact False.elim (j.2.ne_bot (Subsingleton.elim j.1 ⊥))
  · intro j _
    exact False.elim (j.2.ne_bot (Subsingleton.elim j.1 ⊥))

/-- Order isomorphisms preserve `galoisSimpleGraph` adjacency. -/
theorem galoisSimpleGraph_orderIso_adj_iff {L : Type u} {M : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M)
    (hL : IsUniquelyPairedLattice L) (j₁ j₂ : JoinIrred L) :
    (galoisSimpleGraph (isUniquelyPairedLattice_of_orderIso e hL)).Adj
      (joinIrredOrderIsoEquiv e j₁) (joinIrredOrderIsoEquiv e j₂) ↔
      (galoisSimpleGraph hL).Adj j₁ j₂ := by
  have hadj : ∀ a b : JoinIrred L,
      (galoisGraph (isUniquelyPairedLattice_of_orderIso e hL)).Adj
        (joinIrredOrderIsoEquiv e a) (joinIrredOrderIsoEquiv e b) ↔
        (galoisGraph hL).Adj a b := by
    intro a b
    rw [galoisGraph_adj, galoisGraph_adj, coe_joinIrredOrderIsoEquiv,
      uniquePairing_orderIso_apply e hL b, e.le_iff_le,
      (joinIrredOrderIsoEquiv e).injective.ne_iff]
  rw [galoisSimpleGraph_adj, galoisSimpleGraph_adj, hadj j₁ j₂, hadj j₂ j₁]

/-- Order isomorphisms preserve `IsSemidistrimLattice`. -/
theorem isSemidistrimLattice_of_orderIso {L : Type u} {M : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M)
    (h : IsSemidistrimLattice L) : IsSemidistrimLattice M := by
  let hCDM := isCompatiblyDismantlable_of_orderIso e h.isCompatiblyDismantlable
  have hM_eq : hCDM.isUniquelyPairedLattice =
      isUniquelyPairedLattice_of_orderIso e h.isUniquelyPairedLattice :=
    Subsingleton.elim _ _
  refine ⟨hCDM, fun y ↦ ⟨?_, ?_⟩⟩
  · intro j₁ hj₁ j₂ hj₂ hne hadj
    set i₁ := (joinIrredOrderIsoEquiv e).symm j₁
    set i₂ := (joinIrredOrderIsoEquiv e).symm j₂
    have hi₁_eq : joinIrredOrderIsoEquiv e i₁ = j₁ :=
      (joinIrredOrderIsoEquiv e).apply_symm_apply j₁
    have hi₂_eq : joinIrredOrderIsoEquiv e i₂ = j₂ :=
      (joinIrredOrderIsoEquiv e).apply_symm_apply j₂
    have hex : e (e.symm y) = y := e.apply_symm_apply y
    have hmem₁ : i₁ ∈ downLabels h.isOverlappingLattice (e.symm y) := by
      rw [← mem_downLabels_orderIso_iff e h.isOverlappingLattice (e.symm y) i₁, hi₁_eq, hex]
      exact hj₁
    have hmem₂ : i₂ ∈ downLabels h.isOverlappingLattice (e.symm y) := by
      rw [← mem_downLabels_orderIso_iff e h.isOverlappingLattice (e.symm y) i₂, hi₂_eq, hex]
      exact hj₂
    have hne' : i₁ ≠ i₂ := fun h_eq ↦ hne (hi₁_eq ▸ hi₂_eq ▸ congrArg _ h_eq)
    have hadj' : (galoisSimpleGraph h.isUniquelyPairedLattice).Adj i₁ i₂ := by
      rw [← galoisSimpleGraph_orderIso_adj_iff e h.isUniquelyPairedLattice i₁ i₂, hi₁_eq, hi₂_eq]
      exact hM_eq ▸ hadj
    exact h.downLabels_isIndepSet (e.symm y) hmem₁ hmem₂ hne' hadj'
  · intro j₁ hj₁ j₂ hj₂ hne hadj
    set i₁ := (joinIrredOrderIsoEquiv e).symm j₁
    set i₂ := (joinIrredOrderIsoEquiv e).symm j₂
    have hi₁_eq : joinIrredOrderIsoEquiv e i₁ = j₁ :=
      (joinIrredOrderIsoEquiv e).apply_symm_apply j₁
    have hi₂_eq : joinIrredOrderIsoEquiv e i₂ = j₂ :=
      (joinIrredOrderIsoEquiv e).apply_symm_apply j₂
    have hex : e (e.symm y) = y := e.apply_symm_apply y
    have hmem₁ : i₁ ∈ upLabels h.isOverlappingLattice (e.symm y) := by
      rw [← mem_upLabels_orderIso_iff e h.isOverlappingLattice (e.symm y) i₁, hi₁_eq, hex]
      exact hj₁
    have hmem₂ : i₂ ∈ upLabels h.isOverlappingLattice (e.symm y) := by
      rw [← mem_upLabels_orderIso_iff e h.isOverlappingLattice (e.symm y) i₂, hi₂_eq, hex]
      exact hj₂
    have hne' : i₁ ≠ i₂ := fun h_eq ↦ hne (hi₁_eq ▸ hi₂_eq ▸ congrArg _ h_eq)
    have hadj' : (galoisSimpleGraph h.isUniquelyPairedLattice).Adj i₁ i₂ := by
      rw [← galoisSimpleGraph_orderIso_adj_iff e h.isUniquelyPairedLattice i₁ i₂, hi₁_eq, hi₂_eq]
      exact hM_eq ▸ hadj
    exact h.upLabels_isIndepSet (e.symm y) hmem₁ hmem₂ hne' hadj'

/-- Order duality preserves `IsSemidistrimLattice`. -/
theorem isSemidistrimLattice_orderDual {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (h : IsSemidistrimLattice L) : IsSemidistrimLattice Lᵒᵈ := by
  let hCDd := isCompatiblyDismantlable_orderDual h.isCompatiblyDismantlable
  have hLd_eq : hCDd.isUniquelyPairedLattice =
      isUniquelyPairedLattice_orderDual_iff.mpr h.isUniquelyPairedLattice :=
    Subsingleton.elim _ _
  refine ⟨hCDd, fun xd ↦ ⟨?_, ?_⟩⟩
  · intro jd₁ h₁ jd₂ h₂ hne hadj
    set j₁ := (dualJoinIrredEquiv h.isUniquelyPairedLattice).symm jd₁
    set j₂ := (dualJoinIrredEquiv h.isUniquelyPairedLattice).symm jd₂
    have hj₁_eq : dualJoinIrredEquiv h.isUniquelyPairedLattice j₁ = jd₁ :=
      (dualJoinIrredEquiv h.isUniquelyPairedLattice).apply_symm_apply jd₁
    have hj₂_eq : dualJoinIrredEquiv h.isUniquelyPairedLattice j₂ = jd₂ :=
      (dualJoinIrredEquiv h.isUniquelyPairedLattice).apply_symm_apply jd₂
    have hm₁ : j₁ ∈ upLabels h.isOverlappingLattice (OrderDual.ofDual xd) := by
      rw [← mem_downLabels_orderDual_iff h.isOverlappingLattice (OrderDual.ofDual xd) j₁, hj₁_eq]
      exact h₁
    have hm₂ : j₂ ∈ upLabels h.isOverlappingLattice (OrderDual.ofDual xd) := by
      rw [← mem_downLabels_orderDual_iff h.isOverlappingLattice (OrderDual.ofDual xd) j₂, hj₂_eq]
      exact h₂
    have hne' : j₁ ≠ j₂ := fun h_eq ↦ hne (hj₁_eq ▸ hj₂_eq ▸ congrArg _ h_eq)
    have hadj' : (galoisSimpleGraph h.isUniquelyPairedLattice).Adj j₁ j₂ := by
      rw [← dualJoinIrredEquiv_galoisSimpleGraph_adj_iff h.isUniquelyPairedLattice j₁ j₂,
        hj₁_eq, hj₂_eq]
      exact hLd_eq ▸ hadj
    exact h.upLabels_isIndepSet (OrderDual.ofDual xd) hm₁ hm₂ hne' hadj'
  · intro jd₁ h₁ jd₂ h₂ hne hadj
    set j₁ := (dualJoinIrredEquiv h.isUniquelyPairedLattice).symm jd₁
    set j₂ := (dualJoinIrredEquiv h.isUniquelyPairedLattice).symm jd₂
    have hj₁_eq : dualJoinIrredEquiv h.isUniquelyPairedLattice j₁ = jd₁ :=
      (dualJoinIrredEquiv h.isUniquelyPairedLattice).apply_symm_apply jd₁
    have hj₂_eq : dualJoinIrredEquiv h.isUniquelyPairedLattice j₂ = jd₂ :=
      (dualJoinIrredEquiv h.isUniquelyPairedLattice).apply_symm_apply jd₂
    have hm₁ : j₁ ∈ downLabels h.isOverlappingLattice (OrderDual.ofDual xd) := by
      rw [← mem_upLabels_orderDual_iff h.isOverlappingLattice (OrderDual.ofDual xd) j₁, hj₁_eq]
      exact h₁
    have hm₂ : j₂ ∈ downLabels h.isOverlappingLattice (OrderDual.ofDual xd) := by
      rw [← mem_upLabels_orderDual_iff h.isOverlappingLattice (OrderDual.ofDual xd) j₂, hj₂_eq]
      exact h₂
    have hne' : j₁ ≠ j₂ := fun h_eq ↦ hne (hj₁_eq ▸ hj₂_eq ▸ congrArg _ h_eq)
    have hadj' : (galoisSimpleGraph h.isUniquelyPairedLattice).Adj j₁ j₂ := by
      rw [← dualJoinIrredEquiv_galoisSimpleGraph_adj_iff h.isUniquelyPairedLattice j₁ j₂,
        hj₁_eq, hj₂_eq]
      exact hLd_eq ▸ hadj
    exact h.downLabels_isIndepSet (OrderDual.ofDual xd) hm₁ hm₂ hne' hadj'

theorem isSemidistrimLattice_orderDual_iff {L : Type u} [Lattice L] [BoundedOrder L] [Finite L] :
    IsSemidistrimLattice Lᵒᵈ ↔ IsSemidistrimLattice L :=
  ⟨fun h ↦ isSemidistrimLattice_orderDual (L := Lᵒᵈ) h, isSemidistrimLattice_orderDual⟩

/-- Elementary proof of Barnard's canonical join independence (`\cite{barnard19canonical}`): in any
finite semidistributive lattice `L`, $\mathcal{D}_L(x)$ is an independent set of $G_L$. -/
private lemma semidistributive_downLabels_isIndepSet {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [Order.IsSemidistributive L] (x : L) :
    let hCD := isCompatiblyDismantlable_of_isSemidistributive (L := L)
    (galoisSimpleGraph hCD.isUniquelyPairedLattice).IsIndepSet
      (downLabels hCD.isOverlappingLattice x) := by
  intro hCD
  let hL := hCD.isUniquelyPairedLattice
  let hOver := hCD.isOverlappingLattice
  have hκ := uniquePairing_isLatticePairing hL
  have hno_dir : ∀ j j' : JoinIrred L,
      j ∈ downLabels hOver x → j' ∈ downLabels hOver x → j ≠ j' → ¬ (galoisGraph hL).Adj j j' := by
    intro j j' hj hj' hne hadj
    rw [galoisGraph_adj] at hadj
    obtain ⟨y, hyx, hym, hjx⟩ := mem_downLabels_iff.mp hj
    obtain ⟨y', hy'x, hy'm', hj'x⟩ := mem_downLabels_iff.mp hj'
    have hy_ne : y ≠ y' := fun hy_eq ↦ by
      subst hy_eq
      have h1 : coverLabel hOver hyx = j := (coverLabel_eq_iff hOver hyx j).mpr ⟨hym, hjx⟩
      have h2 : coverLabel hOver hyx = j' := (coverLabel_eq_iff hOver hyx j').mpr ⟨hy'm', hj'x⟩
      exact hne (h1.symm.trans h2)
    have hyy'_sup : y ⊔ y' = x := by
      rcases hyx.eq_or_eq le_sup_left (sup_le hyx.le hy'x.le) with h_eq | h_eq
      · exfalso
        have hy'_le_y : y' ≤ y := le_sup_right.trans h_eq.le
        rcases hy'x.eq_or_eq hy'_le_y hyx.le with h | h
        · exact hy_ne h
        · exact hyx.lt.ne h
      · exact h_eq
    have hyj_sup : y ⊔ (j : L) = x := by
      have hlbl : coverLabel hOver hyx = j := (coverLabel_eq_iff hOver hyx j).mpr ⟨hym, hjx⟩
      simpa [hlbl] using sup_coverLabel_eq hOver hyx
    have hjpred_le_y : Order.supIrredPred (j : L) ≤ y := by
      have hle_x : y ⊔ Order.supIrredPred (j : L) ≤ x :=
        sup_le hyx.le ((Order.supIrredPred_le (j : L)).trans hjx)
      rcases hyx.eq_or_eq le_sup_left hle_x with h_eq | h_eq
      · exact le_sup_right.trans h_eq.le
      · exfalso
        have hx_le_m : x ≤ (uniquePairing hL j : L) :=
          h_eq.symm.le.trans (sup_le hym (hκ.supIrredPred_le j))
        exact hκ.not_le j (hjx.trans hx_le_m)
    have hjsd : y ⊔ (y' ⊓ (j : L)) = x := by
      rw [Order.IsJoinSemidistributive.join_inf_eq y y' (j : L) (hyy'_sup.trans hyj_sup.symm),
        hyy'_sup]
    have hj_le_inf : (j : L) ≤ y' ⊓ (j : L) := by
      rcases eq_or_lt_of_le (inf_le_right : y' ⊓ (j : L) ≤ (j : L)) with h_eq | hlt
      · exact h_eq.symm.le
      · exfalso
        have hle_y : y' ⊓ (j : L) ≤ y :=
          (Order.le_supIrredPred_of_lt hlt).trans hjpred_le_y
        rw [sup_eq_left.mpr hle_y] at hjsd
        exact hyx.lt.ne hjsd
    exact hadj.1 ((hj_le_inf.trans inf_le_left).trans hy'm')
  intro j₁ hj₁ j₂ hj₂ hne hadj
  rw [galoisSimpleGraph_adj] at hadj
  rcases hadj with h12 | h21
  · exact hno_dir j₁ j₂ hj₁ hj₂ hne h12
  · exact hno_dir j₂ j₁ hj₂ hj₁ hne.symm h21

/-- Theorem 6.2 (first half): every finite semidistributive lattice is semidistrim. -/
theorem isSemidistrimLattice_of_isSemidistributive {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [Order.IsSemidistributive L] : IsSemidistrimLattice L := by
  let hCD := isCompatiblyDismantlable_of_isSemidistributive (L := L)
  refine ⟨hCD, fun x ↦ ⟨semidistributive_downLabels_isIndepSet x, ?_⟩⟩
  have hIndDual := semidistributive_downLabels_isIndepSet (L := Lᵒᵈ) (OrderDual.toDual x)
  let hCDd := isCompatiblyDismantlable_of_isSemidistributive (L := Lᵒᵈ)
  have hLd_eq : hCDd.isUniquelyPairedLattice =
      isUniquelyPairedLattice_orderDual_iff.mpr hCD.isUniquelyPairedLattice :=
    Subsingleton.elim _ _
  intro j₁ hj₁ j₂ hj₂ hne hadj
  let jd₁ := dualJoinIrredEquiv hCD.isUniquelyPairedLattice j₁
  let jd₂ := dualJoinIrredEquiv hCD.isUniquelyPairedLattice j₂
  have hm₁ : jd₁ ∈ downLabels hCDd.isOverlappingLattice (OrderDual.toDual x) :=
    (mem_downLabels_orderDual_iff hCD.isOverlappingLattice x j₁).mpr hj₁
  have hm₂ : jd₂ ∈ downLabels hCDd.isOverlappingLattice (OrderDual.toDual x) :=
    (mem_downLabels_orderDual_iff hCD.isOverlappingLattice x j₂).mpr hj₂
  have hne' : jd₁ ≠ jd₂ :=
    (dualJoinIrredEquiv hCD.isUniquelyPairedLattice).injective.ne hne
  have hadj' : (galoisSimpleGraph hCDd.isUniquelyPairedLattice).Adj jd₁ jd₂ := by
    rw [hLd_eq, dualJoinIrredEquiv_galoisSimpleGraph_adj_iff]
    exact hadj
  exact hIndDual hm₁ hm₂ hne' hadj'

/-- Elementary dismantling proof of Thomas–Williams upward-label independence
(`\cite[Corollary 5.6]{thomas2019rowmotion}`): in any finite trim lattice `L`, $\mathcal{U}_L(x)$
is an independent set of $G_L$. -/
private lemma trim_upLabels_isIndepSet {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [Order.IsTrimLattice L] :
    ∀ x : L,
      let hCD := isCompatiblyDismantlable_of_isTrimLattice (L := L)
      (galoisSimpleGraph hCD.isUniquelyPairedLattice).IsIndepSet
        (upLabels hCD.isOverlappingLattice x) := by
  suffices ∀ n : ℕ, ∀ (M : Type u) [Lattice M] [BoundedOrder M] [Finite M]
      [Order.IsTrimLattice M], Nat.card M ≤ n → ∀ x : M,
      let hCD := isCompatiblyDismantlable_of_isTrimLattice (L := M)
      (galoisSimpleGraph hCD.isUniquelyPairedLattice).IsIndepSet
        (upLabels hCD.isOverlappingLattice x) from
    this (Nat.card L) L le_rfl
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ hcard x _
    let _ : Fintype M := Fintype.ofFinite M
    rw [Nat.card_eq_fintype_card] at hcard
    have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (hcard.trans (Nat.zero_le 1))
    intro j _
    exact False.elim (j.2.ne_bot (Subsingleton.elim j.1 ⊥))
  | succ n ih =>
    intro M _ _ _ _ hcard x _
    by_cases hsub : Subsingleton M
    · intro j _
      exact False.elim (j.2.ne_bot (Subsingleton.elim j.1 ⊥))
    · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨j₀, m₀, hp, hTrim_U, hTrim_D, hout0, ⟨hαi, hαb, hαp⟩, ⟨hβi, hβb, hβp⟩⟩ :=
        isTrimLattice_dismantling_step (L := M)
      let _ := hTrim_U
      let _ := hTrim_D
      let _ : Fintype M := Fintype.ofFinite M
      let _ : Fintype (Set.Ici j₀) := Fintype.ofFinite _
      let _ : Fintype (Set.Iic m₀) := Fintype.ofFinite _
      have hcardU : Nat.card (Set.Ici j₀) ≤ n := by
        have hlt : Fintype.card (Set.Ici j₀) < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨y, hy⟩, hy_eq⟩ := hsurj m₀
          exact hp.not_le (hy.trans hy_eq.le)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      have hcardD : Nat.card (Set.Iic m₀) ≤ n := by
        have hlt : Fintype.card (Set.Iic m₀) < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨y, hy⟩, hy_eq⟩ := hsurj j₀
          exact hp.not_le (hy_eq ▸ hy)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      let hM_UP := isUniquelyPairedLattice_of_isTrimLattice (L := M)
      let hU_CD := isCompatiblyDismantlable_of_isTrimLattice (L := Set.Ici j₀)
      let hD_CD := isCompatiblyDismantlable_of_isTrimLattice (L := Set.Iic m₀)
      let hd : IsDismantlingPair hM_UP j₀ m₀ := ⟨hp, hU_CD, hD_CD, hαi, hαb, hαp, hβi, hβb, hβp⟩
      let j₀' : JoinIrred M := ⟨j₀, hp.supPrime.supIrred⟩
      have hm₀ : (uniquePairing hM_UP j₀' : M) = m₀ :=
        (uniquePairing_isLatticePairing hM_UP).apply_eq_of_isPrimePair hp
      rcases hp x with ⟨hx_m0, _⟩ | ⟨_, hj0_x⟩
      · -- `x ≤ m₀`: use `upLabels_dismantling_lower`, `galoisGraph_dismantling_lower`, and `hout0`
        have hIndD := ih (Set.Iic m₀) hcardD ⟨x, hx_m0⟩
        have hU_rel := upLabels_dismantling_lower hd hx_m0
        have hG_D := (galoisGraph_dismantling_lower hd).2
        have hno_j0 : ∀ j : JoinIrred M, (j : M) ≤ m₀ → j ≠ j₀' →
            ¬ (galoisSimpleGraph hM_UP).Adj j j₀' := by
          intro j hj_m0 hne hadj
          rw [galoisSimpleGraph_adj] at hadj
          rcases hadj with h12 | h21
          · rw [galoisGraph_adj, hm₀] at h12
            exact h12.1 hj_m0
          · have hmem : j ∈ outNeighbors hM_UP j₀' := (mem_outNeighbors_iff hM_UP).mpr h21
            rw [hout0] at hmem
            exact hmem
        intro j₁ hj₁ j₂ hj₂ hne hadj
        by_cases h1 : j₁ = j₀'
        · subst h1
          have hj₂_diff :
              j₂ ∈ upLabels hd.isCompatiblyDismantlable.isOverlappingLattice x \ {j₀'} :=
            ⟨hj₂, hne.symm⟩
          rw [← hU_rel] at hj₂_diff
          obtain ⟨j₂D, _, rfl⟩ := hj₂_diff
          exact hno_j0 _ (iicJoinIrredEquiv m₀ j₂D).2 hne.symm hadj.symm
        · by_cases h2 : j₂ = j₀'
          · subst h2
            have hj₁_diff :
                j₁ ∈ upLabels hd.isCompatiblyDismantlable.isOverlappingLattice x \ {j₀'} :=
              ⟨hj₁, h1⟩
            rw [← hU_rel] at hj₁_diff
            obtain ⟨j₁D, _, rfl⟩ := hj₁_diff
            exact hno_j0 _ (iicJoinIrredEquiv m₀ j₁D).2 h1 hadj
          · have hj₁_diff :
                j₁ ∈ upLabels hd.isCompatiblyDismantlable.isOverlappingLattice x \ {j₀'} :=
              ⟨hj₁, h1⟩
            have hj₂_diff :
                j₂ ∈ upLabels hd.isCompatiblyDismantlable.isOverlappingLattice x \ {j₀'} :=
              ⟨hj₂, h2⟩
            rw [← hU_rel] at hj₁_diff hj₂_diff
            obtain ⟨j₁D, hm₁D, rfl⟩ := hj₁_diff
            obtain ⟨j₂D, hm₂D, rfl⟩ := hj₂_diff
            have hneD : j₁D ≠ j₂D := fun h_eq ↦
              hne (congrArg (fun a ↦ (iicJoinIrredEquiv m₀ a).1) h_eq)
            have hadjD : (galoisSimpleGraph hD_CD.isUniquelyPairedLattice).Adj j₁D j₂D := by
              rw [galoisSimpleGraph_adj, hG_D j₁D j₂D, hG_D j₂D j₁D, ← galoisSimpleGraph_adj]
              exact hadj
            exact hIndD hm₁D hm₂D hneD hadjD
      · -- `j₀ ≤ x`: use `upLabels_dismantling_upper` and `galoisGraph_dismantling_upper`
        have hIndU := ih (Set.Ici j₀) hcardU ⟨x, hj0_x⟩
        obtain ⟨hdom, hU_rel⟩ := upLabels_dismantling_upper hd hj0_x
        have hG_U := (galoisGraph_dismantling_upper hd).2
        intro j₁ hj₁ j₂ hj₂ hne hadj
        let a₁ : {j : JoinIrred M // j₀ ≤ (uniquePairing hM_UP j : M)} := ⟨j₁, hdom j₁ hj₁⟩
        let a₂ : {j : JoinIrred M // j₀ ≤ (uniquePairing hM_UP j : M)} := ⟨j₂, hdom j₂ hj₂⟩
        have hm₁U : dismantlingUpperAlphaEquiv hd a₁ ∈
            upLabels hU_CD.isOverlappingLattice ⟨x, hj0_x⟩ := by
          rw [← hU_rel]
          exact ⟨a₁, hj₁, rfl⟩
        have hm₂U : dismantlingUpperAlphaEquiv hd a₂ ∈
            upLabels hU_CD.isOverlappingLattice ⟨x, hj0_x⟩ := by
          rw [← hU_rel]
          exact ⟨a₂, hj₂, rfl⟩
        have hneU : dismantlingUpperAlphaEquiv hd a₁ ≠ dismantlingUpperAlphaEquiv hd a₂ :=
          (dismantlingUpperAlphaEquiv hd).injective.ne (Subtype.ext_iff.not.mpr hne)
        have hadjU : (galoisSimpleGraph hU_CD.isUniquelyPairedLattice).Adj
            (dismantlingUpperAlphaEquiv hd a₁) (dismantlingUpperAlphaEquiv hd a₂) := by
          rw [galoisSimpleGraph_adj, hG_U a₁ a₂, hG_U a₂ a₁, ← galoisSimpleGraph_adj]
          exact hadj
        exact hIndU hm₁U hm₂U hneU hadjU

/-- Theorem 6.2 (second half): every finite trim lattice is semidistrim. -/
theorem isSemidistrimLattice_of_isTrimLattice {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [Order.IsTrimLattice L] : IsSemidistrimLattice L := by
  let hCD := isCompatiblyDismantlable_of_isTrimLattice (L := L)
  refine ⟨hCD, fun x ↦ ⟨?_, trim_upLabels_isIndepSet x⟩⟩
  have hIndDual := trim_upLabels_isIndepSet (L := Lᵒᵈ) (OrderDual.toDual x)
  let hCDd := isCompatiblyDismantlable_of_isTrimLattice (L := Lᵒᵈ)
  have hLd_eq : hCDd.isUniquelyPairedLattice =
      isUniquelyPairedLattice_orderDual_iff.mpr hCD.isUniquelyPairedLattice :=
    Subsingleton.elim _ _
  intro j₁ hj₁ j₂ hj₂ hne hadj
  let jd₁ := dualJoinIrredEquiv hCD.isUniquelyPairedLattice j₁
  let jd₂ := dualJoinIrredEquiv hCD.isUniquelyPairedLattice j₂
  have hm₁ : jd₁ ∈ upLabels hCDd.isOverlappingLattice (OrderDual.toDual x) :=
    (mem_upLabels_orderDual_iff hCD.isOverlappingLattice x j₁).mpr hj₁
  have hm₂ : jd₂ ∈ upLabels hCDd.isOverlappingLattice (OrderDual.toDual x) :=
    (mem_upLabels_orderDual_iff hCD.isOverlappingLattice x j₂).mpr hj₂
  have hne' : jd₁ ≠ jd₂ :=
    (dualJoinIrredEquiv hCD.isUniquelyPairedLattice).injective.ne hne
  have hadj' : (galoisSimpleGraph hCDd.isUniquelyPairedLattice).Adj jd₁ jd₂ := by
    rw [hLd_eq, dualJoinIrredEquiv_galoisSimpleGraph_adj_iff]
    exact hadj
  exact hIndDual hm₁ hm₂ hne' hadj'

/-- Lemma 6.3 (`lem:decomposition_intervals_semidistrim`): if `L` is semidistrim with dismantling
pair `(j₀, m₀)`, then both dismantling intervals $L^0 = [j_0, \top]$ and $L_0 = [\bot, m_0]$ are
semidistrim. -/
theorem IsSemidistrimLattice.dismantling_intervals {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) {j₀ m₀ : L}
    (hd : IsDismantlingPair hSD.isUniquelyPairedLattice j₀ m₀) :
    IsSemidistrimLattice (Set.Ici j₀) ∧ IsSemidistrimLattice (Set.Iic m₀) := by
  have hG_U := (galoisGraph_dismantling_upper hd).2
  have hG_D := (galoisGraph_dismantling_lower hd).2
  refine ⟨⟨hd.upperDismantlable, fun ⟨y, hy⟩ ↦ ⟨?_, ?_⟩⟩,
    ⟨hd.lowerDismantlable, fun ⟨x, hx⟩ ↦ ⟨?_, ?_⟩⟩⟩
  · obtain ⟨_, hrel⟩ := downLabels_dismantling_upper hd hy
    intro j₁ hj₁ j₂ hj₂ hne hadj
    rw [← hrel] at hj₁ hj₂
    obtain ⟨a₁, ha₁, rfl⟩ := hj₁
    obtain ⟨a₂, ha₂, rfl⟩ := hj₂
    have hne' : a₁.1 ≠ a₂.1 := fun h_eq ↦ hne (congrArg _ (Subtype.ext h_eq))
    have hadj' : (galoisSimpleGraph hSD.isUniquelyPairedLattice).Adj a₁.1 a₂.1 := by
      rw [galoisSimpleGraph_adj, ← hG_U a₁ a₂, ← hG_U a₂ a₁, ← galoisSimpleGraph_adj]
      exact hadj
    exact hSD.downLabels_isIndepSet y ha₁.1 ha₂.1 hne' hadj'
  · obtain ⟨_, hrel⟩ := upLabels_dismantling_upper hd hy
    intro j₁ hj₁ j₂ hj₂ hne hadj
    rw [← hrel] at hj₁ hj₂
    obtain ⟨a₁, ha₁, rfl⟩ := hj₁
    obtain ⟨a₂, ha₂, rfl⟩ := hj₂
    have hne' : a₁.1 ≠ a₂.1 := fun h_eq ↦ hne (congrArg _ (Subtype.ext h_eq))
    have hadj' : (galoisSimpleGraph hSD.isUniquelyPairedLattice).Adj a₁.1 a₂.1 := by
      rw [galoisSimpleGraph_adj, ← hG_U a₁ a₂, ← hG_U a₂ a₁, ← galoisSimpleGraph_adj]
      exact hadj
    exact hSD.upLabels_isIndepSet y ha₁ ha₂ hne' hadj'
  · have hrel := downLabels_dismantling_lower hd hx
    intro j₁ hj₁ j₂ hj₂ hne hadj
    have hm₁ : (iicJoinIrredEquiv m₀ j₁).1 ∈ downLabels hSD.isOverlappingLattice x := by
      rw [← hrel]; exact ⟨j₁, hj₁, rfl⟩
    have hm₂ : (iicJoinIrredEquiv m₀ j₂).1 ∈ downLabels hSD.isOverlappingLattice x := by
      rw [← hrel]; exact ⟨j₂, hj₂, rfl⟩
    have hne' : (iicJoinIrredEquiv m₀ j₁).1 ≠ (iicJoinIrredEquiv m₀ j₂).1 := fun h_eq ↦
      hne ((iicJoinIrredEquiv m₀).injective (Subtype.ext h_eq))
    have hadj' : (galoisSimpleGraph hSD.isUniquelyPairedLattice).Adj
        (iicJoinIrredEquiv m₀ j₁).1 (iicJoinIrredEquiv m₀ j₂).1 := by
      rw [galoisSimpleGraph_adj, ← hG_D j₁ j₂, ← hG_D j₂ j₁, ← galoisSimpleGraph_adj]
      exact hadj
    exact hSD.downLabels_isIndepSet x hm₁ hm₂ hne' hadj'
  · have hrel := upLabels_dismantling_lower hd hx
    intro j₁ hj₁ j₂ hj₂ hne hadj
    have hm₁ : (iicJoinIrredEquiv m₀ j₁).1 ∈ upLabels hSD.isOverlappingLattice x := by
      have h : (iicJoinIrredEquiv m₀ j₁).1 ∈
          upLabels hd.isCompatiblyDismantlable.isOverlappingLattice x \
            {⟨j₀, hd.primePair.supPrime.supIrred⟩} := by
        rw [← hrel]; exact ⟨j₁, hj₁, rfl⟩
      exact h.1
    have hm₂ : (iicJoinIrredEquiv m₀ j₂).1 ∈ upLabels hSD.isOverlappingLattice x := by
      have h : (iicJoinIrredEquiv m₀ j₂).1 ∈
          upLabels hd.isCompatiblyDismantlable.isOverlappingLattice x \
            {⟨j₀, hd.primePair.supPrime.supIrred⟩} := by
        rw [← hrel]; exact ⟨j₂, hj₂, rfl⟩
      exact h.1
    have hne' : (iicJoinIrredEquiv m₀ j₁).1 ≠ (iicJoinIrredEquiv m₀ j₂).1 := fun h_eq ↦
      hne ((iicJoinIrredEquiv m₀).injective (Subtype.ext h_eq))
    have hadj' : (galoisSimpleGraph hSD.isUniquelyPairedLattice).Adj
        (iicJoinIrredEquiv m₀ j₁).1 (iicJoinIrredEquiv m₀ j₂).1 := by
      rw [galoisSimpleGraph_adj, ← hG_D j₁ j₂, ← hG_D j₂ j₁, ← galoisSimpleGraph_adj]
      exact hadj
    exact hSD.upLabels_isIndepSet x hm₁ hm₂ hne' hadj'

end SemidistrimDef

/-! ### 2. Independent-Set Bijections and Tight Orthogonal Pairs (Theorems 6.4 & 6.6) -/

section IndependentAndTOPs

/-- Theorem 6.4 (`thm:independent`, downward bijection): in a semidistrim lattice `L`, the map
$x \mapsto \mathcal{D}_L(x)$ is a bijection from `L` onto the independent sets of $G_L$. -/
theorem IsSemidistrimLattice.downLabels_bijective {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) :
    Function.Bijective
      (fun x : L ↦
        (⟨downLabels hSD.isOverlappingLattice x, hSD.downLabels_isIndepSet x⟩ :
          {I : Set (JoinIrred L) //
            (galoisSimpleGraph hSD.isUniquelyPairedLattice).IsIndepSet I})) := by
  suffices ∀ n : ℕ, ∀ (M : Type u) [Lattice M] [BoundedOrder M] [Finite M]
      (hM : IsSemidistrimLattice M), Nat.card M ≤ n →
      Function.Surjective
        (fun x : M ↦
          (⟨downLabels hM.isOverlappingLattice x, hM.downLabels_isIndepSet x⟩ :
            {I : Set (JoinIrred M) //
              (galoisSimpleGraph hM.isUniquelyPairedLattice).IsIndepSet I})) by
    refine ⟨fun x y h ↦ downLabels_injective hSD.isOverlappingLattice (congrArg Subtype.val h),
      this (Nat.card L) L hSD le_rfl⟩
  intro n
  induction n with
  | zero =>
    intro M _ _ _ hM hcard ⟨I, _⟩
    let _ : Fintype M := Fintype.ofFinite M
    rw [Nat.card_eq_fintype_card] at hcard
    have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (hcard.trans (Nat.zero_le 1))
    refine ⟨⊥, Subtype.ext ?_⟩
    dsimp only
    rw [downLabels_bot]
    ext j
    exact ⟨fun h ↦ False.elim h, fun _ ↦ False.elim (j.2.ne_bot (Subsingleton.elim j.1 ⊥))⟩
  | succ n ih =>
    intro M _ _ _ hM hcard ⟨I, hI⟩
    by_cases hsub : Subsingleton M
    · refine ⟨⊥, Subtype.ext ?_⟩
      dsimp only
      rw [downLabels_bot]
      ext j
      exact ⟨fun h ↦ False.elim h, fun _ ↦ False.elim (j.2.ne_bot (Subsingleton.elim j.1 ⊥))⟩
    · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨j₀, m₀, hd⟩ := hM.isCompatiblyDismantlable.exists_isDismantlingPair
      obtain ⟨hSD_U, hSD_D⟩ := hM.dismantling_intervals hd
      let _ : Fintype M := Fintype.ofFinite M
      let _ : Fintype (Set.Ici j₀) := Fintype.ofFinite _
      let _ : Fintype (Set.Iic m₀) := Fintype.ofFinite _
      have hcardU : Nat.card (Set.Ici j₀) ≤ n := by
        have hlt : Fintype.card (Set.Ici j₀) < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨y, hy⟩, hy_eq⟩ := hsurj m₀
          exact hd.primePair.not_le (hy.trans hy_eq.le)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      have hcardD : Nat.card (Set.Iic m₀) ≤ n := by
        have hlt : Fintype.card (Set.Iic m₀) < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨y, hy⟩, hy_eq⟩ := hsurj j₀
          exact hd.primePair.not_le (hy_eq ▸ hy)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      let j₀' : JoinIrred M := ⟨j₀, hd.primePair.supPrime.supIrred⟩
      have hG_U := galoisGraph_dismantling_upper hd
      have hG_D := galoisGraph_dismantling_lower hd
      -- Helper for lower-interval lifting when a set is disjoint from `{j₀'} ∪ inNeighbors j₀'`
      have hlift_lower : ∀ (S : Set (JoinIrred M)),
          (galoisSimpleGraph hM.isUniquelyPairedLattice).IsIndepSet S →
          Disjoint S ({j₀'} ∪ inNeighbors hM.isUniquelyPairedLattice j₀') →
          ∃ z ≤ m₀, downLabels hM.isOverlappingLattice z = S := by
        intro S hS_ind hS_disj
        have hS_m0 : ∀ j ∈ S, (j : M) ≤ m₀ := by
          intro j hj
          have hmem : j ∈ Set.univ \ ({j₀'} ∪ inNeighbors hM.isUniquelyPairedLattice j₀') :=
            ⟨ trivial, Set.disjoint_left.mp hS_disj hj ⟩
          rw [← hG_D.1] at hmem
          exact hmem
        let SD : Set (JoinIrred (Set.Iic m₀)) :=
          {jD | (iicJoinIrredEquiv m₀ jD).1 ∈ S}
        have hSD_ind : (galoisSimpleGraph hSD_D.isUniquelyPairedLattice).IsIndepSet SD := by
          intro a ha b hb hne hadj
          have hne' : (iicJoinIrredEquiv m₀ a).1 ≠ (iicJoinIrredEquiv m₀ b).1 := fun h_eq ↦
            hne ((iicJoinIrredEquiv m₀).injective (Subtype.ext h_eq))
          have hadj' : (galoisSimpleGraph hM.isUniquelyPairedLattice).Adj
              (iicJoinIrredEquiv m₀ a).1 (iicJoinIrredEquiv m₀ b).1 := by
            rw [galoisSimpleGraph_adj, ← hG_D.2 a b, ← hG_D.2 b a, ← galoisSimpleGraph_adj]
            exact hadj
          exact hS_ind ha hb hne' hadj'
        obtain ⟨⟨z, hz⟩, hz_eq⟩ := ih (Set.Iic m₀) hSD_D hcardD ⟨SD, hSD_ind⟩
        have hz_val : downLabels hSD_D.isOverlappingLattice ⟨z, hz⟩ = SD :=
          congrArg Subtype.val hz_eq
        refine ⟨z, hz, ?_⟩
        rw [← downLabels_dismantling_lower hd hz]
        change (fun j ↦ (iicJoinIrredEquiv m₀ j).1) ''
            downLabels hSD_D.isOverlappingLattice ⟨z, hz⟩ = S
        rw [hz_val]
        ext j
        simp only [Set.mem_image, SD, Set.mem_ofPred]
        constructor
        · rintro ⟨jD, hjD, rfl⟩; exact hjD
        · intro hj
          refine ⟨(iicJoinIrredEquiv m₀).symm ⟨j, hS_m0 j hj⟩, ?_, ?_⟩
          · simp [hj]
          · simp
      by_cases hdisj : Disjoint I ({j₀'} ∪ inNeighbors hM.isUniquelyPairedLattice j₀')
      · obtain ⟨z, _, hz_eq⟩ := hlift_lower I hI hdisj
        exact ⟨z, Subtype.ext hz_eq⟩
      · -- `I` intersects `{j₀'} ∪ In(j₀')`, hence is disjoint from `Out(j₀')` by Prop 3.6
        rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨w, hwI, hw_in⟩ := hdisj
        have hI_no_out : ∀ u ∈ I \ {j₀'},
            j₀ ≤ (uniquePairing hM.isUniquelyPairedLattice u : M) := by
          intro u ⟨huI, hu_ne⟩
          have hu_not_out : u ∉ outNeighbors hM.isUniquelyPairedLattice j₀' := by
            intro hu_out
            rcases hw_in with rfl | hw_in'
            · exact hI hwI huI (fun h ↦ hu_ne h.symm)
                ((galoisSimpleGraph_adj _ _ _).mpr
                  (Or.inl ((mem_outNeighbors_iff hM.isUniquelyPairedLattice).mp hu_out)))
            · have htrans := (supPrime_iff_galoisGraph_trans hM.isUniquelyPairedLattice j₀').mp
                hd.primePair.supPrime w u
                ((mem_inNeighbors_iff hM.isUniquelyPairedLattice).mp hw_in')
                ((mem_outNeighbors_iff hM.isUniquelyPairedLattice).mp hu_out)
              have hw_ne_u : w ≠ u := fun h_eq ↦ (galoisGraph_irrefl _ u) (h_eq ▸ htrans)
              exact hI hwI huI hw_ne_u ((galoisSimpleGraph_adj _ _ _).mpr (Or.inl htrans))
          have hmem : u ∈ Set.univ \ ({j₀'} ∪ outNeighbors hM.isUniquelyPairedLattice j₀') :=
            ⟨trivial, fun h ↦ h.elim hu_ne hu_not_out⟩
          rw [← hG_U.1] at hmem
          exact hmem
        let IU : Set (JoinIrred (Set.Ici j₀)) :=
          (dismantlingUpperAlphaEquiv hd) ''
            {a : {j : JoinIrred M // j₀ ≤ (uniquePairing hM.isUniquelyPairedLattice j : M)} |
              a.1 ∈ I \ {j₀'}}
        have hIU_ind : (galoisSimpleGraph hSD_U.isUniquelyPairedLattice).IsIndepSet IU := by
          rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne hadj
          have hne' : a₁.1 ≠ a₂.1 := fun h_eq ↦ hne (congrArg _ (Subtype.ext h_eq))
          have hadj' : (galoisSimpleGraph hM.isUniquelyPairedLattice).Adj a₁.1 a₂.1 := by
            rw [galoisSimpleGraph_adj, ← hG_U.2 a₁ a₂, ← hG_U.2 a₂ a₁, ← galoisSimpleGraph_adj]
            exact hadj
          exact hI ha₁.1 ha₂.1 hne' hadj'
        obtain ⟨⟨y, hy⟩, hy_eq⟩ := ih (Set.Ici j₀) hSD_U hcardU ⟨IU, hIU_ind⟩
        have hy_val : downLabels hSD_U.isOverlappingLattice ⟨y, hy⟩ = IU :=
          congrArg Subtype.val hy_eq
        obtain ⟨hdom_y, hrel_y⟩ := downLabels_dismantling_upper hd hy
        have hdiff_eq : downLabels hM.isOverlappingLattice y \ {j₀'} = I \ {j₀'} := by
          ext u
          constructor
          · intro hu
            have hu_img : dismantlingUpperAlphaEquiv hd ⟨u, hdom_y u hu⟩ ∈
                downLabels hSD_U.isOverlappingLattice ⟨y, hy⟩ := by
              rw [← hrel_y]
              exact ⟨⟨u, hdom_y u hu⟩, hu, rfl⟩
            rw [hy_val] at hu_img
            obtain ⟨a, ha, ha_eq⟩ := hu_img
            have ha_u : a.1 = u :=
              congrArg Subtype.val ((dismantlingUpperAlphaEquiv hd).injective ha_eq)
            exact ha_u ▸ ha
          · intro hu
            have hu_img : dismantlingUpperAlphaEquiv hd ⟨u, hI_no_out u hu⟩ ∈
                downLabels hSD_U.isOverlappingLattice ⟨y, hy⟩ := by
              rw [hy_val]
              exact ⟨⟨u, hI_no_out u hu⟩, hu, rfl⟩
            rw [← hrel_y] at hu_img
            obtain ⟨a, ha, ha_eq⟩ := hu_img
            have ha_u : a.1 = u :=
              congrArg Subtype.val ((dismantlingUpperAlphaEquiv hd).injective ha_eq)
            exact ha_u ▸ ha
        refine ⟨y, Subtype.ext ?_⟩
        by_cases hj0_y : j₀' ∈ downLabels hM.isOverlappingLattice y
        · by_cases hj0_I : j₀' ∈ I
          · ext u
            by_cases hu0 : u = j₀'
            · subst hu0; exact ⟨fun _ ↦ hj0_I, fun _ ↦ hj0_y⟩
            · exact ⟨fun hu ↦ (Set.ext_iff.mp hdiff_eq u |>.mp ⟨hu, hu0⟩).1,
                fun hu ↦ (Set.ext_iff.mp hdiff_eq u |>.mpr ⟨hu, hu0⟩).1⟩
          · -- Impossible: `D_M(y) = I ⊔ {j₀'}`, so `w ∈ I ∩ In(j₀')` makes `D_M(y)` non-indep
            exfalso
            rcases hw_in with rfl | hw_in'
            · exact hj0_I hwI
            · have hw_ne : w ≠ j₀' := fun h_eq ↦ hj0_I (h_eq ▸ hwI)
              have hw_Dy : w ∈ downLabels hM.isOverlappingLattice y :=
                (Set.ext_iff.mp hdiff_eq w |>.mpr ⟨hwI, hw_ne⟩).1
              exact hM.downLabels_isIndepSet y hw_Dy hj0_y hw_ne
                ((galoisSimpleGraph_adj _ _ _).mpr
                  (Or.inl ((mem_inNeighbors_iff hM.isUniquelyPairedLattice).mp hw_in')))
        · by_cases hj0_I : j₀' ∈ I
          · -- Impossible: `D_M(y) = I \ {j₀'}` misses `{j₀'} ∪ In(j₀')`, forcing `y = z ≤ m₀`
            exfalso
            have hDy_disj : Disjoint (downLabels hM.isOverlappingLattice y)
                ({j₀'} ∪ inNeighbors hM.isUniquelyPairedLattice j₀') := by
              rw [Set.disjoint_left]
              intro u hu_Dy hu_bad
              have hu_I : u ∈ I :=
                (Set.ext_iff.mp hdiff_eq u |>.mp ⟨hu_Dy, fun h ↦ hj0_y (h ▸ hu_Dy)⟩).1
              rcases hu_bad with rfl | hu_in
              · exact hj0_y hu_Dy
              · have hu_ne : u ≠ j₀' := fun h_eq ↦ hj0_y (h_eq ▸ hu_Dy)
                exact hI hu_I hj0_I hu_ne
                  ((galoisSimpleGraph_adj _ _ _).mpr
                    (Or.inl ((mem_inNeighbors_iff hM.isUniquelyPairedLattice).mp hu_in)))
            obtain ⟨z, hz_m0, hz_eq⟩ := hlift_lower (downLabels hM.isOverlappingLattice y)
              (hM.downLabels_isIndepSet y) hDy_disj
            have hyz : z = y := downLabels_injective hM.isOverlappingLattice hz_eq
            exact hd.primePair.not_le (hy.trans (hyz ▸ hz_m0))
          · ext u
            by_cases hu0 : u = j₀'
            · subst hu0; exact ⟨fun h ↦ False.elim (hj0_y h), fun h ↦ False.elim (hj0_I h)⟩
            · exact ⟨fun hu ↦ (Set.ext_iff.mp hdiff_eq u |>.mp ⟨hu, hu0⟩).1,
                fun hu ↦ (Set.ext_iff.mp hdiff_eq u |>.mpr ⟨hu, hu0⟩).1⟩

/-- Theorem 6.4 (`thm:independent`, upward bijection): in a semidistrim lattice `L`, the map
$x \mapsto \mathcal{U}_L(x)$ is a bijection from `L` onto the independent sets of $G_L$. -/
theorem IsSemidistrimLattice.upLabels_bijective {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) :
    Function.Bijective
      (fun x : L ↦
        (⟨upLabels hSD.isOverlappingLattice x, hSD.upLabels_isIndepSet x⟩ :
          {I : Set (JoinIrred L) //
            (galoisSimpleGraph hSD.isUniquelyPairedLattice).IsIndepSet I})) := by
  refine ⟨fun x y h ↦ upLabels_injective hSD.isOverlappingLattice (congrArg Subtype.val h),
    fun ⟨I, hI⟩ ↦ ?_⟩
  let hSDd := isSemidistrimLattice_orderDual hSD
  have hLd_eq : hSDd.isUniquelyPairedLattice =
      isUniquelyPairedLattice_orderDual_iff.mpr hSD.isUniquelyPairedLattice :=
    Subsingleton.elim _ _
  let Id : Set (JoinIrred Lᵒᵈ) := (dualJoinIrredEquiv hSD.isUniquelyPairedLattice) '' I
  have hId : (galoisSimpleGraph hSDd.isUniquelyPairedLattice).IsIndepSet Id := by
    rintro _ ⟨j₁, hj₁, rfl⟩ _ ⟨j₂, hj₂, rfl⟩ hne hadj
    have hne' : j₁ ≠ j₂ := fun h_eq ↦ hne (congrArg _ h_eq)
    have hadj' : (galoisSimpleGraph hSD.isUniquelyPairedLattice).Adj j₁ j₂ := by
      rw [← dualJoinIrredEquiv_galoisSimpleGraph_adj_iff hSD.isUniquelyPairedLattice j₁ j₂]
      exact hLd_eq ▸ hadj
    exact hI hj₁ hj₂ hne' hadj'
  obtain ⟨xd, hxd⟩ := hSDd.downLabels_bijective.2 ⟨Id, hId⟩
  have hxd_val : downLabels hSDd.isOverlappingLattice xd = Id := congrArg Subtype.val hxd
  refine ⟨OrderDual.ofDual xd, Subtype.ext ?_⟩
  ext j
  rw [← mem_downLabels_orderDual_iff hSD.isOverlappingLattice (OrderDual.ofDual xd) j]
  change dualJoinIrredEquiv hSD.isUniquelyPairedLattice j ∈
    downLabels hSDd.isOverlappingLattice xd ↔ j ∈ I
  rw [hxd_val]
  exact ⟨fun ⟨j', hj', heq⟩ ↦
    (dualJoinIrredEquiv hSD.isUniquelyPairedLattice).injective heq ▸ hj',
    fun hj ↦ ⟨j, hj, rfl⟩⟩

/-- Canonical equivalence $L \simeq \mathrm{Ind}(G_L)$ via $\mathcal{D}_L$ (Theorem 6.4). -/
noncomputable def downLabelsIndepEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    L ≃ {I : Set (JoinIrred L) // (galoisSimpleGraph hSD.isUniquelyPairedLattice).IsIndepSet I} :=
  Equiv.ofBijective _ hSD.downLabels_bijective

@[simp]
theorem coe_downLabelsIndepEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    (downLabelsIndepEquiv hSD x).1 = downLabels hSD.isOverlappingLattice x := by
  rfl

@[simp]
theorem downLabelsIndepEquiv_symm_apply {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L)
    (I : {I : Set (JoinIrred L) // (galoisSimpleGraph hSD.isUniquelyPairedLattice).IsIndepSet I}) :
    (downLabelsIndepEquiv hSD).symm I = joinOfIrredSet I.1 := by
  set x := (downLabelsIndepEquiv hSD).symm I
  have hx : downLabels hSD.isOverlappingLattice x = I.1 :=
    congrArg Subtype.val ((downLabelsIndepEquiv hSD).apply_symm_apply I)
  rw [← hx, sup_downLabels_eq]

/-- Canonical equivalence $L \simeq \mathrm{Ind}(G_L)$ via $\mathcal{U}_L$ (Theorem 6.4). -/
noncomputable def upLabelsIndepEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    L ≃ {I : Set (JoinIrred L) // (galoisSimpleGraph hSD.isUniquelyPairedLattice).IsIndepSet I} :=
  Equiv.ofBijective _ hSD.upLabels_bijective

@[simp]
theorem coe_upLabelsIndepEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    (upLabelsIndepEquiv hSD x).1 = upLabels hSD.isOverlappingLattice x := by
  rfl

@[simp]
theorem upLabelsIndepEquiv_symm_apply {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L)
    (I : {I : Set (JoinIrred L) // (galoisSimpleGraph hSD.isUniquelyPairedLattice).IsIndepSet I}) :
    (upLabelsIndepEquiv hSD).symm I =
      meetOfPairedIrredSet hSD.isUniquelyPairedLattice I.1 := by
  set x := (upLabelsIndepEquiv hSD).symm I
  have hx : upLabels hSD.isOverlappingLattice x = I.1 :=
    congrArg Subtype.val ((upLabelsIndepEquiv hSD).apply_symm_apply I)
  rw [← hx, inf_uniquePairing_upLabels_eq]

/-- An **orthogonal pair** `(X, Y)` of a directed graph `G` consists of disjoint independent sets
`X` and `Y` of `G` with no directed edge from `X` to `Y` (Section 6, preceding Theorem 6.6). -/
structure IsOrthogonalPair {V : Type*} (G : Digraph V) (X Y : Set V) : Prop where
  /-- `X` and `Y` are disjoint. -/
  disjoint : Disjoint X Y
  /-- `X` has no internal directed edges between distinct vertices. -/
  indep_left : ∀ ⦃u : V⦄, u ∈ X → ∀ ⦃v : V⦄, v ∈ X → u ≠ v → ¬ G.Adj u v
  /-- `Y` has no internal directed edges between distinct vertices. -/
  indep_right : ∀ ⦃u : V⦄, u ∈ Y → ∀ ⦃v : V⦄, v ∈ Y → u ≠ v → ¬ G.Adj u v
  /-- There is no directed edge `j → j'` with `j ∈ X` and `j' ∈ Y`. -/
  no_cross_edge : ∀ ⦃j : V⦄, j ∈ X → ∀ ⦃j' : V⦄, j' ∈ Y → ¬ G.Adj j j'

/-- A **tight orthogonal pair** `(X, Y)` of a directed graph `G` (Section 6, preceding
Theorem 6.6). -/
structure IsTightOrthogonalPair {V : Type*} (G : Digraph V) (X Y : Set V) : Prop where
  /-- `(X, Y)` is an orthogonal pair of `G`. -/
  toIsOrthogonalPair : IsOrthogonalPair G X Y
  /-- Adding any vertex outside `X ∪ Y` to `X` or `Y` destroys orthogonality. -/
  not_insert : ∀ j : V, j ∉ X ∪ Y →
    ¬ IsOrthogonalPair G (X ∪ {j}) Y ∧ ¬ IsOrthogonalPair G X (Y ∪ {j})
  /-- Swapping `j' ∈ X` for an incoming neighbor `j ∉ X ∪ Y` destroys orthogonality. -/
  not_swap_left : ∀ j j' : V, G.Adj j j' → j ∉ X ∪ Y → j' ∈ X →
    ¬ IsOrthogonalPair G ((X \ {j'}) ∪ {j}) Y
  /-- Swapping `j' ∈ Y` for an outgoing neighbor `j ∉ X ∪ Y` destroys orthogonality. -/
  not_swap_right : ∀ j j' : V, G.Adj j' j → j ∉ X ∪ Y → j' ∈ Y →
    ¬ IsOrthogonalPair G X ((Y \ {j'}) ∪ {j})

/-- Theorem 6.6 (`thm:tops`): in a semidistrim lattice `L`, for every $x \in L$, the pair
$(\mathcal{D}_L(x), \mathcal{U}_L(x))$ is a tight orthogonal pair of $G_L$. -/
theorem IsSemidistrimLattice.isTightOrthogonalPair_downLabels_upLabels {L : Type u} [Lattice L]
    [BoundedOrder L] [Finite L] (hSD : IsSemidistrimLattice L) (x : L) :
    IsTightOrthogonalPair (galoisGraph hSD.isUniquelyPairedLattice)
      (downLabels hSD.isOverlappingLattice x) (upLabels hSD.isOverlappingLattice x) := by
  let hL := hSD.isUniquelyPairedLattice
  let hOver := hSD.isOverlappingLattice
  have hκ := uniquePairing_isLatticePairing hL
  have horth : IsOrthogonalPair (galoisGraph hL) (downLabels hOver x) (upLabels hOver x) :=
    { disjoint := disjoint_downLabels_upLabels hOver x
      indep_left := fun u hu v hv hne hadj ↦
        hSD.downLabels_isIndepSet x hu hv hne ((galoisSimpleGraph_adj hL u v).mpr (Or.inl hadj))
      indep_right := fun u hu v hv hne hadj ↦
        hSD.upLabels_isIndepSet x hu hv hne ((galoisSimpleGraph_adj hL u v).mpr (Or.inl hadj))
      no_cross_edge := fun j hj j' hj' hadj ↦ by
        rw [galoisGraph_adj] at hadj
        have hjx : (j : L) ≤ x :=
          mem_lowerJoinIrreds_iff.mp (downLabels_subset_lowerJoinIrreds hOver x hj)
        have hxm' : x ≤ (uniquePairing hL j' : L) :=
          mem_upperPairedJoinIrreds_iff.mp (upLabels_subset_upperPairedJoinIrreds hOver x hj')
        exact hadj.1 (hjx.trans hxm') }
  have h_in_or_out : ∀ j : JoinIrred L, j ∉ downLabels hOver x ∪ upLabels hOver x →
      (∃ j' ∈ downLabels hOver x, (galoisGraph hL).Adj j' j) ∨
        (∃ j' ∈ upLabels hOver x, (galoisGraph hL).Adj j j') := by
    intro j hj_not
    by_contra! hboth
    obtain ⟨hno_in, hno_out⟩ := hboth
    have hj_le_x : (j : L) ≤ x := by
      rw [← inf_uniquePairing_upLabels_eq hOver x, le_meetOfPairedIrredSet_iff]
      intro j' hj'
      by_contra hnot
      have hne : j ≠ j' := fun h_eq ↦ hj_not (Or.inr (h_eq ▸ hj'))
      exact hno_out j' hj' ((galoisGraph_adj hL j j').mpr ⟨hnot, hne⟩)
    have hx_le_m : x ≤ (uniquePairing hL j : L) := by
      rw [← sup_downLabels_eq hOver x, joinOfIrredSet_le_iff]
      intro j' hj'
      by_contra hnot
      have hne : j' ≠ j := fun h_eq ↦ hj_not (Or.inl (h_eq ▸ hj'))
      exact hno_in j' hj' ((galoisGraph_adj hL j' j).mpr ⟨hnot, hne⟩)
    exact hκ.not_le j (hj_le_x.trans hx_le_m)
  have hswap_left_general : ∀ (M : Type u) [Lattice M] [BoundedOrder M] [Finite M]
      (hM : IsSemidistrimLattice M) (z : M) (j j' : JoinIrred M),
      (galoisGraph hM.isUniquelyPairedLattice).Adj j j' →
      j ∉ downLabels hM.isOverlappingLattice z ∪ upLabels hM.isOverlappingLattice z →
      j' ∈ downLabels hM.isOverlappingLattice z →
      ¬ IsOrthogonalPair (galoisGraph hM.isUniquelyPairedLattice)
        ((downLabels hM.isOverlappingLattice z \ {j'}) ∪ {j})
        (upLabels hM.isOverlappingLattice z) := by
    intro M _ _ _ hM z j j' hadj hj_not hj'_mem horth'
    let hLM := hM.isUniquelyPairedLattice
    let hOvM := hM.isOverlappingLattice
    let S : Set (JoinIrred M) := (downLabels hOvM z \ {j'}) ∪ {j}
    have hS_ind : (galoisSimpleGraph hLM).IsIndepSet S := by
      intro a ha b hb hne hadj_s
      rw [galoisSimpleGraph_adj] at hadj_s
      rcases hadj_s with h12 | h21
      · exact horth'.indep_left ha hb hne h12
      · exact horth'.indep_left hb ha hne.symm h21
    obtain ⟨z', hz'_eq⟩ := hM.downLabels_bijective.2 ⟨S, hS_ind⟩
    have hz'_D : downLabels hOvM z' = S := congrArg Subtype.val hz'_eq
    have hj_le_z : (j : M) ≤ z := by
      rw [← inf_uniquePairing_upLabels_eq hOvM z, le_meetOfPairedIrredSet_iff]
      intro u hu
      by_contra hnot
      have hne : j ≠ u := fun h_eq ↦ hj_not (Or.inr (h_eq ▸ hu))
      exact horth'.no_cross_edge (Or.inr rfl) hu ((galoisGraph_adj hLM j u).mpr ⟨hnot, hne⟩)
    have hz'_le_z : z' ≤ z := by
      rw [← sup_downLabels_eq hOvM z', hz'_D, joinOfIrredSet_le_iff]
      rintro u (⟨hu_D, _⟩ | rfl)
      · exact mem_lowerJoinIrreds_iff.mp (downLabels_subset_lowerJoinIrreds hOvM z hu_D)
      · exact hj_le_z
    have hz'_ne_z : z' ≠ z := fun h_eq ↦ by
      have hmem : j ∈ downLabels hOvM z := by
        rw [← h_eq, hz'_D]; exact Or.inr rfl
      exact hj_not (Or.inl hmem)
    obtain ⟨y, hz'_y, hyz⟩ := exists_le_covBy_of_lt (lt_of_le_of_ne hz'_le_z hz'_ne_z)
    let j_yz := coverLabel hOvM hyz
    have hy_m : y ≤ (uniquePairing hLM j_yz : M) := (coverLabel_spec hOvM hyz).1
    have hj_yz_D : j_yz ∈ downLabels hOvM z := coverLabel_mem_downLabels hOvM hyz
    by_cases h_eq : j_yz = j'
    · rw [h_eq] at hy_m
      have hj_z' : (j : M) ≤ z' := by
        rw [← sup_downLabels_eq hOvM z']
        exact le_joinOfIrredSet (hz'_D ▸ Or.inr rfl)
      exact ((galoisGraph_adj hLM j j').mp hadj).1 (hj_z'.trans (hz'_y.trans hy_m))
    · have hj_yz_S : j_yz ∈ downLabels hOvM z' := by
        rw [hz'_D]; exact Or.inl ⟨hj_yz_D, h_eq⟩
      have hj_yz_le : (j_yz : M) ≤ z' :=
        mem_lowerJoinIrreds_iff.mp (downLabels_subset_lowerJoinIrreds hOvM z' hj_yz_S)
      exact (uniquePairing_isLatticePairing hLM).not_le j_yz (hj_yz_le.trans (hz'_y.trans hy_m))
  refine ⟨horth, ?_, hswap_left_general L hSD x, ?_⟩
  · intro j hj_not
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rcases h_in_or_out j hj_not with ⟨j', hj'D, hadj⟩ | ⟨j', hj'U, hadj⟩
      · have hne : j' ≠ j := fun h_eq ↦ hj_not (Or.inl (h_eq ▸ hj'D))
        exact h1.indep_left (Or.inl hj'D) (Or.inr rfl) hne hadj
      · exact h1.no_cross_edge (Or.inr rfl) hj'U hadj
    · rcases h_in_or_out j hj_not with ⟨j', hj'D, hadj⟩ | ⟨j', hj'U, hadj⟩
      · exact h2.no_cross_edge hj'D (Or.inr rfl) hadj
      · have hne : j ≠ j' := fun h_eq ↦ hj_not (Or.inr (h_eq ▸ hj'U))
        exact h2.indep_right (Or.inr rfl) (Or.inl hj'U) hne hadj
  · -- Dual swap argument via `Lᵒᵈ` and `dualJoinIrredEquiv`
    intro j j' hadj hj_not hj'_mem horth_r
    let hSDd := isSemidistrimLattice_orderDual hSD
    have hLd_eq : hSDd.isUniquelyPairedLattice = isUniquelyPairedLattice_orderDual_iff.mpr hL :=
      Subsingleton.elim _ _
    let δ := dualJoinIrredEquiv hL
    have hadj_d : (galoisGraph hSDd.isUniquelyPairedLattice).Adj (δ j) (δ j') := by
      rw [hLd_eq, dualJoinIrredEquiv_galoisGraph_adj_iff]
      exact hadj
    have hD_eq : downLabels hSDd.isOverlappingLattice (OrderDual.toDual x) =
        δ '' upLabels hOver x := by
      ext u
      constructor
      · intro hu
        refine ⟨δ.symm u, ?_, δ.apply_symm_apply u⟩
        rw [← mem_downLabels_orderDual_iff hOver x (δ.symm u)]
        simpa [δ] using hu
      · rintro ⟨v, hv, rfl⟩
        exact (mem_downLabels_orderDual_iff hOver x v).mpr hv
    have hU_eq : upLabels hSDd.isOverlappingLattice (OrderDual.toDual x) =
        δ '' downLabels hOver x := by
      ext u
      constructor
      · intro hu
        refine ⟨δ.symm u, ?_, δ.apply_symm_apply u⟩
        rw [← mem_upLabels_orderDual_iff hOver x (δ.symm u)]
        simpa [δ] using hu
      · rintro ⟨v, hv, rfl⟩
        exact (mem_upLabels_orderDual_iff hOver x v).mpr hv
    have hj_not_d : δ j ∉ downLabels hSDd.isOverlappingLattice (OrderDual.toDual x) ∪
        upLabels hSDd.isOverlappingLattice (OrderDual.toDual x) := by
      rw [hD_eq, hU_eq]
      rintro (⟨v, hv, hv_eq⟩ | ⟨v, hv, hv_eq⟩)
      · exact hj_not (Or.inr (δ.injective hv_eq ▸ hv))
      · exact hj_not (Or.inl (δ.injective hv_eq ▸ hv))
    have hj'_mem_d : δ j' ∈ downLabels hSDd.isOverlappingLattice (OrderDual.toDual x) := by
      rw [hD_eq]; exact ⟨j', hj'_mem, rfl⟩
    have horth_d : IsOrthogonalPair (galoisGraph hSDd.isUniquelyPairedLattice)
        ((downLabels hSDd.isOverlappingLattice (OrderDual.toDual x) \ {δ j'}) ∪ {δ j})
        (upLabels hSDd.isOverlappingLattice (OrderDual.toDual x)) := by
      have hset_eq : (downLabels hSDd.isOverlappingLattice (OrderDual.toDual x) \ {δ j'}) ∪ {δ j} =
          δ '' ((upLabels hOver x \ {j'}) ∪ {j}) := by
        rw [hD_eq]
        ext u
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro (⟨⟨v, hv, rfl⟩, hne⟩ | rfl)
          · exact ⟨v, Or.inl ⟨hv, fun h_eq ↦ hne (congrArg δ h_eq)⟩, rfl⟩
          · exact ⟨j, Or.inr rfl, rfl⟩
        · rintro ⟨v, (⟨hv, hne⟩ | rfl), rfl⟩
          · exact Or.inl ⟨⟨v, hv, rfl⟩, fun h_eq ↦ hne (δ.injective h_eq)⟩
          · exact Or.inr rfl
      rw [hset_eq, hU_eq]
      refine
        { disjoint := by
            rw [Set.disjoint_left]
            rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
            exact Set.disjoint_left.mp horth_r.disjoint (δ.injective hab ▸ hb) ha
          indep_left := by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj'
            rw [hLd_eq, dualJoinIrredEquiv_galoisGraph_adj_iff] at hadj'
            exact horth_r.indep_right hb ha (fun h ↦ hne (congrArg δ h.symm)) hadj'
          indep_right := by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj'
            rw [hLd_eq, dualJoinIrredEquiv_galoisGraph_adj_iff] at hadj'
            exact horth_r.indep_left hb ha (fun h ↦ hne (congrArg δ h.symm)) hadj'
          no_cross_edge := by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hadj'
            rw [hLd_eq, dualJoinIrredEquiv_galoisGraph_adj_iff] at hadj'
            exact horth_r.no_cross_edge hb ha hadj' }
    exact hswap_left_general Lᵒᵈ hSDd (OrderDual.toDual x) (δ j) (δ j')
      hadj_d hj_not_d hj'_mem_d horth_d

/-- Remark following Theorem 6.6: the map $x \mapsto (\mathcal{D}_L(x), \mathcal{U}_L(x))$ is
injective on any semidistrim lattice. -/
theorem IsSemidistrimLattice.downLabels_upLabels_injective {L : Type u} [Lattice L]
    [BoundedOrder L] [Finite L] (hSD : IsSemidistrimLattice L) :
    Function.Injective
      (fun x : L ↦ (downLabels hSD.isOverlappingLattice x, upLabels hSD.isOverlappingLattice x)) :=
  fun _ _ h ↦ downLabels_injective hSD.isOverlappingLattice (Prod.mk.inj h).1

end IndependentAndTOPs


end Papers.arxiv_2111_08122
