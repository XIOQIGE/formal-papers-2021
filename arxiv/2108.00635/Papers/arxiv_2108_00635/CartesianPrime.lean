module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeid Alikhani, Mohammad Hadi Shekarriz,
   "The number of distinguishing colorings of a Cartesian product graph", arXiv:2108.00635,
   https://arxiv.org/abs/2108.00635, DOI: https://doi.org/10.2989/16073606.2023.2274580.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PairStability.BoxProductRefinement
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cartesian Prime Graphs, Factor Layers, and Imrich–Miller Automorphism Decomposition

This module formalizes the Cartesian product preliminaries and structural automorphism theory for
`arXiv:2108.00635` under standard Lean axioms: Cartesian primality and relative primality,
concrete prime families ($P_n$, $K_n$, $C_n$ for $n \ne 4$, and graphs of prime order), factor
layers $G_i^v$, quotient subgraphs $Q_i$, factor decompositions $G \simeq G_i \square Q_i$,
the factor-automorphism subgroup $\mathrm{Aut}^F(G)$, the Imrich–Miller automorphism decomposition
theorem for connected Cartesian prime factorizations, the wreath-product bijection for $G^k$,
and explicit automorphism group classifications for $P_n$ and $C_n$.

## Main declarations

* **Cartesian primality**: `IsCartesianPrime` (`_def`, `_iff`), `IsCartesianPrime.nontrivial`,
  `IsCartesianPrime.subsingleton_or_subsingleton`, `Iso.isCartesianPrime_iff`,
  `isCartesianPrime_iff_nonempty_iso`, `AreRelativelyPrime` (`_def`, `.symm`),
  `areRelativelyPrime_of_isCartesianPrime_of_isEmpty_iso`, `isCartesianPrime_of_prime_card`,
  `isCartesianPrime_pathGraph`, `isCartesianPrime_completeGraph`, `isCartesianPrime_cycleGraph`,
  `cycleGraphFourIsoBoxProd`, `not_isCartesianPrime_cycleGraph_four`.
* **Layers, quotients, and $\mathrm{Aut}^F(G)$**: `factorLayerSet`, `factorLayer`,
  `factorLayerIso`, `quotientGraph`, `quotientLayerSet`, `quotientLayer`, `insertQuotientCoord`,
  `quotientLayerIso`, `piBoxProdIsoFactorBoxQuotient`, `card_quotient_mul_eq`,
  `card_quotient_eq_div`, `natCard_quotient_mul_eq`, `natCard_quotient_eq_div`, `factorAutHom`,
  `factorAutHom_injective`, `factorAutSubgroup`, `mem_factorAutSubgroup_iff`.
* **Imrich–Miller decomposition and Cartesian powers**: `boxProd_prime_iso_piBoxProd_split`,
  `piBoxProd_iso_decomposition`, `aut_piBoxProd_decomposition`,
  `aut_piBoxProd_decomposition_unique`, `mem_factorAutSubgroup_of_pairwise_isEmpty_iso`,
  `factorAutSubgroup_eq_top_of_pairwise_isEmpty_iso`, `autPiBoxProdEquivOfPairwiseIsEmptyIso`,
  `boxPowerAutOfPerm`, `boxPowerAutEquiv`, `natCard_aut_boxPower`, `piBoxProdFinTwoIso`,
  `boxPowerTwoIso`, `aut_boxProd_decomposition`, `aut_boxProd_of_isEmpty_iso`,
  `autBoxProdEquivOfIsEmptyIso`, `aut_boxProd_self`.
* **Path and cycle automorphisms**: `pathGraphRevIso_ne_one`, `aut_pathGraph_eq_one_or_rev`,
  `card_aut_pathGraph`, `isEmpty_iso_pathGraph_of_ne`, `cycleGraphRotIso`, `cycleGraphReflIso`,
  `aut_cycleGraph_eq_rot_or_refl`, `card_aut_cycleGraph`.

## Source correspondence

* `main.tex`, Sec. 2.2 (lines 212–235): line 214 (primality),
  `\label{autG}` (lines 219–223, Imrich–Miller theorem), line 224 ($\mathrm{Aut}^F(G)$),
  lines 226–234 ($G_i^v$, $Q_i$, $G \simeq G_i \square Q_i$).
* `main.tex`, Sec. 4: line 374 ($|Q_i| = |G| / |G_i|$),
  line 388 ($\mathrm{Aut}(G^k) \cong \mathrm{Sym}(k) \ltimes \mathrm{Aut}(G)^k$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_00635

open SimpleGraph

universe u v

/-! ### 1. Cartesian Prime and Relatively Prime Graphs -/

/-- A simple graph `G` on a vertex type `V` is *Cartesian prime* if `V` is nontrivial and every
Cartesian product decomposition `G ≃g H₁ □ H₂` has at least one subsingleton factor. -/
def IsCartesianPrime {V : Type u} (G : SimpleGraph V) : Prop :=
  Nontrivial V ∧ ∀ ⦃W₁ W₂ : Type u⦄ (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
    Nonempty (G ≃g H₁ □ H₂) → Subsingleton W₁ ∨ Subsingleton W₂

/-- Definitional unfolding of `IsCartesianPrime`. -/
lemma isCartesianPrime_def {V : Type u} (G : SimpleGraph V) :
    IsCartesianPrime G = (Nontrivial V ∧
      ∀ ⦃W₁ W₂ : Type u⦄ (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
        Nonempty (G ≃g H₁ □ H₂) → Subsingleton W₁ ∨ Subsingleton W₂) := rfl

/-- Logical characterization of `IsCartesianPrime`. -/
theorem isCartesianPrime_iff {V : Type u} {G : SimpleGraph V} :
    IsCartesianPrime G ↔ Nontrivial V ∧
      ∀ ⦃W₁ W₂ : Type u⦄ (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
        Nonempty (G ≃g H₁ □ H₂) → Subsingleton W₁ ∨ Subsingleton W₂ := Iff.rfl

/-- Every Cartesian prime graph has a nontrivial vertex type. -/
theorem IsCartesianPrime.nontrivial {V : Type*} {G : SimpleGraph V} (hG : IsCartesianPrime G) :
    Nontrivial V := hG.1

private def boxProdUniqueLeft {A B : Type*} [Unique A] (GA : SimpleGraph A)
    (GB : SimpleGraph B) : GA □ GB ≃g GB where
  toFun p := p.2
  invFun b := (default, b)
  left_inv p := Prod.ext (Subsingleton.elim default p.1) rfl
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    change GB.Adj p.2 q.2 ↔ (GA □ GB).Adj p q; rw [boxProd_adj]
    have hpq : p.1 = q.1 := Subsingleton.elim p.1 q.1
    exact ⟨fun hB ↦ Or.inr ⟨hB, hpq⟩,
      fun h ↦ h.elim (fun hA ↦ absurd (hpq ▸ hA.1) (GA.loopless.irrefl q.1)) And.left⟩

private def boxProdUniqueRight {A B : Type*} [Unique B] (GA : SimpleGraph A)
    (GB : SimpleGraph B) : GA □ GB ≃g GA where
  toFun p := p.1
  invFun a := (a, default)
  left_inv p := Prod.ext rfl (Subsingleton.elim default p.2)
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    change GA.Adj p.1 q.1 ↔ (GA □ GB).Adj p q; rw [boxProd_adj]
    have hpq : p.2 = q.2 := Subsingleton.elim p.2 q.2
    exact ⟨fun hA ↦ Or.inl ⟨hA, hpq⟩,
      fun h ↦ h.elim And.left (fun hB ↦ absurd (hpq ▸ hB.1) (GB.loopless.irrefl q.2))⟩

/-- Universe-polymorphic elimination for `IsCartesianPrime`: any isomorphism `G ≃g H₁ □ H₂` with
factor vertex types in arbitrary universes forces one of the factor vertex types to be a
subsingleton. -/
theorem IsCartesianPrime.subsingleton_or_subsingleton {V W₁ W₂ : Type*} {G : SimpleGraph V}
    (hG : IsCartesianPrime G) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (he : Nonempty (G ≃g H₁ □ H₂)) : Subsingleton W₁ ∨ Subsingleton W₂ := by
  obtain ⟨e⟩ := he; obtain ⟨v₀⟩ := hG.1.to_nonempty
  let w₁₀ := (e v₀).1; let w₂₀ := (e v₀).2
  let e₁ : {x : V | (e x).2 = w₂₀} ≃ W₁ :=
    { toFun := fun a ↦ (e a.1).1
      invFun := fun w₁ ↦ ⟨e.symm (w₁, w₂₀), by simp [w₂₀]⟩
      left_inv := fun a ↦ Subtype.ext <| by
        change e.symm ((e a.1).1, w₂₀) = a.1
        have hp : ((e a.1).1, w₂₀) = e a.1 := Prod.ext rfl a.2.symm
        rw [hp, e.symm_apply_apply]
      right_inv := fun _ ↦ by simp }
  let e₂ : {x : V | (e x).1 = w₁₀} ≃ W₂ :=
    { toFun := fun b ↦ (e b.1).2
      invFun := fun w₂ ↦ ⟨e.symm (w₁₀, w₂), by simp [w₁₀]⟩
      left_inv := fun b ↦ Subtype.ext <| by
        change e.symm (w₁₀, (e b.1).2) = b.1
        have hp : (w₁₀, (e b.1).2) = e b.1 := Prod.ext b.2.symm rfl
        rw [hp, e.symm_apply_apply]
      right_inv := fun _ ↦ by simp }
  let eAB := Iso.boxProdCongr (Iso.comap e₁ H₁).symm (Iso.comap e₂ H₂).symm
  rcases hG.2 (H₁.comap e₁) (H₂.comap e₂) ⟨e.trans eAB⟩ with hA | hB
  · exact Or.inl e₁.symm.subsingleton
  · exact Or.inr e₂.symm.subsingleton

/-- Transport of `IsCartesianPrime` along a graph isomorphism. -/
theorem IsCartesianPrime.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsCartesianPrime G) (e : G ≃g H) : IsCartesianPrime H := by
  have hnt : Nontrivial V := hG.1
  exact ⟨e.symm.toEquiv.nontrivial, fun _ _ H₁ H₂ ⟨e'⟩ ↦
    hG.subsingleton_or_subsingleton H₁ H₂ ⟨e.trans e'⟩⟩

/-- Graph isomorphisms preserve Cartesian primality. -/
theorem Iso.isCartesianPrime_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsCartesianPrime G ↔ IsCartesianPrime H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- On finite vertex types, `IsCartesianPrime G` is equivalent to `V` being nontrivial and every
finite Cartesian product representation `G ≃g H₁ □ H₂` having a factor isomorphic to `G`. -/
theorem isCartesianPrime_iff_nonempty_iso {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsCartesianPrime G ↔ Nontrivial V ∧
      ∀ (W₁ W₂ : Type*) [Fintype W₁] [Fintype W₂] (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
        Nonempty (G ≃g H₁ □ H₂) → Nonempty (G ≃g H₁) ∨ Nonempty (G ≃g H₂) := by
  refine ⟨fun hG ↦ ⟨hG.1, fun W₁ W₂ _ _ H₁ H₂ ⟨e⟩ ↦ ?_⟩, fun ⟨hnt, hfac⟩ ↦ ⟨hnt, ?_⟩⟩
  · obtain ⟨v₀⟩ := hG.1.to_nonempty
    rcases hG.subsingleton_or_subsingleton H₁ H₂ ⟨e⟩ with hW₁ | hW₂
    · let _ : Unique W₁ := ⟨⟨(e v₀).1⟩, fun w ↦ hW₁.elim w (e v₀).1⟩
      exact Or.inr ⟨e.trans (boxProdUniqueLeft H₁ H₂)⟩
    · let _ : Unique W₂ := ⟨⟨(e v₀).2⟩, fun w ↦ hW₂.elim w (e v₀).2⟩
      exact Or.inl ⟨e.trans (boxProdUniqueRight H₁ H₂)⟩
  · intro W₁' W₂' H₁' H₂' ⟨e⟩
    let _ := Fintype.ofFinite V; obtain ⟨v₀⟩ := hnt.to_nonempty
    have hfinP : Finite (W₁' × W₂') := Finite.of_equiv V e.toEquiv
    have hfin₁ : Finite W₁' := Finite.of_injective (fun w₁ : W₁' ↦ (w₁, (e v₀).2))
      (fun _ _ h ↦ congrArg Prod.fst h)
    have hfin₂ : Finite W₂' := Finite.of_injective (fun w₂ : W₂' ↦ ((e v₀).1, w₂))
      (fun _ _ h ↦ congrArg Prod.snd h)
    let _ := Fintype.ofFinite W₁'; let _ := Fintype.ofFinite W₂'
    let U₁ := ULift (Fin (Fintype.card W₁'))
    let U₂ := ULift (Fin (Fintype.card W₂'))
    let e₁ : W₁' ≃ U₁ := (Fintype.equivFin W₁').trans Equiv.ulift.symm
    let e₂ : W₂' ≃ U₂ := (Fintype.equivFin W₂').trans Equiv.ulift.symm
    let K₁ := H₁'.comap e₁.symm; let K₂ := H₂'.comap e₂.symm
    have heK : Nonempty (G ≃g K₁ □ K₂) :=
      ⟨e.trans (Iso.boxProdCongr (Iso.comap e₁.symm H₁').symm (Iso.comap e₂.symm H₂').symm)⟩
    have hcard_prod : Fintype.card V = Fintype.card U₁ * Fintype.card U₂ := by
      obtain ⟨e'⟩ := heK; rw [Fintype.card_congr e'.toEquiv, Fintype.card_prod]
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    rcases hfac U₁ U₂ K₁ K₂ heK with hG₁ | hG₂
    · obtain ⟨eG₁⟩ := hG₁
      have hc₁ : Fintype.card V = Fintype.card U₁ := Fintype.card_congr eG₁.toEquiv
      have hsub₂ := Fintype.card_le_one_iff_subsingleton.mp (by nlinarith : Fintype.card U₂ ≤ 1)
      exact Or.inr e₂.subsingleton
    · obtain ⟨eG₂⟩ := hG₂
      have hc₂ : Fintype.card V = Fintype.card U₂ := Fintype.card_congr eG₂.toEquiv
      have hsub₁ := Fintype.card_le_one_iff_subsingleton.mp (by nlinarith : Fintype.card U₁ ≤ 1)
      exact Or.inl e₁.subsingleton

/-- Two simple graphs `G` and `H` are *relatively prime* with respect to the Cartesian product if
they share no nontrivial common Cartesian factor `F`. -/
def AreRelativelyPrime {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ ⦃U R₁ R₂ : Type (max u v)⦄ (F : SimpleGraph U) (G' : SimpleGraph R₁) (H' : SimpleGraph R₂),
    Nonempty (G ≃g F □ G') → Nonempty (H ≃g F □ H') → Subsingleton U

/-- Definitional unfolding of `AreRelativelyPrime`. -/
lemma areRelativelyPrime_def {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) :
    AreRelativelyPrime G H = (∀ ⦃U R₁ R₂ : Type (max u v)⦄ (F : SimpleGraph U)
      (G' : SimpleGraph R₁) (H' : SimpleGraph R₂),
      Nonempty (G ≃g F □ G') → Nonempty (H ≃g F □ H') → Subsingleton U) := rfl

/-- Logical characterization of `AreRelativelyPrime`. -/
theorem areRelativelyPrime_iff {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} :
    AreRelativelyPrime G H ↔ ∀ ⦃U R₁ R₂ : Type (max u v)⦄ (F : SimpleGraph U)
      (G' : SimpleGraph R₁) (H' : SimpleGraph R₂),
      Nonempty (G ≃g F □ G') → Nonempty (H ≃g F □ H') → Subsingleton U := Iff.rfl

/-- Relative primality of simple graphs is symmetric. -/
theorem AreRelativelyPrime.symm {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : AreRelativelyPrime G H) : AreRelativelyPrime H G := by
  intro U R₁ R₂ F H' G' ⟨eH⟩ ⟨eG⟩
  let eU : ULift.{max u v} U ≃ U := Equiv.ulift
  let eR₁ : ULift.{max u v} R₁ ≃ R₁ := Equiv.ulift
  let eR₂ : ULift.{max u v} R₂ ≃ R₂ := Equiv.ulift
  have hsub := h (F.comap eU) (G'.comap eR₂) (H'.comap eR₁)
    ⟨eG.trans (Iso.boxProdCongr (Iso.comap eU F).symm (Iso.comap eR₂ G').symm)⟩
    ⟨eH.trans (Iso.boxProdCongr (Iso.comap eU F).symm (Iso.comap eR₁ H').symm)⟩
  exact eU.symm.subsingleton

/-- Any two non-isomorphic Cartesian prime graphs are relatively prime. -/
theorem areRelativelyPrime_of_isCartesianPrime_of_isEmpty_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsCartesianPrime G) (hH : IsCartesianPrime H) (hiso : IsEmpty (G ≃g H)) :
    AreRelativelyPrime G H := by
  intro U R₁ R₂ F G' H' ⟨eG⟩ ⟨eH⟩
  rcases hG.subsingleton_or_subsingleton F G' ⟨eG⟩ with hU | hR₁; · exact hU
  rcases hH.subsingleton_or_subsingleton F H' ⟨eH⟩ with hU | hR₂; · exact hU
  obtain ⟨v₀⟩ := hG.nontrivial.to_nonempty; obtain ⟨w₀⟩ := hH.nontrivial.to_nonempty
  let _ : Unique R₁ := ⟨⟨(eG v₀).2⟩, fun r ↦ hR₁.elim r (eG v₀).2⟩
  let _ : Unique R₂ := ⟨⟨(eH w₀).2⟩, fun r ↦ hR₂.elim r (eH w₀).2⟩
  exact False.elim <| hiso.false <|
    (eG.trans (boxProdUniqueRight F G')).trans (eH.trans (boxProdUniqueRight F H')).symm

/-! ### 2. Concrete Families of Cartesian Prime Graphs -/

private lemma exists_adj_of_connected_nontrivial {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) [Nontrivial W] (u : W) : ∃ u' : W, H.Adj u u' := by
  obtain ⟨v, huv⟩ := exists_ne u; obtain ⟨p⟩ := hconn.preconnected u v
  cases p with | nil => exact absurd rfl huv | cons hadj _ => exact ⟨_, hadj⟩

/-- Every finite simple graph whose vertex count is a prime number is Cartesian prime. -/
theorem isCartesianPrime_of_prime_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hp : Nat.Prime (Fintype.card V)) : IsCartesianPrime G := by
  refine ⟨Fintype.one_lt_card_iff_nontrivial.mp hp.one_lt, fun W₁ W₂ H₁ H₂ ⟨e⟩ ↦ ?_⟩
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hp.pos
  have hfinP : Finite (W₁ × W₂) := Finite.of_equiv V e.toEquiv
  have hfin₁ : Finite W₁ := Finite.of_injective (fun w₁ : W₁ ↦ (w₁, (e v₀).2))
    (fun _ _ h ↦ congrArg Prod.fst h)
  have hfin₂ : Finite W₂ := Finite.of_injective (fun w₂ : W₂ ↦ ((e v₀).1, w₂))
    (fun _ _ h ↦ congrArg Prod.snd h)
  let _ := Fintype.ofFinite W₁; let _ := Fintype.ofFinite W₂
  have hmul : Fintype.card V = Fintype.card W₁ * Fintype.card W₂ := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod]
  rcases hp.eq_one_or_self_of_dvd (Fintype.card W₁) (Dvd.intro (Fintype.card W₂) hmul.symm) with
    h1 | hself
  · exact Or.inl (Fintype.card_le_one_iff_subsingleton.mp h1.le)
  · have h2 : Fintype.card W₂ = 1 := by have hpos := hp.pos; nlinarith
    exact Or.inr (Fintype.card_le_one_iff_subsingleton.mp h2.le)

/-- For every `n ≥ 2`, the path graph `SimpleGraph.pathGraph n` is Cartesian prime. -/
theorem isCartesianPrime_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    IsCartesianPrime (SimpleGraph.pathGraph n) := by
  refine ⟨⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩, fun W₁ W₂ H₁ H₂ ⟨e⟩ ↦ ?_⟩
  by_contra h
  rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at h
  obtain ⟨_, _⟩ := h
  obtain ⟨hH₁, hH₂⟩ :=
    connected_boxProd.mp (e.connected_iff.mp (connected_pathGraph.mpr (by omega)))
  let v0 : Fin n := ⟨0, by omega⟩
  obtain ⟨u', hu'⟩ := exists_adj_of_connected_nontrivial hH₁ (e v0).1
  obtain ⟨w', hw'⟩ := exists_adj_of_connected_nontrivial hH₂ (e v0).2
  let x₁ : Fin n := e.symm (u', (e v0).2); let x₂ : Fin n := e.symm ((e v0).1, w')
  have hx₁ : (pathGraph n).Adj v0 x₁ := by
    have h0 : (H₁ □ H₂).Adj ((e v0).1, (e v0).2) (u', (e v0).2) := boxProd_adj_left.mpr hu'
    simpa [x₁] using e.symm.map_rel_iff.mpr h0
  have hx₂ : (pathGraph n).Adj v0 x₂ := by
    have h0 : (H₁ □ H₂).Adj ((e v0).1, (e v0).2) ((e v0).1, w') := boxProd_adj_right.mpr hw'
    simpa [x₂] using e.symm.map_rel_iff.mpr h0
  rw [pathGraph_adj] at hx₁ hx₂
  have hx₁_val : x₁.val = 1 := by simp [v0] at hx₁; omega
  have hx₂_val : x₂.val = 1 := by simp [v0] at hx₂; omega
  have hpair : (u', (e v0).2) = ((e v0).1, w') := by
    simpa [x₁, x₂] using congrArg e (Fin.ext (hx₁_val.trans hx₂_val.symm))
  exact hu'.ne (congrArg Prod.fst hpair).symm

/-- On any nontrivial vertex type, `completeGraph V` is Cartesian prime. -/
theorem isCartesianPrime_completeGraph_of_nontrivial {V : Type*} [Nontrivial V] :
    IsCartesianPrime (completeGraph V) := by
  refine ⟨‹Nontrivial V›, fun W₁ W₂ H₁ H₂ ⟨e⟩ ↦ ?_⟩
  by_contra h
  rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at h
  obtain ⟨⟨u₁, u₂, hu⟩, ⟨w₁, w₂, hw⟩⟩ := h
  have hne : e.symm (u₁, w₁) ≠ e.symm (u₂, w₂) := fun heq ↦
    hu (congrArg Prod.fst (e.apply_symm_apply (u₁, w₁) ▸ e.apply_symm_apply (u₂, w₂) ▸
      congrArg e heq))
  have hadj : (H₁ □ H₂).Adj (u₁, w₁) (u₂, w₂) := by
    have htop : (completeGraph V).Adj (e.symm (u₁, w₁)) (e.symm (u₂, w₂)) := hne
    simpa using e.map_rel_iff.mpr htop
  exact (boxProd_adj.mp hadj).elim (fun h₁ ↦ hw h₁.2) (fun h₂ ↦ hu h₂.2)

/-- For every `n ≥ 2`, the complete graph `completeGraph (Fin n)` is Cartesian prime. -/
theorem isCartesianPrime_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    IsCartesianPrime (completeGraph (Fin n)) :=
  have hnt : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  isCartesianPrime_completeGraph_of_nontrivial

private lemma eq_pair_of_connected_of_unique_neighbor {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (huniq : ∀ u a b : W, H.Adj u a → H.Adj u b → a = b)
    {u₀ u₁ : W} (hadj₀ : H.Adj u₀ u₁) (x : W) : x = u₀ ∨ x = u₁ := by
  obtain ⟨p⟩ := hconn.preconnected u₀ x
  suffices ∀ {y z : W}, H.Walk y z → (y = u₀ ∨ y = u₁) → (z = u₀ ∨ z = u₁) from
    this p (Or.inl rfl)
  intro y z q hy; induction q with
  | nil => exact hy
  | @cons a b c hab _ ih =>
    exact ih (hy.elim (fun ha ↦ Or.inr (huniq a b u₁ hab (ha ▸ hadj₀)))
      (fun ha ↦ Or.inl (huniq a b u₀ hab (ha ▸ hadj₀.symm))))

/-- For every `n ≥ 3` with `n ≠ 4`, the cycle graph `SimpleGraph.cycleGraph n` is Cartesian
prime. -/
theorem isCartesianPrime_cycleGraph {n : ℕ} (hn : 3 ≤ n) (hne4 : n ≠ 4) :
    IsCartesianPrime (SimpleGraph.cycleGraph n) := by
  refine ⟨⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩, fun W₁ W₂ H₁ H₂ ⟨e⟩ ↦ ?_⟩
  by_contra h
  rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at h
  obtain ⟨_, _⟩ := h
  have hconnC : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact connected_cycleGraph_add_one
  obtain ⟨hH₁, hH₂⟩ := connected_boxProd.mp (e.connected_iff.mp hconnC)
  have huniq₁ : ∀ u a b : W₁, H₁.Adj u a → H₁.Adj u b → a = b := fun u a b ha hb ↦ by
    obtain ⟨w₀⟩ := hH₂.nonempty; obtain ⟨w₁, hw₁⟩ := exists_adj_of_connected_nontrivial hH₂ w₀
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj
      (e.symm.map_rel_iff.mpr (boxProd_adj_left (b := w₀).mpr ha))
      (e.symm.map_rel_iff.mpr (boxProd_adj_left (b := w₀).mpr hb))
      (e.symm.map_rel_iff.mpr (boxProd_adj_right (a := u).mpr hw₁)) with hab | hbw | hwa
    · exact congrArg Prod.fst (e.symm.injective hab)
    · exact False.elim (hw₁.ne (congrArg Prod.snd (e.symm.injective hbw)))
    · exact False.elim (hw₁.ne (congrArg Prod.snd (e.symm.injective hwa)).symm)
  have huniq₂ : ∀ w a b : W₂, H₂.Adj w a → H₂.Adj w b → a = b := fun w a b ha hb ↦ by
    obtain ⟨u₀⟩ := hH₁.nonempty; obtain ⟨u₁, hu₁⟩ := exists_adj_of_connected_nontrivial hH₁ u₀
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj
      (e.symm.map_rel_iff.mpr (boxProd_adj_right (a := u₀).mpr ha))
      (e.symm.map_rel_iff.mpr (boxProd_adj_right (a := u₀).mpr hb))
      (e.symm.map_rel_iff.mpr (boxProd_adj_left (b := w).mpr hu₁)) with hab | hbu | hua
    · exact congrArg Prod.snd (e.symm.injective hab)
    · exact False.elim (hu₁.ne (congrArg Prod.fst (e.symm.injective hbu)))
    · exact False.elim (hu₁.ne (congrArg Prod.fst (e.symm.injective hua)).symm)
  obtain ⟨u₀⟩ := hH₁.nonempty; obtain ⟨u₁, hu₀₁⟩ := exists_adj_of_connected_nontrivial hH₁ u₀
  obtain ⟨w₀⟩ := hH₂.nonempty; obtain ⟨w₁, hw₀₁⟩ := exists_adj_of_connected_nontrivial hH₂ w₀
  classical
  let eB₁ : Bool ≃ W₁ :=
    { toFun := fun b ↦ if b then u₁ else u₀
      invFun := fun u ↦ decide (u = u₁)
      left_inv := fun b ↦ by cases b <;> simp [hu₀₁.ne]
      right_inv := fun u ↦ by
        rcases eq_pair_of_connected_of_unique_neighbor hH₁ huniq₁ hu₀₁ u with rfl | rfl <;>
          simp [hu₀₁.ne] }
  let eB₂ : Bool ≃ W₂ :=
    { toFun := fun b ↦ if b then w₁ else w₀
      invFun := fun w ↦ decide (w = w₁)
      left_inv := fun b ↦ by cases b <;> simp [hw₀₁.ne]
      right_inv := fun w ↦ by
        rcases eq_pair_of_connected_of_unique_neighbor hH₂ huniq₂ hw₀₁ w with rfl | rfl <;>
          simp [hw₀₁.ne] }
  have hcard := Fintype.card_congr (e.toEquiv.trans (eB₁.prodCongr eB₂).symm)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hcard
  exact hne4 hcard

/-- Explicit graph isomorphism `C_4 ≃g P_2 □ P_2` witnessing that the 4-cycle is a nontrivial
Cartesian product. -/
def cycleGraphFourIsoBoxProd :
    SimpleGraph.cycleGraph 4 ≃g SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 2 where
  toFun | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 1) | 3 => (1, 0)
  invFun | (0, 0) => 0 | (0, 1) => 1 | (1, 1) => 2 | (1, 0) => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;>
      simp only [Equiv.coe_fn_mk, boxProd_adj, pathGraph_adj, cycleGraph_adj] <;> decide

/-- The 4-cycle `SimpleGraph.cycleGraph 4` is not Cartesian prime. -/
theorem not_isCartesianPrime_cycleGraph_four : ¬ IsCartesianPrime (SimpleGraph.cycleGraph 4) := by
  intro hp
  rcases hp.2 (pathGraph 2) (pathGraph 2) ⟨cycleGraphFourIsoBoxProd⟩ with h₁ | h₂ <;>
    exact absurd (‹Subsingleton (Fin 2)›.elim 0 1) (by decide)

/-! ### 3. Factor Layers, Quotient Subgraphs, Factor Decomposition, and $\mathrm{Aut}^F(G)$ -/

section LayersAndQuotients

variable {ι : Type*} {V : ι → Type*}

/-- Vertex subset of `∀ j, V j` forming the `i`-th factor layer through `v`, agreeing with `v` in
every coordinate `j ≠ i`. -/
def factorLayerSet (i : ι) (v : ∀ j, V j) : Set (∀ j, V j) := {x | ∀ j, j ≠ i → x j = v j}

/-- Definitional unfolding of `factorLayerSet`. -/
lemma factorLayerSet_def (i : ι) (v : ∀ j, V j) :
    factorLayerSet i v = {x | ∀ j, j ≠ i → x j = v j} := rfl

/-- Membership characterization for `factorLayerSet`. -/
@[simp, grind =]
theorem mem_factorLayerSet_iff {i : ι} {v x : ∀ j, V j} :
    x ∈ factorLayerSet i v ↔ ∀ j, j ≠ i → x j = v j := Iff.rfl

/-- The `G i`-layer $G_i^v$ of `SimpleGraph.piBoxProd G` through a vertex `v`, defined as the
induced subgraph on `factorLayerSet i v`. -/
def factorLayer (G : ∀ i, SimpleGraph (V i)) (i : ι) (v : ∀ j, V j) :
    SimpleGraph (factorLayerSet (V := V) i v) :=
  (SimpleGraph.piBoxProd G).induce (factorLayerSet i v)

/-- Definitional unfolding of `factorLayer`. -/
lemma factorLayer_def (G : ∀ i, SimpleGraph (V i)) (i : ι) (v : ∀ j, V j) :
    factorLayer G i v = (SimpleGraph.piBoxProd G).induce (factorLayerSet i v) := rfl

/-- Adjacency in `factorLayer G i v` coincides with adjacency in `SimpleGraph.piBoxProd G`. -/
@[simp, grind =]
theorem factorLayer_adj (G : ∀ i, SimpleGraph (V i)) (i : ι) (v : ∀ j, V j)
    (x y : factorLayerSet i v) :
    (factorLayer G i v).Adj x y ↔ (SimpleGraph.piBoxProd G).Adj x.1 y.1 := Iff.rfl

/-- Canonical graph isomorphism $G_i^v \simeq_g G_i$ projecting `factorLayer G i v` onto the
`i`-th coordinate, with inverse updating `v` at coordinate `i`. -/
noncomputable def factorLayerIso (G : ∀ i, SimpleGraph (V i)) (i : ι) (v : ∀ j, V j) :
    factorLayer G i v ≃g G i where
  toFun x := x.1 i
  invFun u :=
    let _ := Classical.decEq ι
    ⟨Function.update v i u, by intro j hj; exact Function.update_of_ne hj u v⟩
  left_inv x := Subtype.ext <| funext fun j ↦ by
    change (let _ := Classical.decEq ι; Function.update v i (x.1 i)) j = x.1 j
    classical
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, x.2 j hj]
  right_inv u := by
    change (let _ := Classical.decEq ι; Function.update v i u) i = u
    classical simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, factorLayer_adj, piBoxProd_adj]
    refine ⟨fun hadj ↦ ⟨i, hadj, fun j hj ↦ (x.2 j hj).trans (y.2 j hj).symm⟩, ?_⟩
    rintro ⟨k, hadj, _⟩
    by_cases hki : k = i
    · subst hki; exact hadj
    · exact False.elim (hadj.ne ((x.2 k hki).trans (y.2 k hki).symm))

/-- Evaluation of `factorLayerIso` projects onto the `i`-th coordinate. -/
@[simp, grind =]
theorem factorLayerIso_apply (G : ∀ i, SimpleGraph (V i)) (i : ι) (v : ∀ j, V j)
    (x : factorLayerSet i v) : factorLayerIso G i v x = x.1 i := rfl

/-- Evaluating `(factorLayerIso G i v).symm u` at coordinate `i` recovers `u`. -/
@[simp, grind =]
theorem factorLayerIso_symm_apply_self (G : ∀ i, SimpleGraph (V i)) (i : ι) (v : ∀ j, V j)
    (u : V i) : ((factorLayerIso G i v).symm u).1 i = u := by
  change (let _ := Classical.decEq ι; Function.update v i u) i = u
  classical exact Function.update_self i u v

/-- Evaluating `(factorLayerIso G i v).symm u` at any coordinate `j ≠ i` recovers `v j`. -/
@[simp, grind =]
theorem factorLayerIso_symm_apply_ne (G : ∀ i, SimpleGraph (V i)) (i : ι) (v : ∀ j, V j)
    (u : V i) {j : ι} (hj : j ≠ i) : ((factorLayerIso G i v).symm u).1 j = v j := by
  change (let _ := Classical.decEq ι; Function.update v i u) j = v j
  classical exact Function.update_of_ne hj u v

/-- Given `[DecidableEq ι]`, the inverse of `factorLayerIso G i v` coincides with
`Function.update v i`. -/
theorem factorLayerIso_symm_apply [DecidableEq ι] (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (v : ∀ j, V j) (u : V i) : ((factorLayerIso G i v).symm u).1 = Function.update v i u := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- The `i`-th quotient subgraph $Q_i = G / G_i$, defined as the indexed Cartesian product over all
coordinates `j ≠ i`. -/
def quotientGraph (G : ∀ i, SimpleGraph (V i)) (i : ι) :
    SimpleGraph (∀ j : {j : ι // j ≠ i}, V j.1) :=
  SimpleGraph.piBoxProd (fun j : {j : ι // j ≠ i} ↦ G j.1)

/-- Definitional unfolding of `quotientGraph`. -/
lemma quotientGraph_def (G : ∀ i, SimpleGraph (V i)) (i : ι) :
    quotientGraph G i = SimpleGraph.piBoxProd (fun j : {j : ι // j ≠ i} ↦ G j.1) := rfl

/-- Adjacency characterization in `quotientGraph G i`. -/
@[simp, grind =]
theorem quotientGraph_adj (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (x y : ∀ j : {j : ι // j ≠ i}, V j.1) :
    (quotientGraph G i).Adj x y ↔ ∃ j : {j : ι // j ≠ i},
      (G j.1).Adj (x j) (y j) ∧ ∀ k : {j : ι // j ≠ i}, k ≠ j → x k = y k := Iff.rfl

/-- Vertex subset of `∀ j, V j` forming the `i`-th quotient layer $Q_i^u$ over `u : V i`,
consisting of all tuples whose `i`-th coordinate equals `u`. -/
def quotientLayerSet (i : ι) (u : V i) : Set (∀ j, V j) := {x | x i = u}

/-- Definitional unfolding of `quotientLayerSet`. -/
lemma quotientLayerSet_def (i : ι) (u : V i) : quotientLayerSet i u = {x | x i = u} := rfl

/-- Membership characterization for `quotientLayerSet`. -/
@[simp, grind =]
theorem mem_quotientLayerSet_iff {i : ι} {u : V i} {x : ∀ j, V j} :
    x ∈ quotientLayerSet i u ↔ x i = u := Iff.rfl

/-- The quotient layer $Q_i^u$ of `SimpleGraph.piBoxProd G` at `u : V i`, defined as the induced
subgraph on `quotientLayerSet i u`. -/
def quotientLayer (G : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i) :
    SimpleGraph (quotientLayerSet i u) :=
  (SimpleGraph.piBoxProd G).induce (quotientLayerSet i u)

/-- Definitional unfolding of `quotientLayer`. -/
lemma quotientLayer_def (G : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i) :
    quotientLayer G i u = (SimpleGraph.piBoxProd G).induce (quotientLayerSet i u) := rfl

/-- Adjacency in `quotientLayer G i u` coincides with adjacency in `SimpleGraph.piBoxProd G`. -/
@[simp, grind =]
theorem quotientLayer_adj (G : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i)
    (x y : quotientLayerSet i u) :
    (quotientLayer G i u).Adj x y ↔ (SimpleGraph.piBoxProd G).Adj x.1 y.1 := Iff.rfl

/-- Reassembles a full tuple `∀ j, V j` by placing `u : V i` at coordinate `i` and `y` at all
remaining coordinates `j ≠ i`. -/
noncomputable def insertQuotientCoord {i : ι} (u : V i) (y : ∀ j : {j : ι // j ≠ i}, V j.1) :
    ∀ j, V j :=
  let _ := Classical.decEq ι
  fun j ↦ if hj : j = i then hj ▸ u else y ⟨j, hj⟩

/-- Evaluating `insertQuotientCoord u y` at `i` yields `u`. -/
@[simp, grind =]
theorem insertQuotientCoord_self {i : ι} (u : V i) (y : ∀ j : {j : ι // j ≠ i}, V j.1) :
    insertQuotientCoord u y i = u := dite_eq_left rfl

/-- Evaluating `insertQuotientCoord u y` at `j ≠ i` yields `y ⟨j, hj⟩`. -/
@[simp, grind =]
theorem insertQuotientCoord_ne {i : ι} (u : V i) (y : ∀ j : {j : ι // j ≠ i}, V j.1)
    {j : ι} (hj : j ≠ i) : insertQuotientCoord u y j = y ⟨j, hj⟩ := dite_eq_right hj

/-- Reassembling the `i`-th coordinate and quotient projection of `x` recovers `x`. -/
@[simp]
theorem insertQuotientCoord_restrict (i : ι) (x : ∀ j, V j) :
    insertQuotientCoord (x i) (fun j : {j : ι // j ≠ i} ↦ x j.1) = x := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- Two tuples assembled via `insertQuotientCoord` are equal if and only if both their `i`-th
coordinates and their quotient coordinates agree. -/
theorem insertQuotientCoord_inj {i : ι} {u₁ u₂ : V i}
    {y₁ y₂ : ∀ j : {j : ι // j ≠ i}, V j.1} :
    insertQuotientCoord u₁ y₁ = insertQuotientCoord u₂ y₂ ↔ u₁ = u₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congr_fun h i, funext fun j ↦ by simpa [j.2] using congr_fun h j.1⟩,
    fun ⟨hu, hy⟩ ↦ by rw [hu, hy]⟩

/-- Canonical graph isomorphism $Q_i \simeq_g Q_i^u$ embedding `quotientGraph G i` onto the fiber
`quotientLayer G i u` via `insertQuotientCoord u`. -/
noncomputable def quotientLayerIso (G : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i) :
    quotientGraph G i ≃g quotientLayer G i u where
  toFun y := ⟨insertQuotientCoord u y, by exact insertQuotientCoord_self u y⟩
  invFun x j := x.1 j.1
  left_inv y := funext fun j ↦ insertQuotientCoord_ne u y j.2
  right_inv x := Subtype.ext <| funext fun j ↦ by
    change insertQuotientCoord u (fun k : {k : ι // k ≠ i} ↦ x.1 k.1) j = x.1 j
    by_cases hj : j = i
    · subst hj; simpa using x.2.symm
    · exact insertQuotientCoord_ne u (fun k : {k : ι // k ≠ i} ↦ x.1 k.1) hj
  map_rel_iff' {y₁ y₂} := by
    simp only [Equiv.coe_fn_mk, quotientLayer_adj, quotientGraph_adj, piBoxProd_adj]
    constructor
    · rintro ⟨k, hadj, heq⟩
      by_cases hki : k = i
      · subst hki; rw [insertQuotientCoord_self, insertQuotientCoord_self] at hadj
        exact absurd hadj ((G k).loopless.irrefl u)
      · rw [insertQuotientCoord_ne _ _ hki, insertQuotientCoord_ne _ _ hki] at hadj
        exact ⟨⟨k, hki⟩, hadj, fun ⟨l, hli⟩ hlk ↦ by
          simpa [hli] using heq l (fun h ↦ hlk (Subtype.ext h))⟩
    · rintro ⟨⟨k, hki⟩, hadj, heq⟩
      refine ⟨k, by simpa [hki] using hadj, fun l hlk ↦ ?_⟩
      by_cases hli : l = i
      · subst hli; simp
      · simpa [hli] using heq ⟨l, hli⟩ (fun h ↦ hlk (congrArg Subtype.val h))

/-- Forward evaluation of `quotientLayerIso`. -/
@[simp, grind =]
theorem quotientLayerIso_apply (G : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i)
    (y : ∀ j : {j : ι // j ≠ i}, V j.1) :
    (quotientLayerIso G i u y).1 = insertQuotientCoord u y := rfl

/-- Inverse evaluation of `quotientLayerIso`. -/
@[simp, grind =]
theorem quotientLayerIso_symm_apply (G : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i)
    (x : quotientLayerSet i u) (j : {j : ι // j ≠ i}) :
    (quotientLayerIso G i u).symm x j = x.1 j.1 := rfl

/-- Canonical factor-quotient graph isomorphism $G \simeq_g G_i \mathbin{\square} Q_i$ splitting
`SimpleGraph.piBoxProd G` at coordinate `i`. -/
noncomputable def piBoxProdIsoFactorBoxQuotient (G : ∀ i, SimpleGraph (V i)) (i : ι) :
    SimpleGraph.piBoxProd G ≃g G i □ quotientGraph G i where
  toFun x := (x i, fun j ↦ x j.1)
  invFun p := insertQuotientCoord p.1 p.2
  left_inv x := insertQuotientCoord_restrict i x
  right_inv p := Prod.ext (insertQuotientCoord_self p.1 p.2)
    (funext fun j ↦ insertQuotientCoord_ne p.1 p.2 j.2)
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, boxProd_adj, quotientGraph_adj, piBoxProd_adj]
    constructor
    · rintro (⟨hadj, hqeq⟩ | ⟨⟨⟨k, hki⟩, hadj, hqeq⟩, hieq⟩)
      · exact ⟨i, hadj, fun j hj ↦ congr_fun hqeq ⟨j, hj⟩⟩
      · refine ⟨k, hadj, fun j hjk ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; exact hieq
        · exact hqeq ⟨j, hji⟩ (fun h ↦ hjk (congrArg Subtype.val h))
    · rintro ⟨k, hadj, heq⟩
      by_cases hki : k = i
      · subst hki; exact Or.inl ⟨hadj, funext fun j ↦ heq j.1 j.2⟩
      · exact Or.inr ⟨⟨⟨k, hki⟩, hadj, fun j hj ↦ heq j.1 (fun h ↦ hj (Subtype.ext h))⟩,
          heq i (Ne.symm hki)⟩

/-- Forward evaluation of `piBoxProdIsoFactorBoxQuotient`. -/
@[simp, grind =]
theorem piBoxProdIsoFactorBoxQuotient_apply (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (x : ∀ j, V j) :
    piBoxProdIsoFactorBoxQuotient G i x = (x i, fun j : {j : ι // j ≠ i} ↦ x j.1) := rfl

/-- Inverse evaluation of `piBoxProdIsoFactorBoxQuotient`. -/
@[simp, grind =]
theorem piBoxProdIsoFactorBoxQuotient_symm_apply (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (p : V i × (∀ j : {j : ι // j ≠ i}, V j.1)) :
    (piBoxProdIsoFactorBoxQuotient G i).symm p = insertQuotientCoord p.1 p.2 := rfl

/-- Multiplicative vertex-count identity $|Q_i| \cdot |G_i| = |G|$ for `Fintype.card`. -/
theorem card_quotient_mul_eq [DecidableEq ι] [Fintype ι] [∀ j, Fintype (V j)] (i : ι) :
    Fintype.card (∀ j : {j : ι // j ≠ i}, V j.1) * Fintype.card (V i) =
      Fintype.card (∀ j, V j) := by
  have e := (piBoxProdIsoFactorBoxQuotient (fun j ↦ (⊥ : SimpleGraph (V j))) i).toEquiv
  rw [Fintype.card_congr e, Fintype.card_prod, mul_comm]

/-- Quotient vertex-count formula $|Q_i| = |G| / |G_i|$ for `Fintype.card` when `V i` is
nonempty. -/
theorem card_quotient_eq_div [DecidableEq ι] [Fintype ι] [∀ j, Fintype (V j)] (i : ι)
    [Nonempty (V i)] :
    Fintype.card (∀ j : {j : ι // j ≠ i}, V j.1) =
      Fintype.card (∀ j, V j) / Fintype.card (V i) := by
  rw [← card_quotient_mul_eq (V := V) i, Nat.mul_div_cancel _ Fintype.card_pos]

/-- Multiplicative vertex-count identity $|Q_i| \cdot |G_i| = |G|$ for `Nat.card` (requiring no
`DecidableEq` instance). -/
theorem natCard_quotient_mul_eq (i : ι) :
    Nat.card (∀ j : {j : ι // j ≠ i}, V j.1) * Nat.card (V i) = Nat.card (∀ j, V j) := by
  have e := (piBoxProdIsoFactorBoxQuotient (fun j ↦ (⊥ : SimpleGraph (V j))) i).toEquiv
  rw [Nat.card_congr e, Nat.card_prod, mul_comm]

/-- Quotient vertex-count formula $|Q_i| = |G| / |G_i|$ for `Nat.card` on finite vertex families
when `V i` is nonempty. -/
theorem natCard_quotient_eq_div [∀ j, Finite (V j)] (i : ι) [Nonempty (V i)] :
    Nat.card (∀ j : {j : ι // j ≠ i}, V j.1) = Nat.card (∀ j, V j) / Nat.card (V i) := by
  rw [← natCard_quotient_mul_eq (V := V) i, Nat.mul_div_cancel _ Nat.card_pos]

/-- Monoid homomorphism embedding the direct product of factor automorphism groups
`∀ i, G i ≃g G i` coordinatewise into the automorphism group of `SimpleGraph.piBoxProd G`. -/
def factorAutHom (G : ∀ i, SimpleGraph (V i)) :
    (∀ i, G i ≃g G i) →* (SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G) where
  toFun ψ :=
    { toFun := fun x i ↦ ψ i (x i)
      invFun := fun x i ↦ (ψ i).symm (x i)
      left_inv := fun x ↦ funext fun i ↦ (ψ i).symm_apply_apply (x i)
      right_inv := fun x ↦ funext fun i ↦ (ψ i).apply_symm_apply (x i)
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.coe_fn_mk, piBoxProd_adj]
        exact exists_congr fun i ↦ and_congr (ψ i).map_rel_iff
          (forall_congr' fun j ↦ imp_congr_right fun _ ↦ (ψ j).injective.eq_iff) }
  map_one' := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

/-- Coordinatewise action of `factorAutHom`. -/
@[simp, grind =]
theorem factorAutHom_apply (G : ∀ i, SimpleGraph (V i)) (ψ : ∀ i, G i ≃g G i)
    (x : ∀ i, V i) (i : ι) : factorAutHom G ψ x i = ψ i (x i) := rfl

/-- Coordinatewise action of the inverse of `factorAutHom G ψ`. -/
@[simp, grind =]
theorem factorAutHom_symm_apply (G : ∀ i, SimpleGraph (V i)) (ψ : ∀ i, G i ≃g G i)
    (x : ∀ i, V i) (i : ι) : (factorAutHom G ψ).symm x i = (ψ i).symm (x i) := rfl

/-- When every factor vertex set `V i` is nonempty, `factorAutHom G` is injective. -/
theorem factorAutHom_injective (G : ∀ i, SimpleGraph (V i)) [∀ i, Nonempty (V i)] :
    Function.Injective (factorAutHom G) := by
  classical
  intro ψ₁ ψ₂ h
  let x₀ : ∀ j, V j := fun j ↦ Classical.arbitrary (V j)
  ext i u
  simpa using congr_fun (DFunLike.congr_fun h (Function.update x₀ i u)) i

/-- The subgroup $\mathrm{Aut}^F(G) \le \mathrm{Aut}(G)$ of factor-preserving coordinatewise
automorphisms of `SimpleGraph.piBoxProd G`. -/
def factorAutSubgroup (G : ∀ i, SimpleGraph (V i)) :
    Subgroup (SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G) := (factorAutHom G).range

/-- Definitional unfolding of `factorAutSubgroup`. -/
lemma factorAutSubgroup_def (G : ∀ i, SimpleGraph (V i)) :
    factorAutSubgroup G = (factorAutHom G).range := rfl

/-- Membership characterization for `factorAutSubgroup` via `factorAutHom`. -/
theorem mem_factorAutSubgroup_iff {G : ∀ i, SimpleGraph (V i)}
    {φ : SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G} :
    φ ∈ factorAutSubgroup G ↔ ∃ ψ : ∀ i, G i ≃g G i, factorAutHom G ψ = φ := Iff.rfl

/-- Pointwise coordinate characterization of membership in `factorAutSubgroup`. -/
theorem mem_factorAutSubgroup_iff_forall {G : ∀ i, SimpleGraph (V i)}
    {φ : SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G} :
    φ ∈ factorAutSubgroup G ↔
      ∃ ψ : ∀ i, G i ≃g G i, ∀ (x : ∀ i, V i) (i : ι), φ x i = ψ i (x i) :=
  exists_congr fun _ ↦ ⟨fun h x i ↦ by rw [← h]; rfl,
    fun h ↦ RelIso.ext fun x ↦ funext fun i ↦ (h x i).symm⟩

end LayersAndQuotients

/-! ### 4. Imrich–Miller Automorphism and Isomorphism Decomposition -/

private def piBoxProdCongrLeft {ι ι' : Type*} (e : ι' ≃ ι) {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd (fun k : ι' ↦ G (e k)) where
  toEquiv := (Equiv.piCongrLeft V e).symm
  map_rel_iff' {x y} := by
    simp only [piBoxProd_adj]
    change (∃ k : ι', (G (e k)).Adj (x (e k)) (y (e k)) ∧
        ∀ l : ι', l ≠ k → x (e l) = y (e l)) ↔
      ∃ i : ι, (G i).Adj (x i) (y i) ∧ ∀ j : ι, j ≠ i → x j = y j
    refine ⟨fun ⟨k, hk, heq⟩ ↦ ⟨e k, hk, fun j hj ↦ ?_⟩, fun ⟨i, hi, heq⟩ ↦ ?_⟩
    · obtain ⟨l, rfl⟩ := e.surjective j; exact heq l (fun h ↦ hj (congrArg e h))
    · obtain ⟨k, rfl⟩ := e.surjective i; exact ⟨k, hi, fun l hl ↦ heq (e l) (e.injective.ne hl)⟩

private def quotientZeroIsoTail {n : ℕ} {U : Fin (n + 1) → Type*} (F : ∀ j, SimpleGraph (U j)) :
    quotientGraph F 0 ≃g SimpleGraph.piBoxProd (fun k : Fin n ↦ F k.succ) where
  toFun z k := z ⟨k.succ, Fin.succ_ne_zero k⟩
  invFun y j := Fin.cases (motive := fun i ↦ i ≠ 0 → U i)
    (fun h ↦ False.elim (h rfl)) (fun k _ ↦ y k) j.1 j.2
  left_inv z := funext fun ⟨j, hj⟩ ↦ by
    cases j using Fin.cases with | zero => exact False.elim (hj rfl) | succ _ => rfl
  right_inv _ := funext fun _ ↦ rfl
  map_rel_iff' {z₁ z₂} := by
    simp only [Equiv.coe_fn_mk, piBoxProd_adj, quotientGraph_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hadj, heq⟩
      refine ⟨⟨k.succ, Fin.succ_ne_zero k⟩, hadj, fun ⟨j, hj⟩ hjk ↦ ?_⟩
      cases j using Fin.cases with
      | zero => exact False.elim (hj rfl)
      | succ l => exact heq l (fun h ↦ hjk (Subtype.ext (congrArg Fin.succ h)))
    · rintro ⟨⟨j, hj⟩, hadj, heq⟩
      cases j using Fin.cases with
      | zero => exact False.elim (hj rfl)
      | succ k => exact ⟨k, hadj, fun l hlk ↦ heq ⟨l.succ, Fin.succ_ne_zero l⟩
          (fun h ↦ hlk (Fin.succ_inj.mp (congrArg Subtype.val h)))⟩

private def reinsertZeroQuotientIso {n : ℕ} {U : Fin (n + 1) → Type*}
    (F : ∀ j, SimpleGraph (U j)) (k₀ : Fin n) :
    F 0 □ quotientGraph (fun k : Fin n ↦ F k.succ) k₀ ≃g quotientGraph F k₀.succ where
  toFun p j := Fin.cases (motive := fun i ↦ i ≠ k₀.succ → U i) (fun _ ↦ p.1)
    (fun k hk ↦ p.2 ⟨k, Fin.succ_injective n |>.ne_iff.mp hk⟩) j.1 j.2
  invFun z := (z ⟨0, (Fin.succ_ne_zero k₀).symm⟩,
    fun k ↦ z ⟨k.1.succ, Fin.succ_injective n |>.ne k.2⟩)
  left_inv _ := Prod.ext rfl (funext fun ⟨_, _⟩ ↦ rfl)
  right_inv z := funext fun ⟨j, _⟩ ↦ by cases j using Fin.cases <;> rfl
  map_rel_iff' {p q} := by
    simp only [Equiv.coe_fn_mk, quotientGraph_adj, boxProd_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, hj⟩, hadj, heq⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨hadj, funext fun ⟨k, hk⟩ ↦ heq ⟨k.succ, Fin.succ_injective n |>.ne hk⟩
          (fun h ↦ Fin.succ_ne_zero k (congrArg Subtype.val h))⟩
      | succ k => exact Or.inr ⟨⟨⟨k, Fin.succ_injective n |>.ne_iff.mp hj⟩, hadj,
          fun ⟨l, hl⟩ hlk ↦ heq ⟨l.succ, Fin.succ_injective n |>.ne hl⟩
            (fun h ↦ hlk (Subtype.ext (Fin.succ_inj.mp (congrArg Subtype.val h))))⟩,
          heq ⟨0, (Fin.succ_ne_zero k₀).symm⟩
            (fun h ↦ Fin.succ_ne_zero k (congrArg Subtype.val h).symm)⟩
    · rintro (⟨hadj, hqeq⟩ | ⟨⟨⟨k, hk⟩, hadj, hqeq⟩, h0eq⟩)
      · refine ⟨⟨0, (Fin.succ_ne_zero k₀).symm⟩, hadj, fun ⟨j, hj⟩ hj0 ↦ ?_⟩
        cases j using Fin.cases with
        | zero => exact False.elim (hj0 (Subtype.ext rfl))
        | succ l => exact congr_fun hqeq ⟨l, Fin.succ_injective n |>.ne_iff.mp hj⟩
      · refine ⟨⟨k.succ, Fin.succ_injective n |>.ne hk⟩, hadj, fun ⟨j, hj⟩ hjk ↦ ?_⟩
        cases j using Fin.cases with
        | zero => exact h0eq
        | succ l =>
          exact hqeq ⟨l, Fin.succ_injective n |>.ne_iff.mp hj⟩
            (fun h ↦ hjk (Subtype.ext (congrArg Fin.succ (congrArg Subtype.val h))))

/-- **Single-prime-factor splitting lemma**: if `P` is a connected Cartesian prime graph, `Q` is
connected, and `F` is a finite family of connected Cartesian prime graphs indexed by `Fin m`, then
every graph isomorphism `φ : P □ Q ≃g SimpleGraph.piBoxProd F` matches `P` isomorphically onto a
factor `F j₀` and `Q` isomorphically onto `quotientGraph F j₀` via `insertQuotientCoord`. -/
theorem boxProd_prime_iso_piBoxProd_split :
    ∀ {m : ℕ} {WP WQ : Type*} {U : Fin m → Type*}
      {P : SimpleGraph WP} {Q : SimpleGraph WQ} {F : ∀ j : Fin m, SimpleGraph (U j)},
      P.Connected → IsCartesianPrime P → Q.Connected →
      (∀ j, (F j).Connected) → (∀ j, IsCartesianPrime (F j)) →
      (φ : P □ Q ≃g SimpleGraph.piBoxProd F) →
      ∃ (j₀ : Fin m) (ψ₀ : P ≃g F j₀) (ψ' : Q ≃g quotientGraph F j₀),
        ∀ (p : WP) (q : WQ), φ (p, q) = insertQuotientCoord (ψ₀ p) (ψ' q)
  | 0, _, _, U, _, _, _, _, hpP, hQ, _, _, φ => by
    obtain ⟨p₁, p₂, hpne⟩ := hpP.nontrivial; obtain ⟨q₀⟩ := hQ.nonempty
    have hsub : Subsingleton (∀ j : Fin 0, U j) := ⟨fun _ _ ↦ funext fun j ↦ j.elim0⟩
    exact False.elim (hpne (congrArg Prod.fst (φ.toEquiv.subsingleton.elim (p₁, q₀) (p₂, q₀))))
  | n + 1, _, _, U, P, Q, F, hP, hpP, hQ, hF, hpF, φ => by
    let φ₀ := φ.trans (piBoxProdIsoFactorBoxQuotient F 0)
    obtain ⟨A, B, C, D, GA, GB, GC, GD, eG₁, eH₁, eG₂, eH₂, hGA, hGB, hGC, hGD, hcomm⟩ :=
      boxProduct_common_refinement hP hQ φ₀
    rcases hpP.subsingleton_or_subsingleton GA GB ⟨eG₁⟩ with hA_sub | hB_sub
    · obtain ⟨a₀⟩ := hGA.nonempty
      let _ : Unique A := ⟨⟨a₀⟩, fun a ↦ hA_sub.elim a a₀⟩
      let ePB := eG₁.trans (boxProdUniqueLeft GA GB)
      let eF0C := eG₂.trans (boxProdUniqueLeft GA GC)
      let φ_ind := ((Iso.boxProdCongr ePB (.refl)).trans eH₂.symm).trans (quotientZeroIsoTail F)
      obtain ⟨k₀, ψ₀, ψ_GD, h_ind⟩ := boxProd_prime_iso_piBoxProd_split
        hP hpP hGD (fun k ↦ hF k.succ) (fun k ↦ hpF k.succ) φ_ind
      let ψ' := (eH₁.trans (Iso.boxProdCongr eF0C.symm ψ_GD)).trans (reinsertZeroQuotientIso F k₀)
      refine ⟨k₀.succ, ψ₀, ψ', fun p q ↦ ?_⟩
      have hp_eq : p = eG₁.symm (a₀, (eG₁ p).2) := by
        have h1 : (a₀, (eG₁ p).2) = eG₁ p := Prod.ext (Subsingleton.elim a₀ (eG₁ p).1) rfl
        rw [h1, eG₁.symm_apply_apply]
      have hφ₀_pq : φ₀ (p, q) = (eG₂.symm (a₀, (eH₁ q).1), eH₂.symm ((eG₁ p).2, (eH₁ q).2)) := by
        conv_lhs => rw [hp_eq, ← eH₁.symm_apply_apply q]
        exact hcomm a₀ (eG₁ p).2 (eH₁ q).1 (eH₁ q).2
      have hφ_pq : φ (p, q) =
          insertQuotientCoord (eG₂.symm (a₀, (eH₁ q).1)) (eH₂.symm ((eG₁ p).2, (eH₁ q).2)) := by
        simpa [φ₀] using congrArg (piBoxProdIsoFactorBoxQuotient F 0).symm hφ₀_pq
      rw [hφ_pq]; ext idx; cases idx using Fin.cases with
      | zero =>
        rw [insertQuotientCoord_self, insertQuotientCoord_ne _ _ (Fin.succ_ne_zero k₀).symm]; rfl
      | succ k =>
        rw [insertQuotientCoord_ne _ _ (Fin.succ_ne_zero k)]
        have hind_k : (eH₂.symm ((eG₁ p).2, (eH₁ q).2)) ⟨k.succ, Fin.succ_ne_zero k⟩ =
            insertQuotientCoord (V := fun r : Fin n ↦ U r.succ) (ψ₀ p) (ψ_GD (eH₁ q).2) k :=
          congr_fun (h_ind p (eH₁ q).2) k
        rw [hind_k]
        by_cases hk : k = k₀
        · subst hk; rw [insertQuotientCoord_self, insertQuotientCoord_self]
        · rw [insertQuotientCoord_ne _ _ hk,
            insertQuotientCoord_ne _ _ (Fin.succ_injective n |>.ne hk)]; rfl
    · obtain ⟨b₀⟩ := hGB.nonempty
      let _ : Unique B := ⟨⟨b₀⟩, fun b ↦ hB_sub.elim b b₀⟩
      have hA_not_sub : ¬ Subsingleton A := fun _ ↦
        (not_subsingleton_iff_nontrivial.mpr hpP.nontrivial) eG₁.toEquiv.subsingleton
      have hC_sub := ((hpF 0).subsingleton_or_subsingleton GA GC ⟨eG₂⟩).resolve_left hA_not_sub
      obtain ⟨c₀⟩ := hGC.nonempty
      let _ : Unique C := ⟨⟨c₀⟩, fun c ↦ hC_sub.elim c c₀⟩
      let ψ₀ := ((eG₁.trans (boxProdUniqueRight GA GB)).trans (boxProdUniqueRight GA GC).symm).trans
        eG₂.symm
      let ψ' := ((eH₁.trans (boxProdUniqueLeft GC GD)).trans (boxProdUniqueLeft GB GD).symm).trans
        eH₂.symm
      refine ⟨0, ψ₀, ψ', fun p q ↦ ?_⟩
      have hp_eq : p = eG₁.symm ((eG₁ p).1, b₀) := by
        have h1 : ((eG₁ p).1, b₀) = eG₁ p := Prod.ext rfl (Subsingleton.elim b₀ (eG₁ p).2)
        rw [h1, eG₁.symm_apply_apply]
      have hq_eq : q = eH₁.symm (c₀, (eH₁ q).2) := by
        have h1 : (c₀, (eH₁ q).2) = eH₁ q := Prod.ext (Subsingleton.elim c₀ (eH₁ q).1) rfl
        rw [h1, eH₁.symm_apply_apply]
      have hφ₀_pq : φ₀ (p, q) = (ψ₀ p, ψ' q) := by
        change φ₀ (p, q) = (eG₂.symm ((eG₁ p).1, c₀), eH₂.symm (b₀, (eH₁ q).2))
        conv_lhs => rw [hp_eq, hq_eq]
        exact hcomm (eG₁ p).1 b₀ c₀ (eH₁ q).2
      simpa [φ₀] using congrArg (piBoxProdIsoFactorBoxQuotient F 0).symm hφ₀_pq

private def finIdxIso {m : ℕ} {U : Fin m → Type*} (F : ∀ i, SimpleGraph (U i))
    {i₁ i₂ : Fin m} (h : i₁ = i₂) : F i₁ ≃g F i₂ := h ▸ .refl

private lemma finIdxIso_apply {m : ℕ} {U : Fin m → Type*} (F : ∀ i, SimpleGraph (U i))
    {i₁ i₂ : Fin m} (h : i₁ = i₂) (x : ∀ i, U i) :
    finIdxIso F h (x i₁) = x i₂ := by subst h; rfl

private def permConsZero {n : ℕ} (π' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun r ↦ (π' r).succ)
  invFun := Fin.cases 0 (fun r ↦ (π'.symm r).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

/-- **Imrich–Miller isomorphism decomposition theorem**: any graph isomorphism `φ` between two
`k`-fold indexed Cartesian products of connected Cartesian prime graphs arises from a coordinate
permutation `π : Equiv.Perm (Fin k)` and factor isomorphisms `ψ i : F (π i) ≃g G i`. -/
theorem piBoxProd_iso_decomposition :
    ∀ {k : ℕ} {U V : Fin k → Type*} {F : ∀ i, SimpleGraph (U i)} {G : ∀ i, SimpleGraph (V i)},
      (∀ i, (F i).Connected) → (∀ i, IsCartesianPrime (F i)) →
      (∀ i, (G i).Connected) → (∀ i, IsCartesianPrime (G i)) →
      (φ : SimpleGraph.piBoxProd F ≃g SimpleGraph.piBoxProd G) →
      ∃ (π : Equiv.Perm (Fin k)) (ψ : ∀ i : Fin k, F (π i) ≃g G i),
        ∀ (x : ∀ i, U i) (i : Fin k), φ x i = ψ i (x (π i))
  | 0, _, _, _, _, _, _, _, _, _ => ⟨1, fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
  | n + 1, U, V, F, G, hF, hpF, hG, hpG, φ => by
    have hQ0_conn : (quotientGraph G 0).Connected := Connected.piBoxProd fun j ↦ hG j.1
    let φ_rev := (piBoxProdIsoFactorBoxQuotient G 0).symm.trans φ.symm
    obtain ⟨j₀, α₀, α', hsplit⟩ :=
      boxProd_prime_iso_piBoxProd_split (hG 0) (hpG 0) hQ0_conn hF hpF φ_rev
    have hφ_eq : ∀ x : ∀ i, U i, φ x = insertQuotientCoord (α₀.symm (x j₀))
        (α'.symm (fun j : {j : Fin (n + 1) // j ≠ j₀} ↦ x j.1)) := fun x ↦ by
      have h1 := hsplit (α₀.symm (x j₀)) (α'.symm (fun j : {j : Fin (n + 1) // j ≠ j₀} ↦ x j.1))
      simp only [φ_rev, RelIso.trans_apply, RelIso.apply_symm_apply,
        insertQuotientCoord_restrict] at h1
      exact (congrArg φ h1).symm.trans (φ.apply_symm_apply _)
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    have hσ0 : σ 0 = j₀ := Equiv.swap_apply_left 0 j₀
    let e_rem : Fin n ≃ {j : Fin (n + 1) // j ≠ j₀} :=
      { toFun := fun r ↦ ⟨σ r.succ, fun h ↦ Fin.succ_ne_zero r (σ.injective (h.trans hσ0.symm))⟩
        invFun := fun j ↦ (σ.symm j.1).pred
          (fun h ↦ j.2 ((σ.apply_symm_apply j.1).symm.trans (congrArg σ h ▸ hσ0)))
        left_inv := fun r ↦ Fin.ext (by simp)
        right_inv := fun ⟨j, _⟩ ↦ Subtype.ext <| by
          change σ ((σ.symm j).pred _).succ = j; rw [Fin.succ_pred, σ.apply_symm_apply] }
    let e_congr : quotientGraph F j₀ ≃g SimpleGraph.piBoxProd (fun r : Fin n ↦ F (σ r.succ)) :=
      piBoxProdCongrLeft e_rem (fun j : {j : Fin (n + 1) // j ≠ j₀} ↦ F j.1)
    let φ_tail := (e_congr.symm.trans α'.symm).trans (quotientZeroIsoTail G)
    obtain ⟨π', ψ', h_ih⟩ := piBoxProd_iso_decomposition
      (fun r ↦ hF (σ r.succ)) (fun r ↦ hpF (σ r.succ))
      (fun r ↦ hG r.succ) (fun r ↦ hpG r.succ) φ_tail
    let π : Equiv.Perm (Fin (n + 1)) := (permConsZero π').trans σ
    have hπ0 : π 0 = j₀ := hσ0
    refine ⟨π, Fin.cases ((finIdxIso F hπ0).trans α₀.symm) ψ', fun x i ↦ ?_⟩
    rw [hφ_eq x]; cases i using Fin.cases with
    | zero =>
      rw [insertQuotientCoord_self]
      change ((finIdxIso F hπ0).trans α₀.symm) (x (π 0)) = α₀.symm (x j₀)
      simp [finIdxIso_apply F hπ0 x]
    | succ r =>
      rw [insertQuotientCoord_ne _ _ (Fin.succ_ne_zero r)]
      have htail : (α'.symm (fun j : {j : Fin (n + 1) // j ≠ j₀} ↦ x j.1))
          ⟨r.succ, Fin.succ_ne_zero r⟩ = φ_tail (fun s : Fin n ↦ x (σ s.succ)) r := by
        have he : (fun s : Fin n ↦ x (σ s.succ)) =
            e_congr (fun j : {j : Fin (n + 1) // j ≠ j₀} ↦ x j.1) := rfl
        rw [he]; simp [φ_tail, quotientZeroIsoTail]
      rw [htail, h_ih (fun s : Fin n ↦ x (σ s.succ)) r]; rfl

/-- **Imrich–Miller automorphism decomposition theorem**: every automorphism `ψ` of a connected
Cartesian product `SimpleGraph.piBoxProd G` of Cartesian prime graphs is given by a permutation
`π : Equiv.Perm (Fin k)` of the factor indices together with factor isomorphisms
`ψ_factor i : G (π i) ≃g G i`. -/
theorem aut_piBoxProd_decomposition {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i))
    (ψ : SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G) :
    ∃ (π : Equiv.Perm (Fin k)) (ψ_factor : ∀ i : Fin k, G (π i) ≃g G i),
      ∀ (x : ∀ i, V i) (i : Fin k), ψ x i = ψ_factor i (x (π i)) :=
  piBoxProd_iso_decomposition hG hpG hG hpG ψ

/-- Uniqueness of the coordinate permutation `π` in the Imrich–Miller automorphism decomposition
whenever every factor vertex type `V i` is nontrivial. -/
theorem aut_piBoxProd_perm_unique {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)}
    (hnt : ∀ i, Nontrivial (V i)) {ψ : SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G}
    {π₁ π₂ : Equiv.Perm (Fin k)}
    {ψ₁ : ∀ i : Fin k, G (π₁ i) ≃g G i} {ψ₂ : ∀ i : Fin k, G (π₂ i) ≃g G i}
    (h₁ : ∀ (x : ∀ i, V i) (i : Fin k), ψ x i = ψ₁ i (x (π₁ i)))
    (h₂ : ∀ (x : ∀ i, V i) (i : Fin k), ψ x i = ψ₂ i (x (π₂ i))) : π₁ = π₂ := by
  classical
  let x₀ : ∀ j, V j := fun j ↦ Classical.choice (hnt j).to_nonempty
  ext i; by_contra hne
  have hπ_ne : π₁ i ≠ π₂ i := fun h ↦ hne (congrArg Fin.val h)
  obtain ⟨a, b, hab⟩ := hnt (π₁ i)
  let xa := Function.update x₀ (π₁ i) a; let xb := Function.update x₀ (π₁ i) b
  have heq : ψ₁ i a = ψ₁ i b := calc
    ψ₁ i a = ψ₁ i (xa (π₁ i)) := by simp [xa]
    _ = ψ₂ i (xa (π₂ i)) := (h₁ xa i).symm.trans (h₂ xa i)
    _ = ψ₂ i (xb (π₂ i)) := by simp [xa, xb, Function.update_of_ne hπ_ne.symm]
    _ = ψ₁ i (xb (π₁ i)) := (h₂ xb i).symm.trans (h₁ xb i)
    _ = ψ₁ i b := by simp [xb]
  exact hab ((ψ₁ i).injective heq)

/-- **Uniqueness in the Imrich–Miller automorphism decomposition**: for any automorphism `ψ` of a
connected Cartesian product of Cartesian prime graphs, the dependent pair `⟨π, ψ_factor⟩` is
uniquely determined by `ψ`. -/
theorem aut_piBoxProd_decomposition_unique {k : ℕ} {V : Fin k → Type*}
    {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i))
    (ψ : SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G) :
    ∃! p : (Σ π : Equiv.Perm (Fin k), ∀ i : Fin k, G (π i) ≃g G i),
      ∀ (x : ∀ i, V i) (i : Fin k), ψ x i = p.2 i (x (p.1 i)) := by
  classical
  obtain ⟨π, ψ_factor, hψ⟩ := aut_piBoxProd_decomposition hG hpG ψ
  refine ⟨⟨π, ψ_factor⟩, hψ, fun ⟨π', ψ'⟩ hψ' ↦ ?_⟩
  have hπ : π' = π := aut_piBoxProd_perm_unique (fun i ↦ (hpG i).nontrivial) hψ' hψ
  subst hπ
  refine Sigma.ext rfl (heq_of_eq <| funext fun i ↦ RelIso.ext fun u ↦ ?_)
  let x := Function.update (fun j ↦ Classical.choice (hG j).nonempty) (π' i) u
  have hx1 := hψ' x i; have hx2 := hψ x i
  simp only [x, Function.update_self] at hx1 hx2
  exact hx1.symm.trans hx2

/-- When the connected Cartesian prime factors `G i` are pairwise non-isomorphic, every
automorphism of `SimpleGraph.piBoxProd G` belongs to `factorAutSubgroup G`. -/
theorem mem_factorAutSubgroup_of_pairwise_isEmpty_iso {k : ℕ} {V : Fin k → Type*}
    {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (G i ≃g G j))
    (ψ : SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G) : ψ ∈ factorAutSubgroup G := by
  obtain ⟨π, ψ_factor, hψ⟩ := aut_piBoxProd_decomposition hG hpG ψ
  have hπ : π = 1 := by
    ext i; by_contra hne
    exact (hnoniso (fun h : π i = i ↦ hne (congrArg Fin.val h))).false (ψ_factor i)
  subst hπ; exact mem_factorAutSubgroup_iff_forall.mpr ⟨ψ_factor, hψ⟩

/-- When the connected Cartesian prime factors `G i` are pairwise non-isomorphic,
`factorAutSubgroup G = ⊤`. -/
theorem factorAutSubgroup_eq_top_of_pairwise_isEmpty_iso {k : ℕ} {V : Fin k → Type*}
    {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (G i ≃g G j)) : factorAutSubgroup G = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr (mem_factorAutSubgroup_of_pairwise_isEmpty_iso hG hpG hnoniso)

/-- Group isomorphism `(∀ i, G i ≃g G i) ≃* (SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G)`
for a product of pairwise non-isomorphic connected Cartesian prime graphs. -/
noncomputable def autPiBoxProdEquivOfPairwiseIsEmptyIso {k : ℕ} {V : Fin k → Type*}
    {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (G i ≃g G j)) :
    (∀ i, G i ≃g G i) ≃* (SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G) :=
  MulEquiv.ofBijective (factorAutHom G)
    ⟨@factorAutHom_injective _ _ G (fun i ↦ (hG i).nonempty),
      mem_factorAutSubgroup_of_pairwise_isEmpty_iso hG hpG hnoniso⟩

/-! ### 5. Automorphisms of Cartesian Powers and Binary Products -/

/-- Automorphism of the `k`-th Cartesian power `SimpleGraph.boxPower k G` determined by a
coordinate permutation `π : Equiv.Perm (Fin k)` and a tuple of factor automorphisms
`ψ : Fin k → (G ≃g G)`. -/
def boxPowerAutOfPerm {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (π : Equiv.Perm (Fin k)) (ψ : Fin k → (G ≃g G)) :
    SimpleGraph.boxPower k G ≃g SimpleGraph.boxPower k G where
  toFun x i := ψ i (x (π i))
  invFun y j := (ψ (π.symm j)).symm (y (π.symm j))
  left_inv x := funext fun j ↦ by simp
  right_inv y := funext fun i ↦ by simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, boxPower_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hadj, heq⟩
      refine ⟨π i, (ψ i).map_rel_iff.mp hadj, fun j hj ↦ ?_⟩
      obtain ⟨l, rfl⟩ := π.surjective j
      exact (ψ l).injective (heq l (fun h ↦ hj (congrArg π h)))
    · rintro ⟨j, hadj, heq⟩; obtain ⟨i, rfl⟩ := π.surjective j
      exact ⟨i, (ψ i).map_rel_iff.mpr hadj,
        fun l hl ↦ congrArg (ψ l) (heq (π l) (π.injective.ne hl))⟩

/-- Coordinatewise formula for `boxPowerAutOfPerm`. -/
@[simp, grind =]
theorem boxPowerAutOfPerm_apply {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (π : Equiv.Perm (Fin k)) (ψ : Fin k → (G ≃g G)) (x : Fin k → V) (i : Fin k) :
    boxPowerAutOfPerm π ψ x i = ψ i (x (π i)) := rfl

/-- Coordinatewise formula for the inverse of `boxPowerAutOfPerm`. -/
@[simp, grind =]
theorem boxPowerAutOfPerm_symm_apply {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (π : Equiv.Perm (Fin k)) (ψ : Fin k → (G ≃g G)) (y : Fin k → V) (j : Fin k) :
    (boxPowerAutOfPerm π ψ).symm y j = (ψ (π.symm j)).symm (y (π.symm j)) := rfl

/-- Wreath-product bijection between `Equiv.Perm (Fin k) × (Fin k → (G ≃g G))` and the
automorphism group of `SimpleGraph.boxPower k G` for any connected Cartesian prime graph `G`. -/
noncomputable def boxPowerAutEquiv {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hpG : IsCartesianPrime G) :
    Equiv.Perm (Fin k) × (Fin k → (G ≃g G)) ≃
      (SimpleGraph.boxPower k G ≃g SimpleGraph.boxPower k G) :=
  Equiv.ofBijective (fun p ↦ boxPowerAutOfPerm p.1 p.2)
    ⟨by
      classical
      rintro ⟨π₁, ψ₁⟩ ⟨π₂, ψ₂⟩ heq
      change boxPowerAutOfPerm π₁ ψ₁ = boxPowerAutOfPerm π₂ ψ₂ at heq
      have hπ : π₁ = π₂ := aut_piBoxProd_perm_unique (G := fun _ : Fin k ↦ G)
        (fun _ ↦ hpG.nontrivial) (ψ := boxPowerAutOfPerm π₁ ψ₁) (fun _ _ ↦ rfl)
        (fun x i ↦ by rw [heq]; rfl)
      subst hπ; refine Prod.ext rfl (funext fun i ↦ RelIso.ext fun u ↦ ?_)
      obtain ⟨v₀⟩ := hG.nonempty
      simpa using congr_fun (DFunLike.congr_fun heq (Function.update (fun _ ↦ v₀) (π₁ i) u)) i,
     fun φ ↦ by
      obtain ⟨π, ψ, hφ⟩ :=
        aut_piBoxProd_decomposition (G := fun _ : Fin k ↦ G) (fun _ ↦ hG) (fun _ ↦ hpG) φ
      exact ⟨(π, ψ), RelIso.ext fun x ↦ funext fun i ↦ (hφ x i).symm⟩⟩

/-- Forward evaluation of `boxPowerAutEquiv`. -/
@[simp]
theorem boxPowerAutEquiv_apply {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hpG : IsCartesianPrime G)
    (p : Equiv.Perm (Fin k) × (Fin k → (G ≃g G))) :
    boxPowerAutEquiv hG hpG p = boxPowerAutOfPerm p.1 p.2 := rfl

/-- Cardinality formula `|Aut(G^k)| = k! * |Aut(G)|^k` for a connected Cartesian prime graph `G`. -/
theorem natCard_aut_boxPower {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hpG : IsCartesianPrime G) :
    Nat.card (SimpleGraph.boxPower k G ≃g SimpleGraph.boxPower k G) =
      k.factorial * Nat.card (G ≃g G) ^ k := by
  rw [← Nat.card_congr (boxPowerAutEquiv hG hpG), Nat.card_prod, Nat.card_perm, Nat.card_fun,
    Nat.card_fin]

/-- Canonical graph isomorphism between a `Fin 2`-indexed Cartesian product `SimpleGraph.piBoxProd`
and the binary Cartesian product `G 0 □ G 1` (covering `![G, H]` as a special case). -/
def piBoxProdFinTwoIso {V : Fin 2 → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph.piBoxProd G ≃g G 0 □ G 1 where
  toFun x := (x 0, x 1)
  invFun p := Fin.cases p.1 (Fin.cases p.2 (fun i ↦ i.elim0))
  left_inv x := funext fun i ↦ by
    cases i using Fin.cases with | zero => rfl | succ k => rw [Fin.eq_zero k]; rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    simp only [boxProd_adj, piBoxProd_adj]; refine ⟨?_, ?_⟩
    · rintro (⟨h0, h1⟩ | ⟨h1, h0⟩)
      · refine ⟨0, h0, fun j hj ↦ ?_⟩
        cases j using Fin.cases with
        | zero => exact False.elim (hj rfl)
        | succ k => rw [Fin.eq_zero k]; exact h1
      · refine ⟨1, h1, fun j hj ↦ ?_⟩
        cases j using Fin.cases with
        | zero => exact h0
        | succ k => rw [Fin.eq_zero k] at hj; exact False.elim (hj rfl)
    · rintro ⟨i, hadj, heq⟩
      cases i using Fin.cases with
      | zero => exact Or.inl ⟨hadj, heq 1 (by decide)⟩
      | succ k => rw [Fin.eq_zero k] at hadj heq; exact Or.inr ⟨hadj, heq 0 (by decide)⟩

/-- Forward evaluation of `piBoxProdFinTwoIso`. -/
@[simp, grind =]
theorem piBoxProdFinTwoIso_apply {V : Fin 2 → Type*} (G : ∀ i, SimpleGraph (V i))
    (x : ∀ i, V i) : piBoxProdFinTwoIso G x = (x 0, x 1) := rfl

/-- Evaluation of `(piBoxProdFinTwoIso G).symm` at coordinate `0`. -/
@[simp, grind =]
theorem piBoxProdFinTwoIso_symm_apply_zero {V : Fin 2 → Type*} (G : ∀ i, SimpleGraph (V i))
    (p : V 0 × V 1) : (piBoxProdFinTwoIso G).symm p 0 = p.1 := rfl

/-- Evaluation of `(piBoxProdFinTwoIso G).symm` at coordinate `1`. -/
@[simp, grind =]
theorem piBoxProdFinTwoIso_symm_apply_one {V : Fin 2 → Type*} (G : ∀ i, SimpleGraph (V i))
    (p : V 0 × V 1) : (piBoxProdFinTwoIso G).symm p 1 = p.2 := rfl

/-- Canonical graph isomorphism `SimpleGraph.boxPower 2 G ≃g G □ G`. -/
def boxPowerTwoIso {V : Type*} (G : SimpleGraph V) :
    SimpleGraph.boxPower 2 G ≃g G □ G := piBoxProdFinTwoIso (fun _ : Fin 2 ↦ G)

/-- Forward evaluation of `boxPowerTwoIso`. -/
@[simp, grind =]
theorem boxPowerTwoIso_apply {V : Type*} (G : SimpleGraph V) (x : Fin 2 → V) :
    boxPowerTwoIso G x = (x 0, x 1) := rfl

/-- Evaluation of `(boxPowerTwoIso G).symm` at coordinate `0`. -/
@[simp, grind =]
theorem boxPowerTwoIso_symm_apply_zero {V : Type*} (G : SimpleGraph V) (p : V × V) :
    (boxPowerTwoIso G).symm p 0 = p.1 := rfl

/-- Evaluation of `(boxPowerTwoIso G).symm` at coordinate `1`. -/
@[simp, grind =]
theorem boxPowerTwoIso_symm_apply_one {V : Type*} (G : SimpleGraph V) (p : V × V) :
    (boxPowerTwoIso G).symm p 1 = p.2 := rfl

/-- **Two-factor automorphism classification**: for connected Cartesian prime graphs `G` and `H`,
every automorphism `φ : G □ H ≃g G □ H` is either a direct product automorphism
`Iso.boxProdCongr α β` or a factor-swapping automorphism
`(boxProdComm G H).trans (Iso.boxProdCongr α β)`. -/
theorem aut_boxProd_decomposition {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hpG : IsCartesianPrime G) (hH : H.Connected) (hpH : IsCartesianPrime H)
    (φ : G □ H ≃g G □ H) :
    (∃ (α : G ≃g G) (β : H ≃g H), φ = Iso.boxProdCongr α β) ∨
      (∃ (α : H ≃g G) (β : G ≃g H), φ = (boxProdComm G H).trans (Iso.boxProdCongr α β)) := by
  obtain ⟨A, B, C, D, GA, GB, GC, GD, eG₁, eH₁, eG₂, eH₂, hGA, hGB, hGC, hGD, hcomm⟩ :=
    boxProduct_common_refinement hG hH φ
  rcases hpG.subsingleton_or_subsingleton GA GB ⟨eG₁⟩ with hA_sub | hB_sub
  · right; obtain ⟨a₀⟩ := hGA.nonempty
    let _ : Unique A := ⟨⟨a₀⟩, fun a ↦ hA_sub.elim a a₀⟩
    have hB_not_sub : ¬ Subsingleton B := fun _ ↦
      (not_subsingleton_iff_nontrivial.mpr hpG.nontrivial) eG₁.toEquiv.subsingleton
    have hD_sub := (hpH.subsingleton_or_subsingleton GB GD ⟨eH₂⟩).resolve_left hB_not_sub
    obtain ⟨d₀⟩ := hGD.nonempty; let _ : Unique D := ⟨⟨d₀⟩, fun d ↦ hD_sub.elim d d₀⟩
    refine ⟨((eH₁.trans (boxProdUniqueRight GC GD)).trans (boxProdUniqueLeft GA GC).symm).trans
        eG₂.symm,
      ((eG₁.trans (boxProdUniqueLeft GA GB)).trans (boxProdUniqueRight GB GD).symm).trans eH₂.symm,
      RelIso.ext fun ⟨u, w⟩ ↦ ?_⟩
    have hu : u = eG₁.symm (a₀, (eG₁ u).2) := by
      have h1 : (a₀, (eG₁ u).2) = eG₁ u := Prod.ext (Subsingleton.elim a₀ (eG₁ u).1) rfl
      rw [h1, eG₁.symm_apply_apply]
    have hw : w = eH₁.symm ((eH₁ w).1, d₀) := by
      have h1 : ((eH₁ w).1, d₀) = eH₁ w := Prod.ext rfl (Subsingleton.elim d₀ (eH₁ w).2)
      rw [h1, eH₁.symm_apply_apply]
    change φ (u, w) = (eG₂.symm (a₀, (eH₁ w).1), eH₂.symm ((eG₁ u).2, d₀))
    conv_lhs => rw [hu, hw]
    exact hcomm a₀ (eG₁ u).2 (eH₁ w).1 d₀
  · left; obtain ⟨b₀⟩ := hGB.nonempty
    let _ : Unique B := ⟨⟨b₀⟩, fun b ↦ hB_sub.elim b b₀⟩
    have hA_not_sub : ¬ Subsingleton A := fun _ ↦
      (not_subsingleton_iff_nontrivial.mpr hpG.nontrivial) eG₁.toEquiv.subsingleton
    have hC_sub := (hpG.subsingleton_or_subsingleton GA GC ⟨eG₂⟩).resolve_left hA_not_sub
    obtain ⟨c₀⟩ := hGC.nonempty; let _ : Unique C := ⟨⟨c₀⟩, fun c ↦ hC_sub.elim c c₀⟩
    refine ⟨((eG₁.trans (boxProdUniqueRight GA GB)).trans (boxProdUniqueRight GA GC).symm).trans
        eG₂.symm,
      ((eH₁.trans (boxProdUniqueLeft GC GD)).trans (boxProdUniqueLeft GB GD).symm).trans eH₂.symm,
      RelIso.ext fun ⟨u, w⟩ ↦ ?_⟩
    have hu : u = eG₁.symm ((eG₁ u).1, b₀) := by
      have h1 : ((eG₁ u).1, b₀) = eG₁ u := Prod.ext rfl (Subsingleton.elim b₀ (eG₁ u).2)
      rw [h1, eG₁.symm_apply_apply]
    have hw : w = eH₁.symm (c₀, (eH₁ w).2) := by
      have h1 : (c₀, (eH₁ w).2) = eH₁ w := Prod.ext (Subsingleton.elim c₀ (eH₁ w).1) rfl
      rw [h1, eH₁.symm_apply_apply]
    change φ (u, w) = (eG₂.symm ((eG₁ u).1, c₀), eH₂.symm (b₀, (eH₁ w).2))
    conv_lhs => rw [hu, hw]
    exact hcomm (eG₁ u).1 b₀ c₀ (eH₁ w).2

/-- For non-isomorphic connected Cartesian prime graphs `G` and `H`, every automorphism of `G □ H`
is of the form `Iso.boxProdCongr α β`. -/
theorem aut_boxProd_of_isEmpty_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hpG : IsCartesianPrime G) (hH : H.Connected) (hpH : IsCartesianPrime H)
    (hiso : IsEmpty (G ≃g H)) (φ : G □ H ≃g G □ H) :
    ∃ (α : G ≃g G) (β : H ≃g H), φ = Iso.boxProdCongr α β :=
  (aut_boxProd_decomposition hG hpG hH hpH φ).elim id fun ⟨_, β, _⟩ ↦ False.elim (hiso.false β)

/-- Group isomorphism `(G ≃g G) × (H ≃g H) ≃* (G □ H ≃g G □ H)` for non-isomorphic connected
Cartesian prime graphs `G` and `H`. -/
noncomputable def autBoxProdEquivOfIsEmptyIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hpG : IsCartesianPrime G) (hH : H.Connected) (hpH : IsCartesianPrime H)
    (hiso : IsEmpty (G ≃g H)) : (G ≃g G) × (H ≃g H) ≃* (G □ H ≃g G □ H) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun p : (G ≃g G) × (H ≃g H) ↦ Iso.boxProdCongr p.1 p.2)
      (fun _ _ ↦ RelIso.ext fun _ ↦ rfl))
    ⟨by
      rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ heq; obtain ⟨u₀⟩ := hG.nonempty; obtain ⟨w₀⟩ := hH.nonempty
      exact Prod.ext (RelIso.ext fun u ↦ congrArg Prod.fst (DFunLike.congr_fun heq (u, w₀)))
        (RelIso.ext fun w ↦ congrArg Prod.snd (DFunLike.congr_fun heq (u₀, w))),
     fun φ ↦ by
      obtain ⟨α, β, rfl⟩ := aut_boxProd_of_isEmpty_iso hG hpG hH hpH hiso φ; exact ⟨(α, β), rfl⟩⟩

/-- For a connected Cartesian prime graph `G`, every automorphism of `G □ G` is either
`Iso.boxProdCongr α β` or `(boxProdComm G G).trans (Iso.boxProdCongr α β)`. -/
theorem aut_boxProd_self {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hpG : IsCartesianPrime G) (φ : G □ G ≃g G □ G) :
    (∃ α β : G ≃g G, φ = Iso.boxProdCongr α β) ∨
      (∃ α β : G ≃g G, φ = (boxProdComm G G).trans (Iso.boxProdCongr α β)) :=
  aut_boxProd_decomposition hG hpG hG hpG φ

/-! ### 6. Automorphism Groups of Path and Cycle Graphs -/

/-- For `n ≥ 2`, the path reversal automorphism `TauCeti.pathGraphRevIso n` is not the identity. -/
theorem pathGraphRevIso_ne_one {n : ℕ} (hn : 2 ≤ n) : TauCeti.pathGraphRevIso n ≠ 1 := by
  intro h
  have h0 := congrArg Fin.val (DFunLike.congr_fun h ⟨0, by omega⟩)
  simp [TauCeti.pathGraphRevIso_apply] at h0; omega

private lemma pathGraph_aut_eq_one_of_fix_zero {n : ℕ} (hn : 2 ≤ n)
    (ψ : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n)
    (h0 : (ψ ⟨0, by omega⟩).val = 0) : ψ = 1 := by
  suffices ∀ (k : ℕ) (hk : k < n), (ψ ⟨k, hk⟩).val = k from
    RelIso.ext fun x ↦ Fin.ext (this x.val x.isLt)
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk; match k with
    | 0 => exact h0
    | 1 =>
      have hadj : (pathGraph n).Adj (ψ ⟨0, by omega⟩) (ψ ⟨1, hk⟩) :=
        ψ.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
      rw [pathGraph_adj, h0] at hadj; omega
    | m + 2 =>
      have hm := ih m (by omega) (by omega); have hm1 := ih (m + 1) (by omega) (by omega)
      have hadj : (pathGraph n).Adj (ψ ⟨m + 1, by omega⟩) (ψ ⟨m + 2, hk⟩) :=
        ψ.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
      rw [pathGraph_adj, hm1] at hadj
      rcases hadj with _ | _
      · omega
      · have hinj := ψ.injective (Fin.ext (by omega : (ψ ⟨m + 2, hk⟩).val = (ψ ⟨m, by omega⟩).val))
        simp at hinj

/-- Every automorphism of `SimpleGraph.pathGraph n` (`n ≥ 2`) is either the identity `1` or the
reversal `TauCeti.pathGraphRevIso n`. -/
theorem aut_pathGraph_eq_one_or_rev {n : ℕ} (hn : 2 ≤ n)
    (φ : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n) :
    φ = 1 ∨ φ = TauCeti.pathGraphRevIso n := by
  let v0 : Fin n := ⟨0, by omega⟩; let y : Fin n := φ v0
  have hy_end : y.val = 0 ∨ y.val = n - 1 := by
    by_contra hmid
    let ym : Fin n := ⟨y.val - 1, by omega⟩; let yp : Fin n := ⟨y.val + 1, by omega⟩
    have hadj_m : (pathGraph n).Adj v0 (φ.symm ym) := by
      have h : (pathGraph n).Adj y ym := pathGraph_adj.mpr (Or.inr (by simp [ym]; omega))
      simpa [y] using φ.symm.map_rel_iff.mpr h
    have hadj_p : (pathGraph n).Adj v0 (φ.symm yp) := by
      have h : (pathGraph n).Adj y yp := pathGraph_adj.mpr (Or.inl rfl)
      simpa [y] using φ.symm.map_rel_iff.mpr h
    rw [pathGraph_adj] at hadj_m hadj_p
    have hm_val : (φ.symm ym).val = 1 := by simp [v0] at hadj_m; omega
    have hp_val : (φ.symm yp).val = 1 := by simp [v0] at hadj_p; omega
    have hval := congrArg Fin.val (φ.symm.injective (Fin.ext (hm_val.trans hp_val.symm)))
    simp [ym, yp] at hval
  rcases hy_end with hy0 | hyn
  · exact Or.inl (pathGraph_aut_eq_one_of_fix_zero hn φ hy0)
  · right; let ψ := TauCeti.pathGraphRevIso n * φ
    have hψ0 : (ψ ⟨0, by omega⟩).val = 0 := by
      have hrev : ψ v0 = (φ v0).rev := TauCeti.pathGraphRevIso_apply (φ v0)
      rw [show (⟨0, by omega⟩ : Fin n) = v0 from rfl, hrev, Fin.val_rev, hyn]; omega
    have hψ_one := pathGraph_aut_eq_one_of_fix_zero hn ψ hψ0
    refine RelIso.ext fun x ↦ ?_
    have hx : (φ x).rev = x := by
      simpa [ψ, TauCeti.pathGraphRevIso_apply] using DFunLike.congr_fun hψ_one x
    rw [TauCeti.pathGraphRevIso_apply]; conv_rhs => rw [← hx]
    exact (Fin.rev_rev (φ x)).symm

/-- For every `n ≥ 2`, the automorphism group of `SimpleGraph.pathGraph n` has cardinality `2`. -/
theorem card_aut_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n) = 2 := by
  let e : Bool ≃ (SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n) :=
    Equiv.ofBijective (fun b ↦ if b then TauCeti.pathGraphRevIso n else 1)
      ⟨fun b₁ b₂ h ↦ by
        cases b₁ <;> cases b₂
        · rfl
        · exact False.elim (pathGraphRevIso_ne_one hn h.symm)
        · exact False.elim (pathGraphRevIso_ne_one hn h)
        · rfl,
       fun φ ↦ (aut_pathGraph_eq_one_or_rev hn φ).elim
        (fun h ↦ ⟨false, h.symm⟩) (fun h ↦ ⟨true, h.symm⟩)⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Path graphs of distinct orders `m ≠ n` are non-isomorphic. -/
theorem isEmpty_iso_pathGraph_of_ne {m n : ℕ} (hmn : m ≠ n) :
    IsEmpty (SimpleGraph.pathGraph m ≃g SimpleGraph.pathGraph n) :=
  ⟨fun e ↦ hmn (by simpa using Fintype.card_congr e.toEquiv)⟩

/-- Rotation automorphism `x ↦ x + a` of `SimpleGraph.cycleGraph n`. -/
def cycleGraphRotIso (n : ℕ) (a : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toFun x := x + a
  invFun x := x - a
  left_inv x := by have hnz := a.neZero; exact add_sub_cancel_right x a
  right_inv x := by have hnz := a.neZero; exact sub_add_cancel x a
  map_rel_iff' {x y} := by
    have hnz := a.neZero
    match n with
    | 0 => exact a.elim0
    | 1 => simp [cycleGraph_one_adj]
    | m + 2 =>
      simp only [Equiv.coe_fn_mk, cycleGraph_adj]
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Evaluation of `cycleGraphRotIso`. -/
@[simp, grind =]
theorem cycleGraphRotIso_apply (n : ℕ) (a x : Fin n) : cycleGraphRotIso n a x = x + a := rfl

/-- Evaluation of `(cycleGraphRotIso n a).symm`. -/
@[simp, grind =]
theorem cycleGraphRotIso_symm_apply (n : ℕ) (a x : Fin n) :
    (cycleGraphRotIso n a).symm x = x - a := rfl

/-- Reflection automorphism `x ↦ a - x` of `SimpleGraph.cycleGraph n`. -/
def cycleGraphReflIso (n : ℕ) (a : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toFun x := a - x
  invFun x := a - x
  left_inv x := by have hnz := a.neZero; exact sub_sub_self a x
  right_inv x := by have hnz := a.neZero; exact sub_sub_self a x
  map_rel_iff' {x y} := by
    have hnz := a.neZero
    match n with
    | 0 => exact a.elim0
    | 1 => simp [cycleGraph_one_adj]
    | m + 2 =>
      simp only [Equiv.coe_fn_mk, cycleGraph_adj]
      have h1 : (a - x) - (a - y) = y - x := by abel
      have h2 : (a - y) - (a - x) = x - y := by abel
      rw [h1, h2, or_comm]

/-- Evaluation of `cycleGraphReflIso`. -/
@[simp, grind =]
theorem cycleGraphReflIso_apply (n : ℕ) (a x : Fin n) : cycleGraphReflIso n a x = a - x := rfl

/-- Evaluation of `(cycleGraphReflIso n a).symm`. -/
@[simp, grind =]
theorem cycleGraphReflIso_symm_apply (n : ℕ) (a x : Fin n) :
    (cycleGraphReflIso n a).symm x = a - x := rfl

private lemma fin_two_ne_zero {n : ℕ} (hn : 3 ≤ n) [NeZero n] : (1 : Fin n) + 1 ≠ 0 := by
  intro h20
  have h1 : (1 : Fin n).val = 1 := Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)
  have hval := congrArg Fin.val h20
  rw [Fin.val_add, h1, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega

private lemma cycleGraph_aut_eq_one_of_fix_zero_one {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (ψ : SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) : ψ = 1 := by
  have htwo_ne_zero := fin_two_ne_zero hn
  have hnat : ∀ (k : ℕ) (hk : k < n), ψ ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; match k with
      | 0 => exact h0
      | 1 => rwa [show (⟨1, hk⟩ : Fin n) = 1 from Fin.ext (by simp [Nat.mod_eq_of_lt hk])]
      | m + 2 =>
        have hm := ih m (by omega) (by omega); have hm1 := ih (m + 1) (by omega) (by omega)
        have hstep1 : (⟨m + 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ + 1 :=
          Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : m + 1 < n),
            Nat.mod_eq_of_lt (by omega : 1 < n)])
        have hstep2 : (⟨m + 2, hk⟩ : Fin n) = ⟨m + 1, by omega⟩ + 1 :=
          Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : 1 < n)])
        let u : Fin n := ⟨m + 1, by omega⟩
        have hu_prev : u = ⟨m, by omega⟩ + 1 := hstep1
        have hadj : (cycleGraph n).Adj u (ψ (u + 1)) := by
          simpa [u, hm1] using ψ.map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one hn u)
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with _ | hprev
        · rwa [hstep2]
        · have hprev' : ψ (u + 1) = ψ ⟨m, by omega⟩ :=
            (eq_sub_iff_add_eq.mpr hprev.symm).trans (by rw [hu_prev, add_sub_cancel_right, hm])
          have hinj : u + 1 = ⟨m, by omega⟩ := ψ.injective hprev'
          exact False.elim <| htwo_ne_zero <| add_left_cancel
            (by simpa [u, hu_prev, add_assoc] using hinj :
              (⟨m, by omega⟩ : Fin n) + ((1 : Fin n) + 1) = ⟨m, by omega⟩ + 0)
  exact RelIso.ext fun x ↦ hnat x.val x.isLt

/-- Every automorphism of `SimpleGraph.cycleGraph n` (`n ≥ 3`) is either a rotation
`cycleGraphRotIso n a` or a reflection `cycleGraphReflIso n a`. -/
theorem aut_cycleGraph_eq_rot_or_refl {n : ℕ} (hn : 3 ≤ n)
    (φ : SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n) :
    (∃ a : Fin n, φ = cycleGraphRotIso n a) ∨ (∃ a : Fin n, φ = cycleGraphReflIso n a) := by
  have hnz : NeZero n := ⟨by omega⟩; let a : Fin n := φ 0
  have hadj01 : (cycleGraph n).Adj 0 1 := by simpa using TauCeti.cycleGraph_adj_add_one hn 0
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (φ.map_rel_iff.mpr hadj01) with
    hrot | hrefl
  · left; let ψ := (cycleGraphRotIso n a).symm * φ
    have hψ1 : ψ 1 = 1 := by change φ 1 - a = 1; rw [hrot, add_comm a 1, add_sub_cancel_right]
    have hψ := cycleGraph_aut_eq_one_of_fix_zero_one hn ψ (sub_self a) hψ1
    exact ⟨a, RelIso.ext fun x ↦ sub_eq_iff_eq_add.mp (DFunLike.congr_fun hψ x)⟩
  · right; let ψ := (cycleGraphReflIso n a).symm * φ
    have hψ1 : ψ 1 = 1 := by
      change a - φ 1 = 1; have ha : a = φ 1 + 1 := hrefl; rw [ha, add_sub_cancel_left]
    have hψ := cycleGraph_aut_eq_one_of_fix_zero_one hn ψ (sub_self a) hψ1
    refine ⟨a, RelIso.ext fun x ↦ ?_⟩
    have hx : a - φ x = x := DFunLike.congr_fun hψ x
    change φ x = a - x; conv_rhs => rw [← hx]
    exact (sub_sub_self a (φ x)).symm

/-- For every `n ≥ 3`, the automorphism group of `SimpleGraph.cycleGraph n` has cardinality
`2 * n`. -/
theorem card_aut_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n) = 2 * n := by
  have hnz : NeZero n := ⟨by omega⟩; have htwo_ne_zero := fin_two_ne_zero hn
  let e : (Fin n ⊕ Fin n) ≃ (SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n) :=
    Equiv.ofBijective (Sum.elim (cycleGraphRotIso n) (cycleGraphReflIso n))
      ⟨by
        rintro (a | a) (b | b) h
        · congr 1; simpa using DFunLike.congr_fun h 0
        · exfalso; have h0 : a = b := by simpa using DFunLike.congr_fun h 0
          subst h0; have h1 : (1 : Fin n) + a = a - 1 := DFunLike.congr_fun h 1
          exact htwo_ne_zero <| add_right_cancel (b := a) <| calc
            ((1 : Fin n) + 1) + a = 1 + (1 + a) := by abel
            _ = 1 + (a - 1) := by rw [h1]
            _ = 0 + a := by abel
        · exfalso; have h0 : a = b := by simpa using DFunLike.congr_fun h 0
          subst h0; have h1 : a - 1 = (1 : Fin n) + a := DFunLike.congr_fun h 1
          exact htwo_ne_zero <| add_right_cancel (b := a) <| calc
            ((1 : Fin n) + 1) + a = 1 + (1 + a) := by abel
            _ = 1 + (a - 1) := by rw [← h1]
            _ = 0 + a := by abel
        · congr 1; simpa using DFunLike.congr_fun h 0,
       fun φ ↦ (aut_cycleGraph_eq_rot_or_refl hn φ).elim
        (fun ⟨a, ha⟩ ↦ ⟨Sum.inl a, ha.symm⟩) (fun ⟨a, ha⟩ ↦ ⟨Sum.inr a, ha.symm⟩)⟩
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_fin, two_mul]

end Papers.arxiv_2108_00635
