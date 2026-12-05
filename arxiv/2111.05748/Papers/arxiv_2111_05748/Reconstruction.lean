module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, R. Raveendra Prathap, T.
   Tamizh Chelvam, "Subgroup sum graphs of finite abelian groups", arXiv:2111.05748,
   https://arxiv.org/abs/2111.05748, DOI: https://doi.org/10.1007/s00373-022-02515-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2111_05748.Structure

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Parameter Reconstruction from Subgroup Sum Graphs (Section 8)

This module formalizes Section 8 of Cameron, Prathap, and Tamizh Chelvam, characterizing which
invariants of a finite abelian group pair $(G, H)$ are determined up to graph isomorphism by
$\Gamma^+_{G,H}$ and by $\Gamma_{G,H}$, together with necessary and sufficient isomorphism
criteria and counterexamples for boundary cases.

All results are proved under standard Lean axioms.

## Main declarations

* Reconstruction from $\Gamma^+_{G,H}$: `card_eq_of_extendedSubgroupSumGraphIso`,
  `card_subgroup_eq_of_extendedSubgroupSumGraphIso`,
  `card_quotient_eq_of_extendedSubgroupSumGraphIso`,
  `twoTorsionCard_quotient_eq_of_extendedSubgroupSumGraphIso`,
  `type1CosetCount_eq_of_extendedSubgroupSumGraphIso`, `nonempty_extendedSubgroupSumGraphIso_iff`.
* Reconstruction from $\Gamma_{G,H}$: `card_eq_of_subgroupSumGraphIso`,
  `card_subgroup_eq_of_subgroupSumGraphIso`, `card_quotient_eq_of_subgroupSumGraphIso`,
  `type2CosetCount_eq_of_subgroupSumGraphIso_of_two_le`,
  `type3CosetCount_eq_of_subgroupSumGraphIso`, `type1CosetCount_eq_of_subgroupSumGraphIso`,
  `twoTorsionCard_quotient_eq_of_subgroupSumGraphIso`,
  `twoTorsionCard_subgroup_eq_of_subgroupSumGraphIso`, `twoTorsionCard_eq_of_subgroupSumGraphIso`,
  `nonempty_subgroupSumGraphIso_of_two_lt_iff`, `nonempty_subgroupSumGraphIso_of_card_eq_two_iff`.
* Errata and non-isomorphism witnesses: `quotient_twoTorsionCard_eq_not_iso_zmod6_zmod9`,
  `extendedIso_not_subgroupIso_zmod4_zmod2_prod`, `subgroupIso_twoTorsionCard_ne_zmod2_zmod4`,
  `nonIso_groups_iso_subgroupSumGraphs_zmod9`.

## Source correspondence

`main.tex` (`arXiv:2111.05748`), Section 8 (lines 342–351):
* Recovery of $|G|$, $|H|$, $|G / H|$, and $s(G / H)$ from $\Gamma^+_{G,H}$ (lines 345–347):
  `card_eq_of_extendedSubgroupSumGraphIso`, `card_subgroup_eq_of_extendedSubgroupSumGraphIso`,
  `twoTorsionCard_quotient_eq_of_extendedSubgroupSumGraphIso`,
  `nonempty_extendedSubgroupSumGraphIso_iff`.
* Recovery of $|G|$, $|H|$, $m_2$, $m_3$, $s(H)$, and $s(G)$ from $\Gamma_{G,H}$ when $3 \le |H|$
  (lines 349–351): `card_eq_of_subgroupSumGraphIso`, `card_subgroup_eq_of_subgroupSumGraphIso`,
  `type2CosetCount_eq_of_subgroupSumGraphIso_of_two_le`,
  `type3CosetCount_eq_of_subgroupSumGraphIso`,
  `twoTorsionCard_subgroup_eq_of_subgroupSumGraphIso`, `twoTorsionCard_eq_of_subgroupSumGraphIso`,
  `nonempty_subgroupSumGraphIso_of_two_lt_iff`.
* Non-determination of the group isomorphism class (line 345):
  `nonIso_groups_iso_subgroupSumGraphs_zmod9`.

## Formalization Notes

* Section 8 (lines 347–348): The literal claim that pairs $(G_1, H_1)$ and $(G_2, H_2)$ with
  $s(G_1 / H_1) = s(G_2 / H_2)$ have isomorphic subgroup sum graphs omits the standing conditions
  $|G_1| = |G_2|$ and $|H_1| = |H_2|$ (witnessed by
  `quotient_twoTorsionCard_eq_not_iso_zmod6_zmod9` on $\mathbb{Z}/6\mathbb{Z}$ and
  $\mathbb{Z}/9\mathbb{Z}$), and applies only to the extended graph $\Gamma^+_{G,H}$, not the
  ordinary graph $\Gamma_{G,H}$, even when $|G_1| = |G_2|$, $|H_1| = |H_2|$,
  $s(G_1 / H_1) = s(G_2 / H_2)$, and $1 < |H_i| < |G_i|$ (counterexample
  `extendedIso_not_subgroupIso_zmod4_zmod2_prod` on $\mathbb{Z}/4\mathbb{Z}$ vs.
  $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$).
* Section 8 (lines 349–350): When $|H| = 2$ (which satisfies $1 < |H| < |G|$ for even $|G| \ge 4$),
  `crownGraph 2` splits into $2 K_2$ and becomes indistinguishable from Type 3 components ($K_2$).
  Consequently $\Gamma_{G,H}$ determines $|G|$, $|H| = 2$, $s(H) = 2$, and $m_2$, but does not
  determine $s(G / H)$ or $s(G)$ (`subgroupIso_twoTorsionCard_ne_zmod2_zmod4` on
  $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ vs. $(\mathbb{Z}/2\mathbb{Z})^3$, and
  sharp characterization `nonempty_subgroupSumGraphIso_of_card_eq_two_iff`). For $3 \le |H|$, the
  stated reconstruction holds in full (`nonempty_subgroupSumGraphIso_of_two_lt_iff`).
-/

public section

namespace Papers.arxiv_2111_05748

open SimpleGraph

/-! ### 1. Connected-component support and neighborhood-cardinality helpers -/

section GraphInvariants

private lemma card_bool : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma card_sub_one_of_ne_zero {α : Type*} [Zero α] [Finite α] :
    Nat.card {x : α // x ≠ 0} + 1 = Nat.card α := by
  classical
  let e : {x : α // x ≠ 0} ⊕ Unit ≃ α :=
    { toFun := fun | .inl x => x.1 | .inr () => 0
      invFun := fun x ↦ if h : x = 0 then .inr () else .inl ⟨x, h⟩
      left_inv := by rintro (⟨x, hx⟩ | ⟨⟩) <;> simp_all
      right_inv := fun x ↦ by dsimp; split_ifs with h <;> [exact h.symm; rfl] }
  have h1 : Nat.card Unit = 1 := Nat.card_unique
  rw [← Nat.card_congr e, Nat.card_sum, h1]

private lemma card_sub_two_of_ne {α : Type*} [Finite α] {a b : α} (hab : a ≠ b) :
    Nat.card {x : α // x ≠ a ∧ x ≠ b} + 2 = Nat.card α := by
  classical
  let e : {x : α // x ≠ a ∧ x ≠ b} ⊕ Bool ≃ α :=
    { toFun := fun | .inl x => x.1 | .inr false => a | .inr true => b
      invFun := fun x ↦
        if ha : x = a then .inr false else if hb : x = b then .inr true else .inl ⟨x, ha, hb⟩
      left_inv := by rintro (⟨x, ha, hb⟩ | (_ | _)) <;> simp [*, hab.symm]
      right_inv := fun x ↦ by
        dsimp; split_ifs with ha hb <;> [exact ha.symm; exact hb.symm; rfl] }
  rw [← Nat.card_congr e, Nat.card_sum, card_bool]

private def neighborEquivOfIso {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (x : V) : Γ₁.neighborSet x ≃ Γ₂.neighborSet (e x) where
  toFun y := ⟨e y.1, e.map_adj_iff.mpr y.2⟩
  invFun z := ⟨e.symm z.1, e.map_adj_iff.mp (by rw [e.apply_symm_apply]; exact z.2)⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.1)
  right_inv z := Subtype.ext (e.apply_symm_apply z.1)

private lemma card_neighborSet_eq_of_iso {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (x : V) :
    Nat.card (Γ₁.neighborSet x) = Nat.card (Γ₂.neighborSet (e x)) :=
  Nat.card_congr (neighborEquivOfIso e x)

private lemma sigmaGraph_walk_fst {ι : Type*} {W : ι → Type*} (F : ∀ i, SimpleGraph (W i))
    {x y : Σ i, W i} (w : (sigmaGraph F).Walk x y) :
    ∃ h : x.1 = y.1, (F x.1).Reachable x.2 (h ▸ y.2) := by
  induction w with
  | nil => exact ⟨rfl, Reachable.refl _⟩
  | @cons u v z huv _ ih =>
    obtain ⟨huv1, hadj⟩ := (sigmaGraph_adj_iff F u v).mp huv
    obtain ⟨hvz1, hreach⟩ := ih
    rcases u with ⟨i, u₂⟩; rcases v with ⟨j, v₂⟩; rcases z with ⟨l, z₂⟩
    dsimp at huv1 hvz1 hadj hreach; subst huv1 hvz1
    exact ⟨rfl, (Adj.reachable hadj).trans hreach⟩

private lemma sigmaGraph_walk_lift {ι : Type*} {W : ι → Type*} (F : ∀ i, SimpleGraph (W i))
    (i : ι) {u v : W i} (w : (F i).Walk u v) : (sigmaGraph F).Reachable ⟨i, u⟩ ⟨i, v⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    exact (Adj.reachable ((sigmaGraph_adj_mk_mk F a b).mpr hab)).trans ih

private noncomputable def sigmaComponentEquiv {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) (hconn : ∀ i, (F i).Connected) :
    (sigmaGraph F).ConnectedComponent ≃ ι := by
  refine Equiv.ofBijective
    (ConnectedComponent.lift (fun x ↦ x.1) fun x y w _ ↦ (sigmaGraph_walk_fst F w).1) ⟨?_, ?_⟩
  · refine ConnectedComponent.ind₂ fun ⟨i, u⟩ ⟨j, v⟩ h ↦ ?_
    simp only [ConnectedComponent.lift_mk] at h; subst h
    exact ConnectedComponent.sound
      (sigmaGraph_walk_lift F i (Classical.choice ((hconn i).preconnected u v)))
  · intro i
    exact ⟨(sigmaGraph F).connectedComponentMk ⟨i, Classical.choice (hconn i).nonempty⟩, rfl⟩

private lemma sigmaComponentEquiv_mk {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) (hconn : ∀ i, (F i).Connected) (i : ι) (w : W i) :
    sigmaComponentEquiv F hconn ((sigmaGraph F).connectedComponentMk ⟨i, w⟩) = i := rfl

private lemma cast_sigma_snd {ι : Type*} {W : ι → Type*} {i : ι} {x : Σ j, W j}
    (hx : x.1 = i) {w : W i} (heq : x = ⟨i, w⟩) : cast (congrArg W hx) x.2 = w := by
  subst heq; rfl

private noncomputable def isoInducedToSigmaFiber {V ι : Type*} {Γ : SimpleGraph V}
    {W : ι → Type*} {F : ∀ i, SimpleGraph (W i)} (iso : Γ ≃g sigmaGraph F)
    (hconn : ∀ i, (F i).Connected) (c : Γ.ConnectedComponent) :
    (Γ.induce c.supp) ≃g
      F (((Iso.connectedComponentEquiv iso).trans (sigmaComponentEquiv F hconn)) c) :=
  let cσ := Iso.connectedComponentEquiv iso c
  let eσ := sigmaComponentEquiv F hconn
  have heq : ∀ x : Σ j, W j, x ∈ cσ.supp ↔ x.1 = eσ cσ := fun ⟨j, w⟩ ↦ by
    rw [ConnectedComponent.mem_supp_iff, ← eσ.apply_eq_iff_eq]
    change eσ ((sigmaGraph F).connectedComponentMk ⟨j, w⟩) = eσ cσ ↔ j = eσ cσ
    rw [sigmaComponentEquiv_mk]
  have hfst : ∀ x : c.supp, (iso x.1).1 = eσ cσ := fun x ↦
    (heq (iso x.1)).mp (ConnectedComponent.isoEquivSupp iso c x).2
  have hinj : ∀ w : W (eσ cσ), iso.symm ⟨eσ cσ, w⟩ ∈ c.supp := fun w ↦ by
    have hmem : (⟨eσ cσ, w⟩ : Σ j, W j) ∈ cσ.supp := (heq ⟨eσ cσ, w⟩).mpr rfl
    exact ((ConnectedComponent.isoEquivSupp iso c).symm ⟨⟨eσ cσ, w⟩, hmem⟩).2
  have hp : ∀ x : c.supp, (⟨_, cast (congrArg W (hfst x)) (iso x.1).2⟩ : Σ j, W j) = iso x.1 :=
    fun x ↦ Sigma.ext (hfst x).symm (cast_heq _ _)
  { toFun := fun x ↦ cast (congrArg W (hfst x)) (iso x.1).2
    invFun := fun w ↦ ⟨iso.symm ⟨eσ cσ, w⟩, hinj w⟩
    left_inv := fun x ↦ Subtype.ext <| by
      change iso.symm ⟨_, cast (congrArg W (hfst x)) (iso x.1).2⟩ = x.1
      rw [hp x, iso.symm_apply_apply]
    right_inv := fun w ↦
      cast_sigma_snd (hfst ⟨iso.symm ⟨eσ cσ, w⟩, hinj w⟩) (iso.apply_symm_apply ⟨eσ cσ, w⟩)
    map_rel_iff' := by
      intro u v
      change (F (eσ cσ)).Adj (cast (congrArg W (hfst u)) (iso u.1).2)
        (cast (congrArg W (hfst v)) (iso v.1).2) ↔ Γ.Adj u.1 v.1
      rw [← sigmaGraph_adj_mk_mk F, hp u, hp v, ← iso.map_rel_iff] }

private lemma card_supp_sigmaComponent {V ι : Type*} {Γ : SimpleGraph V}
    {W : ι → Type*} {F : ∀ i, SimpleGraph (W i)} (iso : Γ ≃g sigmaGraph F)
    (hconn : ∀ i, (F i).Connected) (c : Γ.ConnectedComponent) :
    Nat.card c.supp =
      Nat.card (W (((Iso.connectedComponentEquiv iso).trans (sigmaComponentEquiv F hconn)) c)) :=
  Nat.card_congr (isoInducedToSigmaFiber iso hconn c).toEquiv

private abbrev ExtFinIndex {G : Type*} [AddCommGroup G] (H : AddSubgroup G) : Type :=
  Fin (type1CosetCount H / 2) ⊕ Fin (twoTorsionCard (G ⧸ H))

private abbrev ExtFinFiber {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    ExtFinIndex H → Type
  | .inl _ => Fin (Nat.card H) ⊕ Fin (Nat.card H)
  | .inr _ => Fin (Nat.card H)

private def extFinFamily {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    (i : ExtFinIndex H) → SimpleGraph (ExtFinFiber H i)
  | .inl _ => completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H))
  | .inr _ => ⊤

private noncomputable def extendedToSigmaFin {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) : extendedSubgroupSumGraph G H ≃g sigmaGraph (extFinFamily H) :=
  (extendedSubgroupSumGraphFinIso H).symm.trans (sigmaGraphSumIso (extFinFamily H)).symm

private abbrev SubFinIndex {G : Type*} [AddCommGroup G] (H : AddSubgroup G) : Type :=
  (Fin (type1CosetCount H / 2) ⊕ Fin (type2CosetCount H)) ⊕ Fin (type3CosetCount H)

private abbrev SubFinFiber {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    SubFinIndex H → Type
  | .inl (.inl _) => Fin 2 × Fin (Nat.card H)
  | .inl (.inr _) => Fin (Nat.card H / 2) × Bool
  | .inr _ => (Fin ((Nat.card H - twoTorsionCard H) / 2) × Bool) ⊕ Fin (twoTorsionCard H)

private noncomputable def subFinFamily {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    (i : SubFinIndex H) → SimpleGraph (SubFinFiber H i)
  | .inl (.inl _) => crownGraph (Nat.card H)
  | .inl (.inr _) => cocktailPartyGraph (Nat.card H / 2)
  | .inr _ => type3ComponentGraph (Nat.card H) (twoTorsionCard H)

private noncomputable def subgroupToSigmaFin {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) : subgroupSumGraph G H ≃g sigmaGraph (subFinFamily H) :=
  let left := (sigmaGraphSumIso (fun c ↦ subFinFamily H (.inl c))).symm
  let top := (sigmaGraphSumIso (subFinFamily H)).symm
  (subgroupSumGraphFinIso H).symm.trans ((Iso.sumCongr left Iso.refl).trans top)

private def sigmaCast1 {V : ℕ → Type*} (F : ∀ k, SimpleGraph (V k))
    {n₁ n₂ k₁ k₂ : ℕ} (hn : n₁ = n₂) (hk : k₁ = k₂) :
    (sigmaGraph fun _ : Fin n₁ ↦ F k₁) ≃g (sigmaGraph fun _ : Fin n₂ ↦ F k₂) := by
  subst hn hk; exact Iso.refl

private def graphCast1 {V : ℕ → Type*} (F : ∀ k, SimpleGraph (V k)) {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    F k₁ ≃g F k₂ := by
  subst hk; exact Iso.refl

end GraphInvariants

/-! ### 2. Reconstructing parameters from $\Gamma^+_{G,H}$ (Section 8) -/

section ExtendedReconstruction

private lemma connected_extFinFamily {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) (i : ExtFinIndex H) :
    (extFinFamily H i).Connected := by
  have hk : 1 ≤ Nat.card H := Nat.card_pos
  rcases i with p | q <;> dsimp [extFinFamily]
  · let i₀ : Fin (Nat.card H) := ⟨0, hk⟩
    have hadj : ∀ x y, (completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H))).Adj
        (.inl x) (.inr y) := fun _ _ ↦ by simp
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨.inl i₀⟩ }
    rcases u with a | a <;> rcases v with b | b
    · exact (Adj.reachable (hadj a i₀)).trans (Adj.reachable (hadj b i₀).symm)
    · exact Adj.reachable (hadj a b)
    · exact Adj.reachable (hadj b a).symm
    · exact (Adj.reachable (hadj i₀ a).symm).trans (Adj.reachable (hadj i₀ b))
  · refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨0, hk⟩⟩ }
    by_cases h : u = v
    · subst h; exact Reachable.refl _
    · exact Adj.reachable (by simp [h])

private lemma extendedComponent_card_cases {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) (c : (extendedSubgroupSumGraph G H).ConnectedComponent) :
    Nat.card c.supp = Nat.card H ∨ Nat.card c.supp = 2 * Nat.card H := by
  have hconn := connected_extFinFamily H
  let iso := extendedToSigmaFin H
  have hcard := card_supp_sigmaComponent iso hconn c
  rcases hc : ((Iso.connectedComponentEquiv iso).trans
      (sigmaComponentEquiv (extFinFamily H) hconn)) c with p | q <;> rw [hc] at hcard
  · right; rw [hcard]; dsimp [ExtFinFiber]; rw [Nat.card_sum, Nat.card_fin]; omega
  · left; rw [hcard]; dsimp [ExtFinFiber]; rw [Nat.card_fin]

private lemma exists_extendedComponent_card_eq {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) :
    ∃ c : (extendedSubgroupSumGraph G H).ConnectedComponent, Nat.card c.supp = Nat.card H := by
  have hconn := connected_extFinFamily H
  let iso := extendedToSigmaFin H
  let eComp := (Iso.connectedComponentEquiv iso).trans (sigmaComponentEquiv (extFinFamily H) hconn)
  refine ⟨eComp.symm (.inr ⟨0, one_le_twoTorsionCard⟩), ?_⟩
  rw [card_supp_sigmaComponent iso hconn, eComp.apply_symm_apply]
  dsimp [ExtFinFiber]; rw [Nat.card_fin]

section ExtendedParams

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [Finite G₁] [Finite G₂]
  {H₁ : AddSubgroup G₁} {H₂ : AddSubgroup G₂}

omit [Finite G₁] [Finite G₂] in
/-- Section 8: An isomorphism $\Gamma^+_{G_1, H_1} \cong \Gamma^+_{G_2, H_2}$ implies
$|G_1| = |G_2|$. -/
theorem card_eq_of_extendedSubgroupSumGraphIso
    (iso : extendedSubgroupSumGraph G₁ H₁ ≃g extendedSubgroupSumGraph G₂ H₂) :
    Nat.card G₁ = Nat.card G₂ :=
  Nat.card_congr iso.toEquiv

/-- Section 8: An isomorphism $\Gamma^+_{G_1, H_1} \cong \Gamma^+_{G_2, H_2}$ unconditionally
determines $|H_1| = |H_2|$. -/
theorem card_subgroup_eq_of_extendedSubgroupSumGraphIso
    (iso : extendedSubgroupSumGraph G₁ H₁ ≃g extendedSubgroupSumGraph G₂ H₂) :
    Nat.card H₁ = Nat.card H₂ := by
  obtain ⟨c₁, hc₁⟩ := exists_extendedComponent_card_eq H₁
  obtain ⟨c₂, hc₂⟩ := exists_extendedComponent_card_eq H₂
  have hle₁ : Nat.card H₂ ≤ Nat.card H₁ := by
    have heq := Nat.card_congr (ConnectedComponent.isoEquivSupp iso c₁)
    rw [hc₁] at heq
    rcases extendedComponent_card_cases H₂ (Iso.connectedComponentEquiv iso c₁) with h | h <;> omega
  have hle₂ : Nat.card H₁ ≤ Nat.card H₂ := by
    have heq := Nat.card_congr (ConnectedComponent.isoEquivSupp iso.symm c₂)
    rw [hc₂] at heq
    rcases extendedComponent_card_cases H₁ (Iso.connectedComponentEquiv iso.symm c₂) with h | h <;>
      omega
  exact le_antisymm hle₂ hle₁

/-- Section 8: An isomorphism $\Gamma^+_{G_1, H_1} \cong \Gamma^+_{G_2, H_2}$ determines
$|G_1 / H_1| = |G_2 / H_2|$. -/
theorem card_quotient_eq_of_extendedSubgroupSumGraphIso
    (iso : extendedSubgroupSumGraph G₁ H₁ ≃g extendedSubgroupSumGraph G₂ H₂) :
    Nat.card (G₁ ⧸ H₁) = Nat.card (G₂ ⧸ H₂) := by
  have hG := card_eq_of_extendedSubgroupSumGraphIso iso
  have hH := card_subgroup_eq_of_extendedSubgroupSumGraphIso iso
  have hm₁ := card_subgroup_mul_card_quotient H₁
  have hm₂ := card_subgroup_mul_card_quotient H₂
  rw [← hG, ← hH] at hm₂
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hm₁.trans hm₂.symm)

/-- Section 8: An isomorphism $\Gamma^+_{G_1, H_1} \cong \Gamma^+_{G_2, H_2}$ determines
$s(G_1 / H_1) = s(G_2 / H_2)$. -/
theorem twoTorsionCard_quotient_eq_of_extendedSubgroupSumGraphIso
    (iso : extendedSubgroupSumGraph G₁ H₁ ≃g extendedSubgroupSumGraph G₂ H₂) :
    twoTorsionCard (G₁ ⧸ H₁) = twoTorsionCard (G₂ ⧸ H₂) := by
  have hcc : Nat.card (extendedSubgroupSumGraph G₁ H₁).ConnectedComponent =
      Nat.card (extendedSubgroupSumGraph G₂ H₂).ConnectedComponent :=
    Nat.card_congr (Iso.connectedComponentEquiv iso)
  rw [natCard_connectedComponent_extendedSubgroupSumGraph H₁,
    natCard_connectedComponent_extendedSubgroupSumGraph H₂] at hcc
  have hq := card_quotient_eq_of_extendedSubgroupSumGraphIso iso
  obtain ⟨d₁, hd₁⟩ := two_dvd_card_quotient_add_twoTorsionCard H₁
  obtain ⟨d₂, hd₂⟩ := two_dvd_card_quotient_add_twoTorsionCard H₂
  omega

/-- Section 8: An isomorphism $\Gamma^+_{G_1, H_1} \cong \Gamma^+_{G_2, H_2}$ determines
$m_1(G_1, H_1) = m_1(G_2, H_2)$. -/
theorem type1CosetCount_eq_of_extendedSubgroupSumGraphIso
    (iso : extendedSubgroupSumGraph G₁ H₁ ≃g extendedSubgroupSumGraph G₂ H₂) :
    type1CosetCount H₁ = type1CosetCount H₂ := by
  have hm₁ := type1_add_type2_add_type3 H₁
  have hm₂ := type1_add_type2_add_type3 H₂
  have hs₁ := type2_add_type3_eq_twoTorsionCard H₁
  have hs₂ := type2_add_type3_eq_twoTorsionCard H₂
  have hq := card_quotient_eq_of_extendedSubgroupSumGraphIso iso
  have hs := twoTorsionCard_quotient_eq_of_extendedSubgroupSumGraphIso iso
  omega

private noncomputable def extendedFinIsoOfParams
    (hG : Nat.card G₁ = Nat.card G₂) (hH : Nat.card H₁ = Nat.card H₂)
    (hs : twoTorsionCard (G₁ ⧸ H₁) = twoTorsionCard (G₂ ⧸ H₂)) :
    extendedSubgroupSumGraph G₁ H₁ ≃g extendedSubgroupSumGraph G₂ H₂ := by
  have hm₁ := card_subgroup_mul_card_quotient H₁
  have hm₂ := card_subgroup_mul_card_quotient H₂
  rw [← hG, ← hH] at hm₂
  have hq : Nat.card (G₁ ⧸ H₁) = Nat.card (G₂ ⧸ H₂) :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (hm₁.trans hm₂.symm)
  have ht1 : type1CosetCount H₁ = type1CosetCount H₂ := by
    have a₁ := type1_add_type2_add_type3 H₁; have a₂ := type1_add_type2_add_type3 H₂
    have b₁ := type2_add_type3_eq_twoTorsionCard H₁
    have b₂ := type2_add_type3_eq_twoTorsionCard H₂
    omega
  exact (extendedSubgroupSumGraphFinIso H₁).symm.trans
    ((Iso.sumCongr
        (sigmaCast1 (fun k ↦ completeBipartiteGraph (Fin k) (Fin k)) (congrArg (· / 2) ht1) hH)
        (sigmaCast1 (fun k ↦ (⊤ : SimpleGraph (Fin k))) hs hH)).trans
      (extendedSubgroupSumGraphFinIso H₂))

/-- Section 8 (complete characterization for $\Gamma^+_{G,H}$): Two pairs $(G_1, H_1)$ and
$(G_2, H_2)$ have isomorphic extended subgroup sum graphs iff $|G_1| = |G_2|$, $|H_1| = |H_2|$, and
$s(G_1 / H_1) = s(G_2 / H_2)$. -/
theorem nonempty_extendedSubgroupSumGraphIso_iff :
    Nonempty (extendedSubgroupSumGraph G₁ H₁ ≃g extendedSubgroupSumGraph G₂ H₂) ↔
      Nat.card G₁ = Nat.card G₂ ∧ Nat.card H₁ = Nat.card H₂ ∧
        twoTorsionCard (G₁ ⧸ H₁) = twoTorsionCard (G₂ ⧸ H₂) := by
  constructor
  · rintro ⟨iso⟩
    exact ⟨card_eq_of_extendedSubgroupSumGraphIso iso,
      card_subgroup_eq_of_extendedSubgroupSumGraphIso iso,
      twoTorsionCard_quotient_eq_of_extendedSubgroupSumGraphIso iso⟩
  · rintro ⟨hG, hH, hs⟩
    exact ⟨extendedFinIsoOfParams hG hH hs⟩

end ExtendedParams

end ExtendedReconstruction

/-! ### 3. Reconstructing parameters from $\Gamma_{G,H}$ (Section 8) -/

section SubgroupReconstruction

private lemma card_neighborSet_subgroupSumGraph_eq_sub_two {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) {x : G} (hx1 : x + x ∈ H) (hx2 : x + x ≠ 0) :
    Nat.card ((subgroupSumGraph G H).neighborSet x) = Nat.card H - 2 := by
  classical
  have heq : (subgroupSumGraph G H).neighborSet x ≃ {h : H // h.1 ≠ 0 ∧ h.1 ≠ x + x} :=
    { toFun := fun ⟨y, hy⟩ ↦ by
        rw [SimpleGraph.mem_neighborSet, subgroupSumGraph_adj] at hy
        exact ⟨⟨x + y, hy.2.1⟩, hy.2.2, fun h ↦ hy.1 (add_left_cancel h.symm)⟩
      invFun := fun ⟨⟨h, hh⟩, h0, hx2'⟩ ↦ ⟨h - x, by
        rw [SimpleGraph.mem_neighborSet, subgroupSumGraph_adj]
        refine ⟨fun hsub ↦ hx2' (eq_sub_iff_add_eq.mp hsub).symm,
          by simpa [add_sub_cancel] using hh, by simpa [add_sub_cancel] using h0⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext; simp }
  have hc := card_sub_two_of_ne (α := H) (a := 0) (b := ⟨x + x, hx1⟩)
    (fun h ↦ hx2 (congrArg Subtype.val h).symm)
  have hneq : (fun h : H ↦ h.1 ≠ 0 ∧ h.1 ≠ x + x) =
      (fun h : H ↦ h ≠ 0 ∧ h ≠ ⟨x + x, hx1⟩) :=
    funext fun h ↦ propext (and_congr (not_congr (@Subtype.ext_iff _ _ h 0).symm)
      (not_congr (@Subtype.ext_iff _ _ h ⟨x + x, hx1⟩).symm))
  rw [Nat.card_congr heq, hneq]; omega

private lemma card_neighborSet_subgroupSumGraph_eq_sub_one {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) {x : G} (hx : ¬ (x + x ∈ H ∧ x + x ≠ 0)) :
    Nat.card ((subgroupSumGraph G H).neighborSet x) = Nat.card H - 1 := by
  classical
  have heq : (subgroupSumGraph G H).neighborSet x ≃ {h : H // h.1 ≠ 0} :=
    { toFun := fun ⟨y, hy⟩ ↦ by
        rw [SimpleGraph.mem_neighborSet, subgroupSumGraph_adj] at hy
        exact ⟨⟨x + y, hy.2.1⟩, hy.2.2⟩
      invFun := fun ⟨⟨h, hh⟩, h0⟩ ↦ ⟨h - x, by
        rw [SimpleGraph.mem_neighborSet, subgroupSumGraph_adj]
        refine ⟨fun hsub ↦ hx ⟨(eq_sub_iff_add_eq.mp hsub).symm ▸ hh,
            (eq_sub_iff_add_eq.mp hsub).symm ▸ h0⟩,
          by simpa [add_sub_cancel] using hh, by simpa [add_sub_cancel] using h0⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext; simp }
  have hc := card_sub_one_of_ne_zero (α := H)
  have hneq : (fun h : H ↦ h.1 ≠ 0) = (fun h : H ↦ h ≠ 0) :=
    funext fun h ↦ propext (not_congr (@Subtype.ext_iff _ _ h 0).symm)
  rw [Nat.card_congr heq, hneq]; omega

private lemma card_neighborSet_subgroupSumGraph_zero {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) :
    Nat.card ((subgroupSumGraph G H).neighborSet 0) = Nat.card H - 1 :=
  card_neighborSet_subgroupSumGraph_eq_sub_one H (by simp)

private lemma card_neighborSet_subgroupSumGraph_le {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) (x : G) :
    Nat.card ((subgroupSumGraph G H).neighborSet x) ≤ Nat.card H - 1 := by
  by_cases hx : x + x ∈ H ∧ x + x ≠ 0
  · rw [card_neighborSet_subgroupSumGraph_eq_sub_two H hx.1 hx.2]; omega
  · rw [card_neighborSet_subgroupSumGraph_eq_sub_one H hx]

private lemma twoTorsionCard_eq_two_of_card_eq_two {H : Type*} [AddCommGroup H] [Finite H]
    (hk : Nat.card H = 2) : twoTorsionCard H = 2 := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have hnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨h₀, hh₀⟩ := exists_ne (0 : H)
  let S : Finset H := {0, h₀}
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S
    (by rw [Finset.card_pair hh₀.symm, ← Nat.card_eq_fintype_card, hk])
  have hall : ∀ h : H, h = 0 ∨ h = h₀ := fun h ↦ by
    have hm : h ∈ S := huniv ▸ Finset.mem_univ h; simpa [S] using hm
  have hadd : h₀ + h₀ = 0 := by
    rcases hall (h₀ + h₀) with h0 | h0
    · exact h0
    · exact absurd (add_right_cancel (b := h₀) (by simpa using h0 : h₀ + h₀ = 0 + h₀)) hh₀
  have htop : twoTorsionSubgroup H = ⊤ := by
    rw [eq_top_iff]; intro h _
    rw [mem_twoTorsionSubgroup_iff, two_zsmul]
    rcases hall h with rfl | rfl <;> [exact add_zero 0; exact hadd]
  rw [twoTorsionCard_def, htop, AddSubgroup.card_top, hk]

private lemma card_neighborSet_subgroupSumGraph_eq_zero_iff {G : Type*} [AddCommGroup G]
    [Finite G] {H : AddSubgroup G} (hk : Nat.card H = 2) (x : G) :
    Nat.card ((subgroupSumGraph G H).neighborSet x) = 0 ↔ IsType2Coset H (x : G ⧸ H) := by
  have h2s : twoTorsionCard H = 2 := twoTorsionCard_eq_two_of_card_eq_two hk
  constructor
  · intro h
    have hx : x + x ∈ H ∧ x + x ≠ 0 := by
      by_contra hnot
      rw [card_neighborSet_subgroupSumGraph_eq_sub_one H hnot, hk] at h; omega
    refine (isType2Coset_def H _).mpr
      ⟨by rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, two_zsmul]; exact hx.1,
        fun ⟨y, hyx, hy2⟩ ↦ ?_⟩
    have h3 : IsType3Coset H (x : G ⧸ H) := (isType3Coset_iff H).mpr ⟨y, hyx, hy2⟩
    have hnt : Nat.card {z : G // (z : G ⧸ H) = (x : G ⧸ H) ∧ (2 : ℤ) • z = 0} = 2 := by
      have heq : {z : G // (z : G ⧸ H) = (x : G ⧸ H) ∧ (2 : ℤ) • z = 0} ≃
          {z : twoTorsionSubgroup G // (z.1 : G ⧸ H) = (x : G ⧸ H)} :=
        { toFun := fun z ↦ ⟨⟨z.1, mem_twoTorsionSubgroup_iff.mpr z.2.2⟩, z.2.1⟩
          invFun := fun z ↦ ⟨z.1.1, z.2, mem_twoTorsionSubgroup_iff.mp z.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq]
      classical
      simp only [natCard_twoTorsion_in_coset H (x : G ⧸ H), h3, ↓reduceIte, h2s]
    let f : {z : G // (z : G ⧸ H) = (x : G ⧸ H) ∧ (2 : ℤ) • z = 0} →
        {z : G // (z : G ⧸ H) = (x : G ⧸ H)} := fun z ↦ ⟨z.1, z.2.1⟩
    let e := (Finite.equivFinOfCardEq hnt).trans
      (Finite.equivFinOfCardEq (by rw [natCard_coset H (x : G ⧸ H), hk])).symm
    have hsurj : Function.Surjective f :=
      (Finite.injective_iff_surjective_of_equiv e).mp fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Subtype.ext (congrArg (Subtype.val : {z : G // (z : G ⧸ H) = (x : G ⧸ H)} → G) h)
    obtain ⟨⟨z, _, hz2⟩, hz⟩ := hsurj ⟨x, rfl⟩
    have hxz : z = x := congrArg Subtype.val hz
    rw [two_zsmul] at hz2; exact hx.2 (hxz ▸ hz2)
  · intro h2
    have hxH : x + x ∈ H := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add, ← two_zsmul]
      exact ((isType2Coset_def H _).mp h2).1
    have hx0 : x + x ≠ 0 := fun h0 ↦ ((isType2Coset_iff H).mp h2).2 x rfl (by rwa [two_zsmul])
    rw [card_neighborSet_subgroupSumGraph_eq_sub_two H hxH hx0, hk]

private lemma card_isolated_of_card_eq_two {G : Type*} [AddCommGroup G] [Finite G]
    {H : AddSubgroup G} (hk : Nat.card H = 2) :
    Nat.card {x : G // Nat.card ((subgroupSumGraph G H).neighborSet x) = 0} =
      2 * type2CosetCount H := by
  have e1 : {x : G // Nat.card ((subgroupSumGraph G H).neighborSet x) = 0} ≃
      Σ q : {q : G ⧸ H // IsType2Coset H q}, {x : G // (x : G ⧸ H) = q.1} :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨⟨(x : G ⧸ H), (card_neighborSet_subgroupSumGraph_eq_zero_iff hk x).mp hx⟩, ⟨x, rfl⟩⟩
      invFun := fun ⟨q, ⟨x, hxq⟩⟩ ↦
        ⟨x, (card_neighborSet_subgroupSumGraph_eq_zero_iff hk x).mpr (hxq ▸ q.2)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
  classical
  have _ : Fintype {q : G ⧸ H // IsType2Coset H q} := Fintype.ofFinite _
  have _ : ∀ q : {q : G ⧸ H // IsType2Coset H q},
      Fintype {x : G // (x : G ⧸ H) = q.1} := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_congr e1, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card.symm, natCard_coset, hk, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, type2CosetCount_def]
  ring

private lemma connected_subFinFamily {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) (hk : 3 ≤ Nat.card H) (i : SubFinIndex H) :
    (subFinFamily H i).Connected := by
  have h01' : (0 : Fin 2) ≠ 1 := by decide
  have h10' : (1 : Fin 2) ≠ 0 := by decide
  rcases i with (p | q2) | q3
  · let i₀ : Fin (Nat.card H) := ⟨0, by omega⟩
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨(0, i₀)⟩ }
    have h0 : ∀ w : Fin 2 × Fin (Nat.card H), (crownGraph (Nat.card H)).Reachable (0, i₀) w := by
      rintro ⟨b, j⟩; fin_cases b
      · by_cases hj : j = i₀
        · subst hj; exact Reachable.refl _
        · have hlt : ({i₀, j} : Finset (Fin (Nat.card H))).card <
              (Finset.univ : Finset (Fin (Nat.card H))).card := by
            have := Finset.card_le_two (a := i₀) (b := j)
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          exact (Adj.reachable (v := ((1, m) : Fin 2 × Fin (Nat.card H)))
              (crownGraph_adj.mpr ⟨h01', Ne.symm hm.1⟩)).trans
            (Adj.reachable (crownGraph_adj.mpr ⟨h10', hm.2⟩))
      · by_cases hj : j = i₀
        · subst hj
          let i₁ : Fin (Nat.card H) := ⟨1, by omega⟩; let i₂ : Fin (Nat.card H) := ⟨2, hk⟩
          have h01 : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i₀, i₁]; decide)
          have h12 : i₁ ≠ i₂ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i₁, i₂]; decide)
          have h20 : i₂ ≠ i₀ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i₂, i₀]; decide)
          exact ((Adj.reachable (v := ((1, i₁) : Fin 2 × Fin (Nat.card H)))
              (crownGraph_adj.mpr ⟨h01', h01⟩)).trans
            (Adj.reachable (v := ((0, i₂) : Fin 2 × Fin (Nat.card H)))
              (crownGraph_adj.mpr ⟨h10', h12⟩))).trans
            (Adj.reachable (crownGraph_adj.mpr ⟨h01', h20⟩))
        · exact Adj.reachable (crownGraph_adj.mpr ⟨h01', Ne.symm hj⟩)
    exact (h0 u).symm.trans (h0 v)
  · obtain ⟨t, ht⟩ := two_dvd_card_of_pos_type2CosetCount H (Fin.pos q2)
    have hd : 2 ≤ Nat.card H / 2 := by omega
    let i₀ : Fin (Nat.card H / 2) := ⟨0, by omega⟩; let i₁ : Fin (Nat.card H / 2) := ⟨1, hd⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i₀, i₁]; decide)
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨(i₀, false)⟩ }
    have h0 : ∀ w, (cocktailPartyGraph (Nat.card H / 2)).Reachable (i₀, false) w := by
      rintro ⟨i, b⟩; by_cases hi : i = i₀
      · subst hi; cases b
        · exact Reachable.refl _
        · exact (Adj.reachable (v := ((i₁, false) : Fin (Nat.card H / 2) × Bool))
              (cocktailPartyGraph_adj.mpr h01)).trans
            (Adj.reachable (cocktailPartyGraph_adj.mpr h01.symm))
      · exact Adj.reachable (cocktailPartyGraph_adj.mpr (Ne.symm hi))
    exact (h0 u).symm.trans (h0 v)
  · have hs : 1 ≤ twoTorsionCard H := one_le_twoTorsionCard
    let v₀ : (Fin ((Nat.card H - twoTorsionCard H) / 2) × Bool) ⊕ Fin (twoTorsionCard H) :=
      .inr ⟨0, hs⟩
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨v₀⟩ }
    have h0 : ∀ w, (type3ComponentGraph (Nat.card H) (twoTorsionCard H)).Reachable w v₀ := by
      rintro (p | j)
      · exact Adj.reachable (type3ComponentGraph_adj_inl_inr _ _ p _)
      · by_cases hj : j = ⟨0, hs⟩
        · subst hj; exact Reachable.refl _
        · exact Adj.reachable ((type3ComponentGraph_adj_inr _ _ j ⟨0, hs⟩).mpr hj)
    exact (h0 u).trans (h0 v).symm

private lemma card_fin_ne_zero {n : ℕ} (a : Fin n) : Nat.card {i : Fin n // i ≠ a} + 1 = n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact a.elim0
  let a₀ : Fin n := ⟨0, hpos⟩; let sw := Equiv.swap a a₀
  have heq : {i : Fin n // i ≠ a} ≃ {i : Fin n // i ≠ a₀} :=
    { toFun := fun ⟨i, hi⟩ ↦
        ⟨sw i, fun h ↦ hi (sw.injective (h.trans (Equiv.swap_apply_left a a₀).symm))⟩
      invFun := fun ⟨j, hj⟩ ↦
        ⟨sw j, fun h ↦ hj (sw.injective (h.trans (Equiv.swap_apply_right a a₀).symm))⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (Equiv.swap_apply_self a a₀ i)
      right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (Equiv.swap_apply_self a a₀ j) }
  have hc := @card_sub_one_of_ne_zero (Fin n) ⟨a₀⟩ _
  rw [Nat.card_congr heq]; simpa [Nat.card_fin] using hc

private lemma card_cocktailParty_neighborSet {d : ℕ} (w : Fin d × Bool) :
    Nat.card ((cocktailPartyGraph d).neighborSet w) = 2 * d - 2 := by
  have heq : (cocktailPartyGraph d).neighborSet w ≃ {i : Fin d // i ≠ w.1} × Bool :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨⟨u.1, fun h ↦ cocktailPartyGraph_adj.mp hu h.symm⟩, u.2⟩
      invFun := fun ⟨⟨i, hi⟩, b⟩ ↦ ⟨(i, b), cocktailPartyGraph_adj.mpr fun h ↦ hi h.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hc := card_fin_ne_zero w.1
  rw [Nat.card_congr heq, Nat.card_prod, card_bool]; omega

private lemma card_type3_neighborSet {k s : ℕ} (hk : s ≤ k) (hdvd : 2 ∣ k - s)
    (w : (Fin ((k - s) / 2) × Bool) ⊕ Fin s) :
    Nat.card ((type3ComponentGraph k s).neighborSet w) =
      match w with | .inl _ => k - 2 | .inr _ => k - 1 := by
  obtain ⟨t, ht⟩ := hdvd
  rcases w with ⟨a, b⟩ | j
  · have hlt : 2 ≤ k - s := by have := a.2; omega
    have heq : (type3ComponentGraph k s).neighborSet (.inl (a, b)) ≃
        ({i : Fin ((k - s) / 2) // i ≠ a} × Bool) ⊕ Fin s :=
      { toFun := fun
          | ⟨.inl (i, b'), hi⟩ => .inl (⟨i, fun h ↦
              ((type3ComponentGraph_adj_inl k s _ _).mp hi) h.symm⟩, b')
          | ⟨.inr j', _⟩ => .inr j'
        invFun := fun
          | .inl (⟨i, hi⟩, b') => ⟨.inl (i, b'),
              (type3ComponentGraph_adj_inl k s _ _).mpr fun h ↦ hi h.symm⟩
          | .inr j' => ⟨.inr j', type3ComponentGraph_adj_inl_inr k s _ _⟩
        left_inv := by rintro (⟨⟨_, _⟩, _⟩ | ⟨_, _⟩) <;> rfl
        right_inv := by rintro (⟨⟨_, _⟩, _⟩ | _) <;> rfl }
    have hc := card_fin_ne_zero a
    rw [Nat.card_congr heq, Nat.card_sum, Nat.card_prod, card_bool, Nat.card_fin]
    dsimp only; omega
  · have h1s : 1 ≤ s := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact j.elim0
    have heq : (type3ComponentGraph k s).neighborSet (.inr j) ≃
        (Fin ((k - s) / 2) × Bool) ⊕ {j' : Fin s // j' ≠ j} :=
      { toFun := fun
          | ⟨.inl p, _⟩ => .inl p
          | ⟨.inr j', hj⟩ => .inr ⟨j', ((type3ComponentGraph_adj_inr k s _ _).mp hj).symm⟩
        invFun := fun
          | .inl p => ⟨.inl p, type3ComponentGraph_adj_inr_inl k s _ _⟩
          | .inr ⟨j', hj⟩ => ⟨.inr j', (type3ComponentGraph_adj_inr k s _ _).mpr hj.symm⟩
        left_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
        right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl }
    have hc := card_fin_ne_zero j
    rw [Nat.card_congr heq, Nat.card_sum, Nat.card_prod, Nat.card_fin, card_bool]
    dsimp only; omega

private lemma subgroupComponent_invariants {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) (hk : 3 ≤ Nat.card H)
    (c : (subgroupSumGraph G H).ConnectedComponent) :
    let iso := subgroupToSigmaFin H
    let eComp := (Iso.connectedComponentEquiv iso).trans
      (sigmaComponentEquiv (subFinFamily H) (connected_subFinFamily H hk))
    let fd := Nat.card {x : c.supp //
      Nat.card ((subgroupSumGraph G H).neighborSet x.1) = Nat.card H - 1}
    match eComp c with
    | .inl (.inl _) => Nat.card c.supp = 2 * Nat.card H
    | .inl (.inr _) => Nat.card c.supp = Nat.card H ∧ fd = 0
    | .inr _ => Nat.card c.supp = Nat.card H ∧ fd = twoTorsionCard H := by
  intro iso eComp fd
  have hconn := connected_subFinFamily H hk
  have hcard := card_supp_sigmaComponent iso hconn c
  have hfiberIso := isoInducedToSigmaFiber iso hconn c
  let k := Nat.card H
  have heq_deg : {x : c.supp // Nat.card ((subgroupSumGraph G H).neighborSet x.1) = k - 1} ≃
      {w : SubFinFiber H (eComp c) //
        Nat.card ((subFinFamily H (eComp c)).neighborSet w) = k - 1} := by
    have hmatch : ∀ x : c.supp,
        Nat.card ((subgroupSumGraph G H).neighborSet x.1) =
          Nat.card ((subFinFamily H (eComp c)).neighborSet (hfiberIso x)) := fun x ↦ by
      have h1 : Nat.card ((subgroupSumGraph G H).neighborSet x.1) =
          Nat.card (((subgroupSumGraph G H).induce c.supp).neighborSet x) :=
        Nat.card_congr
          { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, ConnectedComponent.mem_supp_of_adj_mem_supp c x.2 hy⟩, hy⟩
            invFun := fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact h1.trans (card_neighborSet_eq_of_iso hfiberIso x)
    refine
      { toFun := fun ⟨x, hx⟩ ↦ ⟨hfiberIso x, (hmatch x).symm.trans hx⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨hfiberIso.symm w, by
          have := hmatch (hfiberIso.symm w); rw [hfiberIso.apply_symm_apply] at this
          exact this.trans hw⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (hfiberIso.symm_apply_apply x)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hfiberIso.apply_symm_apply w) }
  rcases hc : eComp c with (p | q2) | q3
  · rw [hcard, hc]; dsimp [SubFinFiber]; rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  · obtain ⟨t, ht⟩ := two_dvd_card_of_pos_type2CosetCount H (Fin.pos q2)
    refine ⟨?_, ?_⟩
    · rw [hcard, hc]; dsimp [SubFinFiber]; rw [Nat.card_prod, Nat.card_fin, card_bool]; omega
    · change Nat.card {x : c.supp //
          Nat.card ((subgroupSumGraph G H).neighborSet x.1) = k - 1} = 0
      revert heq_deg; rw [hc]; intro heq_deg; rw [Nat.card_congr heq_deg]
      suffices hempty : IsEmpty {w : SubFinFiber H (.inl (.inr q2)) //
          Nat.card ((subFinFamily H (.inl (.inr q2))).neighborSet w) = k - 1} from
        Nat.card_of_isEmpty
      refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
      change Nat.card ((cocktailPartyGraph (Nat.card H / 2)).neighborSet w) = k - 1 at hw
      rw [card_cocktailParty_neighborSet (d := Nat.card H / 2) w] at hw; omega
  · have hsle : twoTorsionCard H ≤ k := twoTorsionCard_le_card H
    obtain ⟨t, ht⟩ := two_dvd_card_sub_twoTorsionCard H
    have hdvd : 2 ∣ k - twoTorsionCard H := ⟨t, ht⟩
    refine ⟨?_, ?_⟩
    · rw [hcard, hc]; dsimp [SubFinFiber]
      rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin, card_bool]; omega
    · change Nat.card {x : c.supp //
          Nat.card ((subgroupSumGraph G H).neighborSet x.1) = k - 1} = twoTorsionCard H
      revert heq_deg; rw [hc]; intro heq_deg; rw [Nat.card_congr heq_deg]
      have himp : ∀ p, Nat.card ((type3ComponentGraph k (twoTorsionCard H)).neighborSet (.inl p)) ≠
          k - 1 := fun p hw ↦ by
        rw [card_type3_neighborSet hsle hdvd (.inl p)] at hw; dsimp only at hw; omega
      have hbi : {w : SubFinFiber H (.inr q3) //
          Nat.card ((subFinFamily H (.inr q3)).neighborSet w) = k - 1} ≃
          Fin (twoTorsionCard H) :=
        { toFun := fun | ⟨.inl p, hw⟩ => absurd hw (himp p) | ⟨.inr j, _⟩ => j
          invFun := fun j ↦ ⟨.inr j, card_type3_neighborSet hsle hdvd (.inr j)⟩
          left_inv := fun | ⟨.inl p, hw⟩ => absurd hw (himp p) | ⟨.inr _, _⟩ => rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr hbi, Nat.card_fin]

section SubgroupParams

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [Finite G₁] [Finite G₂]
  {H₁ : AddSubgroup G₁} {H₂ : AddSubgroup G₂}

omit [Finite G₁] [Finite G₂] in
/-- Section 8: An isomorphism $\Gamma_{G_1, H_1} \cong \Gamma_{G_2, H_2}$ implies
$|G_1| = |G_2|$. -/
theorem card_eq_of_subgroupSumGraphIso
    (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) :
    Nat.card G₁ = Nat.card G₂ :=
  Nat.card_congr iso.toEquiv

/-- Section 8: An isomorphism $\Gamma_{G_1, H_1} \cong \Gamma_{G_2, H_2}$ unconditionally
determines $|H_1| = |H_2|$. -/
theorem card_subgroup_eq_of_subgroupSumGraphIso
    (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) :
    Nat.card H₁ = Nat.card H₂ := by
  have h1 := card_neighborSet_subgroupSumGraph_zero H₁
  have h2 := card_neighborSet_subgroupSumGraph_zero H₂
  have hle1 : Nat.card H₁ - 1 ≤ Nat.card H₂ - 1 := by
    rw [← h1, card_neighborSet_eq_of_iso iso 0]; exact card_neighborSet_subgroupSumGraph_le H₂ _
  have hle2 : Nat.card H₂ - 1 ≤ Nat.card H₁ - 1 := by
    rw [← h2, card_neighborSet_eq_of_iso iso.symm 0]
    exact card_neighborSet_subgroupSumGraph_le H₁ _
  have hp₁ : 1 ≤ Nat.card H₁ := Nat.card_pos; have hp₂ : 1 ≤ Nat.card H₂ := Nat.card_pos
  omega

/-- Section 8: An isomorphism $\Gamma_{G_1, H_1} \cong \Gamma_{G_2, H_2}$ determines
$|G_1 / H_1| = |G_2 / H_2|$. -/
theorem card_quotient_eq_of_subgroupSumGraphIso
    (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) :
    Nat.card (G₁ ⧸ H₁) = Nat.card (G₂ ⧸ H₂) := by
  have hG := card_eq_of_subgroupSumGraphIso iso
  have hH := card_subgroup_eq_of_subgroupSumGraphIso iso
  have hm₁ := card_subgroup_mul_card_quotient H₁; have hm₂ := card_subgroup_mul_card_quotient H₂
  rw [← hG, ← hH] at hm₂
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hm₁.trans hm₂.symm)

omit [Finite G₁] [Finite G₂] in
private lemma comp_equiv_of_iso_pred
    (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂)
    (P₁ : (subgroupSumGraph G₁ H₁).ConnectedComponent → Prop)
    (P₂ : (subgroupSumGraph G₂ H₂).ConnectedComponent → Prop)
    (hpres : ∀ c, P₁ c ↔ P₂ (Iso.connectedComponentEquiv iso c)) :
    Nat.card {c // P₁ c} = Nat.card {c // P₂ c} :=
  Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦ ⟨Iso.connectedComponentEquiv iso c, (hpres c).mp hc⟩
      invFun := fun ⟨c, hc⟩ ↦
        ⟨(Iso.connectedComponentEquiv iso).symm c, by rw [hpres]; simpa using hc⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext ((Iso.connectedComponentEquiv iso).symm_apply_apply c)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext ((Iso.connectedComponentEquiv iso).apply_symm_apply c) }

omit [Finite G₁] [Finite G₂] in
private lemma comp_fullDeg_congr (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂)
    (k : ℕ) (c : (subgroupSumGraph G₁ H₁).ConnectedComponent) :
    Nat.card {x : c.supp // Nat.card ((subgroupSumGraph G₁ H₁).neighborSet x.1) = k - 1} =
      Nat.card {y : (Iso.connectedComponentEquiv iso c).supp //
        Nat.card ((subgroupSumGraph G₂ H₂).neighborSet y.1) = k - 1} :=
  Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨ConnectedComponent.isoEquivSupp iso c x, by
        change Nat.card ((subgroupSumGraph G₂ H₂).neighborSet (iso x.1)) = k - 1
        rwa [← card_neighborSet_eq_of_iso iso x.1]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(ConnectedComponent.isoEquivSupp iso c).symm y, by
        change Nat.card ((subgroupSumGraph G₁ H₁).neighborSet (iso.symm y.1)) = k - 1
        rwa [← card_neighborSet_eq_of_iso iso.symm y.1]⟩
      left_inv := fun ⟨x, _⟩ ↦
        Subtype.ext ((ConnectedComponent.isoEquivSupp iso c).symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦
        Subtype.ext ((ConnectedComponent.isoEquivSupp iso c).apply_symm_apply y) }

private lemma card_subtype_of_equiv_inj {C ι : Type*} (P : C → Prop) (e : C ≃ ι) {m : ℕ}
    (f : Fin m → ι) (hf : Function.Injective f) (hiff : ∀ c, P c ↔ ∃ i, e c = f i) :
    Nat.card {c // P c} = m := by
  classical
  let eqv : {c // P c} ≃ Fin m :=
    { toFun := fun ⟨c, hc⟩ ↦ Classical.choose ((hiff c).mp hc)
      invFun := fun i ↦ ⟨e.symm (f i), (hiff _).mpr ⟨i, e.apply_symm_apply (f i)⟩⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext (e.injective <| by
        rw [e.apply_symm_apply, ← Classical.choose_spec ((hiff c).mp hc)])
      right_inv := fun i ↦ by
        have hs := Classical.choose_spec
          ((hiff (e.symm (f i))).mp ((hiff _).mpr ⟨i, e.apply_symm_apply (f i)⟩))
        exact hf (((e.apply_symm_apply (f i)).symm.trans hs).symm) }
  rw [Nat.card_congr eqv, Nat.card_fin]

private lemma card_type2_comp {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)
    (hk : 3 ≤ Nat.card H) :
    Nat.card {c : (subgroupSumGraph G H).ConnectedComponent //
      Nat.card c.supp = Nat.card H ∧
        Nat.card {x : c.supp //
          Nat.card ((subgroupSumGraph G H).neighborSet x.1) = Nat.card H - 1} = 0} =
      type2CosetCount H := by
  let eC := (Iso.connectedComponentEquiv (subgroupToSigmaFin H)).trans
    (sigmaComponentEquiv (subFinFamily H) (connected_subFinFamily H hk))
  have hs1 : 1 ≤ twoTorsionCard H := one_le_twoTorsionCard
  refine card_subtype_of_equiv_inj _ eC (fun q2 ↦ .inl (.inr q2))
    (fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)) fun c ↦ ?_
  have hinv := subgroupComponent_invariants H hk c
  dsimp only at hinv; change (match eC c with | _ => _) at hinv
  rcases hc : eC c with (p | q2) | q3 <;> rw [hc] at hinv
  · exact ⟨fun ⟨h1, _⟩ ↦ by omega, fun ⟨_, hq⟩ ↦ by cases hq⟩
  · exact ⟨fun _ ↦ ⟨q2, rfl⟩, fun _ ↦ hinv⟩
  · exact ⟨fun ⟨_, h2⟩ ↦ by omega, fun ⟨_, hq⟩ ↦ by cases hq⟩

private lemma card_type3_comp {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)
    (hk : 3 ≤ Nat.card H) :
    Nat.card {c : (subgroupSumGraph G H).ConnectedComponent //
      Nat.card c.supp = Nat.card H ∧
        0 < Nat.card {x : c.supp //
          Nat.card ((subgroupSumGraph G H).neighborSet x.1) = Nat.card H - 1}} =
      type3CosetCount H := by
  let eC := (Iso.connectedComponentEquiv (subgroupToSigmaFin H)).trans
    (sigmaComponentEquiv (subFinFamily H) (connected_subFinFamily H hk))
  have hs1 : 1 ≤ twoTorsionCard H := one_le_twoTorsionCard
  refine card_subtype_of_equiv_inj _ eC Sum.inr (fun _ _ h ↦ Sum.inr.inj h) fun c ↦ ?_
  have hinv := subgroupComponent_invariants H hk c
  dsimp only at hinv; change (match eC c with | _ => _) at hinv
  rcases hc : eC c with (p | q2) | q3 <;> rw [hc] at hinv
  · exact ⟨fun ⟨h1, _⟩ ↦ by omega, fun ⟨_, hq⟩ ↦ by cases hq⟩
  · exact ⟨fun ⟨_, h2⟩ ↦ by omega, fun ⟨_, hq⟩ ↦ by cases hq⟩
  · exact ⟨fun _ ↦ ⟨q3, rfl⟩, fun _ ↦ ⟨hinv.1, by omega⟩⟩

/-- Section 8: For any $2 \le |H_1|$ ($H_1 \ne \{0\}$), an isomorphism
$\Gamma_{G_1, H_1} \cong \Gamma_{G_2, H_2}$ determines $m_2(G_1, H_1) = m_2(G_2, H_2)$. -/
theorem type2CosetCount_eq_of_subgroupSumGraphIso_of_two_le
    (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) (hk : 2 ≤ Nat.card H₁) :
    type2CosetCount H₁ = type2CosetCount H₂ := by
  have hH : Nat.card H₁ = Nat.card H₂ := card_subgroup_eq_of_subgroupSumGraphIso iso
  rcases eq_or_lt_of_le hk with h2 | hk3
  · have h2' : Nat.card H₂ = 2 := by omega
    have heS : {x : G₁ // Nat.card ((subgroupSumGraph G₁ H₁).neighborSet x) = 0} ≃
        {y : G₂ // Nat.card ((subgroupSumGraph G₂ H₂).neighborSet y) = 0} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨iso x, by rwa [← card_neighborSet_eq_of_iso iso x]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨iso.symm y, by rwa [← card_neighborSet_eq_of_iso iso.symm y]⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (iso.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (iso.apply_symm_apply y) }
    have hc := Nat.card_congr heS
    rw [card_isolated_of_card_eq_two h2.symm, card_isolated_of_card_eq_two h2'] at hc
    omega
  · have hk3' : 3 ≤ Nat.card H₂ := by omega
    rw [← card_type2_comp H₁ hk3, ← card_type2_comp H₂ hk3']
    refine comp_equiv_of_iso_pred iso _ _ fun c ↦ ?_
    have hsupp := Nat.card_congr (ConnectedComponent.isoEquivSupp iso c)
    have hdeg := comp_fullDeg_congr iso (Nat.card H₁) c
    rw [hH] at hdeg
    simp only [hsupp, hH, hdeg]

/-- Section 8: For $3 \le |H_1|$, an isomorphism $\Gamma_{G_1, H_1} \cong \Gamma_{G_2, H_2}$
determines $m_3(G_1, H_1) = m_3(G_2, H_2)$. -/
theorem type3CosetCount_eq_of_subgroupSumGraphIso
    (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) (hk : 3 ≤ Nat.card H₁) :
    type3CosetCount H₁ = type3CosetCount H₂ := by
  have hH : Nat.card H₁ = Nat.card H₂ := card_subgroup_eq_of_subgroupSumGraphIso iso
  have hk3' : 3 ≤ Nat.card H₂ := by omega
  rw [← card_type3_comp H₁ hk, ← card_type3_comp H₂ hk3']
  refine comp_equiv_of_iso_pred iso _ _ fun c ↦ ?_
  have hsupp := Nat.card_congr (ConnectedComponent.isoEquivSupp iso c)
  have hdeg := comp_fullDeg_congr iso (Nat.card H₁) c
  rw [hH] at hdeg
  simp only [hsupp, hH, hdeg]

/-- Section 8: For $3 \le |H_1|$, an isomorphism $\Gamma_{G_1, H_1} \cong \Gamma_{G_2, H_2}$
determines $m_1(G_1, H_1) = m_1(G_2, H_2)$. -/
theorem type1CosetCount_eq_of_subgroupSumGraphIso
    (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) (hk : 3 ≤ Nat.card H₁) :
    type1CosetCount H₁ = type1CosetCount H₂ := by
  have hq := card_quotient_eq_of_subgroupSumGraphIso iso
  have hm2 := type2CosetCount_eq_of_subgroupSumGraphIso_of_two_le iso (by omega)
  have hm3 := type3CosetCount_eq_of_subgroupSumGraphIso iso hk
  have a₁ := type1_add_type2_add_type3 H₁; have a₂ := type1_add_type2_add_type3 H₂
  omega

/-- Section 8: For $3 \le |H_1|$, an isomorphism $\Gamma_{G_1, H_1} \cong \Gamma_{G_2, H_2}$
determines $s(G_1 / H_1) = s(G_2 / H_2)$. -/
theorem twoTorsionCard_quotient_eq_of_subgroupSumGraphIso
    (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) (hk : 3 ≤ Nat.card H₁) :
    twoTorsionCard (G₁ ⧸ H₁) = twoTorsionCard (G₂ ⧸ H₂) := by
  rw [← type2_add_type3_eq_twoTorsionCard H₁, ← type2_add_type3_eq_twoTorsionCard H₂,
    type2CosetCount_eq_of_subgroupSumGraphIso_of_two_le iso (by omega),
    type3CosetCount_eq_of_subgroupSumGraphIso iso hk]

/-- Section 8: For $2 \le |H_1|$ ($H_1 \ne \{0\}$), an isomorphism
$\Gamma_{G_1, H_1} \cong \Gamma_{G_2, H_2}$ determines $s(H_1) = s(H_2)$. -/
theorem twoTorsionCard_subgroup_eq_of_subgroupSumGraphIso
    (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) (hk : 2 ≤ Nat.card H₁) :
    twoTorsionCard H₁ = twoTorsionCard H₂ := by
  have hH : Nat.card H₁ = Nat.card H₂ := card_subgroup_eq_of_subgroupSumGraphIso iso
  rcases eq_or_lt_of_le hk with h2 | hk3
  · rw [twoTorsionCard_eq_two_of_card_eq_two h2.symm,
      twoTorsionCard_eq_two_of_card_eq_two (h2 ▸ hH).symm]
  · have hk3' : 3 ≤ Nat.card H₂ := by omega
    let q0 : Fin (type3CosetCount H₁) := ⟨0, one_le_type3CosetCount H₁⟩
    let eC₁ := (Iso.connectedComponentEquiv (subgroupToSigmaFin H₁)).trans
      (sigmaComponentEquiv (subFinFamily H₁) (connected_subFinFamily H₁ hk3))
    let eC₂ := (Iso.connectedComponentEquiv (subgroupToSigmaFin H₂)).trans
      (sigmaComponentEquiv (subFinFamily H₂) (connected_subFinFamily H₂ hk3'))
    let c₁ := eC₁.symm (.inr q0)
    have hinv₁ := subgroupComponent_invariants H₁ hk3 c₁
    dsimp only at hinv₁; change (match eC₁ c₁ with | _ => _) at hinv₁
    rw [eC₁.apply_symm_apply] at hinv₁
    have hinv₂ := subgroupComponent_invariants H₂ hk3' (Iso.connectedComponentEquiv iso c₁)
    dsimp only at hinv₂
    change (match eC₂ (Iso.connectedComponentEquiv iso c₁) with | _ => _) at hinv₂
    have hsupp : Nat.card (Iso.connectedComponentEquiv iso c₁).supp = Nat.card H₁ := by
      rw [← Nat.card_congr (ConnectedComponent.isoEquivSupp iso c₁), hinv₁.1]
    have hdeg := comp_fullDeg_congr iso (Nat.card H₁) c₁
    rw [hinv₁.2, hH] at hdeg
    have hs1 : 1 ≤ twoTorsionCard H₁ := one_le_twoTorsionCard
    rcases hc₂ : eC₂ (Iso.connectedComponentEquiv iso c₁) with (p | q2) | q3 <;>
      rw [hc₂] at hinv₂
    · omega
    · rw [hinv₂.2] at hdeg; omega
    · exact hdeg.trans hinv₂.2

/-- Section 8: For $3 \le |H_1|$, an isomorphism $\Gamma_{G_1, H_1} \cong \Gamma_{G_2, H_2}$
determines $s(G_1) = s(G_2)$. -/
theorem twoTorsionCard_eq_of_subgroupSumGraphIso
    (iso : subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) (hk : 3 ≤ Nat.card H₁) :
    twoTorsionCard G₁ = twoTorsionCard G₂ := by
  rw [← type3CosetCount_mul_twoTorsionCard H₁, ← type3CosetCount_mul_twoTorsionCard H₂,
    type3CosetCount_eq_of_subgroupSumGraphIso iso hk,
    twoTorsionCard_subgroup_eq_of_subgroupSumGraphIso iso (by omega)]

private def sigmaCastType3 {n₁ n₂ k₁ k₂ s₁ s₂ : ℕ} (hn : n₁ = n₂) (hk : k₁ = k₂) (hs : s₁ = s₂) :
    (sigmaGraph fun _ : Fin n₁ ↦ type3ComponentGraph k₁ s₁) ≃g
      (sigmaGraph fun _ : Fin n₂ ↦ type3ComponentGraph k₂ s₂) := by
  subst hn hk hs; exact Iso.refl

private noncomputable def subgroupFinIsoOfParams
    (hG : Nat.card G₁ = Nat.card G₂) (hH : Nat.card H₁ = Nat.card H₂)
    (hsQ : twoTorsionCard (G₁ ⧸ H₁) = twoTorsionCard (G₂ ⧸ H₂))
    (hsH : twoTorsionCard H₁ = twoTorsionCard H₂)
    (hsG : twoTorsionCard G₁ = twoTorsionCard G₂) :
    subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂ := by
  have hm₁ := card_subgroup_mul_card_quotient H₁; have hm₂ := card_subgroup_mul_card_quotient H₂
  rw [← hG, ← hH] at hm₂
  have hq : Nat.card (G₁ ⧸ H₁) = Nat.card (G₂ ⧸ H₂) :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (hm₁.trans hm₂.symm)
  have hc₁ := type3CosetCount_mul_twoTorsionCard H₁
  have hc₂ := type3CosetCount_mul_twoTorsionCard H₂
  rw [← hsG, ← hsH] at hc₂
  have hm3 : type3CosetCount H₁ = type3CosetCount H₂ :=
    Nat.eq_of_mul_eq_mul_right one_le_twoTorsionCard (hc₁.trans hc₂.symm)
  have hm2 : type2CosetCount H₁ = type2CosetCount H₂ := by
    have a₁ := type2_add_type3_eq_twoTorsionCard H₁
    have a₂ := type2_add_type3_eq_twoTorsionCard H₂; omega
  have hm1 : type1CosetCount H₁ = type1CosetCount H₂ := by
    have b₁ := type1_add_type2_add_type3 H₁; have b₂ := type1_add_type2_add_type3 H₂; omega
  exact (subgroupSumGraphFinIso H₁).symm.trans
    ((Iso.sumCongr (Iso.sumCongr (sigmaCast1 crownGraph (congrArg (· / 2) hm1) hH)
        (sigmaCast1 cocktailPartyGraph hm2 (congrArg (· / 2) hH)))
      (sigmaCastType3 hm3 hH hsH)).trans (subgroupSumGraphFinIso H₂))

/-- Section 8 (complete characterization for $3 \le |H_1|$): When $3 \le |H_1|$, two pairs
$(G_1, H_1)$ and $(G_2, H_2)$ have isomorphic subgroup sum graphs iff $|G_1| = |G_2|$,
$|H_1| = |H_2|$, $s(G_1 / H_1) = s(G_2 / H_2)$, $s(H_1) = s(H_2)$, and $s(G_1) = s(G_2)$. -/
theorem nonempty_subgroupSumGraphIso_of_two_lt_iff (hk : 3 ≤ Nat.card H₁) :
    Nonempty (subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) ↔
      Nat.card G₁ = Nat.card G₂ ∧ Nat.card H₁ = Nat.card H₂ ∧
        twoTorsionCard (G₁ ⧸ H₁) = twoTorsionCard (G₂ ⧸ H₂) ∧
        twoTorsionCard H₁ = twoTorsionCard H₂ ∧
        twoTorsionCard G₁ = twoTorsionCard G₂ := by
  constructor
  · rintro ⟨iso⟩
    exact ⟨card_eq_of_subgroupSumGraphIso iso, card_subgroup_eq_of_subgroupSumGraphIso iso,
      twoTorsionCard_quotient_eq_of_subgroupSumGraphIso iso hk,
      twoTorsionCard_subgroup_eq_of_subgroupSumGraphIso iso (by omega),
      twoTorsionCard_eq_of_subgroupSumGraphIso iso hk⟩
  · rintro ⟨hG, hH, hsQ, hsH, hsG⟩
    exact ⟨subgroupFinIsoOfParams hG hH hsQ hsH hsG⟩

private def crownTwoIsoSumTop :
    crownGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) where
  toFun | (0, 0) => .inl 0 | (1, 1) => .inl 1 | (0, 1) => .inr 0 | (1, 0) => .inr 1
  invFun | .inl 0 => (0, 0) | .inl 1 => (1, 1) | .inr 0 => (0, 1) | .inr 1 => (1, 0)
  left_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv := by rintro (a | a) <;> fin_cases a <;> rfl
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide

private def type3TwoTwoIsoTop : type3ComponentGraph 2 2 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun | .inl p => Fin.elim0 p.1 | .inr j => j
  invFun j := .inr j
  left_inv := by rintro (⟨⟨_, h⟩, _⟩ | _) <;> [exact absurd h (by omega); rfl]
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (⟨⟨_, h⟩, _⟩ | i) (v | j)
    · exact absurd h (by omega)
    · exact absurd h (by omega)
    · exact absurd v.1.2 (by omega)
    · change i ≠ j ↔ (type3ComponentGraph 2 2).Adj (.inr i) (.inr j)
      rw [type3ComponentGraph_adj_inr]

private def cocktailPartyOneIsoBot : cocktailPartyGraph 1 ≃g (⊥ : SimpleGraph (Fin 2)) where
  toFun p := if p.2 then 1 else 0
  invFun i := (0, i = 1)
  left_inv := by rintro ⟨i, (_ | _)⟩ <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    fin_cases i₁; fin_cases i₂; cases b₁ <;> (cases b₂ <;> decide)

private def type3IsoOfEq {k₁ k₂ s₁ s₂ : ℕ} (hk : k₁ = k₂) (hs : s₁ = s₂) :
    type3ComponentGraph k₁ s₁ ≃g type3ComponentGraph k₂ s₂ := by
  subst hk hs; exact Iso.refl

private def sigmaFinSumTopIso (n : ℕ) :
    (sigmaGraph fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ≃g
      (sigmaGraph fun _ : Fin n × Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) where
  toFun | ⟨i, .inl v⟩ => ⟨(i, 0), v⟩ | ⟨i, .inr v⟩ => ⟨(i, 1), v⟩
  invFun | ⟨(i, 0), v⟩ => ⟨i, .inl v⟩ | ⟨(i, 1), v⟩ => ⟨i, .inr v⟩
  left_inv := by rintro ⟨i, _ | _⟩ <;> rfl
  right_inv := by rintro ⟨⟨_, b⟩, _⟩; fin_cases b <;> rfl
  map_rel_iff' := by
    rintro ⟨i, u | u⟩ ⟨j, v | v⟩ <;> rw [sigmaGraph_adj_mk, sigmaGraph_adj_mk]
    · constructor
      · rintro ⟨h, h'⟩; have hij : i = j := congrArg Prod.fst h; subst hij
        exact ⟨rfl, sum_adj_inl.mpr (by simpa using h')⟩
      · rintro ⟨rfl, h'⟩; exact ⟨rfl, by simpa using sum_adj_inl.mp h'⟩
    · exact ⟨fun ⟨h, _⟩ ↦ (by have hs : (0 : ℕ) = 1 := congrArg (Fin.val ∘ Prod.snd) h; cases hs),
        fun ⟨h, h'⟩ ↦ by subst h; simp at h'⟩
    · exact ⟨fun ⟨h, _⟩ ↦ (by have hs : (1 : ℕ) = 0 := congrArg (Fin.val ∘ Prod.snd) h; cases hs),
        fun ⟨h, h'⟩ ↦ by subst h; simp at h'⟩
    · constructor
      · rintro ⟨h, h'⟩; have hij : i = j := congrArg Prod.fst h; subst hij
        exact ⟨rfl, sum_adj_inr.mpr (by simpa using h')⟩
      · rintro ⟨rfl, h'⟩; exact ⟨rfl, by simpa using sum_adj_inr.mp h'⟩

private def sigmaGraphReplace {ι : Type*} {V W : Type*} {F : SimpleGraph V} {G : SimpleGraph W}
    (f : F ≃g G) : (sigmaGraph fun _ : ι ↦ F) ≃g (sigmaGraph fun _ : ι ↦ G) :=
  sigmaGraphCongrIso (Equiv.refl ι) fun _ ↦ f

private def swapSumIso {A B C : Type*} (X : SimpleGraph A) (Y : SimpleGraph B) (Z : SimpleGraph C) :
    (X ⊕g Y) ⊕g Z ≃g (X ⊕g Z) ⊕g Y where
  toFun | .inl (.inl a) => .inl (.inl a) | .inl (.inr b) => .inr b | .inr c => .inl (.inr c)
  invFun | .inl (.inl a) => .inl (.inl a) | .inl (.inr c) => .inr c | .inr b => .inl (.inr b)
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl
  map_rel_iff' := by rintro ((_ | _) | _) ((_ | _) | _) <;> simp

private noncomputable def subgroupTwoIsoModel {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) (hk : Nat.card H = 2) :
    subgroupSumGraph G H ≃g
      (sigmaGraph fun _ : (Fin (type1CosetCount H / 2) × Fin 2) ⊕ Fin (type3CosetCount H) ↦
        (⊤ : SimpleGraph (Fin 2))) ⊕g
      (sigmaGraph fun _ : Fin (type2CosetCount H) ↦ (⊥ : SimpleGraph (Fin 2))) := by
  have hs : twoTorsionCard H = 2 := twoTorsionCard_eq_two_of_card_eq_two hk
  have hd : Nat.card H / 2 = 1 := by omega
  let i1 := (sigmaGraphReplace (ι := Fin (type1CosetCount H / 2))
    ((graphCast1 crownGraph hk).trans crownTwoIsoSumTop)).trans (sigmaFinSumTopIso _)
  let i2 := sigmaGraphReplace (ι := Fin (type2CosetCount H))
    ((graphCast1 cocktailPartyGraph hd).trans cocktailPartyOneIsoBot)
  let i3 := sigmaGraphReplace (ι := Fin (type3CosetCount H))
    ((type3IsoOfEq hk hs).trans type3TwoTwoIsoTop)
  let comb := (subgroupSumGraphFinIso H).symm.trans
    ((Iso.sumCongr (Iso.sumCongr i1 i2) i3).trans (swapSumIso _ _ _))
  let foldTop := (sigmaGraphSumIso (fun _ :
      (Fin (type1CosetCount H / 2) × Fin 2) ⊕ Fin (type3CosetCount H) ↦
      (⊤ : SimpleGraph (Fin 2)))).symm
  exact comb.trans (Iso.sumCongr foldTop Iso.refl)

/-- Section 8 (sharp characterization for $|H_1| = 2$): When $|H_1| = 2$, two pairs
$(G_1, H_1)$ and $(G_2, H_2)$ have isomorphic subgroup sum graphs iff $|G_1| = |G_2|$,
$|H_1| = |H_2|$, and $m_2(G_1, H_1) = m_2(G_2, H_2)$. In this case, $s(G / H)$ and $s(G)$ are
not determined by $\Gamma_{G,H}$. -/
theorem nonempty_subgroupSumGraphIso_of_card_eq_two_iff (hk : Nat.card H₁ = 2) :
    Nonempty (subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) ↔
      Nat.card G₁ = Nat.card G₂ ∧ Nat.card H₁ = Nat.card H₂ ∧
        type2CosetCount H₁ = type2CosetCount H₂ := by
  constructor
  · rintro ⟨iso⟩
    exact ⟨card_eq_of_subgroupSumGraphIso iso, card_subgroup_eq_of_subgroupSumGraphIso iso,
      type2CosetCount_eq_of_subgroupSumGraphIso_of_two_le iso (by omega)⟩
  · rintro ⟨hG, hH, hm2⟩
    have hk2 : Nat.card H₂ = 2 := hk ▸ hH.symm
    have hq : Nat.card (G₁ ⧸ H₁) = Nat.card (G₂ ⧸ H₂) := by
      have hm₁ := card_subgroup_mul_card_quotient H₁
      have hm₂ := card_subgroup_mul_card_quotient H₂; rw [← hG, ← hH] at hm₂
      exact Nat.eq_of_mul_eq_mul_left (by omega) (hm₁.trans hm₂.symm)
    have hcard : Nat.card ((Fin (type1CosetCount H₁ / 2) × Fin 2) ⊕ Fin (type3CosetCount H₁)) =
        Nat.card ((Fin (type1CosetCount H₂ / 2) × Fin 2) ⊕ Fin (type3CosetCount H₂)) := by
      simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]
      obtain ⟨d₁, hd₁⟩ := two_dvd_type1CosetCount H₁
      obtain ⟨d₂, hd₂⟩ := two_dvd_type1CosetCount H₂
      have a₁ := type1_add_type2_add_type3 H₁; have a₂ := type1_add_type2_add_type3 H₂; omega
    let eTop := (Finite.equivFinOfCardEq rfl).trans (Finite.equivFinOfCardEq hcard.symm).symm
    let iTop : (sigmaGraph fun _ : (Fin (type1CosetCount H₁ / 2) × Fin 2) ⊕
          Fin (type3CosetCount H₁) ↦ (⊤ : SimpleGraph (Fin 2))) ≃g
        (sigmaGraph fun _ : (Fin (type1CosetCount H₂ / 2) × Fin 2) ⊕
          Fin (type3CosetCount H₂) ↦ (⊤ : SimpleGraph (Fin 2))) :=
      sigmaGraphCongrIso eTop fun _ ↦ Iso.refl
    let iBot : (sigmaGraph fun _ : Fin (type2CosetCount H₁) ↦ (⊥ : SimpleGraph (Fin 2))) ≃g
        (sigmaGraph fun _ : Fin (type2CosetCount H₂) ↦ (⊥ : SimpleGraph (Fin 2))) :=
      sigmaGraphCongrIso (finCongr hm2) fun _ ↦ Iso.refl
    exact ⟨(subgroupTwoIsoModel H₁ hk).trans
      ((Iso.sumCongr iTop iBot).trans (subgroupTwoIsoModel H₂ hk2).symm)⟩

end SubgroupParams

end SubgroupReconstruction

/-! ### 4. Concrete errata and non-isomorphism witnesses -/

section Witnesses

private lemma twoTorsionCard_eq_one_of_odd {Q : Type*} [AddCommGroup Q] [Finite Q]
    (hQ : Odd (Nat.card Q)) : twoTorsionCard Q = 1 := by
  rw [twoTorsionCard_eq_pow_pRank]
  have hr : AddCommGroup.pRank Q 2 = 0 := by
    by_contra hne
    have hd := twoTorsionCard_dvd_card (G := Q); rw [twoTorsionCard_eq_pow_pRank] at hd
    exact (Nat.not_even_iff_odd.mpr hQ) (even_iff_two_dvd.mpr (dvd_trans (dvd_pow_self 2 hne) hd))
  simp [hr]

private lemma zsmul_two_cases {G : Type*} [AddCommGroup G] (g : G) (h2 : (2 : ℤ) • g = 0)
    (k : ℤ) : k • g = 0 ∨ k • g = g := by
  have hdiv : (k / 2) * 2 + k % 2 = k := by omega
  have hk' : k • g = (k % 2) • g := by
    conv_lhs => rw [← hdiv, add_zsmul, mul_zsmul, h2, smul_zero, zero_add]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [hk', h]

private lemma card_zmultiples_two {G : Type*} [AddCommGroup G] (g : G) (hne : g ≠ 0)
    (h2 : (2 : ℤ) • g = 0) : Nat.card (AddSubgroup.zmultiples g) = 2 := by
  classical
  let H := AddSubgroup.zmultiples g
  have heq : H ≃ Bool :=
    { toFun := fun ⟨x, _⟩ ↦ decide (x = g)
      invFun := fun | false => ⟨0, H.zero_mem⟩ | true => ⟨g, AddSubgroup.mem_zmultiples g⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
        rcases hk ▸ zsmul_two_cases g h2 k with rfl | rfl
        · simp [decide_eq_false hne.symm]
        · simp
      right_inv := by rintro (_ | _) <;> simp [hne.symm] }
  rw [Nat.card_congr heq, card_bool]

private lemma card_zmultiples_three_zmod9 :
    Nat.card (AddSubgroup.zmultiples (3 : ZMod 9)) = 3 := by
  let H := AddSubgroup.zmultiples (3 : ZMod 9)
  have hz : ∀ k : ℤ, k • (3 : ZMod 9) = 0 ∨ k • (3 : ZMod 9) = 3 ∨ k • (3 : ZMod 9) = 6 :=
    fun k ↦ by
      have h3 : (3 : ℤ) • (3 : ZMod 9) = 0 := by decide
      have hdiv : (k / 3) * 3 + k % 3 = k := by omega
      have hk' : k • (3 : ZMod 9) = (k % 3) • (3 : ZMod 9) := by
        conv_lhs => rw [← hdiv, add_zsmul, mul_zsmul, h3, smul_zero, zero_add]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h | h | h <;> rw [hk', h] <;> decide
  have heq : H ≃ Fin 3 :=
    { toFun := fun ⟨x, _⟩ ↦ if x = 0 then 0 else if x = 3 then 1 else 2
      invFun := fun
        | 0 => ⟨0, H.zero_mem⟩ | 1 => ⟨3, AddSubgroup.mem_zmultiples (3 : ZMod 9)⟩
        | 2 => ⟨6, ⟨2, by decide⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
        rcases hk ▸ hz k with rfl | rfl | rfl <;> rfl
      right_inv := by rintro i; fin_cases i <;> rfl }
  rw [Nat.card_congr heq]; simp

private lemma card_snd_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B] :
    Nat.card (AddMonoidHom.snd A B).ker = Nat.card A := by
  have heq : (AddMonoidHom.snd A B).ker ≃ A :=
    { toFun := fun ⟨⟨a, _⟩, _⟩ ↦ a
      invFun := fun a ↦ ⟨(a, 0), rfl⟩
      left_inv := fun ⟨⟨_, b⟩, hb⟩ ↦ by have hb' : b = 0 := hb; subst hb'; rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr heq

/-- Counterexample to the literal sentence in Section 8 (lines 347–348): pairs $(G_1, H_1)$ and
$(G_2, H_2)$ satisfying $1 < |H_i| < |G_i|$ and $s(G_1 / H_1) = s(G_2 / H_2)$ need not have
isomorphic $\Gamma^+_{G,H}$ or $\Gamma_{G,H}$ when $|G_1| \ne |G_2|$. Here
$G_1 = \mathbb{Z}/6\mathbb{Z}$, $H_1 = \langle 3 \rangle$ ($|H_1| = 2$) and
$G_2 = \mathbb{Z}/9\mathbb{Z}$, $H_2 = \langle 3 \rangle$ ($|H_2| = 3$) both have
$s(G_i / H_i) = 1$, yet neither graph pair is isomorphic. -/
theorem quotient_twoTorsionCard_eq_not_iso_zmod6_zmod9 :
    let H₁ : AddSubgroup (ZMod 6) := AddSubgroup.zmultiples (3 : ZMod 6)
    let H₂ : AddSubgroup (ZMod 9) := AddSubgroup.zmultiples (3 : ZMod 9)
    1 < Nat.card H₁ ∧ Nat.card H₁ < Nat.card (ZMod 6) ∧
      1 < Nat.card H₂ ∧ Nat.card H₂ < Nat.card (ZMod 9) ∧
      twoTorsionCard (ZMod 6 ⧸ H₁) = twoTorsionCard (ZMod 9 ⧸ H₂) ∧
      IsEmpty (extendedSubgroupSumGraph (ZMod 6) H₁ ≃g
        extendedSubgroupSumGraph (ZMod 9) H₂) ∧
      IsEmpty (subgroupSumGraph (ZMod 6) H₁ ≃g subgroupSumGraph (ZMod 9) H₂) := by
  intro H₁ H₂
  have hH₁ : Nat.card H₁ = 2 := card_zmultiples_two (3 : ZMod 6) (by decide) (by decide)
  have hH₂ : Nat.card H₂ = 3 := card_zmultiples_three_zmod9
  have hG₁ : Nat.card (ZMod 6) = 6 := by simp
  have hG₂ : Nat.card (ZMod 9) = 9 := by simp
  have hq₁ : Nat.card (ZMod 6 ⧸ H₁) = 3 := by
    have hm := card_subgroup_mul_card_quotient H₁; rw [hH₁, hG₁] at hm; omega
  have hq₂ : Nat.card (ZMod 9 ⧸ H₂) = 3 := by
    have hm := card_subgroup_mul_card_quotient H₂; rw [hH₂, hG₂] at hm; omega
  have hs₁ : twoTorsionCard (ZMod 6 ⧸ H₁) = 1 :=
    twoTorsionCard_eq_one_of_odd (by rw [hq₁]; decide)
  have hs₂ : twoTorsionCard (ZMod 9 ⧸ H₂) = 1 :=
    twoTorsionCard_eq_one_of_odd (by rw [hq₂]; decide)
  refine ⟨by omega, by omega, by omega, by omega, hs₁.trans hs₂.symm, ⟨fun iso ↦ ?_⟩,
    ⟨fun iso ↦ ?_⟩⟩
  · have h := card_eq_of_extendedSubgroupSumGraphIso iso; omega
  · have h := card_eq_of_subgroupSumGraphIso iso; omega

/-- Counterexample to Section 8 (lines 347–348): even when $|G_1| = |G_2|$, $|H_1| = |H_2|$,
$s(G_1 / H_1) = s(G_2 / H_2)$, and $1 < |H_i| < |G_i|$, the extended subgroup sum graphs
$\Gamma^+_{G_1, H_1} \cong \Gamma^+_{G_2, H_2}$ are isomorphic while the ordinary subgroup sum
graphs $\Gamma_{G_1, H_1} \not\cong \Gamma_{G_2, H_2}$ need not be isomorphic. Witnessed by
$G_1 = \mathbb{Z}/4\mathbb{Z}, H_1 = \langle 2 \rangle$ and
$G_2 = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$,
$H_2 = \mathbb{Z}/2\mathbb{Z} \times \{0\}$. -/
theorem extendedIso_not_subgroupIso_zmod4_zmod2_prod :
    let H₁ : AddSubgroup (ZMod 4) := AddSubgroup.zmultiples (2 : ZMod 4)
    let H₂ : AddSubgroup (ZMod 2 × ZMod 2) := (AddMonoidHom.snd (ZMod 2) (ZMod 2)).ker
    1 < Nat.card H₁ ∧ Nat.card H₁ < Nat.card (ZMod 4) ∧
      1 < Nat.card H₂ ∧ Nat.card H₂ < Nat.card (ZMod 2 × ZMod 2) ∧
      twoTorsionCard (ZMod 4 ⧸ H₁) = twoTorsionCard ((ZMod 2 × ZMod 2) ⧸ H₂) ∧
      Nonempty (extendedSubgroupSumGraph (ZMod 4) H₁ ≃g
        extendedSubgroupSumGraph (ZMod 2 × ZMod 2) H₂) ∧
      IsEmpty (subgroupSumGraph (ZMod 4) H₁ ≃g subgroupSumGraph (ZMod 2 × ZMod 2) H₂) := by
  intro H₁ H₂
  have hH₁ : Nat.card H₁ = 2 := card_zmultiples_two (2 : ZMod 4) (by decide) (by decide)
  have hH₂ : Nat.card H₂ = 2 := by rw [card_snd_ker]; simp
  have hG₁ : Nat.card (ZMod 4) = 4 := by simp
  have hG₂ : Nat.card (ZMod 2 × ZMod 2) = 4 := by simp
  have hq₁ : Nat.card (ZMod 4 ⧸ H₁) = 2 := by
    have hm := card_subgroup_mul_card_quotient H₁; rw [hH₁, hG₁] at hm; omega
  have hq₂ : Nat.card ((ZMod 2 × ZMod 2) ⧸ H₂) = 2 := by
    have hm := card_subgroup_mul_card_quotient H₂; rw [hH₂, hG₂] at hm; omega
  have hs₁ : twoTorsionCard (ZMod 4 ⧸ H₁) = 2 := twoTorsionCard_eq_two_of_card_eq_two hq₁
  have hs₂ : twoTorsionCard ((ZMod 2 × ZMod 2) ⧸ H₂) = 2 :=
    twoTorsionCard_eq_two_of_card_eq_two hq₂
  have hext : Nonempty (extendedSubgroupSumGraph (ZMod 4) H₁ ≃g
      extendedSubgroupSumGraph (ZMod 2 × ZMod 2) H₂) :=
    nonempty_extendedSubgroupSumGraphIso_iff.mpr ⟨by omega, by omega, hs₁.trans hs₂.symm⟩
  refine ⟨by omega, by omega, by omega, by omega, hs₁.trans hs₂.symm, hext, ⟨fun iso ↦ ?_⟩⟩
  have hn1 : Nat.card ((subgroupSumGraph (ZMod 4) H₁).neighborSet 1) = 0 := by
    have h12 : (1 + 1 : ZMod 4) ∈ H₁ := ⟨1, by decide⟩
    rw [card_neighborSet_subgroupSumGraph_eq_sub_two H₁ h12 (by decide), hH₁]
  have hn2 : 0 < Nat.card ((subgroupSumGraph (ZMod 2 × ZMod 2) H₂).neighborSet (iso 1)) := by
    have hadj : (subgroupSumGraph (ZMod 2 × ZMod 2) H₂).Adj (iso 1) (iso 1 + (1, 0)) := by
      rw [subgroupSumGraph_adj]
      refine ⟨fun h ↦ by simp at h, ?_, ?_⟩
      · change (iso 1 + (iso 1 + (1, 0))).2 = 0
        rcases iso 1 with ⟨a, b⟩; fin_cases b <;> rfl
      · rcases iso 1 with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
    have : Nonempty ((subgroupSumGraph (ZMod 2 × ZMod 2) H₂).neighborSet (iso 1)) :=
      ⟨⟨iso 1 + (1, 0), hadj⟩⟩
    exact Nat.card_pos
  rw [card_neighborSet_eq_of_iso iso 1] at hn1; omega

/-- Counterexample to Section 8 (lines 349–350) when $|H| = 2$:
$G_1 = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ with $H_1 = \langle (1, 0) \rangle$
and $G_2 = (\mathbb{Z}/2\mathbb{Z})^3$ with $H_2 = \langle (1, 0, 0) \rangle$ both satisfy
$1 < |H_i| = 2 < |G_i| = 8$ and have isomorphic subgroup sum graphs ($4 K_2$), yet
$s(G_1 / H_1) = 2 \ne 4 = s(G_2 / H_2)$ and $s(G_1) = 4 \ne 8 = s(G_2)$. -/
theorem subgroupIso_twoTorsionCard_ne_zmod2_zmod4 :
    let G₁ := ZMod 2 × ZMod 4
    let H₁ : AddSubgroup G₁ := AddSubgroup.zmultiples ((1, 0) : G₁)
    let G₂ := ZMod 2 × ZMod 2 × ZMod 2
    let H₂ : AddSubgroup G₂ := AddSubgroup.zmultiples ((1, 0, 0) : G₂)
    1 < Nat.card H₁ ∧ Nat.card H₁ < Nat.card G₁ ∧
      1 < Nat.card H₂ ∧ Nat.card H₂ < Nat.card G₂ ∧
      Nonempty (subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) ∧
      twoTorsionCard (G₁ ⧸ H₁) ≠ twoTorsionCard (G₂ ⧸ H₂) ∧
      twoTorsionCard G₁ ≠ twoTorsionCard G₂ := by
  intro G₁ H₁ G₂ H₂
  have hH₁_eq : H₁ = (AddMonoidHom.snd (ZMod 2) (ZMod 4)).ker := by
    ext ⟨a, b⟩
    simp only [H₁, AddSubgroup.mem_zmultiples_iff, AddMonoidHom.mem_ker]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hk ▸ zsmul_two_cases ((1, 0) : G₁) (by decide) k with h | h <;>
        exact congrArg Prod.snd h
    · change b = 0 at h; subst h; fin_cases a <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  have hH₂_eq : H₂ = (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 2)).ker := by
    ext ⟨a, b, c⟩
    simp only [H₂, AddSubgroup.mem_zmultiples_iff, AddMonoidHom.mem_ker]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hk ▸ zsmul_two_cases ((1, 0, 0) : G₂) (by decide) k with h | h <;>
        exact congrArg Prod.snd h
    · change (b, c) = (0, 0) at h; cases h; fin_cases a <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  have hH₁ : Nat.card H₁ = 2 := card_zmultiples_two ((1, 0) : G₁) (by decide) (by decide)
  have hH₂ : Nat.card H₂ = 2 := card_zmultiples_two ((1, 0, 0) : G₂) (by decide) (by decide)
  have hG₁ : Nat.card G₁ = 8 := by simp [G₁]
  have hG₂ : Nat.card G₂ = 8 := by simp [G₂]
  have hm2₁ : type2CosetCount H₁ = 0 := by
    rw [type2CosetCount_def, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hmem : (2 : ℤ) • (a, b) ∈ H₁ :=
      (QuotientAddGroup.eq_zero_iff _).mp
        (by rw [QuotientAddGroup.mk_zsmul]; exact ((isType2Coset_def H₁ _).mp hq).1)
    have hne : (2 : ℤ) • (a, b) ≠ 0 := ((isType2Coset_iff H₁).mp hq).2 (a, b) rfl
    rw [hH₁_eq] at hmem
    have h2b : (2 : ℤ) • b = 0 := hmem
    have h2a : (2 : ℤ) • a = 0 := by fin_cases a <;> decide
    exact hne (Prod.ext h2a h2b)
  have hm2₂ : type2CosetCount H₂ = 0 := by
    rw [type2CosetCount_def, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨⟨a, b, c⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ((isType2Coset_iff H₂).mp hq).2 (a, b, c) rfl
      (by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide)
  have hiso : Nonempty (subgroupSumGraph G₁ H₁ ≃g subgroupSumGraph G₂ H₂) :=
    (nonempty_subgroupSumGraphIso_of_card_eq_two_iff hH₁).mpr
      ⟨by omega, by omega, hm2₁.trans hm2₂.symm⟩
  have hq₁ : twoTorsionCard (G₁ ⧸ H₁) = 2 := by
    have e1 : G₁ ⧸ H₁ ≃+ ZMod 4 :=
      (QuotientAddGroup.quotientAddEquivOfEq hH₁_eq).trans
        (QuotientAddGroup.quotientKerEquivOfRightInverse
          (AddMonoidHom.snd (ZMod 2) (ZMod 4)) (fun b ↦ (0, b)) fun _ ↦ rfl)
    rw [twoTorsionCard_congr e1, twoTorsionCard_def]
    have heq : twoTorsionSubgroup (ZMod 4) ≃ Bool :=
      { toFun := fun ⟨x, _⟩ ↦ decide (x = 2)
        invFun := fun
          | false => ⟨0, (mem_twoTorsionSubgroup_iff).mpr (by decide)⟩
          | true => ⟨2, (mem_twoTorsionSubgroup_iff).mpr (by decide)⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          have hdec : ∀ a : ZMod 4, (2 : ℤ) • a = 0 → a = 0 ∨ a = 2 := by decide
          rcases hdec x (mem_twoTorsionSubgroup_iff.mp hx) with rfl | rfl <;> rfl
        right_inv := by rintro (_ | _) <;> rfl }
    rw [Nat.card_congr heq, card_bool]
  have hq₂ : twoTorsionCard (G₂ ⧸ H₂) = 4 := by
    have e2 : G₂ ⧸ H₂ ≃+ ZMod 2 × ZMod 2 :=
      (QuotientAddGroup.quotientAddEquivOfEq hH₂_eq).trans
        (QuotientAddGroup.quotientKerEquivOfRightInverse
          (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 2)) (fun u ↦ (0, u)) fun _ ↦ rfl)
    rw [twoTorsionCard_congr e2, twoTorsionCard_def]
    have htop : twoTorsionSubgroup (ZMod 2 × ZMod 2) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨a, b⟩ _; rw [mem_twoTorsionSubgroup_iff]
      fin_cases a <;> fin_cases b <;> decide
    rw [htop, AddSubgroup.card_top]; simp
  have hg₁ : twoTorsionCard G₁ = 4 := by
    rw [twoTorsionCard_def]
    have heq : twoTorsionSubgroup G₁ ≃ ZMod 2 × Bool :=
      { toFun := fun ⟨⟨a, b⟩, _⟩ ↦ (a, decide (b = 2))
        invFun := fun
          | (a, false) => ⟨(a, 0), (mem_twoTorsionSubgroup_iff).mpr (by fin_cases a <;> decide)⟩
          | (a, true) => ⟨(a, 2), (mem_twoTorsionSubgroup_iff).mpr (by fin_cases a <;> decide)⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
          have hdec : ∀ (x : ZMod 2) (y : ZMod 4), (2 : ℤ) • (x, y) = 0 → y = 0 ∨ y = 2 := by
            decide
          rcases hdec a b (mem_twoTorsionSubgroup_iff.mp hab) with rfl | rfl <;> rfl
        right_inv := by rintro ⟨a, (_ | _)⟩ <;> rfl }
    rw [Nat.card_congr heq, Nat.card_prod, card_bool]; simp
  have hg₂ : twoTorsionCard G₂ = 8 := by
    rw [twoTorsionCard_def]
    have htop : twoTorsionSubgroup G₂ = ⊤ := by
      rw [eq_top_iff]; rintro ⟨a, b, c⟩ _; rw [mem_twoTorsionSubgroup_iff]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    rw [htop, AddSubgroup.card_top]; simp [G₂]
  exact ⟨by omega, by omega, by omega, by omega, hiso, by omega, by omega⟩

/-- Witness to the opening thesis of Section 8 (line 345): even with $3 \le |H|$, non-isomorphic
finite abelian group pairs $(G_1, H_1)$ and $(G_2, H_2)$ can have both
$\Gamma^+_{G_1, H_1} \cong \Gamma^+_{G_2, H_2}$ and $\Gamma_{G_1, H_1} \cong \Gamma_{G_2, H_2}$.
Witnessed by $G_1 = \mathbb{Z}/9\mathbb{Z}, H_1 = \langle 3 \rangle$ and
$G_2 = \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$,
$H_2 = \mathbb{Z}/3\mathbb{Z} \times \{0\}$. -/
theorem nonIso_groups_iso_subgroupSumGraphs_zmod9 :
    let H₁ : AddSubgroup (ZMod 9) := AddSubgroup.zmultiples (3 : ZMod 9)
    let H₂ : AddSubgroup (ZMod 3 × ZMod 3) := (AddMonoidHom.snd (ZMod 3) (ZMod 3)).ker
    2 < Nat.card H₁ ∧ Nat.card H₁ < Nat.card (ZMod 9) ∧
      2 < Nat.card H₂ ∧ Nat.card H₂ < Nat.card (ZMod 3 × ZMod 3) ∧
      Nonempty (extendedSubgroupSumGraph (ZMod 9) H₁ ≃g
        extendedSubgroupSumGraph (ZMod 3 × ZMod 3) H₂) ∧
      Nonempty (subgroupSumGraph (ZMod 9) H₁ ≃g subgroupSumGraph (ZMod 3 × ZMod 3) H₂) ∧
      IsEmpty (ZMod 9 ≃+ ZMod 3 × ZMod 3) := by
  intro H₁ H₂
  have hH₁ : Nat.card H₁ = 3 := card_zmultiples_three_zmod9
  have hH₂ : Nat.card H₂ = 3 := by rw [card_snd_ker]; simp
  have hG₁ : Nat.card (ZMod 9) = 9 := by simp
  have hG₂ : Nat.card (ZMod 3 × ZMod 3) = 9 := by simp
  have hq₁ : Nat.card (ZMod 9 ⧸ H₁) = 3 := by
    have hm := card_subgroup_mul_card_quotient H₁; rw [hH₁, hG₁] at hm; omega
  have hq₂ : Nat.card ((ZMod 3 × ZMod 3) ⧸ H₂) = 3 := by
    have hm := card_subgroup_mul_card_quotient H₂; rw [hH₂, hG₂] at hm; omega
  have hsQ₁ := twoTorsionCard_eq_one_of_odd (Q := ZMod 9 ⧸ H₁) (by rw [hq₁]; decide)
  have hsQ₂ := twoTorsionCard_eq_one_of_odd (Q := (ZMod 3 × ZMod 3) ⧸ H₂) (by rw [hq₂]; decide)
  have hsH₁ := twoTorsionCard_eq_one_of_odd (Q := H₁) (by rw [hH₁]; decide)
  have hsH₂ := twoTorsionCard_eq_one_of_odd (Q := H₂) (by rw [hH₂]; decide)
  have hsG₁ := twoTorsionCard_eq_one_of_odd (Q := ZMod 9) (by rw [hG₁]; decide)
  have hsG₂ := twoTorsionCard_eq_one_of_odd (Q := ZMod 3 × ZMod 3) (by rw [hG₂]; decide)
  refine ⟨by omega, by omega, by omega, by omega,
    nonempty_extendedSubgroupSumGraphIso_iff.mpr ⟨by omega, by omega, hsQ₁.trans hsQ₂.symm⟩,
    (nonempty_subgroupSumGraphIso_of_two_lt_iff (by omega)).mpr
      ⟨by omega, by omega, hsQ₁.trans hsQ₂.symm, hsH₁.trans hsH₂.symm, hsG₁.trans hsG₂.symm⟩,
    ⟨fun e ↦ ?_⟩⟩
  have h3 : (3 : ℤ) • e (1 : ZMod 9) = 0 := by
    rcases e (1 : ZMod 9) with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  have h1 : (3 : ℤ) • (1 : ZMod 9) = 0 := by apply e.injective; rw [map_zsmul, map_zero, h3]
  exact absurd h1 (by decide)

end Witnesses

end Papers.arxiv_2111_05748
