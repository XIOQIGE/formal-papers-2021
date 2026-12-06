module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2107_10610.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Universal Tree Lower Bound and 2-Closure Upper Bound

Proves the universal sharp lower bound
$\mathrm{ex}(n, T, K_{2, t}) = \Omega(n^{\alpha_2(T, \emptyset)/2})$ for every finite tree $T$
and $t \ge 2$, together with the elementary $2$-closure upper bound and asymptotic exponent
comparison lemmas used in `NonNiceTreesCounterex.lean` for Dániel Gerbner's *Generalized Turán
problems for $K_{2,t}$* (`arXiv:2107.10610v1`).

## Main declarations (`Papers.arxiv_2107_10610`)

* `generalizedExtremalNumber_isTree_isOmega_alpha2`: universal sharp lower bound
  $n^{\alpha_2(T, \emptyset)/2} = O(\mathrm{ex}(n, T, K_{2, t}))$ for every finite tree $T$ and
  $t \ge 2$.
* `generalizedExtremalNumber_le_of_twoClosure_eq_univ`: elementary upper bound
  $\mathrm{ex}(n, H, K_{2, t}) \le (t - 1)^{|W| - |S|} n^{|S|}$ whenever `twoClosure H S = univ`.
* `not_rpow_isBigO_of_le_const_mul_pow`, `alpha2_le_of_generalizedExtremalNumber_le`: asymptotic
  exponent comparison helpers.

## Source correspondence (`main.tex`)

* Lines 199–209 (Theorem 1.2): `generalizedExtremalNumber_isTree_isOmega_alpha2`,
  `generalizedExtremalNumber_le_of_twoClosure_eq_univ`.
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_10610

/-! ### 1. Universal Sharp Lower Bound `ex(n, T, K_{2, t}) = Ω(n ^ (alpha2 T ∅ / 2))` -/

section UniversalLowerBound

private abbrev ComplComp {W : Type*} (T : SimpleGraph W) (H : Finset W) :=
  (T.induce (Hᶜ : Set W)).ConnectedComponent

private def compVerts {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W)
    (C : ComplComp T H) : Finset W := by
  classical
  exact Finset.univ.filter fun w ↦
    ∃ hw : w ∈ (Hᶜ : Set W), (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨w, hw⟩ = C

private def compNbrs {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W)
    (C : ComplComp T H) : Finset W := by
  classical
  exact H.filter fun h ↦ ∃ u ∈ compVerts T H C, T.Adj u h

private lemma mem_compVerts {W : Type*} [Fintype W] {T : SimpleGraph W} {H : Finset W}
    {C : ComplComp T H} {w : W} :
    w ∈ compVerts T H C ↔
      ∃ hw : w ∉ H, (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨w, hw⟩ = C := by
  classical
  unfold compVerts
  simp

private lemma mem_compNbrs {W : Type*} [Fintype W] {T : SimpleGraph W} {H : Finset W}
    {C : ComplComp T H} {h : W} :
    h ∈ compNbrs T H C ↔ h ∈ H ∧ ∃ u ∈ compVerts T H C, T.Adj u h := by
  classical
  unfold compNbrs
  simp

private lemma notMem_H_of_mem_compVerts {W : Type*} [Fintype W] {T : SimpleGraph W}
    {H : Finset W} {C : ComplComp T H} {w : W} (hw : w ∈ compVerts T H C) : w ∉ H :=
  (mem_compVerts.mp hw).1

private lemma compVerts_nonempty {W : Type*} [Fintype W] {T : SimpleGraph W} {H : Finset W}
    (C : ComplComp T H) : (compVerts T H C).Nonempty := by
  obtain ⟨⟨w, hw⟩, hmk⟩ := C.exists_rep
  exact ⟨w, mem_compVerts.mpr ⟨hw, hmk⟩⟩

private lemma card_compVerts_eq_compCard {W : Type*} [Fintype W] (T : SimpleGraph W)
    (H : Finset W) (C : ComplComp T H) : #(compVerts T H C) = compCard T H C := by
  rw [compCard_def, ← Fintype.card_coe, Fintype.card_eq_nat_card]
  refine Nat.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨⟨w, (mem_compVerts.mp hw).1⟩, (mem_compVerts.mp hw).2⟩
      invFun := fun ⟨⟨w, hw⟩, hmk⟩ ↦ ⟨w, mem_compVerts.mpr ⟨hw, hmk⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma compVerts_disjoint {W : Type*} [Fintype W] {T : SimpleGraph W} {H : Finset W}
    {C₁ C₂ : ComplComp T H} (hne : C₁ ≠ C₂) :
    Disjoint (compVerts T H C₁) (compVerts T H C₂) := by
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
  obtain ⟨_, hm1⟩ := mem_compVerts.mp hw₁
  obtain ⟨_, hm2⟩ := mem_compVerts.mp hw₂
  exact hm1.symm.trans hm2

private lemma sum_card_compVerts_le {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W)
    [Fintype (ComplComp T H)] :
    ∑ C : ComplComp T H, #(compVerts T H C) ≤ Fintype.card W := by
  classical
  calc ∑ C : ComplComp T H, #(compVerts T H C)
      = #(Finset.univ.biUnion fun C : ComplComp T H ↦ compVerts T H C) := by
          symm
          exact Finset.card_biUnion fun C₁ _ C₂ _ hne ↦ compVerts_disjoint hne
    _ ≤ #(Finset.univ : Finset W) := Finset.card_le_univ _
    _ = Fintype.card W := Finset.card_univ

private lemma exists_path_in_compVerts {W : Type*} [Fintype W] {T : SimpleGraph W} {H : Finset W}
    {C : ComplComp T H} {u₁ u₂ : W} (hu₁ : u₁ ∈ compVerts T H C) (hu₂ : u₂ ∈ compVerts T H C) :
    ∃ p : T.Walk u₁ u₂, p.IsPath ∧ ∀ w ∈ p.support, w ∈ compVerts T H C := by
  classical
  obtain ⟨h1, hm1⟩ := mem_compVerts.mp hu₁
  obtain ⟨h2, hm2⟩ := mem_compVerts.mp hu₂
  have hreach : (T.induce (Hᶜ : Set W)).Reachable ⟨u₁, h1⟩ ⟨u₂, h2⟩ :=
    ConnectedComponent.exact (hm1.trans hm2.symm)
  obtain ⟨q⟩ := hreach
  let q' := q.toPath
  let emb : T.induce (Hᶜ : Set W) ↪g T := Embedding.induce (Hᶜ : Set W)
  refine ⟨q'.1.map emb.toHom, q'.2.map emb.injective, fun w hw ↦ ?_⟩
  have hw' : w ∈ (Walk.map emb.toHom q'.1).support := hw
  rw [Walk.support_map] at hw'
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw'
  have hrz : (T.induce (Hᶜ : Set W)).Reachable ⟨u₁, h1⟩ z := (q'.1.takeUntil z hz).reachable
  exact mem_compVerts.mpr ⟨z.2, (ConnectedComponent.sound hrz).symm.trans hm1⟩

private lemma exists_path_through_compVerts {W : Type*} [Fintype W] {T : SimpleGraph W}
    {H : Finset W} {C : ComplComp T H} {h₁ h₂ : W}
    (hh₁ : h₁ ∈ compNbrs T H C) (hh₂ : h₂ ∈ compNbrs T H C) (hne : h₁ ≠ h₂) :
    ∃ p : T.Walk h₁ h₂, p.IsPath ∧ p.snd ∈ compVerts T H C ∧
      ∀ w ∈ p.support, w = h₁ ∨ w = h₂ ∨ w ∈ compVerts T H C := by
  classical
  obtain ⟨h₁H, u₁, hu₁, hadj₁⟩ := mem_compNbrs.mp hh₁
  obtain ⟨h₂H, u₂, hu₂, hadj₂⟩ := mem_compNbrs.mp hh₂
  obtain ⟨p, hp, hpsupp⟩ := exists_path_in_compVerts hu₁ hu₂
  have hh₁_not : h₁ ∉ p.support := fun hm ↦ notMem_H_of_mem_compVerts (hpsupp h₁ hm) h₁H
  have hp1 : (Walk.cons hadj₁.symm p).IsPath := hp.cons hh₁_not
  have hh₂_not : h₂ ∉ (Walk.cons hadj₁.symm p).support := by
    simp only [Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hne.symm, fun hm ↦ notMem_H_of_mem_compVerts (hpsupp h₂ hm) h₂H⟩
  let q := (Walk.cons hadj₁.symm p).concat hadj₂
  refine ⟨q, hp1.concat hh₂_not hadj₂, ?_, fun w hw ↦ ?_⟩
  · simp [q, Walk.concat_cons, hu₁]
  · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw' | rfl
    · simp only [Walk.support_cons, List.mem_cons] at hw'
      rcases hw' with rfl | hw''
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (hpsupp w hw''))
    · exact Or.inr (Or.inl rfl)

private lemma exists_mem_support_compVerts_of_mem_compNbrs {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) {H : Finset W} {C : ComplComp T H} {h₁ h₂ : W}
    (hh₁ : h₁ ∈ compNbrs T H C) (hh₂ : h₂ ∈ compNbrs T H C) (hne : h₁ ≠ h₂)
    (q : T.Walk h₁ h₂) : ∃ w ∈ q.support, w ∈ compVerts T H C := by
  classical
  obtain ⟨p, hp, hsnd, -⟩ := exists_path_through_compVerts hh₁ hh₂ hne
  have heq : q.toPath = ⟨p, hp⟩ := (hT.isAcyclic.subsingleton_path h₁ h₂).elim _ _
  refine ⟨p.snd, ?_, hsnd⟩
  have hsnd_mem : p.snd ∈ p.support := by
    cases p with
    | nil => simp
    | cons _ _ => simp
  have hmem : p.snd ∈ q.toPath.1.support := by
    rw [heq]; exact hsnd_mem
  exact Walk.support_toPath_subset_support q hmem

private lemma not_adj_of_mem_compNbrs {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {H : Finset W} {C : ComplComp T H} {h₁ h₂ : W}
    (hh₁ : h₁ ∈ compNbrs T H C) (hh₂ : h₂ ∈ compNbrs T H C) : ¬ T.Adj h₁ h₂ := by
  intro hadj
  obtain ⟨w, hw, hwC⟩ := exists_mem_support_compVerts_of_mem_compNbrs hT hh₁ hh₂
    (T.ne_of_adj hadj) (Walk.cons hadj .nil)
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact notMem_H_of_mem_compVerts hwC (mem_compNbrs.mp hh₁).1
  · exact notMem_H_of_mem_compVerts hwC (mem_compNbrs.mp hh₂).1

private lemma eq_of_mem_compNbrs_inter {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {H : Finset W} {C₁ C₂ : ComplComp T H} {h₁ h₂ : W}
    (h11 : h₁ ∈ compNbrs T H C₁) (h21 : h₂ ∈ compNbrs T H C₁)
    (h12 : h₁ ∈ compNbrs T H C₂) (h22 : h₂ ∈ compNbrs T H C₂) (hne : h₁ ≠ h₂) :
    C₁ = C₂ := by
  by_contra hCne
  obtain ⟨p, -, -, hpsupp⟩ := exists_path_through_compVerts h11 h21 hne
  obtain ⟨w, hw, hwC₂⟩ := exists_mem_support_compVerts_of_mem_compNbrs hT h12 h22 hne p
  rcases hpsupp w hw with rfl | rfl | hwC₁
  · exact notMem_H_of_mem_compVerts hwC₂ (mem_compNbrs.mp h12).1
  · exact notMem_H_of_mem_compVerts hwC₂ (mem_compNbrs.mp h22).1
  · exact Finset.disjoint_left.mp (compVerts_disjoint hCne) hwC₁ hwC₂

private lemma eq_of_adj_compVerts {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {H : Finset W} {C : ComplComp T H} {h u₁ u₂ : W} (hh : h ∈ H)
    (hu₁ : u₁ ∈ compVerts T H C) (hu₂ : u₂ ∈ compVerts T H C)
    (hadj₁ : T.Adj u₁ h) (hadj₂ : T.Adj u₂ h) : u₁ = u₂ := by
  obtain ⟨p, hp, hpsupp⟩ := exists_path_in_compVerts hu₁ hu₂
  have hh_not : h ∉ p.support := fun hm ↦ notMem_H_of_mem_compVerts (hpsupp h hm) hh
  have hp1 : (Walk.cons hadj₁.symm p).IsPath := hp.cons hh_not
  have hp2 : (Walk.cons hadj₂.symm .nil).IsPath :=
    Walk.IsPath.nil.cons (by simp [T.ne_of_adj hadj₂.symm])
  have heq : (⟨Walk.cons hadj₁.symm p, hp1⟩ : T.Path h u₂) = ⟨Walk.cons hadj₂.symm .nil, hp2⟩ :=
    (hT.isAcyclic.subsingleton_path h u₂).elim _ _
  have hlen := congrArg (fun x : T.Path h u₂ ↦ x.1.length) heq
  simp only [Walk.length_cons, Walk.length_nil] at hlen
  cases p with
  | nil => rfl
  | cons _ _ => simp at hlen

private lemma compBridgeCount_eq_card_compNbrs {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (H : Finset W) (C : ComplComp T H) :
    compBridgeCount T H C = #(compNbrs T H C) := by
  rw [compBridgeCount_def, ← Fintype.card_coe, Fintype.card_eq_nat_card]
  refine Nat.card_congr
    { toFun := fun ⟨⟨u, h⟩, hmk, hadj⟩ ↦
        ⟨h.1, mem_compNbrs.mpr ⟨h.2, u.1, mem_compVerts.mpr ⟨u.2, hmk⟩, hadj⟩⟩
      invFun := fun ⟨h, hh⟩ ↦
        let h_ex := (mem_compNbrs.mp hh).2
        let u := h_ex.choose
        let hu := h_ex.choose_spec
        ⟨⟨⟨u, (mem_compVerts.mp hu.1).1⟩, ⟨h, (mem_compNbrs.mp hh).1⟩⟩,
          (mem_compVerts.mp hu.1).2, hu.2⟩
      left_inv := fun ⟨⟨u, h⟩, hmk, hadj⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          set h_ex := (mem_compNbrs.mp (mem_compNbrs.mpr
            ⟨h.2, u.1, mem_compVerts.mpr ⟨u.2, hmk⟩, hadj⟩)).2
          exact eq_of_adj_compVerts hT h.2 h_ex.choose_spec.1 (mem_compVerts.mpr ⟨u.2, hmk⟩)
            h_ex.choose_spec.2 hadj
        · rfl
      right_inv := fun _ ↦ rfl }

private lemma isTree_induce_compVerts_union_compNbrs {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (H : Finset W) (C : ComplComp T H) :
    (T.induce ((compVerts T H C ∪ compNbrs T H C : Finset W) : Set W)).IsTree := by
  let S : Finset W := compVerts T H C ∪ compNbrs T H C
  have _ : Nonempty ↥(S : Set W) :=
    let ⟨u, hu⟩ := compVerts_nonempty C
    ⟨⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ hu)⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, hT.isAcyclic.induce _⟩
  have hreach_in : ∀ u v : W, (hu : u ∈ compVerts T H C) → (hv : v ∈ compVerts T H C) →
      (T.induce (S : Set W)).Reachable ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ hu)⟩
        ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ hv)⟩ := by
    intro u v hu hv
    obtain ⟨p, -, hpsupp⟩ := exists_path_in_compVerts hu hv
    exact ⟨p.induce (S : Set W) fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (hpsupp w hw))⟩
  have hreach_to_comp : ∀ x : ↥(S : Set W), ∃ u : W, ∃ hu : u ∈ compVerts T H C,
      (T.induce (S : Set W)).Reachable x
        ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ hu)⟩ := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxC | hxN
    · exact ⟨x, hxC, Reachable.refl _⟩
    · obtain ⟨_, u, hu, hadj⟩ := mem_compNbrs.mp hxN
      exact ⟨u, hu, Adj.reachable hadj.symm⟩
  obtain ⟨ua, hua, hra⟩ := hreach_to_comp a
  obtain ⟨ub, hub, hrb⟩ := hreach_to_comp b
  exact hra.trans ((hreach_in ua ub hua hub).trans hrb.symm)

private lemma card_compVerts_union_compNbrs {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (H : Finset W) (C : ComplComp T H) :
    Fintype.card ↥((compVerts T H C ∪ compNbrs T H C : Finset W) : Set W) =
      compCard T H C + compBridgeCount T H C := by
  have hcard : Fintype.card ↥((compVerts T H C ∪ compNbrs T H C : Finset W) : Set W) =
      #(compVerts T H C ∪ compNbrs T H C) := by
    rw [Fintype.card_subtype]; congr 1; ext x; simp
  rw [hcard, Finset.card_union_of_disjoint]
  · rw [card_compVerts_eq_compCard, compBridgeCount_eq_card_compNbrs hT]
  · exact Finset.disjoint_left.mpr fun w hwC hwN ↦
      notMem_H_of_mem_compVerts hwC (mem_compNbrs.mp hwN).1

private lemma sum_pinnedCopyCount_eq_labelledCopyCount {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] (H : SimpleGraph U) (S : Finset U) (G : SimpleGraph V) (v₀ : V) :
    ∑ y : ↥S → V,
      pinnedCopyCount H S G (fun u ↦ if hu : u ∈ S then y ⟨u, hu⟩ else v₀) =
      G.labelledCopyCount H := by
  classical
  have _ : Finite (H.Copy G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let π : H.Copy G → (↥S → V) := fun f s ↦ f s.1
  rw [labelledCopyCount, Fintype.card_eq_nat_card, ← Nat.card_congr (Equiv.sigmaFiberEquiv π),
    Nat.card_sigma]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [pinnedCopyCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f, funext fun ⟨u, hu⟩ ↦ by
        have h := hf u hu; simpa [hu] using h⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨f, fun u hu ↦ by
        simp only [hu, ↓reduceDIte]
        exact congrFun hf ⟨u, hu⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma exists_pinned_furedi_lower {U : Type*} [Fintype U] [DecidableEq U]
    (T₀ : SimpleGraph U) (hT₀ : T₀.IsTree) (S : Finset U) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n' ≥ N₀, ∃ hn1 : 1 ≤ n',
      ∃ y : ↥S ↪ Fin n',
        c * (n' : ℝ) ^ (((Fintype.card U : ℝ) + 1) / 2 - (#S : ℝ)) ≤
          (pinnedCopyCount T₀ S (furediGraph n' t)
            (fun u ↦ if hu : u ∈ S then y ⟨u, hu⟩ else ⟨0, by omega⟩) : ℝ) := by
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  let c₀ : ℝ := ((t : ℝ) - 1) ^ (((Fintype.card U : ℝ) - 1) / 2)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos ht1 _
  have heq := labelledCopyCount_isTree_furediGraph_isEquivalent ht T₀ hT₀
  have htarget_pos : ∀ᶠ n' : ℕ in atTop,
      0 < c₀ * (n' : ℝ) ^ (((Fintype.card U : ℝ) + 1) / 2) := by
    filter_upwards [eventually_ge_atTop 1] with n' hn'
    exact mul_pos hc₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn') _)
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one
    (htarget_pos.mono fun _ h ↦ h.ne')).mp heq
  have hev : ∀ᶠ n' : ℕ in atTop,
      (c₀ / 2) * (n' : ℝ) ^ (((Fintype.card U : ℝ) + 1) / 2) ≤
        ((furediGraph n' t).labelledCopyCount T₀ : ℝ) := by
    have hlt := (Metric.tendsto_nhds.mp hratio) (1 / 2) (by norm_num)
    filter_upwards [hlt, htarget_pos] with n' hdist hpos
    rw [Pi.div_apply, Real.dist_eq, abs_lt] at hdist
    have hge : 1 / 2 ≤ ((furediGraph n' t).labelledCopyCount T₀ : ℝ) /
        (c₀ * (n' : ℝ) ^ (((Fintype.card U : ℝ) + 1) / 2)) := by linarith [hdist.1]
    have hmul := (le_div_iff₀ hpos).mp hge
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  refine ⟨c₀ / 2, max N₁ 1, half_pos hc₀, fun n' hn' ↦ ?_⟩
  have hn1 : 1 ≤ n' := le_trans (le_max_right _ _) hn'
  refine ⟨hn1, ?_⟩
  let v₀ : Fin n' := ⟨0, by omega⟩
  have _ : Nonempty (Fin n') := ⟨v₀⟩
  have hsum := sum_pinnedCopyCount_eq_labelledCopyCount T₀ S (furediGraph n' t) v₀
  have hcard_fun : Fintype.card (↥S → Fin n') = n' ^ #S := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hcard_pos : (0 : ℝ) < ((n' : ℝ) ^ #S) := pow_pos (Nat.cast_pos.mpr hn1) _
  have hex : ∃ y : ↥S → Fin n',
      ((furediGraph n' t).labelledCopyCount T₀ : ℝ) ≤
        ((n' : ℝ) ^ #S) *
          (pinnedCopyCount T₀ S (furediGraph n' t)
            (fun u ↦ if hu : u ∈ S then y ⟨u, hu⟩ else v₀) : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ y : ↥S → Fin n',
        ((n' : ℝ) ^ #S) *
          (pinnedCopyCount T₀ S (furediGraph n' t)
            (fun u ↦ if hu : u ∈ S then y ⟨u, hu⟩ else v₀) : ℝ) <
        ∑ _ : ↥S → Fin n', ((furediGraph n' t).labelledCopyCount T₀ : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hno y
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard_fun, nsmul_eq_mul,
      Nat.cast_pow] at hlt
    have hsumR : ∑ y : ↥S → Fin n',
        (pinnedCopyCount T₀ S (furediGraph n' t)
          (fun u ↦ if hu : u ∈ S then y ⟨u, hu⟩ else v₀) : ℝ) =
        ((furediGraph n' t).labelledCopyCount T₀ : ℝ) := by exact_mod_cast hsum
    rw [hsumR] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨y, hy⟩ := hex
  have hlow := hN₁ n' (le_trans (le_max_left _ _) hn')
  have hn'_pos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn1
  have hbound : (c₀ / 2) * (n' : ℝ) ^ (((Fintype.card U : ℝ) + 1) / 2 - (#S : ℝ)) ≤
      (pinnedCopyCount T₀ S (furediGraph n' t)
        (fun u ↦ if hu : u ∈ S then y ⟨u, hu⟩ else v₀) : ℝ) := by
    have hpow : (n' : ℝ) ^ (((Fintype.card U : ℝ) + 1) / 2 - (#S : ℝ)) =
        (n' : ℝ) ^ (((Fintype.card U : ℝ) + 1) / 2) / ((n' : ℝ) ^ #S) := by
      rw [Real.rpow_sub hn'_pos, Real.rpow_natCast]
    rw [hpow, ← mul_div_assoc, div_le_iff₀ hcard_pos]
    exact (hlow.trans hy).trans_eq (mul_comm _ _)
  have hpos_cnt : 0 < pinnedCopyCount T₀ S (furediGraph n' t)
      (fun u ↦ if hu : u ∈ S then y ⟨u, hu⟩ else v₀) := by
    have : (0 : ℝ) < (pinnedCopyCount T₀ S (furediGraph n' t)
        (fun u ↦ if hu : u ∈ S then y ⟨u, hu⟩ else v₀) : ℝ) :=
      lt_of_lt_of_le (mul_pos (half_pos hc₀) (Real.rpow_pos_of_pos hn'_pos _)) hbound
    exact Nat.cast_pos.mp this
  have hinj : Function.Injective y := by
    intro a b hab
    by_contra hne
    have hzero := pinnedCopyCount_eq_zero_of_eq T₀ (furediGraph n' t)
      (fun u ↦ if hu : u ∈ S then y ⟨u, hu⟩ else v₀) a.2 b.2
      (fun h ↦ hne (Subtype.ext h)) (by simp [a.2, b.2, hab])
    omega
  exact ⟨⟨y, hinj⟩, hbound⟩

private def IsCase2 {W : Type*} (T : SimpleGraph W) (H : Finset W)
    (C : ComplComp T H) : Prop :=
  3 ≤ compCard T H C + 1 - compBridgeCount T H C

private inductive GadgetInt {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W)
    (n' : ℕ) (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n')
    (C : ComplComp T H) : Type _
  | case1 (hC : ¬ IsCase2 T H C) (j : Fin n') (u : ↥(compVerts T H C))
  | case2 (hC : IsCase2 T H C) (v : Fin n') (hv : ∀ h : ↥(compNbrs T H C), pin C hC h ≠ v)

private def gadgetIntEquivCase1 {W : Type*} [Fintype W] {T : SimpleGraph W} {H : Finset W}
    {n' : ℕ} {pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n'}
    {C : ComplComp T H} (hC : ¬ IsCase2 T H C) :
    GadgetInt T H n' pin C ≃ Fin n' × ↥(compVerts T H C) where
  toFun | .case1 _ j u => (j, u) | .case2 h _ _ => absurd h hC
  invFun p := .case1 hC p.1 p.2
  left_inv | .case1 _ _ _ => rfl | .case2 h _ _ => absurd h hC
  right_inv _ := rfl

private def gadgetIntEquivCase2 {W : Type*} [Fintype W] {T : SimpleGraph W} {H : Finset W}
    {n' : ℕ} {pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n'}
    {C : ComplComp T H} (hC : IsCase2 T H C) :
    GadgetInt T H n' pin C ≃ {v : Fin n' // ∀ h : ↥(compNbrs T H C), pin C hC h ≠ v} where
  toFun | .case1 h _ _ => absurd hC h | .case2 _ v hv => ⟨v, hv⟩
  invFun v := .case2 hC v.1 v.2
  left_inv | .case1 h _ _ => absurd hC h | .case2 _ _ _ => rfl
  right_inv _ := rfl

@[instance_reducible]
private def fintypeGadgetInt {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W)
    (n' : ℕ) (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n')
    (C : ComplComp T H) : Fintype (GadgetInt T H n' pin C) := by
  classical
  exact if hC : IsCase2 T H C then
    Fintype.ofEquiv _ (gadgetIntEquivCase2 hC).symm
  else
    Fintype.ofEquiv _ (gadgetIntEquivCase1 hC).symm

private abbrev GluedVert {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W)
    (n' : ℕ) (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n') :=
  ↥H ⊕ (Σ C : ComplComp T H, GadgetInt T H n' pin C)

private def gluedAdj {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W) (n' t : ℕ)
    (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n') :
    GluedVert T H n' pin → GluedVert T H n' pin → Prop
  | .inl h₁, .inl h₂ =>
      T.Adj h₁.1 h₂.1 ∨ ∃ (C : ComplComp T H) (hC : IsCase2 T H C)
        (hh₁ : h₁.1 ∈ compNbrs T H C) (hh₂ : h₂.1 ∈ compNbrs T H C),
        (furediGraph n' t).Adj (pin C hC ⟨h₁.1, hh₁⟩) (pin C hC ⟨h₂.1, hh₂⟩)
  | .inl h, .inr ⟨C, z⟩ =>
      match z with
      | .case1 _ _ u => T.Adj u.1 h.1
      | .case2 hC v _ =>
          ∃ hh : h.1 ∈ compNbrs T H C, (furediGraph n' t).Adj (pin C hC ⟨h.1, hh⟩) v
  | .inr ⟨C, z⟩, .inl h =>
      match z with
      | .case1 _ _ u => T.Adj u.1 h.1
      | .case2 hC v _ =>
          ∃ hh : h.1 ∈ compNbrs T H C, (furediGraph n' t).Adj v (pin C hC ⟨h.1, hh⟩)
  | .inr ⟨C₁, z₁⟩, .inr ⟨C₂, z₂⟩ =>
      ∃ hEq : C₁ = C₂, match hEq, z₁, z₂ with
        | rfl, .case1 _ j₁ u₁, .case1 _ j₂ u₂ => j₁ = j₂ ∧ T.Adj u₁.1 u₂.1
        | rfl, .case2 _ v₁ _, .case2 _ v₂ _ => (furediGraph n' t).Adj v₁ v₂
        | rfl, .case1 h₁ _ _, .case2 h₂ _ _ => absurd h₂ h₁
        | rfl, .case2 h₁ _ _, .case1 h₂ _ _ => absurd h₁ h₂

private def gluedGraph {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W) (n' t : ℕ)
    (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n') :
    SimpleGraph (GluedVert T H n' pin) where
  Adj := gluedAdj T H n' t pin
  symm := ⟨by
    rintro (h₁ | ⟨C₁, z₁⟩) (h₂ | ⟨C₂, z₂⟩) hadj
    · rcases hadj with h | ⟨C, hC, hh₁, hh₂, hF⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨C, hC, hh₂, hh₁, hF.symm⟩
    · rcases z₂ with ⟨_, _, _⟩ | ⟨_, _, _⟩
      · exact hadj
      · rcases hadj with ⟨hh, hF⟩; exact ⟨hh, hF.symm⟩
    · rcases z₁ with ⟨_, _, _⟩ | ⟨_, _, _⟩
      · exact hadj
      · rcases hadj with ⟨hh, hF⟩; exact ⟨hh, hF.symm⟩
    · rcases hadj with ⟨rfl, hz⟩
      refine ⟨rfl, ?_⟩
      rcases z₁ with ⟨h₁, j₁, u₁⟩ | ⟨h₁, v₁, _⟩ <;> rcases z₂ with ⟨h₂, j₂, u₂⟩ | ⟨h₂, v₂, _⟩
      · exact ⟨hz.1.symm, hz.2.symm⟩
      · exact absurd h₂ h₁
      · exact absurd h₁ h₂
      · exact hz.symm⟩
  loopless := ⟨by
    rintro (h | ⟨C, z⟩) hadj
    · rcases hadj with hT | ⟨_, _, _, _, hF⟩
      · exact T.loopless.irrefl _ hT
      · exact (furediGraph n' t).loopless.irrefl _ hF
    · rcases hadj with ⟨_, hz⟩
      rcases z with ⟨_, _, u⟩ | ⟨_, v, _⟩
      · exact T.loopless.irrefl _ hz.2
      · exact (furediGraph n' t).loopless.irrefl _ hz⟩

private def InBlock {W : Type*} [Fintype W] {T : SimpleGraph W} {H : Finset W} {n' : ℕ}
    {pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n'}
    (C : ComplComp T H) : GluedVert T H n' pin → Prop
  | .inl h => h.1 ∈ compNbrs T H C
  | .inr ⟨C', _⟩ => C' = C

private lemma inBlock_of_adj_inr {W : Type*} [Fintype W] {T : SimpleGraph W} {H : Finset W}
    {n' t : ℕ} {pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n'}
    {C : ComplComp T H} {z : GadgetInt T H n' pin C} {x : GluedVert T H n' pin}
    (hadj : (gluedGraph T H n' t pin).Adj x (.inr ⟨C, z⟩)) : InBlock C x := by
  rcases x with h | ⟨C', z'⟩
  · rcases z with ⟨_, _, u⟩ | ⟨_, _, _⟩
    · exact mem_compNbrs.mpr ⟨h.2, u.1, u.2, hadj⟩
    · exact hadj.1
  · exact hadj.1

private lemma eq_of_inBlock_pair {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {H : Finset W} {n' : ℕ}
    {pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n'}
    {C₁ C₂ : ComplComp T H} {x y : GluedVert T H n' pin}
    (hx₁ : InBlock C₁ x) (hy₁ : InBlock C₁ y) (hx₂ : InBlock C₂ x) (hy₂ : InBlock C₂ y)
    (hne : x ≠ y) : C₁ = C₂ := by
  rcases x with h₁ | ⟨Cx, _⟩
  · rcases y with h₂ | ⟨Cy, _⟩
    · exact eq_of_mem_compNbrs_inter hT hx₁ hy₁ hx₂ hy₂
        (fun h ↦ hne (congrArg Sum.inl (Subtype.ext h)))
    · exact hy₁.symm.trans hy₂
  · exact hx₁.symm.trans hx₂

private lemma exists_walk_avoiding_of_adj_inl {W : Type*} [Fintype W] {T : SimpleGraph W}
    {H : Finset W} {n' t : ℕ}
    {pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n'}
    (C : ComplComp T H) {h₁ h₂ : ↥H}
    (hadj : (gluedGraph T H n' t pin).Adj (.inl h₁) (.inl h₂))
    (hout : h₁.1 ∉ compNbrs T H C ∨ h₂.1 ∉ compNbrs T H C) :
    ∃ p : T.Walk h₁.1 h₂.1, ∀ w ∈ p.support, w ∉ compVerts T H C := by
  rcases hadj with hTadj | ⟨C', hC', hh₁, hh₂, hF⟩
  · refine ⟨Walk.cons hTadj .nil, fun w hw hwC ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact notMem_H_of_mem_compVerts hwC h₁.2
    · exact notMem_H_of_mem_compVerts hwC h₂.2
  · have hCne : C' ≠ C := by
      rintro rfl
      exact hout.elim (fun h ↦ h hh₁) (fun h ↦ h hh₂)
    have hne : h₁.1 ≠ h₂.1 := fun h ↦ by
      have : (⟨h₁.1, hh₁⟩ : ↥(compNbrs T H C')) = ⟨h₂.1, hh₂⟩ := Subtype.ext h
      rw [this] at hF
      exact (furediGraph n' t).loopless.irrefl _ hF
    obtain ⟨p, -, -, hpsupp⟩ := exists_path_through_compVerts hh₁ hh₂ hne
    refine ⟨p, fun w hw hwC ↦ ?_⟩
    rcases hpsupp w hw with rfl | rfl | hwC'
    · exact notMem_H_of_mem_compVerts hwC h₁.2
    · exact notMem_H_of_mem_compVerts hwC h₂.2
    · exact Finset.disjoint_left.mp (compVerts_disjoint hCne) hwC' hwC

private lemma inl_fourCycle_in_block_of_first {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {H : Finset W} {n' t : ℕ}
    {pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n'}
    {h₁ h₂ h₃ h₄ : ↥H} (h13 : h₁ ≠ h₃) (h24 : h₂ ≠ h₄)
    (e12 : (gluedGraph T H n' t pin).Adj (.inl h₁) (.inl h₂))
    (e23 : (gluedGraph T H n' t pin).Adj (.inl h₂) (.inl h₃))
    (e34 : (gluedGraph T H n' t pin).Adj (.inl h₃) (.inl h₄))
    (e41 : (gluedGraph T H n' t pin).Adj (.inl h₄) (.inl h₁))
    {C : ComplComp T H} (hh₁ : h₁.1 ∈ compNbrs T H C) (hh₂ : h₂.1 ∈ compNbrs T H C) :
    h₃.1 ∈ compNbrs T H C ∧ h₄.1 ∈ compNbrs T H C := by
  have h12 : h₁.1 ≠ h₂.1 := fun h ↦ by
    have h12' : h₁ = h₂ := Subtype.ext h
    subst h12'
    exact (gluedGraph T H n' t pin).loopless.irrefl (.inl h₁) e12
  have h13' : h₁.1 ≠ h₃.1 := fun h ↦ h13 (Subtype.ext h)
  have h24' : h₂.1 ≠ h₄.1 := fun h ↦ h24 (Subtype.ext h)
  by_cases hh₃ : h₃.1 ∈ compNbrs T H C <;> by_cases hh₄ : h₄.1 ∈ compNbrs T H C
  · exact ⟨hh₃, hh₄⟩
  · exfalso
    obtain ⟨p34, hp34⟩ := exists_walk_avoiding_of_adj_inl C e34 (Or.inr hh₄)
    obtain ⟨p41, hp41⟩ := exists_walk_avoiding_of_adj_inl C e41 (Or.inl hh₄)
    obtain ⟨w, hw, hwC⟩ := exists_mem_support_compVerts_of_mem_compNbrs hT hh₃ hh₁ h13'.symm
      (p34.append p41)
    rcases (Walk.mem_support_append_iff p34 p41).mp hw with h | h
    · exact hp34 w h hwC
    · exact hp41 w h hwC
  · exfalso
    obtain ⟨p23, hp23⟩ := exists_walk_avoiding_of_adj_inl C e23 (Or.inr hh₃)
    obtain ⟨p34, hp34⟩ := exists_walk_avoiding_of_adj_inl C e34 (Or.inl hh₃)
    obtain ⟨w, hw, hwC⟩ := exists_mem_support_compVerts_of_mem_compNbrs hT hh₂ hh₄ h24'
      (p23.append p34)
    rcases (Walk.mem_support_append_iff p23 p34).mp hw with h | h
    · exact hp23 w h hwC
    · exact hp34 w h hwC
  · exfalso
    obtain ⟨p23, hp23⟩ := exists_walk_avoiding_of_adj_inl C e23 (Or.inr hh₃)
    obtain ⟨p34, hp34⟩ := exists_walk_avoiding_of_adj_inl C e34 (Or.inl hh₃)
    obtain ⟨p41, hp41⟩ := exists_walk_avoiding_of_adj_inl C e41 (Or.inl hh₄)
    obtain ⟨w, hw, hwC⟩ := exists_mem_support_compVerts_of_mem_compNbrs hT hh₂ hh₁ h12.symm
      ((p23.append p34).append p41)
    rcases (Walk.mem_support_append_iff (p23.append p34) p41).mp hw with h1 | h2
    · rcases (Walk.mem_support_append_iff p23 p34).mp h1 with ha | hb
      · exact hp23 w ha hwC
      · exact hp34 w hb hwC
    · exact hp41 w h2 hwC

private lemma not_fourCycle_in_tree {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {a b c d : W} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d) (hda : T.Adj d a) : False := by
  have p1 : (Walk.cons hab (Walk.cons hbc .nil)).IsPath :=
    (Walk.IsPath.nil.cons (by simp [T.ne_of_adj hbc])).cons
      (by simp [T.ne_of_adj hab, hac])
  have p2 : (Walk.cons hda.symm (Walk.cons hcd.symm .nil)).IsPath :=
    (Walk.IsPath.nil.cons (by simp [T.ne_of_adj hcd.symm])).cons
      (by simp [T.ne_of_adj hda.symm, hac])
  have heq : (⟨Walk.cons hab (Walk.cons hbc .nil), p1⟩ : T.Path a c) =
      ⟨Walk.cons hda.symm (Walk.cons hcd.symm .nil), p2⟩ :=
    (hT.isAcyclic.subsingleton_path a c).elim _ _
  have hsnd := congrArg (fun x : T.Path a c ↦ x.1.snd) heq
  exact hbd hsnd

private lemma gluedGraph_fourCycle_in_block {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {H : Finset W} {n' t : ℕ}
    {pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n'}
    {a w₁ b w₂ : GluedVert T H n' pin} (hab : a ≠ b) (hw : w₁ ≠ w₂)
    (e1 : (gluedGraph T H n' t pin).Adj a w₁) (e2 : (gluedGraph T H n' t pin).Adj w₁ b)
    (e3 : (gluedGraph T H n' t pin).Adj b w₂) (e4 : (gluedGraph T H n' t pin).Adj w₂ a) :
    ∃ C : ComplComp T H, InBlock C a ∧ InBlock C w₁ ∧ InBlock C b ∧ InBlock C w₂ := by
  have h_inr : ∀ {x y z u : GluedVert T H n' pin} {C : ComplComp T H}
      {gz : GadgetInt T H n' pin C},
      x ≠ z → y ≠ u → y = .inr ⟨C, gz⟩ →
      (gluedGraph T H n' t pin).Adj x y → (gluedGraph T H n' t pin).Adj y z →
      (gluedGraph T H n' t pin).Adj z u → (gluedGraph T H n' t pin).Adj u x →
      InBlock C x ∧ InBlock C y ∧ InBlock C z ∧ InBlock C u := by
    intro x y z u C gz hxz _ hy exy eyz ezu eux
    subst hy
    have hxC : InBlock C x := inBlock_of_adj_inr exy
    have hzC : InBlock C z := inBlock_of_adj_inr eyz.symm
    refine ⟨hxC, rfl, hzC, ?_⟩
    rcases u with hu | ⟨Cu, gzu⟩
    · rcases x with hx | ⟨Cx, gzx⟩
      · rcases z with hz | ⟨Cz, gzz⟩
        · by_contra huN
          obtain ⟨pzu, hpzu⟩ := exists_walk_avoiding_of_adj_inl C ezu (Or.inr huN)
          obtain ⟨pux, hpux⟩ := exists_walk_avoiding_of_adj_inl C eux (Or.inl huN)
          obtain ⟨w, hmw, hwC⟩ := exists_mem_support_compVerts_of_mem_compNbrs hT hzC hxC
            (fun h ↦ hxz (congrArg Sum.inl (Subtype.ext h.symm))) (pzu.append pux)
          rcases (Walk.mem_support_append_iff pzu pux).mp hmw with h | h
          · exact hpzu w h hwC
          · exact hpux w h hwC
        · have hCz : Cz = C := hzC
          subst hCz
          exact inBlock_of_adj_inr ezu.symm
      · have hCx : Cx = C := hxC
        subst hCx
        exact inBlock_of_adj_inr eux
    · have hxCu : InBlock Cu x := inBlock_of_adj_inr eux.symm
      have hzCu : InBlock Cu z := inBlock_of_adj_inr ezu
      exact eq_of_inBlock_pair hT hxCu hzCu hxC hzC hxz
  rcases w₁ with hw₁ | ⟨C, gz⟩
  · rcases w₂ with hw₂ | ⟨C, gz⟩
    · rcases a with ha | ⟨C, gz⟩
      · rcases b with hb | ⟨C, gz⟩
        · have hab' : ha ≠ hb := fun h ↦ hab (congrArg Sum.inl h)
          have hw' : hw₁ ≠ hw₂ := fun h ↦ hw (congrArg Sum.inl h)
          have he1 := e1
          rcases he1 with h1 | ⟨C, _, hha, hhw₁, _⟩
          · have he2 := e2
            rcases he2 with h2 | ⟨C, _, hhw₁, hhb, _⟩
            · have he3 := e3
              rcases he3 with h3 | ⟨C, _, hhb, hhw₂, _⟩
              · have he4 := e4
                rcases he4 with h4 | ⟨C, _, hhw₂, hha, _⟩
                · exact absurd (not_fourCycle_in_tree hT
                    (fun h ↦ hab' (Subtype.ext h)) (fun h ↦ hw' (Subtype.ext h)) h1 h2 h3 h4)
                    id
                · obtain ⟨h1', h2'⟩ := inl_fourCycle_in_block_of_first hT hw'.symm hab'
                    e4 e1 e2 e3 hhw₂ hha
                  exact ⟨C, hha, h1', h2', hhw₂⟩
              · obtain ⟨h1', h2'⟩ := inl_fourCycle_in_block_of_first hT hab'.symm hw'.symm
                  e3 e4 e1 e2 hhb hhw₂
                exact ⟨C, h1', h2', hhb, hhw₂⟩
            · obtain ⟨h1', h2'⟩ := inl_fourCycle_in_block_of_first hT hw' hab'.symm
                e2 e3 e4 e1 hhw₁ hhb
              exact ⟨C, h2', hhw₁, hhb, h1'⟩
          · obtain ⟨h1', h2'⟩ := inl_fourCycle_in_block_of_first hT hab' hw'
              e1 e2 e3 e4 hha hhw₁
            exact ⟨C, hha, hhw₁, h1', h2'⟩
        · obtain ⟨h1, h2, h3, h4⟩ := h_inr hw hab.symm rfl e2 e3 e4 e1
          exact ⟨C, h4, h1, h2, h3⟩
      · obtain ⟨h1, h2, h3, h4⟩ := h_inr hw.symm hab rfl e4 e1 e2 e3
        exact ⟨C, h2, h3, h4, h1⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h_inr hab.symm hw.symm rfl e3 e4 e1 e2
      exact ⟨C, h3, h4, h1, h2⟩
  · exact ⟨C, h_inr hab hw rfl e1 e2 e3 e4⟩

private lemma free_k2t_gluedGraph {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {H : Finset W} (hH : IsTwoClosed T H) {n' t : ℕ} (ht : 2 ≤ t)
    (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n') :
    (completeBipartiteGraph (Fin 2) (Fin t)).Free (gluedGraph T H n' t pin) := by
  rintro ⟨f⟩
  let a := f (.inl 0)
  let b := f (.inl 1)
  let w₀ := f (.inr ⟨0, by omega⟩)
  let w₁ := f (.inr ⟨1, by omega⟩)
  have hab : a ≠ b := fun h ↦ by
    have := f.injective h; simp at this
  have hw01 : w₀ ≠ w₁ := fun h ↦ by
    have := f.injective h; simp at this
  have h_adj : ∀ (i : Fin 2) (j : Fin t),
      (gluedGraph T H n' t pin).Adj (f (.inl i)) (f (.inr j)) := fun i j ↦
    f.toHom.map_rel (by simp [completeBipartiteGraph_adj])
  obtain ⟨C, haC, hw₀C, hbC, _⟩ := gluedGraph_fourCycle_in_block hT hab hw01
    (h_adj 0 ⟨0, by omega⟩) (h_adj 1 ⟨0, by omega⟩).symm
    (h_adj 1 ⟨1, by omega⟩) (h_adj 0 ⟨1, by omega⟩).symm
  have hallC : ∀ j : Fin t, InBlock C (f (.inr j)) := fun j ↦ by
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj; exact hw₀C
    · have hne : w₀ ≠ f (.inr j) := fun h ↦ hj (by simpa using (f.injective h).symm)
      obtain ⟨C', haC', _, hbC', hjC'⟩ := gluedGraph_fourCycle_in_block hT hab hne
        (h_adj 0 ⟨0, by omega⟩) (h_adj 1 ⟨0, by omega⟩).symm
        (h_adj 1 j) (h_adj 0 j).symm
      have hCC' : C' = C := eq_of_inBlock_pair hT haC' hbC' haC hbC hab
      exact hCC' ▸ hjC'
  by_cases hC : IsCase2 T H C
  · let emb : {x : GluedVert T H n' pin // InBlock C x} → Fin n' := fun ⟨x, hx⟩ ↦
      match x, hx with
      | .inl h, hh => pin C hC ⟨h.1, hh⟩
      | .inr ⟨C', .case1 h1 _ _⟩, hEq => absurd (hEq ▸ hC) h1
      | .inr ⟨C', .case2 _ v _⟩, hEq => by subst hEq; exact v
    have hemb_inj : Function.Injective emb := by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      apply Subtype.ext
      rcases x₁ with h₁ | ⟨C₁, z₁⟩ <;> rcases x₂ with h₂ | ⟨C₂, z₂⟩
      · have hpin_eq : (⟨h₁.1, hx₁⟩ : ↥(compNbrs T H C)) = ⟨h₂.1, hx₂⟩ :=
          (pin C hC).injective heq
        have hval_eq : h₁.1 = h₂.1 := congrArg (Subtype.val : ↥(compNbrs T H C) → W) hpin_eq
        exact congrArg Sum.inl (Subtype.ext hval_eq)
      · change C₂ = C at hx₂; subst hx₂
        rcases z₂ with ⟨h2, _, _⟩ | ⟨h2, v₂, hv₂⟩
        · exact absurd hC h2
        · exact absurd heq (hv₂ ⟨h₁.1, hx₁⟩)
      · change C₁ = C at hx₁; subst hx₁
        rcases z₁ with ⟨h1, _, _⟩ | ⟨h1, v₁, hv₁⟩
        · exact absurd hC h1
        · exact absurd heq.symm (hv₁ ⟨h₂.1, hx₂⟩)
      · change C₁ = C at hx₁; change C₂ = C at hx₂
        subst hx₁; subst hx₂
        rcases z₁ with ⟨h1, _, _⟩ | ⟨h1, v₁, _⟩
        · exact absurd hC h1
        · rcases z₂ with ⟨h2, _, _⟩ | ⟨h2, v₂, _⟩
          · exact absurd hC h2
          · have hv : v₁ = v₂ := heq
            subst hv; rfl
    have hemb_adj : ∀ {x y : {x : GluedVert T H n' pin // InBlock C x}},
        (gluedGraph T H n' t pin).Adj x.1 y.1 → (furediGraph n' t).Adj (emb x) (emb y) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj
      rcases x with h₁ | ⟨C₁, z₁⟩ <;> rcases y with h₂ | ⟨C₂, z₂⟩
      · rcases hadj with hTadj | ⟨C', hC', hh₁, hh₂, hF⟩
        · exact absurd hTadj (not_adj_of_mem_compNbrs hT hx hy)
        · have hne : h₁.1 ≠ h₂.1 := fun h ↦ by
            have : (⟨h₁.1, hh₁⟩ : ↥(compNbrs T H C')) = ⟨h₂.1, hh₂⟩ := Subtype.ext h
            rw [this] at hF; exact (furediGraph n' t).loopless.irrefl _ hF
          have hEq : C' = C := eq_of_mem_compNbrs_inter hT hh₁ hh₂ hx hy hne
          subst hEq; exact hF
      · change C₂ = C at hy; subst hy
        rcases z₂ with ⟨h2, _, _⟩ | ⟨h2, v₂, _⟩
        · exact absurd hC h2
        · exact hadj.2
      · change C₁ = C at hx; subst hx
        rcases z₁ with ⟨h1, _, _⟩ | ⟨h1, v₁, _⟩
        · exact absurd hC h1
        · exact hadj.2
      · change C₁ = C at hx; change C₂ = C at hy
        subst hx; subst hy
        rcases z₁ with ⟨h1, _, _⟩ | ⟨h1, v₁, _⟩
        · exact absurd hC h1
        · rcases z₂ with ⟨h2, _, _⟩ | ⟨h2, v₂, _⟩
          · exact absurd hC h2
          · exact hadj.2
    let lift : Fin 2 ⊕ Fin t → {x : GluedVert T H n' pin // InBlock C x}
      | .inl 0 => ⟨a, haC⟩
      | .inl 1 => ⟨b, hbC⟩
      | .inr j => ⟨f (.inr j), hallC j⟩
    have hlift_val : ∀ z, (lift z).1 = f z := by
      rintro (i | j)
      · fin_cases i <;> rfl
      · rfl
    refine free_completeBipartiteGraph_two_furediGraph n' ht ⟨{
      toHom :=
        { toFun := fun z ↦ emb (lift z)
          map_rel' := fun {u v} huv ↦
            hemb_adj (by rw [hlift_val, hlift_val]; exact f.toHom.map_rel huv) }
      injective' := fun u v heq ↦ by
        have h1 := congrArg Subtype.val (hemb_inj heq)
        rw [hlift_val, hlift_val] at h1
        exact f.injective h1 }⟩
  · -- Case 1: block C is K_{2, 2}-free
    let hproj : ∀ {x : GluedVert T H n' pin}, InBlock C x → W := fun {x} hx ↦
      match x, hx with
      | .inl h, _ => h.1
      | .inr ⟨_, .case1 _ _ u⟩, _ => u.1
      | .inr ⟨_, .case2 h2 _ _⟩, hEq => absurd (hEq ▸ h2) hC
    have hproj_adj : ∀ {x y : GluedVert T H n' pin} (hx : InBlock C x) (hy : InBlock C y),
        (gluedGraph T H n' t pin).Adj x y → T.Adj (hproj hx) (hproj hy) := by
      intro x y hx hy hadj
      rcases x with h₁ | ⟨C₁, z₁⟩ <;> rcases y with h₂ | ⟨C₂, z₂⟩
      · rcases hadj with hTadj | ⟨C', hC', hh₁, hh₂, hF⟩
        · exact absurd hTadj (not_adj_of_mem_compNbrs hT hx hy)
        · have hne : h₁.1 ≠ h₂.1 := fun h ↦ by
            have : (⟨h₁.1, hh₁⟩ : ↥(compNbrs T H C')) = ⟨h₂.1, hh₂⟩ := Subtype.ext h
            rw [this] at hF; exact (furediGraph n' t).loopless.irrefl _ hF
          have hEq : C' = C := eq_of_mem_compNbrs_inter hT hh₁ hh₂ hx hy hne
          exact absurd (hEq ▸ hC') hC
      · rcases z₂ with ⟨_, _, u₂⟩ | ⟨h2, _, _⟩
        · exact SimpleGraph.Adj.symm (G := T) hadj
        · exact absurd (hy ▸ h2) hC
      · rcases z₁ with ⟨_, _, u₁⟩ | ⟨h1, _, _⟩
        · exact hadj
        · exact absurd (hx ▸ h1) hC
      · rcases z₁ with ⟨_, _, u₁⟩ | ⟨h1, _, _⟩
        · rcases z₂ with ⟨_, _, u₂⟩ | ⟨h2, _, _⟩
          · rcases hadj with ⟨rfl, _, hTadj⟩; exact hTadj
          · exact absurd (hy ▸ h2) hC
        · exact absurd (hx ▸ h1) hC
    have hne_proj : ∀ {x y z₁ z₂ : GluedVert T H n' pin}
        (hx : InBlock C x) (hy : InBlock C y) (hz₁ : InBlock C z₁) (hz₂ : InBlock C z₂),
        x ≠ y → z₁ ≠ z₂ →
        (gluedGraph T H n' t pin).Adj x z₁ → (gluedGraph T H n' t pin).Adj y z₁ →
        (gluedGraph T H n' t pin).Adj x z₂ → (gluedGraph T H n' t pin).Adj y z₂ →
        hproj hx ≠ hproj hy := by
      intro x y z₁ z₂ hx hy _ _ hxy hzz ex1 ey1 ex2 ey2 heq
      rcases x with hx' | ⟨Cx, gx⟩ <;> rcases y with hy' | ⟨Cy, gy⟩
      · exact hxy (congrArg Sum.inl (Subtype.ext heq))
      · rcases gy with ⟨_, _, uy⟩ | ⟨h2, _, _⟩
        · dsimp only [hproj] at heq
          exact notMem_H_of_mem_compVerts uy.2 (heq ▸ hx'.2)
        · exact absurd (hy ▸ h2) hC
      · rcases gx with ⟨_, _, ux⟩ | ⟨h1, _, _⟩
        · dsimp only [hproj] at heq
          exact notMem_H_of_mem_compVerts ux.2 (heq.symm ▸ hy'.2)
        · exact absurd (hx ▸ h1) hC
      · change Cx = C at hx; change Cy = C at hy
        subst Cx; subst Cy
        rcases gx with ⟨h1, jx, ux⟩ | ⟨h1, _, _⟩
        · rcases gy with ⟨h2, jy, uy⟩ | ⟨h2, _, _⟩
          · have huxy : ux = uy := Subtype.ext heq
            have hjne : jx ≠ jy := fun hj ↦ hxy (by subst huxy; subst hj; rfl)
            have hz_inl : ∀ {z : GluedVert T H n' pin},
                (gluedGraph T H n' t pin).Adj (.inr ⟨C, .case1 h1 jx ux⟩) z →
                (gluedGraph T H n' t pin).Adj (.inr ⟨C, .case1 h2 jy uy⟩) z →
                ∃ h : ↥H, z = .inl h ∧ T.Adj ux.1 h.1 := by
              intro z exz eyz
              rcases z with hz | ⟨Cz, gz⟩
              · exact ⟨hz, rfl, exz⟩
              · rcases exz with ⟨rfl, hex⟩
                rcases eyz with ⟨_, hey⟩
                rcases gz with ⟨_, jz, _⟩ | ⟨h3, _, _⟩
                · exact absurd (hex.1.trans hey.1.symm) hjne
                · exact absurd h3 hC
            obtain ⟨h₁, hz1, hadj₁⟩ := hz_inl ex1 ey1
            obtain ⟨h₂, hz2, hadj₂⟩ := hz_inl ex2 ey2
            have hhne : h₁.1 ≠ h₂.1 := fun h ↦
              hzz (hz1.trans ((congrArg Sum.inl (Subtype.ext h)).trans hz2.symm))
            exact hhne ((isTwoClosed_def T H).mp hH ux.1 (notMem_H_of_mem_compVerts ux.2)
              h₁.1 h₁.2 h₂.1 h₂.2 hadj₁ hadj₂)
          · exact absurd h2 hC
        · exact absurd h1 hC
    have hw₁C : InBlock C w₁ := hallC ⟨1, by omega⟩
    exact not_fourCycle_in_tree hT
      (hne_proj haC hbC hw₀C hw₁C hab hw01
        (h_adj 0 ⟨0, by omega⟩) (h_adj 1 ⟨0, by omega⟩)
        (h_adj 0 ⟨1, by omega⟩) (h_adj 1 ⟨1, by omega⟩))
      (hne_proj hw₀C hw₁C haC hbC hw01 hab
        (h_adj 0 ⟨0, by omega⟩).symm (h_adj 0 ⟨1, by omega⟩).symm
        (h_adj 1 ⟨0, by omega⟩).symm (h_adj 1 ⟨1, by omega⟩).symm)
      (hproj_adj haC hw₀C (h_adj 0 ⟨0, by omega⟩))
      (hproj_adj hw₀C hbC (h_adj 1 ⟨0, by omega⟩).symm)
      (hproj_adj hbC hw₁C (h_adj 1 ⟨1, by omega⟩))
      (hproj_adj hw₁C haC (h_adj 0 ⟨1, by omega⟩).symm)

private lemma card_gluedVert_le {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W)
    (n' : ℕ) (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n')
    [Fintype (ComplComp T H)]
    [∀ C, Fintype (GadgetInt T H n' pin C)] :
    Fintype.card (GluedVert T H n' pin) ≤ #H + n' * Fintype.card W := by
  classical
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma]
  refine Nat.add_le_add_left ?_ #H
  have hcomp : ∀ C : ComplComp T H,
      Fintype.card (GadgetInt T H n' pin C) ≤ n' * #(compVerts T H C) := fun C ↦ by
    by_cases hC : IsCase2 T H C
    · have h1 : Fintype.card (GadgetInt T H n' pin C) ≤ n' := by
        rw [Fintype.card_congr (gadgetIntEquivCase2 hC)]
        calc Fintype.card {v : Fin n' // ∀ h : ↥(compNbrs T H C), pin C hC h ≠ v}
            ≤ Fintype.card (Fin n') := Fintype.card_subtype_le _
          _ = n' := Fintype.card_fin n'
      have hpos : 1 ≤ #(compVerts T H C) := Finset.Nonempty.card_pos (compVerts_nonempty C)
      calc Fintype.card (GadgetInt T H n' pin C) ≤ n' := h1
        _ = n' * 1 := (Nat.mul_one n').symm
        _ ≤ n' * #(compVerts T H C) := Nat.mul_le_mul_left n' hpos
    · rw [Fintype.card_congr (gadgetIntEquivCase1 hC), Fintype.card_prod, Fintype.card_fin,
        Fintype.card_coe]
  calc ∑ C : ComplComp T H, Fintype.card (GadgetInt T H n' pin C)
      ≤ ∑ C : ComplComp T H, n' * #(compVerts T H C) := Finset.sum_le_sum fun C _ ↦ hcomp C
    _ = n' * ∑ C : ComplComp T H, #(compVerts T H C) := (Finset.mul_sum _ _ _).symm
    _ ≤ n' * Fintype.card W := Nat.mul_le_mul_left n' (sum_card_compVerts_le T H)

private def compExtSet {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W) (n' t : ℕ)
    (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n')
    (C : ComplComp T H) : Type _ :=
  {g : ↥(compVerts T H C) → GadgetInt T H n' pin C //
    Function.Injective g ∧
    (∀ u₁ u₂ : ↥(compVerts T H C), T.Adj u₁.1 u₂.1 →
      (gluedGraph T H n' t pin).Adj (.inr ⟨C, g u₁⟩) (.inr ⟨C, g u₂⟩)) ∧
    (∀ (u : ↥(compVerts T H C)) (h : ↥H), T.Adj u.1 h.1 →
      (gluedGraph T H n' t pin).Adj (.inr ⟨C, g u⟩) (.inl h))}

private lemma prod_compExtSet_le_pinnedCopyCount {W : Type*} [Fintype W] (T : SimpleGraph W)
    (H S : Finset W) (hSH : S ⊆ H) (n' t n : ℕ)
    (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n')
    (ι : GluedVert T H n' pin ↪ Fin n) (x : W → Fin n)
    (hx : ∀ w (hw : w ∈ H), x w = ι (.inl ⟨w, hw⟩))
    [Fintype (ComplComp T H)] :
    ∏ C : ComplComp T H, Nat.card (compExtSet T H n' t pin C) ≤
      pinnedCopyCount T S ((gluedGraph T H n' t pin).map ι) x := by
  classical
  have _ : Finite (T.Copy ((gluedGraph T H n' t pin).map ι)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let assemble : ((C : ComplComp T H) → compExtSet T H n' t pin C) →
      {f : T.Copy ((gluedGraph T H n' t pin).map ι) // ∀ w ∈ S, f w = x w} := fun φ ↦
    ⟨{ toHom :=
        { toFun := fun w ↦ ι <|
            if hw : w ∈ H then .inl ⟨w, hw⟩
            else
              let C := (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨w, hw⟩
              .inr ⟨C, (φ C).1 ⟨w, mem_compVerts.mpr ⟨hw, rfl⟩⟩⟩
          map_rel' := by
            intro u v huv
            have hadj : (gluedGraph T H n' t pin).Adj
                (if hw : u ∈ H then .inl ⟨u, hw⟩
                else .inr ⟨(T.induce (Hᶜ : Set W)).connectedComponentMk ⟨u, hw⟩,
                  (φ _).1 ⟨u, mem_compVerts.mpr ⟨hw, rfl⟩⟩⟩)
                (if hw : v ∈ H then .inl ⟨v, hw⟩
                else .inr ⟨(T.induce (Hᶜ : Set W)).connectedComponentMk ⟨v, hw⟩,
                  (φ _).1 ⟨v, mem_compVerts.mpr ⟨hw, rfl⟩⟩⟩) := by
              by_cases hu : u ∈ H <;> by_cases hv : v ∈ H
              · simp only [hu, hv, ↓reduceDIte]
                exact Or.inl huv
              · simp only [hu, hv, ↓reduceDIte]
                let C := (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨v, hv⟩
                exact ((φ C).2.2.2 ⟨v, mem_compVerts.mpr ⟨hv, rfl⟩⟩ ⟨u, hu⟩ huv.symm).symm
              · simp only [hu, hv, ↓reduceDIte]
                let C := (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨u, hu⟩
                exact (φ C).2.2.2 ⟨u, mem_compVerts.mpr ⟨hu, rfl⟩⟩ ⟨v, hv⟩ huv
              · simp only [hu, hv, ↓reduceDIte]
                have hC : (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨u, hu⟩ =
                    (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨v, hv⟩ :=
                  ConnectedComponent.sound (Adj.reachable (show (T.induce (Hᶜ : Set W)).Adj
                    ⟨u, hu⟩ ⟨v, hv⟩ from huv))
                set C := (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨u, hu⟩
                have hvC : v ∈ compVerts T H C := mem_compVerts.mpr ⟨hv, hC.symm⟩
                have hsig_eq : ∀ {C₁ C₂ : ComplComp T H} (h : C₁ = C₂)
                    (h1 : v ∈ compVerts T H C₁) (h2 : v ∈ compVerts T H C₂),
                    (⟨C₁, (φ C₁).1 ⟨v, h1⟩⟩ : Σ C', GadgetInt T H n' pin C') =
                      ⟨C₂, (φ C₂).1 ⟨v, h2⟩⟩ := by
                  rintro C₁ _ rfl _ _; rfl
                rw [hsig_eq hC.symm (mem_compVerts.mpr ⟨hv, rfl⟩) hvC]
                exact (φ C).2.2.1 ⟨u, mem_compVerts.mpr ⟨hu, rfl⟩⟩ ⟨v, hvC⟩ huv
            exact ⟨ι.injective.ne ((gluedGraph T H n' t pin).ne_of_adj hadj),
              _, _, hadj, rfl, rfl⟩ }
       injective' := by
        intro u v heq
        have heq' : (if hw : u ∈ H then Sum.inl ⟨u, hw⟩
            else Sum.inr ⟨(T.induce (Hᶜ : Set W)).connectedComponentMk ⟨u, hw⟩,
              (φ _).1 ⟨u, mem_compVerts.mpr ⟨hw, rfl⟩⟩⟩ : GluedVert T H n' pin) =
            (if hw : v ∈ H then Sum.inl ⟨v, hw⟩
            else Sum.inr ⟨(T.induce (Hᶜ : Set W)).connectedComponentMk ⟨v, hw⟩,
              (φ _).1 ⟨v, mem_compVerts.mpr ⟨hw, rfl⟩⟩⟩) := ι.injective heq
        by_cases hu : u ∈ H <;> by_cases hv : v ∈ H
        · simp only [hu, hv, ↓reduceDIte] at heq'
          exact congrArg Subtype.val (Sum.inl.inj heq')
        · simp only [hu, hv, ↓reduceDIte] at heq'
          exact absurd heq' (by simp)
        · simp only [hu, hv, ↓reduceDIte] at heq'
          exact absurd heq' (by simp)
        · simp only [hu, hv, ↓reduceDIte] at heq'
          have hsig := Sum.inr.inj heq'
          set C₁ := (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨u, hu⟩
          set C₂ := (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨v, hv⟩
          have hCeq : C₁ = C₂ := congrArg Sigma.fst hsig
          have hval : ∀ {C₁' C₂' : ComplComp T H} (h : C₁' = C₂')
              (hu' : u ∈ compVerts T H C₁') (hv' : v ∈ compVerts T H C₂')
              (hv1 : v ∈ compVerts T H C₁'),
              (⟨C₁', (φ C₁').1 ⟨u, hu'⟩⟩ : Σ C', GadgetInt T H n' pin C') =
                ⟨C₂', (φ C₂').1 ⟨v, hv'⟩⟩ →
              (φ C₁').1 ⟨u, hu'⟩ = (φ C₁').1 ⟨v, hv1⟩ := by
            rintro C₁' _ rfl _ _ _ hs
            exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
          have hφ := hval hCeq (mem_compVerts.mpr ⟨hu, rfl⟩) (mem_compVerts.mpr ⟨hv, rfl⟩)
            (mem_compVerts.mpr ⟨hv, hCeq.symm⟩) hsig
          exact congrArg Subtype.val ((φ C₁).2.1 hφ) },
     fun w hw ↦ by
      have hwH : w ∈ H := hSH hw
      change ι (if hw : w ∈ H then Sum.inl ⟨w, hw⟩ else _) = x w
      split_ifs
      exact (hx w hwH).symm⟩
  have hinj : Function.Injective assemble := by
    intro φ₁ φ₂ heq
    funext C
    apply Subtype.ext; funext ⟨u, hu⟩
    have huH : u ∉ H := notMem_H_of_mem_compVerts hu
    have hmk : (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨u, huH⟩ = C := (mem_compVerts.mp hu).2
    have hf : (if hw : u ∈ H then Sum.inl ⟨u, hw⟩
        else Sum.inr ⟨(T.induce (Hᶜ : Set W)).connectedComponentMk ⟨u, hw⟩,
          (φ₁ _).1 ⟨u, mem_compVerts.mpr ⟨hw, rfl⟩⟩⟩ : GluedVert T H n' pin) =
        (if hw : u ∈ H then Sum.inl ⟨u, hw⟩
        else Sum.inr ⟨(T.induce (Hᶜ : Set W)).connectedComponentMk ⟨u, hw⟩,
          (φ₂ _).1 ⟨u, mem_compVerts.mpr ⟨hw, rfl⟩⟩⟩) :=
      ι.injective (DFunLike.congr_fun (congrArg Subtype.val heq) u)
    simp only [huH, ↓reduceDIte] at hf
    have hsig := Sum.inr.inj hf
    subst hmk
    exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
  rw [pinnedCopyCount_def, ← Nat.card_pi]
  exact Nat.card_le_card_of_injective assemble hinj

private lemma card_compExtSet_case1 {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W)
    (n' t : ℕ) (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n')
    {C : ComplComp T H} (hC : ¬ IsCase2 T H C) :
    n' ≤ Nat.card (compExtSet T H n' t pin C) := by
  classical
  let _ := fintypeGadgetInt T H n' pin C
  have _ : Finite (compExtSet T H n' t pin C) := Subtype.finite
  let f : Fin n' → compExtSet T H n' t pin C := fun j ↦
    ⟨fun u ↦ .case1 hC j u,
      fun u₁ u₂ h ↦ by cases h; rfl,
      fun u₁ u₂ hadj ↦ ⟨rfl, rfl, hadj⟩,
      fun u h hadj ↦ hadj⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ h
    obtain ⟨u₀, hu₀⟩ := compVerts_nonempty C
    have hval := congrFun (congrArg Subtype.val h) ⟨u₀, hu₀⟩
    cases hval; rfl
  simpa using Nat.card_le_card_of_injective f hinj

private lemma card_compExtSet_case2 {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W)
    (H : Finset W) {n' t : ℕ} (hn' : 1 ≤ n')
    (pin : ∀ C : ComplComp T H, IsCase2 T H C → ↥(compNbrs T H C) ↪ Fin n')
    {C : ComplComp T H} (hC : IsCase2 T H C) :
    pinnedCopyCount (T.induce ((compVerts T H C ∪ compNbrs T H C : Finset W) : Set W))
      (Finset.univ.filter fun w ↦ w.1 ∈ compNbrs T H C) (furediGraph n' t)
      (fun w ↦ if hw : w.1 ∈ compNbrs T H C then pin C hC ⟨w.1, hw⟩ else ⟨0, by omega⟩) ≤
      Nat.card (compExtSet T H n' t pin C) := by
  classical
  let _ := fintypeGadgetInt T H n' pin C
  have _ : Finite (compExtSet T H n' t pin C) := Subtype.finite
  let U : Finset W := compVerts T H C ∪ compNbrs T H C
  let S : Finset ↥(U : Set W) := Finset.univ.filter fun w ↦ w.1 ∈ compNbrs T H C
  let T_C := T.induce (U : Set W)
  let x : ↥(U : Set W) → Fin n' :=
    fun w ↦ if hw : w.1 ∈ compNbrs T H C then pin C hC ⟨w.1, hw⟩ else ⟨0, by omega⟩
  rw [pinnedCopyCount_def]
  let toExt : {f : T_C.Copy (furediGraph n' t) // ∀ w ∈ S, f w = x w} →
      compExtSet T H n' t pin C := fun ⟨f, hf⟩ ↦
    ⟨fun u ↦ .case2 hC (f ⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_left _ u.2)⟩) (fun h heq ↦ by
        have hmemS : (⟨h.1, Finset.mem_coe.mpr (Finset.mem_union_right _ h.2)⟩ : ↥(U : Set W)) ∈
            S := by simp [S, h.2]
        have hfh := hf ⟨h.1, Finset.mem_coe.mpr (Finset.mem_union_right _ h.2)⟩ hmemS
        simp only [x, h.2, ↓reduceDIte] at hfh
        have hinj := f.injective (hfh.trans heq)
        exact notMem_H_of_mem_compVerts u.2 (congrArg Subtype.val hinj ▸ (mem_compNbrs.mp h.2).1)),
      fun u₁ u₂ heq ↦ by
        injection heq with hval
        have hu_eq : u₁.1 = u₂.1 := congrArg (Subtype.val : ↥(U : Set W) → W) (f.injective hval)
        exact Subtype.ext hu_eq,
      fun u₁ u₂ hadj ↦ ⟨rfl, f.toHom.map_rel hadj⟩,
      fun u h hadj ↦ by
        have hhN : h.1 ∈ compNbrs T H C := mem_compNbrs.mpr ⟨h.2, u.1, u.2, hadj⟩
        refine ⟨hhN, ?_⟩
        have hmemS : (⟨h.1, Finset.mem_coe.mpr (Finset.mem_union_right _ hhN)⟩ : ↥(U : Set W)) ∈
            S := by simp [S, hhN]
        have hfh := hf ⟨h.1, Finset.mem_coe.mpr (Finset.mem_union_right _ hhN)⟩ hmemS
        simp only [x, hhN, ↓reduceDIte] at hfh
        rw [← hfh]
        exact f.toHom.map_rel hadj⟩
  have hinj : Function.Injective toExt := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    apply Subtype.ext; apply Copy.ext; rintro ⟨w, hw⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with hwC | hwN
    · have hval := congrFun (congrArg Subtype.val heq) ⟨w, hwC⟩
      injection hval with hfv
    · have hmemS : (⟨w, hw⟩ : ↥(U : Set W)) ∈ S := by simp [S, hwN]
      exact (hf₁ ⟨w, hw⟩ hmemS).trans (hf₂ ⟨w, hw⟩ hmemS).symm
  exact Nat.card_le_card_of_injective toExt hinj

private lemma isBigO_rpow_of_eventually_le {α : ℝ} {f : ℕ → ℝ}
    {c : ℝ} (hc : 0 < c) (hev : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ f n) :
    (fun n : ℕ ↦ (n : ℝ) ^ α) =O[atTop] f := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨c⁻¹, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hle hn
  have hpow : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
  have hfn : 0 ≤ f n := le_trans (mul_nonneg hc.le hpow) hle
  rw [Real.norm_of_nonneg hpow, Real.norm_of_nonneg hfn]
  calc (n : ℝ) ^ α = c⁻¹ * (c * (n : ℝ) ^ α) := by field_simp [hc.ne']
    _ ≤ c⁻¹ * f n := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)

/-- **Universal sharp pinned tree lower bound**: for every finite tree `T`, pinned set `S`, and
`t ≥ 2`, there exist `c > 0` and eventually $K_{2, t}$-free graphs `G` on `Fin n` and
`x : W → Fin n` achieving `c * n ^ (alpha2 T S / 2) ≤ pinnedCopyCount T S G x`. -/
theorem exists_pinnedCopyCount_isOmega_alpha2 {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) (S : Finset W) {t : ℕ} (ht : 2 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (G : SimpleGraph (Fin n)) (x : W → Fin n),
        (completeBipartiteGraph (Fin 2) (Fin t)).Free G ∧
        c * (n : ℝ) ^ ((alpha2 T S : ℝ) / 2) ≤ (pinnedCopyCount T S G x : ℝ) := by
  classical
  obtain ⟨H, hSH, hH, hscore⟩ := exists_isTwoClosed_score2_eq_alpha2 T S
  have _ : Nonempty W := hT.connected.nonempty
  have _ : Finite (ComplComp T H) :=
    Finite.of_surjective (T.induce (Hᶜ : Set W)).connectedComponentMk fun C ↦ C.exists_rep
  let _ : Fintype (ComplComp T H) := Fintype.ofFinite _
  set K := Fintype.card W
  have hK : 1 ≤ K := Fintype.card_pos
  have hcase2 : ∀ C : ComplComp T H, IsCase2 T H C →
      ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n' ≥ N₀, ∃ hn1 : 1 ≤ n',
        ∃ y : ↥(compNbrs T H C) ↪ Fin n',
          c * (n' : ℝ) ^ (((max 2 (compCard T H C + 1 - compBridgeCount T H C) : ℕ) : ℝ) / 2) ≤
            (pinnedCopyCount (T.induce ((compVerts T H C ∪ compNbrs T H C : Finset W) : Set W))
              (Finset.univ.filter fun w ↦ w.1 ∈ compNbrs T H C) (furediGraph n' t)
              (fun w ↦ if hw : w.1 ∈ compNbrs T H C then y ⟨w.1, hw⟩ else ⟨0, by omega⟩) : ℝ) := by
    intro C hC
    let U : Finset W := compVerts T H C ∪ compNbrs T H C
    let SC : Finset ↥(U : Set W) := Finset.univ.filter fun w ↦ w.1 ∈ compNbrs T H C
    let T_C := T.induce (U : Set W)
    have hT_C : T_C.IsTree := isTree_induce_compVerts_union_compNbrs hT H C
    obtain ⟨c, N₀, hc, hN₀⟩ := exists_pinned_furedi_lower T_C hT_C SC ht
    let eSN : ↥SC ≃ ↥(compNbrs T H C) :=
      { toFun := fun ⟨⟨w, _⟩, hw⟩ ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ hw)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcardU : Fintype.card ↥(U : Set W) = compCard T H C + compBridgeCount T H C :=
      card_compVerts_union_compNbrs hT H C
    have hcardS : #SC = compBridgeCount T H C := by
      rw [← Fintype.card_coe, Fintype.card_congr eSN, Fintype.card_coe,
        compBridgeCount_eq_card_compNbrs hT]
    have hexp : ((Fintype.card ↥(U : Set W) : ℝ) + 1) / 2 - (#SC : ℝ) =
        ((max 2 (compCard T H C + 1 - compBridgeCount T H C) : ℕ) : ℝ) / 2 := by
      rw [hcardU, hcardS]
      have h3 : 3 ≤ compCard T H C + 1 - compBridgeCount T H C := hC
      have hmax : max 2 (compCard T H C + 1 - compBridgeCount T H C) =
          compCard T H C + 1 - compBridgeCount T H C := max_eq_right (by omega)
      rw [hmax, Nat.cast_sub (by omega : compBridgeCount T H C ≤ compCard T H C + 1),
        Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨c, N₀, hc, fun n' hn' ↦ ?_⟩
    obtain ⟨hn1, y₀, hy₀⟩ := hN₀ n' hn'
    refine ⟨hn1, eSN.symm.toEmbedding.trans y₀, ?_⟩
    rw [← hexp]
    refine hy₀.trans_eq (congrArg Nat.cast (pinnedCopyCount_eq_of_eqOn T_C _ fun w hw ↦ ?_))
    have hwN : w.1 ∈ compNbrs T H C := (Finset.mem_filter.mp hw).2
    simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, eSN]
    split_ifs
    exact congrArg y₀ (Subtype.ext rfl)
  choose c2 N2 hc2 hN2 using hcase2
  let cComp : ComplComp T H → ℝ := fun C ↦ if hC : IsCase2 T H C then c2 C hC else 1
  have hcComp_pos : ∀ C : ComplComp T H, 0 < cComp C := fun C ↦ by
    dsimp [cComp]
    split_ifs with hC
    · exact hc2 C hC
    · exact one_pos
  let N_max : ℕ :=
    Finset.univ.sup fun C : ComplComp T H ↦ if hC : IsCase2 T H C then N2 C hC else 1
  let cOut : ℝ := (∏ C : ComplComp T H, cComp C) /
    ((2 * (K : ℝ)) ^ ((alpha2 T S : ℝ) / 2))
  have hcOut : 0 < cOut := div_pos (Finset.prod_pos fun C _ ↦ hcComp_pos C)
    (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨cOut, hcOut, ?_⟩
  filter_upwards [eventually_ge_atTop (max (#H + K * max N_max 1) (2 * (#H + K)))] with n hn
  have hnH : #H + K * max N_max 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 * (#H + K) ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  set n' := (n - #H) / K
  have hn'_ge : max N_max 1 ≤ n' := (Nat.le_div_iff_mul_le hK).mpr (by rw [Nat.mul_comm]; omega)
  have hn'1 : 1 ≤ n' := le_trans (le_max_right _ _) hn'_ge
  have hn'_big : (n : ℝ) / (2 * (K : ℝ)) ≤ (n' : ℝ) := by
    have hdiv : n' * K + K > n - #H := by
      have h1 : K * n' + (n - #H) % K = n - #H := Nat.div_add_mod (n - #H) K
      rw [Nat.mul_comm] at h1
      have h2 := Nat.mod_lt (n - #H) hK
      omega
    have hR : (n : ℝ) ≤ 2 * (K : ℝ) * (n' : ℝ) := by
      have h2 : (n : ℝ) - (#H : ℝ) < (n' : ℝ) * (K : ℝ) + (K : ℝ) := by
        have := (Nat.cast_lt (α := ℝ)).mpr hdiv
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul] at this
        exact this
      have h3 : 2 * ((#H : ℝ) + (K : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hpin_ex : ∀ (C : ComplComp T H) (hC : IsCase2 T H C),
      ∃ y : ↥(compNbrs T H C) ↪ Fin n',
        c2 C hC *
            (n' : ℝ) ^ (((max 2 (compCard T H C + 1 - compBridgeCount T H C) : ℕ) : ℝ) / 2) ≤
          (pinnedCopyCount (T.induce ((compVerts T H C ∪ compNbrs T H C : Finset W) : Set W))
            (Finset.univ.filter fun w ↦ w.1 ∈ compNbrs T H C) (furediGraph n' t)
            (fun w ↦ if hw : w.1 ∈ compNbrs T H C then y ⟨w.1, hw⟩ else ⟨0, by omega⟩) : ℝ) := by
    intro C hC
    have hle : N2 C hC ≤ n' := by
      have h1 : N2 C hC ≤ N_max := by
        simpa [N_max, hC] using Finset.le_sup (f := fun C' : ComplComp T H ↦
          if hC' : IsCase2 T H C' then N2 C' hC' else 1) (Finset.mem_univ C)
      exact h1.trans ((le_max_left _ _).trans hn'_ge)
    exact (hN2 C hC n' hle).2
  choose pin hpin using hpin_ex
  let _ : ∀ C : ComplComp T H, Fintype (GadgetInt T H n' pin C) := fintypeGadgetInt T H n' pin
  let G := gluedGraph T H n' t pin
  have hcardG : Fintype.card (GluedVert T H n' pin) ≤ n := by
    refine (card_gluedVert_le T H n' pin).trans ?_
    have hmul : n' * Fintype.card W ≤ n - #H := Nat.div_mul_le_self (n - #H) K
    omega
  let ι : GluedVert T H n' pin ↪ Fin n :=
    (Fintype.equivFin (GluedVert T H n' pin)).toEmbedding.trans (Fin.castLEEmb hcardG)
  have hfree_map : (completeBipartiteGraph (Fin 2) (Fin t)).Free (G.map ι) := by
    have hnoiso : ∀ w : Fin 2 ⊕ Fin t,
        ∃ w', (completeBipartiteGraph (Fin 2) (Fin t)).Adj w w' := by
      rintro (i | j)
      · exact ⟨.inr ⟨0, by omega⟩, by simp [completeBipartiteGraph_adj]⟩
      · exact ⟨.inl 0, by simp [completeBipartiteGraph_adj]⟩
    exact (free_map_iff_of_forall_exists_adj hnoiso G ι).mpr (free_k2t_gluedGraph hT hH ht pin)
  let x : W → Fin n := fun w ↦ if hw : w ∈ H then ι (.inl ⟨w, hw⟩) else ⟨0, by omega⟩
  have hx : ∀ w (hw : w ∈ H), x w = ι (.inl ⟨w, hw⟩) := fun w hw ↦ by simp [x, hw]
  have hterm : ∀ C : ComplComp T H,
      cComp C *
          (n' : ℝ) ^ (((max 2 (compCard T H C + 1 - compBridgeCount T H C) : ℕ) : ℝ) / 2) ≤
        (Nat.card (compExtSet T H n' t pin C) : ℝ) := fun C ↦ by
    by_cases hC : IsCase2 T H C
    · simp only [cComp, hC, ↓reduceDIte]
      exact (hpin C hC).trans (Nat.cast_le.mpr (card_compExtSet_case2 T H hn'1 pin hC))
    · simp only [cComp, hC, ↓reduceDIte, one_mul]
      have hmax : max 2 (compCard T H C + 1 - compBridgeCount T H C) = 2 := by
        unfold IsCase2 at hC; omega
      rw [hmax]; norm_num
      exact Nat.cast_le.mpr (card_compExtSet_case1 T H n' t pin hC)
  have hprod_ge : (∏ C : ComplComp T H, cComp C) * (n' : ℝ) ^ ((alpha2 T S : ℝ) / 2) ≤
      (pinnedCopyCount T S (G.map ι) x : ℝ) := by
    have h1 : ∏ C : ComplComp T H,
        (cComp C *
          (n' : ℝ) ^ (((max 2 (compCard T H C + 1 - compBridgeCount T H C) : ℕ) : ℝ) / 2)) ≤
        ∏ C : ComplComp T H, (Nat.card (compExtSet T H n' t pin C) : ℝ) :=
      Finset.prod_le_prod₀ (fun C _ ↦ mul_nonneg (hcComp_pos C).le (by positivity))
        (fun C _ ↦ hterm C)
    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (Nat.cast_pos.mpr hn'1)] at h1
    have hsum_exp : ∑ C : ComplComp T H,
        (((max 2 (compCard T H C + 1 - compBridgeCount T H C) : ℕ) : ℝ) / 2) =
        (alpha2 T S : ℝ) / 2 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← Nat.cast_sum, ← score2_eq, hscore]
    rw [hsum_exp] at h1
    exact h1.trans
      (by exact_mod_cast prod_compExtSet_le_pinnedCopyCount T H S hSH n' t n pin ι x hx)
  have hpow_le : ((n : ℝ) / (2 * (K : ℝ))) ^ ((alpha2 T S : ℝ) / 2) ≤
      (n' : ℝ) ^ ((alpha2 T S : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hn'_big (by positivity)
  rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity)] at hpow_le
  refine ⟨G.map ι, x, hfree_map, ?_⟩
  calc cOut * (n : ℝ) ^ ((alpha2 T S : ℝ) / 2)
      = (∏ C : ComplComp T H, cComp C) *
          ((n : ℝ) ^ ((alpha2 T S : ℝ) / 2) / (2 * (K : ℝ)) ^ ((alpha2 T S : ℝ) / 2)) := by
        dsimp only [cOut]; ring
    _ ≤ (∏ C : ComplComp T H, cComp C) * (n' : ℝ) ^ ((alpha2 T S : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hpow_le (Finset.prod_nonneg fun C _ ↦ (hcComp_pos C).le)
    _ ≤ (pinnedCopyCount T S (G.map ι) x : ℝ) := hprod_ge

/-- **Universal sharp tree lower bound**: for every finite tree `T` and `t ≥ 2`,
`ex(n, T, K_{2, t}) = Ω(n ^ (alpha2 T ∅ / 2))`. -/
theorem generalizedExtremalNumber_isTree_isOmega_alpha2 {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) {t : ℕ} (ht : 2 ≤ t) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((alpha2 T ∅ : ℝ) / 2)) =O[atTop]
      (fun n : ℕ ↦
        (generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) := by
  obtain ⟨c, hc, hev⟩ := exists_pinnedCopyCount_isOmega_alpha2 T hT ∅ ht
  have hAut_pos : 0 < Nat.card (T ≃g T) := by
    have : Finite (T ≃g T) :=
      Finite.of_injective RelIso.toEquiv fun _ _ h ↦ by ext x; exact Equiv.congr_fun h x
    exact Nat.card_pos
  refine isBigO_rpow_of_eventually_le (div_pos hc (Nat.cast_pos.mpr hAut_pos)) ?_
  filter_upwards [hev] with n ⟨G, x, hfree, hle⟩
  have hcopy : (pinnedCopyCount T ∅ G x : ℝ) ≤
      (Nat.card (T ≃g T) : ℝ) *
        (generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := by
    rw [pinnedCopyCount_empty, labelledCopyCount_eq_card_iso_mul_copyCount]
    have hle_nat : Nat.card (T ≃g T) * G.copyCount T ≤
        Nat.card (T ≃g T) *
          generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin t)) :=
      Nat.mul_le_mul_left _ (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hfree)
    exact_mod_cast hle_nat
  have hprod : c * (n : ℝ) ^ ((alpha2 T ∅ : ℝ) / 2) ≤
      (generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) *
        (Nat.card (T ≃g T) : ℝ) := by
    linarith [hle, hcopy]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hAut_pos)).mpr hprod

end UniversalLowerBound

/-! ### 2. Two-Closure Upper Bound and Asymptotic Exponent Comparison -/

section TwoClosureUpper

private lemma pinnedCopyCount_univ_le_one {W V : Type*} [Fintype W] (H : SimpleGraph W)
    (G : SimpleGraph V) (x : W → V) : pinnedCopyCount H Finset.univ G x ≤ 1 := by
  rw [pinnedCopyCount_def]
  have hsub : Subsingleton {f : H.Copy G // ∀ w ∈ (Finset.univ : Finset W), f w = x w} :=
    ⟨fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ Subtype.ext (Copy.ext fun w ↦
      (hf₁ w (Finset.mem_univ w)).trans (hf₂ w (Finset.mem_univ w)).symm)⟩
  by_cases hne : Nonempty {f : H.Copy G // ∀ w ∈ (Finset.univ : Finset W), f w = x w}
  · let _ : Fintype {f : H.Copy G // ∀ w ∈ (Finset.univ : Finset W), f w = x w} :=
      Fintype.ofSubsingleton hne.some
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  · have _ : IsEmpty {f : H.Copy G // ∀ w ∈ (Finset.univ : Finset W), f w = x w} :=
      not_nonempty_iff.mp hne
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le 1

private lemma pinnedCopyCount_le_of_twoClosure_eq_univ_aux {W V : Type*} [Fintype W] [Finite V]
    (H : SimpleGraph W) {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    ∀ k : ℕ, ∀ S : Finset W, Fintype.card W - #S = k → twoClosure H S = Finset.univ →
      ∀ x : W → V, pinnedCopyCount H S G x ≤ (t - 1) ^ k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro k
  induction k with
  | zero =>
      intro S hcard _ x
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by
        have := Finset.card_le_univ S; omega)
      subst hSuniv
      simpa using pinnedCopyCount_univ_le_one H G x
  | succ m ih =>
      intro S hcard hcl x
      have hne : S ≠ Finset.univ := by
        intro h; rw [h, Finset.card_univ] at hcard; omega
      have hnot : ¬ IsTwoClosed H S := by
        intro h2
        have hsub := twoClosure_subset_of_isTwoClosed H Subset.rfl h2
        rw [hcl] at hsub
        exact hne (Finset.eq_univ_iff_forall.mpr fun w ↦ hsub (Finset.mem_univ w))
      rw [isTwoClosed_def] at hnot
      push Not at hnot
      obtain ⟨v, hv, u₁, hu₁, u₂, hu₂, hadj₁, hadj₂, hune⟩ := hnot
      have hcl' : twoClosure H (insert v S) = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun w ↦ ?_
        have hsub := twoClosure_subset_of_isTwoClosed H
          ((Finset.subset_insert v S).trans (subset_twoClosure H (insert v S)))
          (isTwoClosed_twoClosure H (insert v S))
        rw [hcl] at hsub
        exact hsub (Finset.mem_univ w)
      have hcard' : Fintype.card W - #(insert v S) = m := by
        rw [Finset.card_insert_of_notMem hv]; omega
      rw [pow_succ']
      exact pinnedCopyCount_two_neighbors_le H hv hu₁ hu₂ hune hadj₁ hadj₂ ht hfree x
        ((t - 1) ^ m) fun y _ ↦ ih (insert v S) hcard' hcl' _

private lemma labelledCopyCount_le_of_forall_pinnedCopyCount_le {W V : Type*} [Fintype W]
    [Fintype V] (H : SimpleGraph W) (S : Finset W) (G : SimpleGraph V) (M : ℕ)
    (hM : ∀ x : W → V, pinnedCopyCount H S G x ≤ M) :
    G.labelledCopyCount H ≤ Fintype.card V ^ #S * M := by
  classical
  by_cases hV : Nonempty V
  · revert M
    refine Finset.induction_on S ?_ ?_
    · intro M hM
      rw [Finset.card_empty, pow_zero, one_mul, ← pinnedCopyCount_empty H G (fun _ ↦ hV.some)]
      exact hM _
    · intro v S hv ih M hM
      have hstep : ∀ x : W → V, pinnedCopyCount H S G x ≤ Fintype.card V * M := fun x ↦
        pinnedCopyCount_le_card_mul H hv G x M fun y ↦ hM _
      calc G.labelledCopyCount H ≤ Fintype.card V ^ #S * (Fintype.card V * M) := ih _ hstep
        _ = Fintype.card V ^ #(insert v S) * M := by
            rw [Finset.card_insert_of_notMem hv, pow_succ]; ring
  · by_cases hW : Nonempty W
    · have : IsEmpty (H.Copy G) := ⟨fun f ↦ hV ⟨f hW.some⟩⟩
      rw [labelledCopyCount, Fintype.card_eq_nat_card, Nat.card_of_isEmpty]
      exact Nat.zero_le _
    · have _ : IsEmpty W := not_nonempty_iff.mp hW
      have hSe : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hSe
      rw [Finset.card_empty, pow_zero, one_mul, ← pinnedCopyCount_empty H G isEmptyElim]
      exact hM isEmptyElim

/-- Elementary `2`-closure upper bound: if `twoClosure H S = Finset.univ`, then for `t ≥ 1` and
every `n`, `ex(n, H, K_{2, t}) ≤ (t - 1) ^ (|W| - #S) * n ^ #S`. -/
theorem generalizedExtremalNumber_le_of_twoClosure_eq_univ {W : Type*} [Fintype W]
    (H : SimpleGraph W) (S : Finset W) (hcl : twoClosure H S = Finset.univ)
    {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    generalizedExtremalNumber n H (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      (t - 1) ^ (Fintype.card W - #S) * n ^ #S := by
  classical
  rw [generalizedExtremalNumber_le_iff]
  intro G hfree
  have h1 := labelledCopyCount_le_of_forall_pinnedCopyCount_le H S G
    ((t - 1) ^ (Fintype.card W - #S))
    (pinnedCopyCount_le_of_twoClosure_eq_univ_aux H ht hfree _ S rfl hcl)
  have hAut : 1 ≤ Nat.card (H ≃g H) := by
    have : Finite (H ≃g H) :=
      Finite.of_injective RelIso.toEquiv fun _ _ h ↦ by ext x; exact Equiv.congr_fun h x
    exact Nat.card_pos
  have hcopy : G.copyCount H ≤ G.labelledCopyCount H := by
    rw [labelledCopyCount_eq_card_iso_mul_copyCount]
    exact Nat.le_mul_of_pos_left _ hAut
  rw [Fintype.card_fin, mul_comm] at h1
  exact hcopy.trans h1

private lemma le_of_rpow_isBigO_rpow {a b : ℝ}
    (h : (fun n : ℕ ↦ (n : ℝ) ^ a) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  rw [Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hle, hgt⟩ :=
    ((eventually_ge_atTop 1).and (hC.and (htend.eventually (eventually_gt_atTop (max C 0))))).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le a),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le b)] at hle
  have hdiv : (n : ℝ) ^ (a - b) ≤ C := by
    rw [Real.rpow_sub hn_pos, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos b)]
    exact hle
  linarith [le_max_left C 0]

/-- If `f n ≤ C * n ^ k` for all `n` and `k < a`, then `n ^ a` is not `O(f n)`. -/
theorem not_rpow_isBigO_of_le_const_mul_pow {a : ℝ} {f : ℕ → ℕ} {C k : ℕ}
    (hbound : ∀ n : ℕ, f n ≤ C * n ^ k) (hlt : (k : ℝ) < a) :
    ¬ ((fun n : ℕ ↦ (n : ℝ) ^ a) =O[atTop] (fun n : ℕ ↦ (f n : ℝ))) := by
  intro hO
  have hfO : (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) k)]
    exact_mod_cast hbound n
  linarith [le_of_rpow_isBigO_rpow (hO.trans hfO)]

/-- Any polynomial upper bound `ex(n, T, K_{2, 2}) ≤ C * n ^ k` on a finite tree `T` implies
`alpha2 T ∅ ≤ 2 * k`. -/
theorem alpha2_le_of_generalizedExtremalNumber_le {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) {C k : ℕ}
    (hbound : ∀ n : ℕ,
      generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin 2)) ≤ C * n ^ k) :
    alpha2 T ∅ ≤ 2 * k := by
  have h1 := generalizedExtremalNumber_isTree_isOmega_alpha2 T hT (by decide : 2 ≤ 2)
  have h2 : (fun n : ℕ ↦
      (generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) k)]
    exact_mod_cast hbound n
  have hle := le_of_rpow_isBigO_rpow (h1.trans h2)
  have hR : (alpha2 T ∅ : ℝ) ≤ (2 * k : ℕ) := by push_cast; linarith
  exact_mod_cast hR

end TwoClosureUpper

end Papers.arxiv_2107_10610
