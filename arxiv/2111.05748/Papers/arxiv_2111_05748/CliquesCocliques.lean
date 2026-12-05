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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2111_05748.Structure

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cliques, Cocliques, Chromatic Numbers, and Clique Cover Numbers (Section 5.1)

This module computes the clique number $\omega$, independence number $\alpha$ (denoted $\beta$ in
the paper), chromatic number $\chi$, and clique cover number $\theta(\Gamma)$ (which equals
$\chi(\overline{\Gamma})$) for the extended subgroup sum graph $\Gamma^+_{G,H}$ and the subgroup
sum graph $\Gamma_{G,H}$ of a finite abelian group $G$ and subgroup $H \le G$, together with the
cubic power graph corollary $\Gamma_{cpg}(G) = \Gamma_{G, 3G}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
by constructing explicit optimal colorings on the canonical component decomposition of Theorem 3.2.

## Main declarations

* Component invariants: `cliqueNum_type3ComponentGraph`, `chromaticNumber_type3ComponentGraph`,
  `indepNum_type3ComponentGraph_of_lt`, `indepNum_type3ComponentGraph_of_le`,
  `chromaticNumber_compl_type3ComponentGraph_of_lt`,
  `chromaticNumber_compl_type3ComponentGraph_of_le`.
* Theorem 5.1 (extended subgroup sum graph): `cliqueNum_extendedSubgroupSumGraph`,
  `chromaticNumber_extendedSubgroupSumGraph`, `indepNum_extendedSubgroupSumGraph`,
  `chromaticNumber_compl_extendedSubgroupSumGraph`.
* Theorem 5.1 (subgroup sum graph): `cliqueNum_subgroupSumGraph`,
  `chromaticNumber_subgroupSumGraph`, `indepNum_subgroupSumGraph`,
  `indepNum_subgroupSumGraph_of_lt`, `indepNum_subgroupSumGraph_of_eq`,
  `chromaticNumber_compl_subgroupSumGraph`, `chromaticNumber_compl_subgroupSumGraph_of_lt`,
  `chromaticNumber_compl_subgroupSumGraph_of_eq`.
* Prime-index helpers and Corollary 5.2: `card_nsmulSubgroup_prime`,
  `card_quotient_nsmulSubgroup_prime`, `cliqueNum_cubicPowerGraph`,
  `cliqueNum_cubicPowerGraph_eq_twoTorsionCard_add_ceil`, `chromaticNumber_cubicPowerGraph`.

## Source correspondence

`main.tex` (`arXiv:2111.05748`), Section 5.1 (lines 211–262):
* Theorem 5.1: `cliqueNum_extendedSubgroupSumGraph`,
  `indepNum_extendedSubgroupSumGraph`, `cliqueNum_subgroupSumGraph`, `indepNum_subgroupSumGraph`,
  and the chromatic / clique cover counterparts.
* Corollary 5.2: `cliqueNum_cubicPowerGraph`,
  `cliqueNum_cubicPowerGraph_eq_twoTorsionCard_add_ceil`, `chromaticNumber_cubicPowerGraph`.
-/

public section

namespace Papers.arxiv_2111_05748

open SimpleGraph

/-! ### 1. Coloring, clique number, and independence calculus on disjoint unions -/

section ComponentCalculus

private lemma colorable_sum_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ} :
    (G ⊕g H).Colorable n ↔ G.Colorable n ∧ H.Colorable n := by
  constructor
  · intro hc
    exact ⟨hc.of_hom (Embedding.sumInl (G := G) (H := H)).toHom,
      hc.of_hom (Embedding.sumInr (G := G) (H := H)).toHom⟩
  · rintro ⟨⟨cG⟩, ⟨cH⟩⟩
    refine ⟨Coloring.mk (Sum.elim cG cH) ?_⟩
    rintro (u | u) (v | v) hadj
    · exact cG.valid (sum_adj_inl.mp hadj)
    · exact absurd hadj (not_adj_sum_inl_inr u v)
    · exact absurd hadj.symm (not_adj_sum_inl_inr v u)
    · exact cH.valid (sum_adj_inr.mp hadj)

private lemma colorable_sigmaGraph {ι : Type*} {W : ι → Type*} {F : ∀ i, SimpleGraph (W i)}
    {n : ℕ} (h : ∀ i, (F i).Colorable n) : (sigmaGraph F).Colorable n := by
  let c : ∀ i, (F i).Coloring (Fin n) := fun i ↦ (h i).some
  refine ⟨Coloring.mk (fun x ↦ c x.1 x.2) ?_⟩
  rintro ⟨i, u⟩ ⟨j, v⟩ hadj
  obtain ⟨rfl, hij⟩ := (sigmaGraph_adj_mk F u v).mp hadj
  exact (c i).valid hij

private lemma compl_sum_colorable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : ℕ} (hG : Gᶜ.Colorable a) (hH : Hᶜ.Colorable b) :
    (G ⊕g H)ᶜ.Colorable (a + b) := by
  obtain ⟨cG⟩ := hG
  obtain ⟨cH⟩ := hH
  let col : (G ⊕g H)ᶜ.Coloring (Fin a ⊕ Fin b) :=
    Coloring.mk (Sum.elim (Sum.inl ∘ cG) (Sum.inr ∘ cH)) <| by
      rintro (u | u) (v | v) hadj
      · rw [compl_adj] at hadj
        have hGc : Gᶜ.Adj u v :=
          ⟨fun h ↦ hadj.1 (congrArg Sum.inl h), fun h ↦ hadj.2 (sum_adj_inl.mpr h)⟩
        exact fun h ↦ cG.valid hGc (Sum.inl.inj h)
      · exact Sum.inl_ne_inr
      · exact Sum.inr_ne_inl
      · rw [compl_adj] at hadj
        have hHc : Hᶜ.Adj u v :=
          ⟨fun h ↦ hadj.1 (congrArg Sum.inr h), fun h ↦ hadj.2 (sum_adj_inr.mpr h)⟩
        exact fun h ↦ cH.valid hHc (Sum.inr.inj h)
  simpa [Fintype.card_sum] using col.colorable

private lemma compl_sigmaGraph_colorable {ι : Type*} [Fintype ι] {W : ι → Type*}
    {F : ∀ i, SimpleGraph (W i)} {c : ι → ℕ} (h : ∀ i, (F i)ᶜ.Colorable (c i)) :
    (sigmaGraph F)ᶜ.Colorable (∑ i : ι, c i) := by
  let fc : ∀ i, (F i)ᶜ.Coloring (Fin (c i)) := fun i ↦ (h i).some
  let col : (sigmaGraph F)ᶜ.Coloring (Σ i : ι, Fin (c i)) :=
    Coloring.mk (fun x ↦ ⟨x.1, fc x.1 x.2⟩) <| by
      rintro ⟨i, u⟩ ⟨j, v⟩ hadj hcol
      rw [compl_adj] at hadj
      have hij : i = j := congrArg Sigma.fst hcol
      subst hij
      have hne : u ≠ v := fun h ↦ hadj.1 (by subst h; rfl)
      have hnadj : ¬ (F i).Adj u v := fun h ↦ hadj.2 ((sigmaGraph_adj_mk_mk F u v).mpr h)
      have hval : fc i u = fc i v := eq_of_heq (Sigma.ext_iff.mp hcol).2
      exact (fc i).valid ⟨hne, hnadj⟩ hval
  simpa [Fintype.card_sigma] using col.colorable

private lemma compl_sigmaGraph_const_colorable {m c : ℕ} {V : Type*} (G : SimpleGraph V)
    (hG : Gᶜ.Colorable c) :
    (sigmaGraph fun _ : Fin m ↦ G)ᶜ.Colorable (m * c) := by
  simpa [Finset.sum_const, smul_eq_mul] using
    compl_sigmaGraph_colorable (F := fun _ : Fin m ↦ G) fun _ ↦ hG

private lemma cliqueNum_sigmaGraph_le {ι : Type*} {W : ι → Type*}
    [∀ i, Finite (W i)] (F : ∀ i, SimpleGraph (W i)) {M : ℕ}
    (h : ∀ i, (F i).cliqueNum ≤ M) : (sigmaGraph F).cliqueNum ≤ M := by
  classical
  obtain ⟨s, hs⟩ := (sigmaGraph F).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  rcases s.eq_empty_or_nonempty with rfl | ⟨⟨i₀, w₀⟩, hw₀⟩
  · simp
  · have hfst : ∀ x ∈ s, x.1 = i₀ := by
      intro x hx
      by_contra hne
      rcases x with ⟨j, v⟩
      dsimp at hne
      have hne' : (⟨j, v⟩ : Σ i, W i) ≠ ⟨i₀, w₀⟩ := fun h ↦ hne (congrArg Sigma.fst h)
      exact sigmaGraph_adj_of_fst_ne F hne (hs.isClique hx hw₀ hne')
    let emb : W i₀ ↪ Σ i, W i := ⟨Sigma.mk i₀, sigma_mk_injective⟩
    let t : Finset (W i₀) := s.preimage emb (emb.injective.injOn)
    have hmap : t.map emb = s := by
      ext ⟨j, v⟩
      simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨w, hw, hweq⟩
        rw [← hweq]
        exact Finset.mem_preimage.mp hw
      · intro hjv
        obtain rfl : j = i₀ := hfst ⟨j, v⟩ hjv
        exact ⟨v, Finset.mem_preimage.mpr hjv, rfl⟩
    have ht : (F i₀).IsClique (t : Set (W i₀)) := by
      intro u hu v hv huv
      have hu' : (⟨i₀, u⟩ : Σ i, W i) ∈ s := Finset.mem_preimage.mp hu
      have hv' : (⟨i₀, v⟩ : Σ i, W i) ∈ s := Finset.mem_preimage.mp hv
      have hne : (⟨i₀, u⟩ : Σ i, W i) ≠ ⟨i₀, v⟩ := fun h' ↦ huv (sigma_mk_injective h')
      exact (sigmaGraph_adj_mk_mk F u v).mp (hs.isClique hu' hv' hne)
    calc
      s.card = (t.map emb).card := by rw [hmap]
      _ = t.card := Finset.card_map emb
      _ ≤ (F i₀).cliqueNum := ht.card_le_cliqueNum
      _ ≤ M := h i₀

private lemma cliqueNum_le_sigmaGraph {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (F : ∀ i, SimpleGraph (W i)) (i : ι) :
    (F i).cliqueNum ≤ (sigmaGraph F).cliqueNum := by
  obtain ⟨t, ht⟩ := (F i).exists_isNClique_cliqueNum
  let emb : W i ↪ Σ j, W j := ⟨Sigma.mk i, sigma_mk_injective⟩
  have hcl : (sigmaGraph F).IsClique ((t.map emb : Finset (Σ j, W j)) : Set (Σ j, W j)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have huv : u ≠ v := fun h ↦ hxy (congrArg emb h)
    exact (sigmaGraph_adj_mk_mk F u v).mpr (ht.isClique hu hv huv)
  rw [← ht.card_eq, ← Finset.card_map emb]
  exact hcl.card_le_cliqueNum

private lemma cliqueNum_sigmaGraph_const {m : ℕ} {V : Type*} [Finite V] (C : SimpleGraph V)
    (hm : 1 ≤ m) : (sigmaGraph fun _ : Fin m ↦ C).cliqueNum = C.cliqueNum :=
  le_antisymm (cliqueNum_sigmaGraph_le _ fun _ ↦ le_rfl)
    (cliqueNum_le_sigmaGraph (fun _ : Fin m ↦ C) ⟨0, hm⟩)

private lemma cliqueNum_sigmaGraph_zero {V : Type*} (C : SimpleGraph V) :
    (sigmaGraph fun _ : Fin 0 ↦ C).cliqueNum = 0 :=
  cliqueNum_of_isEmpty _

private lemma indepNum_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, Finite (W i)]
    (F : ∀ i, SimpleGraph (W i)) : (sigmaGraph F).indepNum = ∑ i : ι, (F i).indepNum := by
  have heq : sigmaGraph F = disjointUnion F := by ext x y; rfl
  rw [heq, indepNum_disjointUnion]

private lemma indepNum_sigmaGraph_const {m : ℕ} {V : Type*} [Finite V] (C : SimpleGraph V) :
    (sigmaGraph fun _ : Fin m ↦ C).indepNum = m * C.indepNum := by
  simp [indepNum_sigmaGraph]

private lemma chromaticNumber_eq_of_cliqueNum_of_colorable {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hω : G.cliqueNum = n) (hc : G.Colorable n) :
    G.chromaticNumber = (n : ℕ∞) :=
  le_antisymm hc.chromaticNumber_le (hω ▸ cliqueNum_le_chromaticNumber)

private lemma chromaticNumber_compl_eq_of_indepNum_of_colorable {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hα : G.indepNum = n) (hc : Gᶜ.Colorable n) :
    Gᶜ.chromaticNumber = (n : ℕ∞) :=
  chromaticNumber_eq_of_cliqueNum_of_colorable (by simpa [cliqueNum_compl] using hα) hc

end ComponentCalculus

/-! ### 2. Clique, independence, and coloring lemmas on canonical component graphs -/

section CanonicalComponents

private lemma colorable_bot_one {V : Type*} : (⊥ : SimpleGraph V).Colorable 1 :=
  ⟨Coloring.mk (fun _ ↦ 0) fun h ↦ False.elim h⟩

private lemma colorable_top_self {k : ℕ} : (⊤ : SimpleGraph (Fin k)).Colorable k := by
  simpa using (⊤ : SimpleGraph (Fin k)).selfColoring.colorable

private lemma colorable_completeBipartite_two {k : ℕ} :
    (completeBipartiteGraph (Fin k) (Fin k)).Colorable 2 := by
  simpa using (CompleteBipartiteGraph.bicoloring (Fin k) (Fin k)).colorable

private lemma cliqueNum_completeBipartite_fin {k : ℕ} (hk : 1 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).cliqueNum = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := colorable_completeBipartite_two (k := k).chromaticNumber_le
    have hω := cliqueNum_le_chromaticNumber (G := completeBipartiteGraph (Fin k) (Fin k))
    have hle' : ((completeBipartiteGraph (Fin k) (Fin k)).cliqueNum : ℕ∞) ≤ 2 := hω.trans hle
    exact_mod_cast hle'
  · let u : Fin k ⊕ Fin k := .inl ⟨0, hk⟩
    let v : Fin k ⊕ Fin k := .inr ⟨0, hk⟩
    have huv : u ≠ v := Sum.inl_ne_inr
    let S : Finset (Fin k ⊕ Fin k) := {u, v}
    have hcl : (completeBipartiteGraph (Fin k) (Fin k)).IsClique (S : Set (Fin k ⊕ Fin k)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, S] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · simp [u, v]
      · simp [u, v]
      · exact absurd rfl hxy
    have hcard : S.card = 2 := Finset.card_pair huv
    simpa [hcard] using hcl.card_le_cliqueNum

private lemma compl_completeBipartite_colorable {k : ℕ} :
    (completeBipartiteGraph (Fin k) (Fin k))ᶜ.Colorable k := by
  let col : (completeBipartiteGraph (Fin k) (Fin k))ᶜ.Coloring (Fin k) :=
    Coloring.mk (Sum.elim id id) <| by
      rintro (i | i) (j | j) hadj
      · rw [compl_adj] at hadj
        exact fun h ↦ hadj.1 (congrArg Sum.inl h)
      · rw [compl_adj] at hadj
        exact False.elim (hadj.2 (by simp))
      · rw [compl_adj] at hadj
        exact False.elim (hadj.2 (by simp))
      · rw [compl_adj] at hadj
        exact fun h ↦ hadj.1 (congrArg Sum.inr h)
  simpa using col.colorable

private lemma colorable_crownGraph_two {k : ℕ} : (crownGraph k).Colorable 2 := by
  let col : (crownGraph k).Coloring (Fin 2) := Coloring.mk Prod.fst fun h ↦ h.1
  simpa using col.colorable

private lemma cliqueNum_crownGraph_le {k : ℕ} : (crownGraph k).cliqueNum ≤ 2 := by
  have hle : ((crownGraph k).cliqueNum : ℕ∞) ≤ 2 :=
    cliqueNum_le_chromaticNumber.trans (colorable_crownGraph_two (k := k)).chromaticNumber_le
  exact_mod_cast hle

private lemma compl_crownGraph_colorable {k : ℕ} (hk : 2 ≤ k) :
    (crownGraph k)ᶜ.Colorable k := by
  have : NeZero k := ⟨by omega⟩
  let one : Fin k := ⟨1, hk⟩
  have hone : one ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [one] at hv
  let col : (crownGraph k)ᶜ.Coloring (Fin k) :=
    Coloring.mk (fun p ↦ if p.1 = 0 then p.2 else p.2 - one) <| by
      rintro ⟨b₁, i⟩ ⟨b₂, j⟩ hadj hcol
      rw [compl_adj] at hadj
      fin_cases b₁ <;> fin_cases b₂
      · dsimp at hcol
        exact hadj.1 (Prod.ext rfl hcol)
      · dsimp at hcol
        have hj : j = i + one := eq_add_of_sub_eq hcol.symm
        have hne : i ≠ j := by
          intro hij
          apply hone
          have : i + 0 = i + one := by simpa using hij.trans hj
          exact (add_left_cancel this).symm
        exact hadj.2 ⟨by simp, hne⟩
      · dsimp at hcol
        have hi : i = j + one := eq_add_of_sub_eq hcol
        have hne : i ≠ j := by
          intro hij
          apply hone
          have : j + one = j + 0 := by simpa using hi.symm.trans hij
          exact add_left_cancel this
        exact hadj.2 ⟨by simp, hne⟩
      · dsimp at hcol
        exact hadj.1 (Prod.ext rfl (sub_left_inj.mp hcol))
  simpa using col.colorable

private lemma indepNum_crownGraph_ge {k : ℕ} : k ≤ (crownGraph k).indepNum := by
  let f : Fin k → Fin 2 × Fin k := fun i ↦ (0, i)
  have hf : Function.Injective f := fun _ _ h ↦ (Prod.ext_iff.mp h).2
  let S : Finset (Fin 2 × Fin k) := Finset.univ.image f
  have hind : (crownGraph k).IsIndepSet (S : Set (Fin 2 × Fin k)) := by
    intro x hx y hy _ hadj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
      S, f] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact hadj.1 rfl
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  simpa [hcard] using hind.card_le_indepNum

private lemma indepNum_crownGraph {k : ℕ} (hk : 2 ≤ k) : (crownGraph k).indepNum = k := by
  refine le_antisymm ?_ indepNum_crownGraph_ge
  have hle : ((crownGraph k)ᶜ.cliqueNum : ℕ∞) ≤ k :=
    cliqueNum_le_chromaticNumber.trans (compl_crownGraph_colorable hk).chromaticNumber_le
  rw [cliqueNum_compl] at hle
  exact_mod_cast hle

private lemma colorable_cocktailPartyGraph {d : ℕ} :
    (cocktailPartyGraph d).Colorable d := by
  let col : (cocktailPartyGraph d).Coloring (Fin d) :=
    Coloring.mk Prod.fst fun h ↦ cocktailPartyGraph_adj.mp h
  simpa using col.colorable

private lemma cliqueNum_cocktailPartyGraph {d : ℕ} :
    (cocktailPartyGraph d).cliqueNum = d := by
  refine le_antisymm ?_ ?_
  · have hle : ((cocktailPartyGraph d).cliqueNum : ℕ∞) ≤ d :=
      cliqueNum_le_chromaticNumber.trans (colorable_cocktailPartyGraph (d := d)).chromaticNumber_le
    exact_mod_cast hle
  · let f : Fin d → Fin d × Bool := fun i ↦ (i, false)
    have hf : Function.Injective f := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    let S : Finset (Fin d × Bool) := Finset.univ.image f
    have hcl : (cocktailPartyGraph d).IsClique (S : Set (Fin d × Bool)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
        S, f] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rw [cocktailPartyGraph_adj]
      exact fun hij ↦ hxy (by subst hij; rfl)
    have hcard : S.card = d := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    simpa [hcard] using hcl.card_le_cliqueNum

private lemma compl_cocktailPartyGraph_colorable {d : ℕ} :
    (cocktailPartyGraph d)ᶜ.Colorable 2 := by
  let col : (cocktailPartyGraph d)ᶜ.Coloring Bool :=
    Coloring.mk Prod.snd <| by
      rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hadj hcol
      dsimp at hcol
      subst hcol
      rw [compl_adj, cocktailPartyGraph_adj, not_not] at hadj
      exact hadj.1 (Prod.ext hadj.2 rfl)
  simpa using col.colorable

private lemma indepNum_cocktailPartyGraph {d : ℕ} (hd : 1 ≤ d) :
    (cocktailPartyGraph d).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · have hle : ((cocktailPartyGraph d)ᶜ.cliqueNum : ℕ∞) ≤ 2 :=
      cliqueNum_le_chromaticNumber.trans
        (compl_cocktailPartyGraph_colorable (d := d)).chromaticNumber_le
    rw [cliqueNum_compl] at hle
    exact_mod_cast hle
  · let i0 : Fin d := ⟨0, hd⟩
    let S : Finset (Fin d × Bool) := {(i0, false), (i0, true)}
    have hind : (cocktailPartyGraph d).IsIndepSet (S : Set (Fin d × Bool)) := by
      intro x hx y hy _ hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, S] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        exact cocktailPartyGraph_adj.mp hadj rfl
    have hcard : S.card = 2 := Finset.card_pair (by simp [Prod.ext_iff])
    simpa [hcard] using hind.card_le_indepNum

private lemma colorable_type3ComponentGraph (k s : ℕ) :
    (type3ComponentGraph k s).Colorable ((k - s) / 2 + s) := by
  let col : (type3ComponentGraph k s).Coloring (Fin ((k - s) / 2) ⊕ Fin s) :=
    Coloring.mk (fun
      | .inl p => .inl p.1
      | .inr j => .inr j) <| by
      rintro (u | u) (v | v) hadj
      · exact Sum.inl_injective.ne ((type3ComponentGraph_adj_inl k s u v).mp hadj)
      · exact Sum.inl_ne_inr
      · exact Sum.inr_ne_inl
      · exact Sum.inr_injective.ne ((type3ComponentGraph_adj_inr k s u v).mp hadj)
  simpa [Fintype.card_sum] using col.colorable

private lemma compl_type3ComponentGraph_colorable_two (k s : ℕ) :
    (type3ComponentGraph k s)ᶜ.Colorable 2 := by
  rw [type3ComponentGraph_def, compl_completeJoin, compl_top]
  have h1 : (cocktailPartyGraph ((k - s) / 2))ᶜ.Colorable 2 :=
    compl_cocktailPartyGraph_colorable
  have h2 : (⊥ : SimpleGraph (Fin s)).Colorable 2 :=
    (colorable_bot_one).mono (by decide)
  exact ⟨Coloring.mk (Sum.elim h1.some h2.some) <| by
    rintro (u | u) (v | v) hadj
    · exact h1.some.valid (sum_adj_inl.mp hadj)
    · exact absurd hadj (not_adj_sum_inl_inr u v)
    · exact absurd hadj.symm (not_adj_sum_inl_inr v u)
    · exact h2.some.valid (sum_adj_inr.mp hadj)⟩

private lemma compl_type3ComponentGraph_colorable_one {k s : ℕ} (hs : k ≤ s) :
    (type3ComponentGraph k s)ᶜ.Colorable 1 := by
  have hd : (k - s) / 2 = 0 := by omega
  rw [type3ComponentGraph_def, hd, compl_completeJoin, compl_top]
  refine ⟨Coloring.mk (fun _ ↦ 0) ?_⟩
  rintro (⟨i, _⟩ | u) (v | v) hadj
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · exact absurd hadj.symm (not_adj_sum_inl_inr v u)
  · simp only [sum_adj_inr, bot_adj] at hadj

/-- The clique number of `type3ComponentGraph k s` is `(k - s) / 2 + s`. -/
theorem cliqueNum_type3ComponentGraph (k s : ℕ) :
    (type3ComponentGraph k s).cliqueNum = (k - s) / 2 + s := by
  rw [type3ComponentGraph_def, cliqueNum_completeJoin, cliqueNum_cocktailPartyGraph,
    cliqueNum_top, Nat.card_fin]

/-- The chromatic number of `type3ComponentGraph k s` is `(k - s) / 2 + s`. -/
theorem chromaticNumber_type3ComponentGraph (k s : ℕ) :
    (type3ComponentGraph k s).chromaticNumber = (((k - s) / 2 + s : ℕ) : ℕ∞) :=
  chromaticNumber_eq_of_cliqueNum_of_colorable (cliqueNum_type3ComponentGraph k s)
    (colorable_type3ComponentGraph k s)

/-- When $s < k$ and $2 \mid (k - s)$, the independence number of `type3ComponentGraph k s`
is `2`. -/
theorem indepNum_type3ComponentGraph_of_lt {k s : ℕ} (hs : s < k) (hdvd : 2 ∣ k - s) :
    (type3ComponentGraph k s).indepNum = 2 := by
  have hd : 1 ≤ (k - s) / 2 := by
    obtain ⟨d, hd'⟩ := hdvd
    omega
  rw [type3ComponentGraph_def, indepNum_completeJoin, indepNum_cocktailPartyGraph hd]
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · simp
  · have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
    simp [indepNum_top_of_nonempty]

/-- When $k \le s$ and $1 \le s$, the independence number of `type3ComponentGraph k s` is `1`. -/
theorem indepNum_type3ComponentGraph_of_le {k s : ℕ} (hs : k ≤ s) (hs1 : 1 ≤ s) :
    (type3ComponentGraph k s).indepNum = 1 := by
  have hd : (k - s) / 2 = 0 := by omega
  have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  rw [type3ComponentGraph_def, hd, indepNum_completeJoin, indepNum_of_isEmpty,
    indepNum_top_of_nonempty]
  simp

/-- When $s < k$ and $2 \mid (k - s)$, the chromatic number of `(type3ComponentGraph k s)ᶜ`
is `2`. -/
theorem chromaticNumber_compl_type3ComponentGraph_of_lt {k s : ℕ} (hs : s < k) (hdvd : 2 ∣ k - s) :
    (type3ComponentGraph k s)ᶜ.chromaticNumber = 2 :=
  chromaticNumber_compl_eq_of_indepNum_of_colorable
    (indepNum_type3ComponentGraph_of_lt hs hdvd) (compl_type3ComponentGraph_colorable_two k s)

/-- When $k \le s$ and $1 \le s$, the chromatic number of `(type3ComponentGraph k s)ᶜ` is `1`. -/
theorem chromaticNumber_compl_type3ComponentGraph_of_le {k s : ℕ} (hs : k ≤ s) (hs1 : 1 ≤ s) :
    (type3ComponentGraph k s)ᶜ.chromaticNumber = 1 :=
  chromaticNumber_compl_eq_of_indepNum_of_colorable
    (indepNum_type3ComponentGraph_of_le hs hs1) (compl_type3ComponentGraph_colorable_one hs)

end CanonicalComponents

/-! ### 3. Section 5.1 — General results (Theorem 5.1 and Corollary 5.2) -/

section Theorem51

variable {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)

private lemma two_le_card_of_ne_bot {H : AddSubgroup G} (hH : H ≠ ⊥) : 2 ≤ Nat.card H := by
  have hpos : 1 ≤ Nat.card H := Nat.card_pos
  have hne1 : Nat.card H ≠ 1 := fun h1 ↦ hH (AddSubgroup.card_eq_one.mp h1)
  omega

private def iso_compl {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) : Γ₁ᶜ ≃g Γ₂ᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    change Γ₂ᶜ.Adj (e x) (e y) ↔ Γ₁ᶜ.Adj x y
    rw [compl_adj, compl_adj, e.injective.ne_iff, e.map_adj_iff]

private lemma mul_div_two_eq (k : ℕ) {m : ℕ} (hm : 2 ∣ m) : (m / 2) * k = (k * m) / 2 := by
  obtain ⟨d, rfl⟩ := hm
  rw [Nat.mul_div_cancel_left _ (by decide), show k * (2 * d) = 2 * (d * k) by ring,
    Nat.mul_div_cancel_left _ (by decide)]

/-- **Theorem 5.1 (a)** (Clique number): If $H \neq \{0\}$, then
$\omega(\Gamma^+_{G,H}) = |H|$. -/
theorem cliqueNum_extendedSubgroupSumGraph (hH : H ≠ ⊥) :
    (extendedSubgroupSumGraph G H).cliqueNum = Nat.card H := by
  have hk2 : 2 ≤ Nat.card H := two_le_card_of_ne_bot hH
  have hk1 : 1 ≤ Nat.card H := by omega
  have hs : 1 ≤ twoTorsionCard (G ⧸ H) := one_le_twoTorsionCard
  rw [← cliqueNum_eq_of_iso (extendedSubgroupSumGraphFinIso H), cliqueNum_sum_eq_max,
    cliqueNum_sigmaGraph_const _ hs, cliqueNum_top, Nat.card_fin]
  rcases Nat.eq_zero_or_pos (type1CosetCount H / 2) with h0 | hm1
  · rw [h0, cliqueNum_sigmaGraph_zero, Nat.zero_max]
  · rw [cliqueNum_sigmaGraph_const _ hm1, cliqueNum_completeBipartite_fin hk1]
    omega

/-- **Theorem 5.1 (a)** (Chromatic number): If $H \neq \{0\}$, then
$\chi(\Gamma^+_{G,H}) = |H|$. -/
theorem chromaticNumber_extendedSubgroupSumGraph (hH : H ≠ ⊥) :
    (extendedSubgroupSumGraph G H).chromaticNumber = (Nat.card H : ℕ∞) := by
  have hk2 : 2 ≤ Nat.card H := two_le_card_of_ne_bot hH
  refine chromaticNumber_eq_of_cliqueNum_of_colorable (cliqueNum_extendedSubgroupSumGraph H hH) ?_
  rw [colorable_congr (extendedSubgroupSumGraphFinIso H).symm, colorable_sum_iff]
  exact ⟨colorable_sigmaGraph fun _ ↦ (colorable_completeBipartite_two).mono hk2,
    colorable_sigmaGraph fun _ ↦ colorable_top_self⟩

/-- **Theorem 5.1 (a)** (Independence number): $\alpha(\Gamma^+_{G,H}) = |H| m_1 / 2 + m_2 + m_3$.
Holds for every subgroup $H \le G$. -/
theorem indepNum_extendedSubgroupSumGraph :
    (extendedSubgroupSumGraph G H).indepNum =
      (Nat.card H * type1CosetCount H) / 2 + type2CosetCount H + type3CosetCount H := by
  have hk1 : 1 ≤ Nat.card H := Nat.card_pos
  have : Nonempty (Fin (Nat.card H)) := ⟨⟨0, hk1⟩⟩
  rw [← indepNum_eq_of_iso (extendedSubgroupSumGraphFinIso H), indepNum_sum_eq_add,
    indepNum_sigmaGraph_const, indepNum_sigmaGraph_const, indepNum_completeBipartiteGraph,
    indepNum_top_of_nonempty, Nat.card_fin, max_self, mul_one,
    mul_div_two_eq _ (two_dvd_type1CosetCount H), ← type2_add_type3_eq_twoTorsionCard H]
  omega

/-- **Theorem 5.1 (a)** (Clique cover number):
$\theta(\Gamma^+_{G,H}) = \chi(\overline{\Gamma}^+_{G,H}) = |H| m_1 / 2 + m_2 + m_3$. -/
theorem chromaticNumber_compl_extendedSubgroupSumGraph :
    (extendedSubgroupSumGraph G H)ᶜ.chromaticNumber =
      (((Nat.card H * type1CosetCount H) / 2 + type2CosetCount H + type3CosetCount H : ℕ) :
        ℕ∞) := by
  refine chromaticNumber_compl_eq_of_indepNum_of_colorable
    (indepNum_extendedSubgroupSumGraph H) ?_
  rw [colorable_congr (iso_compl (extendedSubgroupSumGraphFinIso H)).symm]
  have hc1 : (sigmaGraph fun _ : Fin (type1CosetCount H / 2) ↦
      completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H)))ᶜ.Colorable
      ((type1CosetCount H / 2) * Nat.card H) :=
    compl_sigmaGraph_const_colorable _ compl_completeBipartite_colorable
  have hc2 : (sigmaGraph fun _ : Fin (twoTorsionCard (G ⧸ H)) ↦
      (⊤ : SimpleGraph (Fin (Nat.card H))))ᶜ.Colorable (twoTorsionCard (G ⧸ H) * 1) :=
    compl_sigmaGraph_const_colorable _ (by rw [compl_top]; exact colorable_bot_one)
  have hcol := compl_sum_colorable hc1 hc2
  have hcnt : type1CosetCount H / 2 * Nat.card H + twoTorsionCard (G ⧸ H) * 1 =
      Nat.card H * type1CosetCount H / 2 + type2CosetCount H + type3CosetCount H := by
    rw [mul_div_two_eq _ (two_dvd_type1CosetCount H), mul_one,
      ← type2_add_type3_eq_twoTorsionCard H, add_assoc]
  rwa [hcnt] at hcol

/-- **Theorem 5.1 (b)** (Clique number): For every subgroup $H \le G$,
$\omega(\Gamma_{G,H}) = (|H| + s(H)) / 2$. -/
theorem cliqueNum_subgroupSumGraph :
    (subgroupSumGraph G H).cliqueNum = (Nat.card H + twoTorsionCard H) / 2 := by
  have hs1 : 1 ≤ twoTorsionCard H := one_le_twoTorsionCard
  have hle : twoTorsionCard H ≤ Nat.card H := twoTorsionCard_le_card H
  have hdvd : 2 ∣ Nat.card H - twoTorsionCard H := two_dvd_card_sub_twoTorsionCard H
  have hm3 : 1 ≤ type3CosetCount H := one_le_type3CosetCount H
  have ht3 : (Nat.card H - twoTorsionCard H) / 2 + twoTorsionCard H =
      (Nat.card H + twoTorsionCard H) / 2 := by
    obtain ⟨d, hd⟩ := hdvd
    omega
  rw [← cliqueNum_eq_of_iso (subgroupSumGraphFinIso H), cliqueNum_sum_eq_max,
    cliqueNum_sum_eq_max, cliqueNum_sigmaGraph_const _ hm3, cliqueNum_type3ComponentGraph, ht3]
  have h1 : (sigmaGraph fun _ : Fin (type1CosetCount H / 2) ↦ crownGraph (Nat.card H)).cliqueNum ≤
      (Nat.card H + twoTorsionCard H) / 2 := by
    rcases Nat.eq_zero_or_pos (type1CosetCount H / 2) with h0 | hm1
    · rw [h0, cliqueNum_sigmaGraph_zero]; exact Nat.zero_le _
    · rw [cliqueNum_sigmaGraph_const _ hm1]
      rcases le_or_gt (Nat.card H) 1 with hk1 | hk2
      · have hbot : crownGraph (Nat.card H) = ⊥ := (crownGraph_eq_bot_iff _).mpr hk1
        rw [hbot, cliqueNum_bot]
        omega
      · have hle2 : (crownGraph (Nat.card H)).cliqueNum ≤ 2 := cliqueNum_crownGraph_le
        obtain ⟨d, hd⟩ := hdvd
        have h2 : 2 ≤ (Nat.card H + twoTorsionCard H) / 2 := by omega
        omega
  have h2 : (sigmaGraph fun _ : Fin (type2CosetCount H) ↦
      cocktailPartyGraph (Nat.card H / 2)).cliqueNum ≤ (Nat.card H + twoTorsionCard H) / 2 := by
    rcases Nat.eq_zero_or_pos (type2CosetCount H) with h0 | hm2
    · rw [h0, cliqueNum_sigmaGraph_zero]; exact Nat.zero_le _
    · rw [cliqueNum_sigmaGraph_const _ hm2, cliqueNum_cocktailPartyGraph]
      omega
  omega

/-- **Theorem 5.1 (b)** (Chromatic number): For every subgroup $H \le G$,
$\chi(\Gamma_{G,H}) = (|H| + s(H)) / 2$. -/
theorem chromaticNumber_subgroupSumGraph :
    (subgroupSumGraph G H).chromaticNumber =
      (((Nat.card H + twoTorsionCard H) / 2 : ℕ) : ℕ∞) := by
  refine chromaticNumber_eq_of_cliqueNum_of_colorable (cliqueNum_subgroupSumGraph H) ?_
  rw [colorable_congr (subgroupSumGraphFinIso H).symm, colorable_sum_iff, colorable_sum_iff]
  have hs1 : 1 ≤ twoTorsionCard H := one_le_twoTorsionCard
  have hle : twoTorsionCard H ≤ Nat.card H := twoTorsionCard_le_card H
  have hdvd : 2 ∣ Nat.card H - twoTorsionCard H := two_dvd_card_sub_twoTorsionCard H
  have hc1 : (sigmaGraph fun _ : Fin (type1CosetCount H / 2) ↦
      crownGraph (Nat.card H)).Colorable ((Nat.card H + twoTorsionCard H) / 2) := by
    refine colorable_sigmaGraph fun _ ↦ ?_
    rcases le_or_gt (Nat.card H) 1 with hk1 | hk2
    · rw [(crownGraph_eq_bot_iff _).mpr hk1]
      exact (colorable_bot_one).mono (by omega)
    · obtain ⟨d, hd⟩ := hdvd
      exact (colorable_crownGraph_two).mono (by omega)
  have hc2 : (sigmaGraph fun _ : Fin (type2CosetCount H) ↦
      cocktailPartyGraph (Nat.card H / 2)).Colorable ((Nat.card H + twoTorsionCard H) / 2) :=
    colorable_sigmaGraph fun _ ↦ (colorable_cocktailPartyGraph).mono (by omega)
  have hc3 : (sigmaGraph fun _ : Fin (type3CosetCount H) ↦
      type3ComponentGraph (Nat.card H) (twoTorsionCard H)).Colorable
      ((Nat.card H + twoTorsionCard H) / 2) := by
    have heq : (Nat.card H - twoTorsionCard H) / 2 + twoTorsionCard H =
        (Nat.card H + twoTorsionCard H) / 2 := by
      obtain ⟨d, hd⟩ := hdvd
      omega
    rw [← heq]
    exact colorable_sigmaGraph fun _ ↦ colorable_type3ComponentGraph _ _
  exact ⟨⟨hc1, hc2⟩, hc3⟩

private lemma indepNum_type2_part (hH : H ≠ ⊥) :
    (sigmaGraph fun _ : Fin (type2CosetCount H) ↦
      cocktailPartyGraph (Nat.card H / 2)).indepNum = 2 * type2CosetCount H := by
  have hk2 : 2 ≤ Nat.card H := two_le_card_of_ne_bot hH
  rw [indepNum_sigmaGraph_const]
  rcases Nat.eq_zero_or_pos (type2CosetCount H) with h0 | hm2
  · simp [h0]
  · have hdvd2 : 2 ∣ Nat.card H := two_dvd_card_of_pos_type2CosetCount H hm2
    have hd1 : 1 ≤ Nat.card H / 2 := by omega
    rw [indepNum_cocktailPartyGraph hd1, mul_comm]

omit [Finite G] in
private lemma compl_type2_part_colorable :
    (sigmaGraph fun _ : Fin (type2CosetCount H) ↦
      cocktailPartyGraph (Nat.card H / 2))ᶜ.Colorable (2 * type2CosetCount H) := by
  have h := compl_sigmaGraph_const_colorable (m := type2CosetCount H)
    (cocktailPartyGraph (Nat.card H / 2)) compl_cocktailPartyGraph_colorable
  simpa [mul_comm] using h

/-- **Theorem 5.1 (c)** (Independence number, $s(H) < |H|$):
If $H \neq \{0\}$ and $s(H) < |H|$, then
$\alpha(\Gamma_{G,H}) = |H| m_1 / 2 + 2(m_2 + m_3)$. -/
theorem indepNum_subgroupSumGraph_of_lt (hH : H ≠ ⊥) (hlt : twoTorsionCard H < Nat.card H) :
    (subgroupSumGraph G H).indepNum =
      (Nat.card H * type1CosetCount H) / 2 + 2 * (type2CosetCount H + type3CosetCount H) := by
  have hk2 : 2 ≤ Nat.card H := two_le_card_of_ne_bot hH
  have hdvd : 2 ∣ Nat.card H - twoTorsionCard H := two_dvd_card_sub_twoTorsionCard H
  rw [← indepNum_eq_of_iso (subgroupSumGraphFinIso H), indepNum_sum_eq_add, indepNum_sum_eq_add,
    indepNum_sigmaGraph_const, indepNum_crownGraph hk2, indepNum_type2_part H hH,
    indepNum_sigmaGraph_const, indepNum_type3ComponentGraph_of_lt hlt hdvd,
    mul_div_two_eq _ (two_dvd_type1CosetCount H)]
  omega

/-- **Theorem 5.1 (c)** (Independence number, $s(H) = |H|$):
If $H \neq \{0\}$ and $s(H) = |H|$, then
$\alpha(\Gamma_{G,H}) = |H| m_1 / 2 + 2 m_2 + m_3$. -/
theorem indepNum_subgroupSumGraph_of_eq (hH : H ≠ ⊥) (heq : twoTorsionCard H = Nat.card H) :
    (subgroupSumGraph G H).indepNum =
      (Nat.card H * type1CosetCount H) / 2 + 2 * type2CosetCount H + type3CosetCount H := by
  have hk2 : 2 ≤ Nat.card H := two_le_card_of_ne_bot hH
  have hs1 : 1 ≤ twoTorsionCard H := one_le_twoTorsionCard
  rw [← indepNum_eq_of_iso (subgroupSumGraphFinIso H), indepNum_sum_eq_add, indepNum_sum_eq_add,
    indepNum_sigmaGraph_const, indepNum_crownGraph hk2, indepNum_type2_part H hH,
    indepNum_sigmaGraph_const, indepNum_type3ComponentGraph_of_le heq.ge hs1, mul_one,
    mul_div_two_eq _ (two_dvd_type1CosetCount H)]

/-- **Theorem 5.1 (c)** (Independence number, combined): If $H \neq \{0\}$, then
$\alpha(\Gamma_{G,H}) = |H| m_1 / 2 + 2(m_2 + m_3)$ if $s(H) < |H|$, and
$|H| m_1 / 2 + 2 m_2 + m_3$ if $s(H) = |H|$. -/
theorem indepNum_subgroupSumGraph (hH : H ≠ ⊥) :
    (subgroupSumGraph G H).indepNum =
      if twoTorsionCard H < Nat.card H then
        (Nat.card H * type1CosetCount H) / 2 + 2 * (type2CosetCount H + type3CosetCount H)
      else
        (Nat.card H * type1CosetCount H) / 2 + 2 * type2CosetCount H + type3CosetCount H := by
  split_ifs with hlt
  · exact indepNum_subgroupSumGraph_of_lt H hH hlt
  · have hle := twoTorsionCard_le_card H
    exact indepNum_subgroupSumGraph_of_eq H hH (by omega)

/-- **Theorem 5.1 (c)** (Clique cover number, $s(H) < |H|$):
If $H \neq \{0\}$ and $s(H) < |H|$, then
$\theta(\Gamma_{G,H}) = \chi(\overline{\Gamma}_{G,H}) = |H| m_1 / 2 + 2(m_2 + m_3)$. -/
theorem chromaticNumber_compl_subgroupSumGraph_of_lt (hH : H ≠ ⊥)
    (hlt : twoTorsionCard H < Nat.card H) :
    (subgroupSumGraph G H)ᶜ.chromaticNumber =
      (((Nat.card H * type1CosetCount H) / 2 + 2 * (type2CosetCount H + type3CosetCount H) : ℕ) :
        ℕ∞) := by
  have hk2 : 2 ≤ Nat.card H := two_le_card_of_ne_bot hH
  refine chromaticNumber_compl_eq_of_indepNum_of_colorable
    (indepNum_subgroupSumGraph_of_lt H hH hlt) ?_
  rw [colorable_congr (iso_compl (subgroupSumGraphFinIso H)).symm]
  have hc1 := compl_sigmaGraph_const_colorable (m := type1CosetCount H / 2)
    (crownGraph (Nat.card H)) (compl_crownGraph_colorable hk2)
  have hc2 := compl_type2_part_colorable H
  have hc3 := compl_sigmaGraph_const_colorable (m := type3CosetCount H)
    (type3ComponentGraph (Nat.card H) (twoTorsionCard H))
    (compl_type3ComponentGraph_colorable_two _ _)
  have hcol := compl_sum_colorable (compl_sum_colorable hc1 hc2) hc3
  rw [mul_div_two_eq _ (two_dvd_type1CosetCount H),
    show Nat.card H * type1CosetCount H / 2 + 2 * type2CosetCount H +
      type3CosetCount H * 2 =
      Nat.card H * type1CosetCount H / 2 + 2 * (type2CosetCount H + type3CosetCount H) by
      omega] at hcol
  exact hcol

/-- **Theorem 5.1 (c)** (Clique cover number, $s(H) = |H|$):
If $H \neq \{0\}$ and $s(H) = |H|$, then
$\theta(\Gamma_{G,H}) = \chi(\overline{\Gamma}_{G,H}) = |H| m_1 / 2 + 2 m_2 + m_3$. -/
theorem chromaticNumber_compl_subgroupSumGraph_of_eq (hH : H ≠ ⊥)
    (heq : twoTorsionCard H = Nat.card H) :
    (subgroupSumGraph G H)ᶜ.chromaticNumber =
      (((Nat.card H * type1CosetCount H) / 2 + 2 * type2CosetCount H + type3CosetCount H : ℕ) :
        ℕ∞) := by
  have hk2 : 2 ≤ Nat.card H := two_le_card_of_ne_bot hH
  refine chromaticNumber_compl_eq_of_indepNum_of_colorable
    (indepNum_subgroupSumGraph_of_eq H hH heq) ?_
  rw [colorable_congr (iso_compl (subgroupSumGraphFinIso H)).symm]
  have hc1 := compl_sigmaGraph_const_colorable (m := type1CosetCount H / 2)
    (crownGraph (Nat.card H)) (compl_crownGraph_colorable hk2)
  have hc2 := compl_type2_part_colorable H
  have hc3 := compl_sigmaGraph_const_colorable (m := type3CosetCount H)
    (type3ComponentGraph (Nat.card H) (twoTorsionCard H))
    (compl_type3ComponentGraph_colorable_one heq.ge)
  have hcol := compl_sum_colorable (compl_sum_colorable hc1 hc2) hc3
  rw [mul_div_two_eq _ (two_dvd_type1CosetCount H), mul_one] at hcol
  exact hcol

/-- **Theorem 5.1 (c)** (Clique cover number, combined):
$\theta(\Gamma_{G,H}) = \chi(\overline{\Gamma}_{G,H}) = \alpha(\Gamma_{G,H})$ for $H \neq \{0\}$. -/
theorem chromaticNumber_compl_subgroupSumGraph (hH : H ≠ ⊥) :
    (subgroupSumGraph G H)ᶜ.chromaticNumber =
      ((if twoTorsionCard H < Nat.card H then
          (Nat.card H * type1CosetCount H) / 2 + 2 * (type2CosetCount H + type3CosetCount H)
        else
          (Nat.card H * type1CosetCount H) / 2 + 2 * type2CosetCount H + type3CosetCount H : ℕ) :
        ℕ∞) := by
  split_ifs with hlt
  · exact chromaticNumber_compl_subgroupSumGraph_of_lt H hH hlt
  · have hle := twoTorsionCard_le_card H
    exact chromaticNumber_compl_subgroupSumGraph_of_eq H hH (by omega)

end Theorem51

/-! ### 4. Prime-multiple subgroup cardinality and Corollary 5.2 (cubic power graph) -/

section Corollary52

/-- For any finite abelian group $G$ and prime $p$, $|pG| = |G| / p^{r_p(G)}$. -/
theorem card_nsmulSubgroup_prime (G : Type*) [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) :
    Nat.card (AddCommGroup.nsmulSubgroup G p) = Nat.card G / p ^ AddCommGroup.pRank G p := by
  have hmul := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy G p
  rw [AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp] at hmul
  have hpos : 0 < p ^ AddCommGroup.pRank G p := pow_pos hp.pos _
  exact Nat.eq_div_of_mul_eq_left hpos.ne' hmul

/-- For any finite abelian group $G$ and prime $p$, $|G / pG| = p^{r_p(G)}$. -/
theorem card_quotient_nsmulSubgroup_prime (G : Type*) [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) :
    Nat.card (G ⧸ AddCommGroup.nsmulSubgroup G p) = p ^ AddCommGroup.pRank G p := by
  have hmul := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy G p
  rw [AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp] at hmul
  have hq := card_subgroup_mul_card_quotient (AddCommGroup.nsmulSubgroup G p)
  have hpos : 0 < Nat.card (AddCommGroup.nsmulSubgroup G p) := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (hq.trans hmul.symm)

/-- **Corollary 5.2** (Clique number): For every finite abelian group $G$,
$\omega(\Gamma_{cpg}(G)) = (|G| / 3^{r_3(G)} + s(3G)) / 2$. -/
theorem cliqueNum_cubicPowerGraph (G : Type*) [AddCommGroup G] [Finite G] :
    (cubicPowerGraph G).cliqueNum =
      (Nat.card G / 3 ^ AddCommGroup.pRank G 3 +
        twoTorsionCard (AddCommGroup.nsmulSubgroup G 3)) / 2 := by
  rw [cubicPowerGraph_def, generalizedSumGraph_def,
    cliqueNum_subgroupSumGraph (AddCommGroup.nsmulSubgroup G 3),
    card_nsmulSubgroup_prime G Nat.prime_three]

/-- **Corollary 5.2** (Ceiling expression):
$\omega(\Gamma_{cpg}(G)) = s(3G) + \lceil (|G| / 3^{r_3(G)} - s(3G)) / 2 \rceil$. -/
theorem cliqueNum_cubicPowerGraph_eq_twoTorsionCard_add_ceil (G : Type*) [AddCommGroup G]
    [Finite G] :
    (cubicPowerGraph G).cliqueNum =
      twoTorsionCard (AddCommGroup.nsmulSubgroup G 3) +
        Nat.ceil (((Nat.card G / 3 ^ AddCommGroup.pRank G 3 -
          twoTorsionCard (AddCommGroup.nsmulSubgroup G 3) : ℕ) : ℝ) / 2) := by
  let H := AddCommGroup.nsmulSubgroup G 3
  have hk : Nat.card H = Nat.card G / 3 ^ AddCommGroup.pRank G 3 :=
    card_nsmulSubgroup_prime G Nat.prime_three
  have hle : twoTorsionCard H ≤ Nat.card H := twoTorsionCard_le_card H
  obtain ⟨d, hd⟩ := two_dvd_card_sub_twoTorsionCard H
  have hsub : ((Nat.card G / 3 ^ AddCommGroup.pRank G 3 - twoTorsionCard H : ℕ) : ℝ) / 2 =
      (d : ℝ) := by
    rw [← hk, hd]
    push_cast
    ring
  rw [cliqueNum_cubicPowerGraph G, hsub, Nat.ceil_natCast, ← hk]
  dsimp only [H] at hle hd ⊢
  omega

/-- **Corollary 5.2** (Chromatic number): For every finite abelian group $G$,
$\chi(\Gamma_{cpg}(G)) = (|G| / 3^{r_3(G)} + s(3G)) / 2$. -/
theorem chromaticNumber_cubicPowerGraph (G : Type*) [AddCommGroup G] [Finite G] :
    (cubicPowerGraph G).chromaticNumber =
      (((Nat.card G / 3 ^ AddCommGroup.pRank G 3 +
        twoTorsionCard (AddCommGroup.nsmulSubgroup G 3)) / 2 : ℕ) : ℕ∞) := by
  rw [cubicPowerGraph_def, generalizedSumGraph_def,
    chromaticNumber_subgroupSumGraph (AddCommGroup.nsmulSubgroup G 3),
    card_nsmulSubgroup_prime G Nat.prime_three]

end Corollary52

end Papers.arxiv_2111_05748
