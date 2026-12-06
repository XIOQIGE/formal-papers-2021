module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.UniversalObstructionsDefs

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card

/-!
# Structural Properties of General Edge Subdivision

This module proves the contraction, graph-minor, treewidth, and biconnectedness theorems for
`subdivideEdges` defined in `UniversalObstructionsDefs`:

* `weakContractStar_subdivideEdges_of_subset` and `weakTopMinor_subdivideEdges_of_subset`,
* `isMinor_subdivideEdges` and `treewidth_subdivideEdges_le`,
* `biconnected_subdivideEdges`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

section SubdivideProperties

/-- Helper: contracting one edge between a degree-`2` endpoint `u` of `e₀ ∈ S` and its
subdivision vertex `w_{e₀}` turns `subdivideEdges G S` into `subdivideEdges G (S.erase e₀)`. -/
private lemma weakContractStep_subdivideEdges_erase {G : FinMultigraph} (hS : IsSimpleMultigraph G)
    (S : Finset (Fin G.m)) {e₀ : Fin G.m} (he₀ : e₀ ∈ S)
    {u : Fin G.n} (hu_mem : u ∈ G.graph.ends e₀) (hu_deg : edeg G.graph u = 2) :
    WeakContractStep (subdivideEdges G S) (subdivideEdges G (S.erase e₀)) := by
  classical
  let G₁ := subdivideEdges G S
  let G₂ := subdivideEdges G (S.erase e₀)
  have hn1 : G₁.n = G.n + S.card := rfl
  have hm1 : G₁.m = G.m + S.card := rfl
  have hn2 : G₂.n = G.n + (S.erase e₀).card := rfl
  have hm2 : G₂.m = G.m + (S.erase e₀).card := rfl
  let k₀ : Fin S.card := subdivEquiv S ⟨e₀, he₀⟩
  let w₀ : Fin G₁.n := ⟨G.n + k₀.1, by omega⟩
  let u' : Fin G₁.n := ⟨u.1, by omega⟩
  have hS_card : (S.erase e₀).card + 1 = S.card := Finset.card_erase_add_one he₀
  have hlink0 : G.graph.IsLink e₀ (edgeEndA G e₀) (edgeEndB G e₀) := edgeEnd_isLink G e₀
  have hu_ab : u = edgeEndA G e₀ ∨ u = edgeEndB G e₀ := by
    rw [hlink0.ends_eq, Sym2.mem_iff] at hu_mem; exact hu_mem
  have hG1_simple : IsSimpleMultigraph G₁ := hS.subdivideEdges S
  have hu_edeg : edeg G₁.graph u' = 2 := (edeg_subdivideEdges_orig G S u).trans hu_deg
  have hu_vdeg : vdeg G₁.graph u' = 2 := (hG1_simple.vdeg_eq_edeg u').trans hu_edeg
  have hw_edeg : edeg G₁.graph w₀ = 2 := edeg_subdivideEdges_new G S k₀
  have hw_vdeg : vdeg G₁.graph w₀ = 2 := vdeg_subdivideEdges_new G S k₀
  let f₀ : Fin G₁.m :=
    if u = edgeEndA G e₀ then ⟨e₀.1, by omega⟩ else ⟨G.m + k₀.1, by omega⟩
  have hf0_link : G₁.graph.IsLink f₀ u' w₀ := by
    rw [Multigraph.isLink_iff]
    change subdivideEdgesEnds G S ⟨f₀.1, f₀.isLt⟩ = s(u', w₀)
    dsimp only [f₀]; rw [subdivideEdgesEnds_eq]
    by_cases hua : u = edgeEndA G e₀
    · simp only [hua, ↓reduceIte]
      have hlt : e₀.1 < G.m := e₀.isLt
      simp only [hlt, ↓reduceDIte]
      have he₀' : (⟨e₀.1, hlt⟩ : Fin G.m) ∈ S := he₀
      simp only [he₀', ↓reduceDIte]
      exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext (congrArg Fin.val hua).symm) (Fin.ext rfl)
    · simp only [hua, ↓reduceIte]
      have hlt : ¬ G.m + k₀.1 < G.m := by omega
      simp only [hlt, ↓reduceDIte]
      have hsub : (⟨G.m + k₀.1 - G.m, by omega⟩ : Fin S.card) = k₀ := Fin.ext (by dsimp only; omega)
      have hub : u = edgeEndB G e₀ := hu_ab.elim (fun h ↦ (hua h).elim) id
      rw [Sym2.eq_swap]
      refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only; rw [hsub, Equiv.symm_apply_apply]; exact (congrArg Fin.val hub).symm
      · dsimp only [w₀]; omega
  refine weakContractStep_iff.mpr ⟨f₀, u', w₀, hf0_link, hu_vdeg, hu_edeg, hw_vdeg, hw_edeg, ?_⟩
  -- Build the explicit isomorphism `contractEdge f₀ ≃ G₂`.
  let toV : Fin G₁.n → Fin G₂.n := fun x ↦
    if hx : x.1 < G.n then ⟨x.1, by omega⟩
    else
      let k : Fin S.card := ⟨x.1 - G.n, by omega⟩
      let e := ((subdivEquiv S).symm k).1
      if he : e = e₀ then ⟨u.1, by omega⟩
      else ⟨G.n + (subdivEquiv (S.erase e₀)
        ⟨e, Finset.mem_erase.mpr ⟨he, ((subdivEquiv S).symm k).2⟩⟩).1, by omega⟩
  have htoV_u : toV u' = ⟨u.1, by omega⟩ := by
    dsimp only [toV, u']; have huLt : u.1 < G.n := u.isLt; simp only [huLt, ↓reduceDIte]
  have htoV_w : toV w₀ = ⟨u.1, by omega⟩ := by
    dsimp only [toV, w₀]
    have hge : ¬ G.n + k₀.1 < G.n := by omega
    simp only [hge, ↓reduceDIte]
    have hsub : (⟨G.n + k₀.1 - G.n, by omega⟩ : Fin S.card) = k₀ := Fin.ext (by dsimp only; omega)
    have he0 : ((subdivEquiv S).symm ⟨G.n + k₀.1 - G.n, by omega⟩).1 = e₀ := by
      rw [hsub, Equiv.symm_apply_apply]
    simp only [he0, ↓reduceDIte]
  have htoV_ker : ∀ a b : Fin G₁.n,
      toV a = toV b ↔ (G₁.graph.contractSetoid f₀).r a b := by
    intro a b
    rw [Multigraph.contractSetoid_rel, hf0_link.ends_eq]
    constructor
    · intro hab
      by_cases ha : a = u' ∨ a = w₀
      · by_cases hb : b = u' ∨ b = w₀
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr Sym2.eq_swap
          · exact Or.inl rfl
        · exfalso
          have htu : toV a = ⟨u.1, by omega⟩ := ha.elim (fun h ↦ h ▸ htoV_u) (fun h ↦ h ▸ htoV_w)
          rw [htu] at hab
          have hv := congrArg Fin.val hab; dsimp only [toV] at hv
          by_cases hblt : b.1 < G.n
          · simp only [hblt, ↓reduceDIte] at hv
            exact hb (Or.inl (Fin.ext hv.symm))
          · simp only [hblt, ↓reduceDIte] at hv
            by_cases hbe : ((subdivEquiv S).symm ⟨b.1 - G.n, by omega⟩).1 = e₀
            · apply hb; right
              have hk : (⟨b.1 - G.n, by omega⟩ : Fin S.card) = k₀ := by
                apply (subdivEquiv S).symm.injective
                exact Subtype.ext (by rw [hbe, Equiv.symm_apply_apply])
              have hkv := congrArg Fin.val hk; dsimp only at hkv
              exact Fin.ext (by dsimp only [w₀]; omega)
            · simp only [hbe, ↓reduceDIte] at hv; have := u.isLt; omega
      · by_cases hb : b = u' ∨ b = w₀
        · exfalso
          have htu : toV b = ⟨u.1, by omega⟩ :=
            hb.elim (fun h ↦ h ▸ htoV_u) (fun h ↦ h ▸ htoV_w)
          rw [htu] at hab
          have hv := congrArg Fin.val hab; dsimp only [toV] at hv
          by_cases halt : a.1 < G.n
          · simp only [halt, ↓reduceDIte] at hv
            exact ha (Or.inl (Fin.ext hv))
          · simp only [halt, ↓reduceDIte] at hv
            by_cases hae : ((subdivEquiv S).symm ⟨a.1 - G.n, by omega⟩).1 = e₀
            · apply ha; right
              have hk : (⟨a.1 - G.n, by omega⟩ : Fin S.card) = k₀ := by
                apply (subdivEquiv S).symm.injective
                exact Subtype.ext (by rw [hae, Equiv.symm_apply_apply])
              have hkv := congrArg Fin.val hk; dsimp only at hkv
              exact Fin.ext (by dsimp only [w₀]; omega)
            · simp only [hae, ↓reduceDIte] at hv; have := u.isLt; omega
        · left
          have hv := congrArg Fin.val hab; dsimp only [toV] at hv
          by_cases halt : a.1 < G.n <;> by_cases hblt : b.1 < G.n
          · simp only [halt, hblt, ↓reduceDIte] at hv; exact Fin.ext hv
          · simp only [halt, hblt, ↓reduceDIte] at hv
            by_cases hbe : ((subdivEquiv S).symm ⟨b.1 - G.n, by omega⟩).1 = e₀
            · exfalso; apply hb; right
              have hk : (⟨b.1 - G.n, by omega⟩ : Fin S.card) = k₀ := by
                apply (subdivEquiv S).symm.injective
                exact Subtype.ext (by rw [hbe, Equiv.symm_apply_apply])
              have hkv := congrArg Fin.val hk; dsimp only at hkv
              exact Fin.ext (by dsimp only [w₀]; omega)
            · simp only [hbe, ↓reduceDIte] at hv; omega
          · simp only [halt, hblt, ↓reduceDIte] at hv
            by_cases hae : ((subdivEquiv S).symm ⟨a.1 - G.n, by omega⟩).1 = e₀
            · exfalso; apply ha; right
              have hk : (⟨a.1 - G.n, by omega⟩ : Fin S.card) = k₀ := by
                apply (subdivEquiv S).symm.injective
                exact Subtype.ext (by rw [hae, Equiv.symm_apply_apply])
              have hkv := congrArg Fin.val hk; dsimp only at hkv
              exact Fin.ext (by dsimp only [w₀]; omega)
            · simp only [hae, ↓reduceDIte] at hv; omega
          · simp only [halt, hblt, ↓reduceDIte] at hv
            have hae : ((subdivEquiv S).symm ⟨a.1 - G.n, by omega⟩).1 ≠ e₀ := fun h ↦ by
              apply ha; right
              have hk : (⟨a.1 - G.n, by omega⟩ : Fin S.card) = k₀ :=
                (subdivEquiv S).symm.injective (Subtype.ext (by rw [h, Equiv.symm_apply_apply]))
              have hkv := congrArg Fin.val hk; dsimp only at hkv
              exact Fin.ext (by dsimp only [w₀]; omega)
            have hbe : ((subdivEquiv S).symm ⟨b.1 - G.n, by omega⟩).1 ≠ e₀ := fun h ↦ by
              apply hb; right
              have hk : (⟨b.1 - G.n, by omega⟩ : Fin S.card) = k₀ :=
                (subdivEquiv S).symm.injective (Subtype.ext (by rw [h, Equiv.symm_apply_apply]))
              have hkv := congrArg Fin.val hk; dsimp only at hkv
              exact Fin.ext (by dsimp only [w₀]; omega)
            simp only [hae, hbe, ↓reduceDIte] at hv
            have hk2 : subdivEquiv (S.erase e₀)
                ⟨((subdivEquiv S).symm ⟨a.1 - G.n, by omega⟩).1, _⟩ =
              subdivEquiv (S.erase e₀)
                ⟨((subdivEquiv S).symm ⟨b.1 - G.n, by omega⟩).1, _⟩ := Fin.ext (by omega)
            have heqE := congrArg Subtype.val ((subdivEquiv (S.erase e₀)).injective hk2)
            have hk1 : (⟨a.1 - G.n, by omega⟩ : Fin S.card) = ⟨b.1 - G.n, by omega⟩ :=
              (subdivEquiv S).symm.injective (Subtype.ext heqE)
            have hkv := congrArg Fin.val hk1; dsimp only at hkv
            exact Fin.ext (by omega)
    · rintro (rfl | hpair)
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact htoV_u.trans htoV_w.symm
        · exact htoV_w.trans htoV_u.symm
  let vQuot : Quotient (G₁.graph.contractSetoid f₀) → Fin G₂.n :=
    Quotient.lift toV fun a b hab ↦ (htoV_ker a b).mpr hab
  have hvQuot_bij : Function.Bijective vQuot := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨b, rfl⟩ := Quotient.exists_rep c₂
      exact Quotient.sound ((htoV_ker a b).mp h)
    · by_cases hy : y.1 < G.n
      · refine ⟨Quotient.mk _ ⟨y.1, by omega⟩, ?_⟩
        change toV ⟨y.1, by omega⟩ = y
        dsimp only [toV]; simp only [hy, ↓reduceDIte]
      · let k₂ : Fin (S.erase e₀).card := ⟨y.1 - G.n, by omega⟩
        let e : Fin G.m := ((subdivEquiv (S.erase e₀)).symm k₂).1
        have he_mem : e ∈ S.erase e₀ := ((subdivEquiv (S.erase e₀)).symm k₂).2
        have heS : e ∈ S := Finset.mem_of_mem_erase he_mem
        have hene : e ≠ e₀ := Finset.ne_of_mem_erase he_mem
        let k₁ : Fin S.card := subdivEquiv S ⟨e, heS⟩
        refine ⟨Quotient.mk _ ⟨G.n + k₁.1, by omega⟩, ?_⟩
        change toV ⟨G.n + k₁.1, by omega⟩ = y
        dsimp only [toV]
        have hge : ¬ G.n + k₁.1 < G.n := by omega
        simp only [hge, ↓reduceDIte]
        have hsub : (⟨G.n + k₁.1 - G.n, by omega⟩ : Fin S.card) = k₁ :=
          Fin.ext (by dsimp only; omega)
        have he_eq : ((subdivEquiv S).symm ⟨G.n + k₁.1 - G.n, by omega⟩).1 = e := by
          rw [hsub, Equiv.symm_apply_apply]
        have hene' : ((subdivEquiv S).symm ⟨G.n + k₁.1 - G.n, by omega⟩).1 ≠ e₀ :=
          he_eq ▸ hene
        simp only [hene', ↓reduceDIte]
        have heq2 : subdivEquiv (S.erase e₀)
            ⟨((subdivEquiv S).symm ⟨G.n + k₁.1 - G.n, by omega⟩).1,
              Finset.mem_erase.mpr ⟨hene', ((subdivEquiv S).symm _).2⟩⟩ = k₂ := by
          have hs : (⟨((subdivEquiv S).symm ⟨G.n + k₁.1 - G.n, by omega⟩).1,
              Finset.mem_erase.mpr ⟨hene', ((subdivEquiv S).symm _).2⟩⟩ :
              {x // x ∈ S.erase e₀}) = ⟨e, he_mem⟩ := Subtype.ext he_eq
          rw [hs]; exact (subdivEquiv (S.erase e₀)).apply_symm_apply k₂
        exact Fin.ext (by dsimp only; rw [heq2]; dsimp only [k₂]; omega)
  let eTo : {f : Fin G₁.m // f ≠ f₀} → Fin G₂.m := fun ⟨f, hf⟩ ↦
    if hlt : f.1 < G.m then
      ⟨f.1, by omega⟩
    else
      let k : Fin S.card := ⟨f.1 - G.m, by omega⟩
      let e := ((subdivEquiv S).symm k).1
      if he : e = e₀ then ⟨e₀.1, by omega⟩
      else ⟨G.m + (subdivEquiv (S.erase e₀)
        ⟨e, Finset.mem_erase.mpr ⟨he, ((subdivEquiv S).symm k).2⟩⟩).1, by omega⟩
  have heTo_bij : Function.Bijective eTo := by
    refine ⟨fun ⟨f₁, hf1⟩ ⟨f₂, hf2⟩ heq ↦ Subtype.ext ?_, fun g ↦ ?_⟩
    · have hv := congrArg Fin.val heq; dsimp only [eTo] at hv
      have hne_f0_lt : ∀ (f : Fin G₁.m), f ≠ f₀ → f.1 < G.m → f.1 = e₀.1 →
          u ≠ edgeEndA G e₀ := by
        intro f hf _ heq_e hua
        apply hf; dsimp only [f₀]; simp only [hua, ↓reduceIte]; exact Fin.ext heq_e
      have hne_f0_ge : ∀ (f : Fin G₁.m), f ≠ f₀ → ¬ f.1 < G.m →
          ((subdivEquiv S).symm ⟨f.1 - G.m, by omega⟩).1 = e₀ → u = edgeEndA G e₀ := by
        intro f hf hge heq_e
        by_contra hua
        apply hf; dsimp only [f₀]; simp only [hua, ↓reduceIte]
        have hk : (⟨f.1 - G.m, by omega⟩ : Fin S.card) = k₀ :=
          (subdivEquiv S).symm.injective (Subtype.ext (by rw [heq_e, Equiv.symm_apply_apply]))
        have hkv := congrArg Fin.val hk; dsimp only at hkv
        exact Fin.ext (by dsimp only; omega)
      by_cases h1 : f₁.1 < G.m <;> by_cases h2 : f₂.1 < G.m
      · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext hv
      · simp only [h1, h2, ↓reduceDIte] at hv
        exfalso
        by_cases he2 : ((subdivEquiv S).symm ⟨f₂.1 - G.m, by omega⟩).1 = e₀
        · simp only [he2, ↓reduceDIte] at hv
          exact hne_f0_lt f₁ hf1 h1 hv (hne_f0_ge f₂ hf2 h2 he2)
        · simp only [he2, ↓reduceDIte] at hv; omega
      · simp only [h1, h2, ↓reduceDIte] at hv
        exfalso
        by_cases he1 : ((subdivEquiv S).symm ⟨f₁.1 - G.m, by omega⟩).1 = e₀
        · simp only [he1, ↓reduceDIte] at hv
          exact hne_f0_lt f₂ hf2 h2 hv.symm (hne_f0_ge f₁ hf1 h1 he1)
        · simp only [he1, ↓reduceDIte] at hv; omega
      · simp only [h1, h2, ↓reduceDIte] at hv
        by_cases he1 : ((subdivEquiv S).symm ⟨f₁.1 - G.m, by omega⟩).1 = e₀ <;>
          by_cases he2 : ((subdivEquiv S).symm ⟨f₂.1 - G.m, by omega⟩).1 = e₀
        · have hk1 : (⟨f₁.1 - G.m, by omega⟩ : Fin S.card) = k₀ :=
            (subdivEquiv S).symm.injective (Subtype.ext (by rw [he1, Equiv.symm_apply_apply]))
          have hk2 : (⟨f₂.1 - G.m, by omega⟩ : Fin S.card) = k₀ :=
            (subdivEquiv S).symm.injective (Subtype.ext (by rw [he2, Equiv.symm_apply_apply]))
          have h1v := congrArg Fin.val hk1; have h2v := congrArg Fin.val hk2
          dsimp only at h1v h2v; exact Fin.ext (by dsimp only; omega)
        · simp only [he1, he2, ↓reduceDIte] at hv; have := e₀.isLt; omega
        · simp only [he1, he2, ↓reduceDIte] at hv; have := e₀.isLt; omega
        · simp only [he1, he2, ↓reduceDIte] at hv
          have hk2 : subdivEquiv (S.erase e₀)
              ⟨((subdivEquiv S).symm ⟨f₁.1 - G.m, by omega⟩).1, _⟩ =
            subdivEquiv (S.erase e₀)
              ⟨((subdivEquiv S).symm ⟨f₂.1 - G.m, by omega⟩).1, _⟩ := Fin.ext (by omega)
          have heqE := congrArg Subtype.val ((subdivEquiv (S.erase e₀)).injective hk2)
          have hk1 : (⟨f₁.1 - G.m, by omega⟩ : Fin S.card) = ⟨f₂.1 - G.m, by omega⟩ :=
            (subdivEquiv S).symm.injective (Subtype.ext heqE)
          have hkv := congrArg Fin.val hk1; dsimp only at hkv
          exact Fin.ext (by dsimp only; omega)
    · by_cases hg : g.1 < G.m
      · by_cases hge0 : g.1 = e₀.1
        · by_cases hua : u = edgeEndA G e₀
          · have hne : (⟨G.m + k₀.1, by omega⟩ : Fin G₁.m) ≠ f₀ := by
              intro h; dsimp only [f₀] at h; simp only [hua, ↓reduceIte] at h
              have hv := congrArg Fin.val h; dsimp only at hv; have := e₀.isLt; omega
            refine ⟨⟨⟨G.m + k₀.1, by omega⟩, hne⟩, ?_⟩
            dsimp only [eTo]
            have hnot : ¬ G.m + k₀.1 < G.m := by omega
            simp only [hnot, ↓reduceDIte]
            have hsub : (⟨G.m + k₀.1 - G.m, by omega⟩ : Fin S.card) = k₀ :=
              Fin.ext (by dsimp only; omega)
            have he0 : ((subdivEquiv S).symm ⟨G.m + k₀.1 - G.m, by omega⟩).1 = e₀ := by
              rw [hsub, Equiv.symm_apply_apply]
            simp only [he0, ↓reduceDIte]; exact Fin.ext hge0.symm
          · have hne : (⟨g.1, by omega⟩ : Fin G₁.m) ≠ f₀ := by
              intro h; dsimp only [f₀] at h; simp only [hua, ↓reduceIte] at h
              have hv := congrArg Fin.val h; dsimp only at hv; omega
            refine ⟨⟨⟨g.1, by omega⟩, hne⟩, ?_⟩
            dsimp only [eTo]; simp only [hg, ↓reduceDIte]
        · have hne : (⟨g.1, by omega⟩ : Fin G₁.m) ≠ f₀ := by
            intro h; dsimp only [f₀] at h
            by_cases hua : u = edgeEndA G e₀
            · simp only [hua, ↓reduceIte] at h
              exact hge0 (congrArg Fin.val h)
            · simp only [hua, ↓reduceIte] at h
              have hv := congrArg Fin.val h; dsimp only at hv; omega
          refine ⟨⟨⟨g.1, by omega⟩, hne⟩, ?_⟩
          dsimp only [eTo]; simp only [hg, ↓reduceDIte]
      · let k₂ : Fin (S.erase e₀).card := ⟨g.1 - G.m, by omega⟩
        let e : Fin G.m := ((subdivEquiv (S.erase e₀)).symm k₂).1
        have he_mem : e ∈ S.erase e₀ := ((subdivEquiv (S.erase e₀)).symm k₂).2
        have heS : e ∈ S := Finset.mem_of_mem_erase he_mem
        have hene : e ≠ e₀ := Finset.ne_of_mem_erase he_mem
        let k₁ : Fin S.card := subdivEquiv S ⟨e, heS⟩
        have hne : (⟨G.m + k₁.1, by omega⟩ : Fin G₁.m) ≠ f₀ := by
          intro h; dsimp only [f₀] at h
          by_cases hua : u = edgeEndA G e₀
          · simp only [hua, ↓reduceIte] at h
            have hv := congrArg Fin.val h; dsimp only at hv; have := e₀.isLt; omega
          · simp only [hua, ↓reduceIte] at h
            have hv := congrArg Fin.val h; dsimp only at hv
            have hk : k₁ = k₀ := Fin.ext (by omega)
            exact hene (congrArg Subtype.val ((subdivEquiv S).injective hk))
        refine ⟨⟨⟨G.m + k₁.1, by omega⟩, hne⟩, ?_⟩
        dsimp only [eTo]
        have hnot : ¬ G.m + k₁.1 < G.m := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : (⟨G.m + k₁.1 - G.m, by omega⟩ : Fin S.card) = k₁ :=
          Fin.ext (by dsimp only; omega)
        have he_eq : ((subdivEquiv S).symm ⟨G.m + k₁.1 - G.m, by omega⟩).1 = e := by
          rw [hsub, Equiv.symm_apply_apply]
        have hene' : ((subdivEquiv S).symm ⟨G.m + k₁.1 - G.m, by omega⟩).1 ≠ e₀ :=
          he_eq ▸ hene
        simp only [hene', ↓reduceDIte]
        have heq2 : subdivEquiv (S.erase e₀)
            ⟨((subdivEquiv S).symm ⟨G.m + k₁.1 - G.m, by omega⟩).1,
              Finset.mem_erase.mpr ⟨hene', ((subdivEquiv S).symm _).2⟩⟩ = k₂ := by
          have hs : (⟨((subdivEquiv S).symm ⟨G.m + k₁.1 - G.m, by omega⟩).1,
              Finset.mem_erase.mpr ⟨hene', ((subdivEquiv S).symm _).2⟩⟩ :
              {x // x ∈ S.erase e₀}) = ⟨e, he_mem⟩ := Subtype.ext he_eq
          rw [hs]; exact (subdivEquiv (S.erase e₀)).apply_symm_apply k₂
        exact Fin.ext (by dsimp only; rw [heq2]; dsimp only [k₂]; omega)
  refine ⟨⟨Equiv.ofBijective vQuot hvQuot_bij, Equiv.ofBijective eTo heTo_bij, fun ⟨f, hf⟩ ↦ ?_⟩⟩
  change G₂.graph.ends (eTo ⟨f, hf⟩) =
    Sym2.map vQuot ((G₁.graph.contractEdge f₀).ends ⟨f, hf⟩)
  rw [Multigraph.contractEdge_ends, Sym2.map_map]
  have hfLt : f.1 < G.m + S.card := f.isLt
  let toV' : Fin (G.n + S.card) → Fin (G.n + (S.erase e₀).card) := fun x ↦
    if hx : x.1 < G.n then ⟨x.1, by omega⟩
    else
      let k : Fin S.card := ⟨x.1 - G.n, by omega⟩
      let e := ((subdivEquiv S).symm k).1
      if he : e = e₀ then ⟨u.1, by omega⟩
      else ⟨G.n + (subdivEquiv (S.erase e₀)
        ⟨e, Finset.mem_erase.mpr ⟨he, ((subdivEquiv S).symm k).2⟩⟩).1, by omega⟩
  change subdivideEdgesEnds G (S.erase e₀) ⟨(eTo ⟨f, hf⟩).1, by have := (eTo ⟨f, hf⟩).isLt; omega⟩ =
    Sym2.map toV' (subdivideEdgesEnds G S ⟨f.1, hfLt⟩)
  dsimp only [eTo]; simp only [subdivideEdgesEnds_eq]
  by_cases hlt : f.1 < G.m
  · simp only [hlt, ↓reduceDIte]
    by_cases heS : (⟨f.1, hlt⟩ : Fin G.m) ∈ S
    · simp only [heS, ↓reduceDIte, Sym2.map_mk]
      by_cases hee0 : (⟨f.1, hlt⟩ : Fin G.m) = e₀
      · have heNot : (⟨f.1, hlt⟩ : Fin G.m) ∉ S.erase e₀ := by
          rw [hee0]; exact Finset.notMem_erase e₀ S
        simp only [heNot, ↓reduceDIte]
        have hua : u ≠ edgeEndA G e₀ := fun h ↦ hf (by
          dsimp only [f₀]; simp only [h, ↓reduceIte]
          have hfv := congrArg Fin.val hee0; exact Fin.ext hfv)
        have hub : u = edgeEndB G e₀ := hu_ab.elim (fun h ↦ (hua h).elim) id
        have haLt : (edgeEndA G ⟨f.1, hlt⟩).1 < G.n := (edgeEndA G _).isLt
        have hwGe : ¬ G.n + (subdivEquiv S ⟨⟨f.1, hlt⟩, heS⟩).1 < G.n := by omega
        dsimp only [toV']
        simp only [haLt, hwGe, ↓reduceDIte]
        have hsub : (⟨G.n + (subdivEquiv S ⟨⟨f.1, hlt⟩, heS⟩).1 - G.n, by omega⟩ : Fin S.card) =
            subdivEquiv S ⟨⟨f.1, hlt⟩, heS⟩ := Fin.ext (by dsimp only; omega)
        have he_eq : ((subdivEquiv S).symm
            ⟨G.n + (subdivEquiv S ⟨⟨f.1, hlt⟩, heS⟩).1 - G.n, by omega⟩).1 = e₀ := by
          rw [hsub, Equiv.symm_apply_apply]; exact hee0
        simp only [he_eq, ↓reduceDIte]
        exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl)
          (Fin.ext (by dsimp only; rw [hee0, hub]))
      · have heIn : (⟨f.1, hlt⟩ : Fin G.m) ∈ S.erase e₀ := Finset.mem_erase.mpr ⟨hee0, heS⟩
        simp only [heIn, ↓reduceDIte]
        have haLt : (edgeEndA G ⟨f.1, hlt⟩).1 < G.n := (edgeEndA G _).isLt
        have hwGe : ¬ G.n + (subdivEquiv S ⟨⟨f.1, hlt⟩, heS⟩).1 < G.n := by omega
        dsimp only [toV']
        simp only [haLt, hwGe, ↓reduceDIte]
        have hsub : (⟨G.n + (subdivEquiv S ⟨⟨f.1, hlt⟩, heS⟩).1 - G.n, by omega⟩ : Fin S.card) =
            subdivEquiv S ⟨⟨f.1, hlt⟩, heS⟩ := Fin.ext (by dsimp only; omega)
        have he_eq : ((subdivEquiv S).symm
            ⟨G.n + (subdivEquiv S ⟨⟨f.1, hlt⟩, heS⟩).1 - G.n, by omega⟩).1 = ⟨f.1, hlt⟩ := by
          rw [hsub, Equiv.symm_apply_apply]
        have hene' : ((subdivEquiv S).symm
            ⟨G.n + (subdivEquiv S ⟨⟨f.1, hlt⟩, heS⟩).1 - G.n, by omega⟩).1 ≠ e₀ := by
          rw [he_eq]; exact hee0
        simp only [hene', ↓reduceDIte]
        refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext ?_)
        dsimp only
        exact congrArg (fun x ↦ G.n + (subdivEquiv (S.erase e₀) x).1) (Subtype.ext he_eq.symm)
    · have heNot : (⟨f.1, hlt⟩ : Fin G.m) ∉ S.erase e₀ :=
        fun h ↦ heS (Finset.mem_of_mem_erase h)
      simp only [heS, heNot, ↓reduceDIte, Sym2.map_mk]
      have haLt : (edgeEndA G ⟨f.1, hlt⟩).1 < G.n := (edgeEndA G _).isLt
      have hbLt : (edgeEndB G ⟨f.1, hlt⟩).1 < G.n := (edgeEndB G _).isLt
      dsimp only [toV']
      simp only [haLt, hbLt, ↓reduceDIte]
  · simp only [hlt, ↓reduceDIte, Sym2.map_mk]
    have hkLt : f.1 - G.m < S.card := by omega
    have heS : ((subdivEquiv S).symm ⟨f.1 - G.m, hkLt⟩).1 ∈ S :=
      ((subdivEquiv S).symm ⟨f.1 - G.m, hkLt⟩).2
    have hbLt : (edgeEndB G ((subdivEquiv S).symm ⟨f.1 - G.m, hkLt⟩).1).1 < G.n :=
      (edgeEndB G _).isLt
    have hwGe : ¬ G.n + (f.1 - G.m) < G.n := by omega
    have hsub : (⟨G.n + (f.1 - G.m) - G.n, by omega⟩ : Fin S.card) = ⟨f.1 - G.m, hkLt⟩ :=
      Fin.ext (by dsimp only; omega)
    by_cases hee0 : ((subdivEquiv S).symm ⟨f.1 - G.m, hkLt⟩).1 = e₀
    · simp only [hee0, ↓reduceDIte]
      have hlt0 : e₀.1 < G.m := e₀.isLt
      have heNot : (⟨e₀.1, hlt0⟩ : Fin G.m) ∉ S.erase e₀ := Finset.notMem_erase e₀ S
      simp only [hlt0, heNot, ↓reduceDIte]
      have hua : u = edgeEndA G e₀ := by
        by_contra hne
        apply hf; dsimp only [f₀]; simp only [hne, ↓reduceIte]
        have hk : (⟨f.1 - G.m, hkLt⟩ : Fin S.card) = k₀ :=
          (subdivEquiv S).symm.injective (Subtype.ext (by rw [hee0, Equiv.symm_apply_apply]))
        have hkv := congrArg Fin.val hk; dsimp only at hkv
        exact Fin.ext (by dsimp only; omega)
      dsimp only [toV']
      have hbLt0 : (edgeEndB G e₀).1 < G.n := (edgeEndB G e₀).isLt
      simp only [hbLt0, hwGe, ↓reduceDIte]
      have he_eq : ((subdivEquiv S).symm ⟨G.n + (f.1 - G.m) - G.n, by omega⟩).1 = e₀ := by
        rw [hsub]; exact hee0
      simp only [he_eq, ↓reduceDIte]
      exact congrArg₂ (fun x y ↦ s(x, y))
        (Fin.ext (congrArg Fin.val hua).symm) (Fin.ext rfl)
    · have heIn : ((subdivEquiv S).symm ⟨f.1 - G.m, hkLt⟩).1 ∈ S.erase e₀ :=
        Finset.mem_erase.mpr ⟨hee0, heS⟩
      simp only [hee0, ↓reduceDIte]
      have hnot2 : ¬ G.m + (subdivEquiv (S.erase e₀)
          ⟨((subdivEquiv S).symm ⟨f.1 - G.m, hkLt⟩).1, heIn⟩).1 < G.m := by omega
      simp only [hnot2, ↓reduceDIte]
      have hsub2 : (⟨G.m + (subdivEquiv (S.erase e₀)
          ⟨((subdivEquiv S).symm ⟨f.1 - G.m, hkLt⟩).1, heIn⟩).1 - G.m, by omega⟩ :
          Fin (S.erase e₀).card) =
        subdivEquiv (S.erase e₀) ⟨((subdivEquiv S).symm ⟨f.1 - G.m, hkLt⟩).1, heIn⟩ :=
        Fin.ext (by dsimp only; omega)
      dsimp only [toV']
      simp only [hbLt, hwGe, ↓reduceDIte]
      have hene' : ((subdivEquiv S).symm ⟨G.n + (f.1 - G.m) - G.n, by omega⟩).1 ≠ e₀ := by
        rw [hsub]; exact hee0
      simp only [hene', ↓reduceDIte]
      refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only
        rw [Nat.add_sub_cancel_left]
        refine congrArg (fun x ↦ G.n + (subdivEquiv (S.erase e₀) x).1) (Subtype.ext ?_)
        exact congrArg (fun y : Fin S.card ↦ ((subdivEquiv S).symm y).1) hsub.symm
      · dsimp only; rw [hsub2, Equiv.symm_apply_apply]

/-- Unsubdividing edges incident to degree-`2` vertices is a `WeakContractStar` (hence `≤_wtp`). -/
theorem weakContractStar_subdivideEdges_of_subset {G : FinMultigraph} (hS : IsSimpleMultigraph G)
    {S₁ S₂ : Finset (Fin G.m)} (hsub : S₁ ⊆ S₂)
    (hdeg2 : ∀ e ∈ S₂ \ S₁, ∃ u ∈ G.graph.ends e, edeg G.graph u = 2) :
    WeakContractStar (subdivideEdges G S₂) (subdivideEdges G S₁) := by
  classical
  have hgen : ∀ (n : ℕ) (S₂ : Finset (Fin G.m)), (S₂ \ S₁).card = n → S₁ ⊆ S₂ →
      (∀ e ∈ S₂ \ S₁, ∃ u ∈ G.graph.ends e, edeg G.graph u = 2) →
      WeakContractStar (subdivideEdges G S₂) (subdivideEdges G S₁) := by
    intro n
    induction n with
    | zero =>
      intro S₂ hcard hsub _
      have heq : S₂ = S₁ := by
        have hempty := Finset.card_eq_zero.mp hcard
        exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hsub
      subst heq
      exact WeakContractStar.of_iso (Multigraph.Iso.refl _)
    | succ n ih =>
      intro S₂ hcard hsub hdeg2
      have hne : (S₂ \ S₁).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨u, humem, hudeg⟩ := hdeg2 e₀ he₀
      have he₀S2 : e₀ ∈ S₂ := (Finset.mem_sdiff.mp he₀).1
      have he₀nS1 : e₀ ∉ S₁ := (Finset.mem_sdiff.mp he₀).2
      have hstep := weakContractStep_subdivideEdges_erase hS S₂ he₀S2 humem hudeg
      have hsub' : S₁ ⊆ S₂.erase e₀ := fun e he ↦
        Finset.mem_erase.mpr ⟨fun h ↦ he₀nS1 (h ▸ he), hsub he⟩
      have hsdiff_eq : (S₂.erase e₀) \ S₁ = (S₂ \ S₁).erase e₀ := by
        ext e; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hcard' : ((S₂.erase e₀) \ S₁).card = n := by
        rw [hsdiff_eq, Finset.card_erase_of_mem he₀, hcard]; omega
      exact WeakContractStar.step hstep (ih (S₂.erase e₀) hcard' hsub' fun e he ↦
        hdeg2 e (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp he).1,
          (Finset.mem_sdiff.mp he).2⟩))
  exact hgen (S₂ \ S₁).card S₂ rfl hsub hdeg2

/-- Corollary: `subdivideEdges G S₁ ≤_wtp subdivideEdges G S₂` whenever `G` is simple, `S₁ ⊆ S₂`,
and every `e ∈ S₂ \ S₁` has an endpoint of edge-degree `2` in `G`. -/
theorem weakTopMinor_subdivideEdges_of_subset {G : FinMultigraph} (hS : IsSimpleMultigraph G)
    {S₁ S₂ : Finset (Fin G.m)} (hsub : S₁ ⊆ S₂)
    (hdeg2 : ∀ e ∈ S₂ \ S₁, ∃ u ∈ G.graph.ends e, edeg G.graph u = 2) :
    WeakTopMinor (subdivideEdges G S₁) (subdivideEdges G S₂) :=
  weakTopMinor_iff.mpr ⟨subdivideEdges G S₂, isMultigraphSubgraph_refl _,
    weakContractStar_subdivideEdges_of_subset hS hsub hdeg2⟩

/-- `G.toSimpleGraph` is a graph minor of `(subdivideEdges G S).toSimpleGraph`. -/
theorem isMinor_subdivideEdges (G : FinMultigraph) (S : Finset (Fin G.m)) :
    IsMinor G.graph.toSimpleGraph (subdivideEdges G S).graph.toSimpleGraph := by
  classical
  have hn : (subdivideEdges G S).n = G.n + S.card := rfl
  have hm : (subdivideEdges G S).m = G.m + S.card := rfl
  let B : Fin G.n → Set (Fin (subdivideEdges G S).n) := fun v ↦
    {x | x.1 = v.1 ∨ ∃ (hx : G.n ≤ x.1),
      edgeEndA G ((subdivEquiv S).symm ⟨x.1 - G.n, by omega⟩).1 = v}
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro v; exact ⟨⟨v.1, by omega⟩, Or.inl rfl⟩
  · intro v
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨⟨v.1, by omega⟩, Or.inl rfl⟩, ?_⟩
    rintro ⟨x, hx | ⟨hx, hva⟩⟩
    · have hsub_eq : (⟨⟨v.1, by omega⟩, Or.inl rfl⟩ : B v) = ⟨x, Or.inl hx⟩ :=
        Subtype.ext (Fin.ext hx.symm)
      rw [hsub_eq]
    · let k : Fin S.card := ⟨x.1 - G.n, by omega⟩
      let e : Fin G.m := ((subdivEquiv S).symm k).1
      have heS : e ∈ S := ((subdivEquiv S).symm k).2
      have hadj : (subdivideEdges G S).graph.toSimpleGraph.Adj ⟨v.1, by omega⟩ x := by
        rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
        refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; have := v.isLt; omega,
          ⟨e.1, by omega⟩, ?_⟩
        change subdivideEdgesEnds G S ⟨e.1, by omega⟩ = s(⟨v.1, by omega⟩, x)
        rw [subdivideEdgesEnds_eq]
        have hflt : e.1 < G.m := e.isLt
        simp only [hflt, ↓reduceDIte]
        have heS' : (⟨e.1, hflt⟩ : Fin G.m) ∈ S := heS
        simp only [heS', ↓reduceDIte]
        have hv_eq : (edgeEndA G ⟨e.1, hflt⟩).1 = v.1 := by
          have := congrArg Fin.val hva; exact this
        refine congrArg₂ (fun p q ↦ s(p, q)) (Fin.ext hv_eq) (Fin.ext ?_)
        dsimp only
        have hk : subdivEquiv S ⟨⟨e.1, hflt⟩, heS'⟩ = k := (subdivEquiv S).apply_symm_apply k
        rw [hk]; dsimp only [k]; omega
      exact (show ((subdivideEdges G S).graph.toSimpleGraph.induce (B v)).Adj
        ⟨⟨v.1, by omega⟩, Or.inl rfl⟩ ⟨x, Or.inr ⟨hx, hva⟩⟩ from hadj).reachable
  · intro u v huv
    refine Set.disjoint_left.mpr fun x hxu hxv ↦ huv ?_
    rcases hxu with h1 | ⟨h1, ha1⟩ <;> rcases hxv with h2 | ⟨h2, ha2⟩
    · exact Fin.ext (h1.symm.trans h2)
    · exfalso; have := u.isLt; omega
    · exfalso; have := v.isLt; omega
    · exact ha1.symm.trans ha2
  · intro u v huv
    rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at huv
    rcases huv with ⟨hne, e, he⟩
    have hlink := edgeEnd_isLink G e
    have hpair : (edgeEndA G e = u ∧ edgeEndB G e = v) ∨
        (edgeEndA G e = v ∧ edgeEndB G e = u) :=
      Sym2.eq_iff.mp (hlink.ends_eq.symm.trans he)
    by_cases heS : e ∈ S
    · let k : Fin S.card := subdivEquiv S ⟨e, heS⟩
      have hge : G.n ≤ G.n + k.1 := by omega
      have hsub : (⟨G.n + k.1 - G.n, by omega⟩ : Fin S.card) = k := Fin.ext (by dsimp only; omega)
      have hadj_wb : (subdivideEdges G S).graph.toSimpleGraph.Adj
          ⟨G.n + k.1, by omega⟩ ⟨(edgeEndB G e).1, by omega⟩ := by
        rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
        refine ⟨fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only at hv
            have := (edgeEndB G e).isLt; omega, ⟨G.m + k.1, by omega⟩, ?_⟩
        change subdivideEdgesEnds G S ⟨G.m + k.1, by omega⟩ =
          s(⟨G.n + k.1, by omega⟩, ⟨(edgeEndB G e).1, by omega⟩)
        rw [subdivideEdgesEnds_eq]
        have hnot : ¬ G.m + k.1 < G.m := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub' : (⟨G.m + k.1 - G.m, by omega⟩ : Fin S.card) = k :=
          Fin.ext (by dsimp only; omega)
        refine congrArg₂ (fun p q ↦ s(p, q)) (Fin.ext (by dsimp only; omega)) (Fin.ext ?_)
        dsimp only; rw [hsub', Equiv.symm_apply_apply]
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨⟨G.n + k.1, by omega⟩, Or.inr ⟨hge, ?_⟩, ⟨v.1, by omega⟩, Or.inl rfl, ?_⟩
        · rw [hsub, Equiv.symm_apply_apply]; exact ha
        · simpa only [hb] using hadj_wb
      · refine ⟨⟨u.1, by omega⟩, Or.inl rfl, ⟨G.n + k.1, by omega⟩, Or.inr ⟨hge, ?_⟩, ?_⟩
        · rw [hsub, Equiv.symm_apply_apply]; exact ha
        · simpa only [hb] using hadj_wb.symm
    · refine ⟨⟨u.1, by omega⟩, Or.inl rfl, ⟨v.1, by omega⟩, Or.inl rfl, ?_⟩
      rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; exact hne (Fin.ext hv),
        ⟨e.1, by omega⟩, ?_⟩
      change subdivideEdgesEnds G S ⟨e.1, by omega⟩ = s(⟨u.1, by omega⟩, ⟨v.1, by omega⟩)
      rw [subdivideEdgesEnds_eq]
      have hflt : e.1 < G.m := e.isLt
      simp only [hflt, ↓reduceDIte]
      have heS' : (⟨e.1, hflt⟩ : Fin G.m) ∉ S := heS
      simp only [heS', ↓reduceDIte]
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb
        exact congrArg₂ (fun p q ↦ s(p, q)) (Fin.ext hva) (Fin.ext hvb)
      · have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb
        rw [Sym2.eq_swap]
        exact congrArg₂ (fun p q ↦ s(p, q)) (Fin.ext hvb) (Fin.ext hva)

/-- Subdividing edges never increases treewidth above `max 2 (tw G)`. -/
theorem treewidth_subdivideEdges_le (G : FinMultigraph) (S : Finset (Fin G.m)) {k : ℕ}
    (hk2 : 2 ≤ k) (htw : G.graph.toSimpleGraph.treewidth ≤ k) :
    (subdivideEdges G S).graph.toSimpleGraph.treewidth ≤ k := by
  classical
  have hn : (subdivideEdges G S).n = G.n + S.card := rfl
  have hm : (subdivideEdges G S).m = G.m + S.card := rfl
  have hle : G.graph.toSimpleGraph.HasTreewidthLe k :=
    G.graph.toSimpleGraph.hasTreewidthLe_treewidth.mono htw
  rcases SimpleGraph.hasTreewidthLe_iff.mp hle with ⟨n, T, X, hTD, hbags⟩
  -- For each `j : Fin S.card`, choose a bag `anchor j : Fin n` containing both endpoints of `e`.
  have hanchor_ex : ∀ j : Fin S.card,
      ∃ t : Fin n, edgeEndA G ((subdivEquiv S).symm j).1 ∈ X t ∧
        edgeEndB G ((subdivEquiv S).symm j).1 ∈ X t := by
    intro j
    let e := ((subdivEquiv S).symm j).1
    have hadj : G.graph.toSimpleGraph.Adj (edgeEndA G e) (edgeEndB G e) :=
      (Multigraph.toSimpleGraph_adj _).mpr ((G.graph.adj_iff).mpr
        ⟨edgeEnd_ne G e, e, (edgeEnd_isLink G e).ends_eq⟩)
    exact hTD.exists_bag_of_adj hadj
  choose anchor hanchorA hanchorB using hanchor_ex
  let T' : SimpleGraph (Fin n ⊕ Fin S.card) :=
    { Adj := fun p q ↦ match p, q with
        | .inl t₁, .inl t₂ => T.Adj t₁ t₂
        | .inl t, .inr j => t = anchor j
        | .inr j, .inl t => t = anchor j
        | .inr _, .inr _ => False
      symm := ⟨fun p q h ↦ by cases p <;> cases q <;> first | exact h.symm | exact h⟩
      loopless := ⟨fun p h ↦ by
        cases p with | inl t => exact T.loopless.irrefl t h | inr _ => exact h⟩ }
  let injV : Fin G.n → Fin (subdivideEdges G S).n := fun v ↦ ⟨v.1, by omega⟩
  let X' : Fin n ⊕ Fin S.card → Set (Fin (subdivideEdges G S).n) := fun
    | .inl t => injV '' X t
    | .inr j =>
        let e := ((subdivEquiv S).symm j).1
        {injV (edgeEndA G e), injV (edgeEndB G e), ⟨G.n + j.1, by omega⟩}
  have hT'_conn : T'.Connected := by
    have hTne : Nonempty (Fin n) := hTD.isTree.connected.nonempty
    obtain ⟨t₀⟩ := hTne
    refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl t₀, fun p ↦ ?_⟩
    cases p with
    | inl t =>
      exact (hTD.isTree.connected t₀ t).map
        ⟨Sum.inl, fun h ↦ h⟩
    | inr j =>
      have h1 : T'.Reachable (.inl t₀) (.inl (anchor j)) :=
        (hTD.isTree.connected t₀ (anchor j)).map ⟨Sum.inl, fun h ↦ h⟩
      exact h1.trans (show T'.Adj (.inl (anchor j)) (.inr j) from rfl).reachable
  have hT'_acyc : T'.IsAcyclic := by
    intro p c hc
    -- A cycle in `T'` cannot contain any degree-1 leaf `.inr j`, hence lies entirely in `T`.
    have hno_inr_aux : ∀ (j : Fin S.card) (c' : T'.Walk (.inr j) (.inr j)),
        c'.IsCycle → False := by
      intro j c' hc'
      cases c' with
      | nil => exact hc'.ne_nil rfl
      | @cons _ b _ hab rest =>
        cases b with
        | inr _ => exact hab
        | inl t₁ =>
          have ht1 : t₁ = anchor j := hab
          have hlen3 : 3 ≤ (Walk.cons hab rest).length := hc'.three_le_length
          cases rest with
          | @cons _ d _ hbc rest2 =>
            have hrest2_ne : ¬ rest2.Nil := by
              intro hnil
              have := Walk.length_eq_zero_iff.mpr hnil
              simp only [Walk.length_cons] at hlen3
              omega
            have hadj_pen : T'.Adj rest2.penultimate (.inr j) := rest2.adj_penultimate hrest2_ne
            have hpen_eq : rest2.penultimate = .inl (anchor j) := by
              cases hp : rest2.penultimate with
              | inl t => rw [hp] at hadj_pen; exact congrArg Sum.inl hadj_pen
              | inr _ => rw [hp] at hadj_pen; exact hadj_pen.elim
            have hmem_rest2 : .inl (anchor j) ∈ rest2.support :=
              hpen_eq ▸ Walk.getVert_mem_support rest2 (rest2.length - 1)
            have hne := hc'.support_nodup
            simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hne
            exact hne.1 (ht1 ▸ hmem_rest2)
    have hno_inr : ∀ j : Fin S.card, Sum.inr j ∉ c.support :=
      fun j hj ↦ hno_inr_aux j (c.rotate (.inr j) hj) (hc.rotate hj)
    cases p with
    | inr j => exact hno_inr j (Walk.start_mem_support c)
    | inl t =>
      -- Lift `c` back to a cycle in `T`!
      have hlift : ∀ {a b : Fin n ⊕ Fin S.card} (w : T'.Walk a b),
          (∀ j : Fin S.card, Sum.inr j ∉ w.support) →
          ∀ (u v : Fin n) (ha : a = .inl u) (hb : b = .inl v),
          ∃ w' : T.Walk u v, w.copy ha hb = w'.map ⟨Sum.inl, fun h ↦ h⟩ := by
        intro a b w hw
        induction w with
        | nil =>
          intro u v ha hb
          cases ha; cases hb; exact ⟨Walk.nil, rfl⟩
        | @cons a x b hax rest ih =>
          intro u v ha hb
          cases ha; cases hb
          cases x with
          | inr j =>
            exact (hw j (by simp [Walk.support_cons])).elim
          | inl m =>
            obtain ⟨w', hw'⟩ :=
              ih (fun j hj ↦ hw j (by simp [Walk.support_cons, hj])) m v rfl rfl
            exact ⟨Walk.cons hax w', by simpa [Walk.copy] using congrArg (Walk.cons hax) hw'⟩
      obtain ⟨cT, hcT⟩ := hlift c hno_inr t t rfl rfl
      have hcT_cyc : cT.IsCycle := by
        simp only [Walk.copy_rfl_rfl] at hcT
        rw [hcT] at hc
        exact hc.of_map
      exact hTD.isTree.isAcyclic cT hcT_cyc
  have hTD' : (subdivideEdges G S).graph.toSimpleGraph.IsTreeDecomposition T' X' := by
    rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨⟨hT'_conn, hT'_acyc⟩, ?_, ?_, ?_⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x.1 < G.n
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨x.1, hx⟩
        exact ⟨.inl t, ⟨⟨x.1, hx⟩, ht, Fin.ext rfl⟩⟩
      · refine ⟨.inr ⟨x.1 - G.n, by have := x.isLt; omega⟩, ?_⟩
        simp only [X', Set.mem_insert_iff, Set.mem_singleton_iff]
        right; right; exact Fin.ext (by dsimp only; omega)
    · intro x y hxy
      rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at hxy
      rcases hxy with ⟨_, f, hf⟩
      have hf' : subdivideEdgesEnds G S ⟨f.1, by have := f.isLt; omega⟩ =
          s((⟨x.1, by have := x.isLt; omega⟩ : Fin (G.n + S.card)),
            (⟨y.1, by have := y.isLt; omega⟩ : Fin (G.n + S.card))) := hf
      rw [subdivideEdgesEnds_eq] at hf'
      by_cases hflt : f.1 < G.m
      · simp only [hflt, ↓reduceDIte] at hf'
        by_cases heS : (⟨f.1, hflt⟩ : Fin G.m) ∈ S
        · simp only [heS, ↓reduceDIte, Sym2.eq_iff] at hf'
          let j : Fin S.card := subdivEquiv S ⟨⟨f.1, hflt⟩, heS⟩
          refine ⟨.inr j, ?_⟩
          have he_eq : ((subdivEquiv S).symm j).1 = ⟨f.1, hflt⟩ := by
            change ((subdivEquiv S).symm (subdivEquiv S ⟨⟨f.1, hflt⟩, heS⟩)).1 = ⟨f.1, hflt⟩
            rw [Equiv.symm_apply_apply]
          dsimp only [X']; rw [he_eq]
          rcases hf' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hx_eq : x = injV (edgeEndA G ⟨f.1, hflt⟩) := Fin.ext (congrArg Fin.val h1).symm
            have hy_eq : y = ⟨G.n + j.1, by omega⟩ := Fin.ext (congrArg Fin.val h2).symm
            rw [hx_eq, hy_eq]; exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
          · have hy_eq : y = injV (edgeEndA G ⟨f.1, hflt⟩) := Fin.ext (congrArg Fin.val h1).symm
            have hx_eq : x = ⟨G.n + j.1, by omega⟩ := Fin.ext (congrArg Fin.val h2).symm
            rw [hx_eq, hy_eq]; exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
        · simp only [heS, ↓reduceDIte, Sym2.eq_iff] at hf'
          let e : Fin G.m := ⟨f.1, hflt⟩
          have hadj : G.graph.toSimpleGraph.Adj (edgeEndA G e) (edgeEndB G e) :=
            (Multigraph.toSimpleGraph_adj _).mpr ((G.graph.adj_iff).mpr
              ⟨edgeEnd_ne G e, e, (edgeEnd_isLink G e).ends_eq⟩)
          obtain ⟨t, htA, htB⟩ := hTD.exists_bag_of_adj hadj
          refine ⟨.inl t, ?_⟩
          rcases hf' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hx_eq : x = injV (edgeEndA G e) := Fin.ext (congrArg Fin.val h1).symm
            have hy_eq : y = injV (edgeEndB G e) := Fin.ext (congrArg Fin.val h2).symm
            rw [hx_eq, hy_eq]; exact ⟨⟨edgeEndA G e, htA, rfl⟩, ⟨edgeEndB G e, htB, rfl⟩⟩
          · have hy_eq : y = injV (edgeEndA G e) := Fin.ext (congrArg Fin.val h1).symm
            have hx_eq : x = injV (edgeEndB G e) := Fin.ext (congrArg Fin.val h2).symm
            rw [hx_eq, hy_eq]; exact ⟨⟨edgeEndB G e, htB, rfl⟩, ⟨edgeEndA G e, htA, rfl⟩⟩
      · simp only [hflt, ↓reduceDIte, Sym2.eq_iff] at hf'
        let j : Fin S.card := ⟨f.1 - G.m, by have := f.isLt; omega⟩
        refine ⟨.inr j, ?_⟩
        dsimp only [X']
        rcases hf' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx_eq : x = ⟨G.n + j.1, by omega⟩ := Fin.ext (congrArg Fin.val h1).symm
          have hy_eq : y = injV (edgeEndB G ((subdivEquiv S).symm j).1) :=
            Fin.ext (congrArg Fin.val h2).symm
          rw [hx_eq, hy_eq]; exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · have hy_eq : y = ⟨G.n + j.1, by omega⟩ := Fin.ext (congrArg Fin.val h1).symm
          have hx_eq : x = injV (edgeEndB G ((subdivEquiv S).symm j).1) :=
            Fin.ext (congrArg Fin.val h2).symm
          rw [hx_eq, hy_eq]; exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · intro x
      by_cases hx : x.1 < G.n
      · let v : Fin G.n := ⟨x.1, hx⟩
        have hx_eq : x = injV v := Fin.ext rfl
        rw [hx_eq]
        have hmem_inl : ∀ t : Fin n, injV v ∈ X' (.inl t) ↔ v ∈ X t := fun t ↦ by
          dsimp only [X']
          exact ⟨fun ⟨w, hw, h⟩ ↦ by rwa [show v = w from Fin.ext (congrArg Fin.val h).symm],
            fun hv ↦ ⟨v, hv, rfl⟩⟩
        have hmem_inr : ∀ j : Fin S.card, injV v ∈ X' (.inr j) →
            v ∈ X (anchor j) := fun j hj ↦ by
          dsimp only [X'] at hj
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
          rcases hj with h1 | h2 | h3
          · have hv1 := congrArg Fin.val h1
            have hv : v = edgeEndA G ((subdivEquiv S).symm j).1 := Fin.ext hv1
            exact hv ▸ hanchorA j
          · have hv2 := congrArg Fin.val h2
            have hv : v = edgeEndB G ((subdivEquiv S).symm j).1 := Fin.ext hv2
            exact hv ▸ hanchorB j
          · exfalso; have hv := congrArg Fin.val h3; dsimp only [injV] at hv; have := v.isLt; omega
        intro ⟨p, hp⟩ ⟨q, hq⟩
        have hreach_inl : ∀ (a : Fin n ⊕ Fin S.card) (ha : injV v ∈ X' a),
            ∃ t : Fin n, ∃ ht : v ∈ X t,
              (T'.induce {p | injV v ∈ X' p}).Reachable ⟨a, ha⟩ ⟨.inl t, (hmem_inl t).mpr ht⟩ := by
          rintro (t | j) ha
          · exact ⟨t, (hmem_inl t).mp ha, Reachable.refl _⟩
          · refine ⟨anchor j, hmem_inr j ha, ?_⟩
            exact (show (T'.induce {p | injV v ∈ X' p}).Adj ⟨.inr j, ha⟩
              ⟨.inl (anchor j), (hmem_inl _).mpr (hmem_inr j ha)⟩ from rfl).reachable
        obtain ⟨tp, htp, hrp⟩ := hreach_inl p hp
        obtain ⟨tq, htq, hrq⟩ := hreach_inl q hq
        have hTreach : (T.induce {t : Fin n | v ∈ X t}).Reachable ⟨tp, htp⟩ ⟨tq, htq⟩ :=
          hTD.preconnected_fiber v ⟨tp, htp⟩ ⟨tq, htq⟩
        let emb : T.induce {t : Fin n | v ∈ X t} →g T'.induce {p | injV v ∈ X' p} :=
          ⟨fun z ↦ ⟨.inl z.1, (hmem_inl z.1).mpr z.2⟩, fun h ↦ h⟩
        exact (hrp.trans (hTreach.map emb)).trans hrq.symm
      · let j₀ : Fin S.card := ⟨x.1 - G.n, by have := x.isLt; omega⟩
        intro ⟨p, hp⟩ ⟨q, hq⟩
        have huniq : ∀ p : Fin n ⊕ Fin S.card, x ∈ X' p → p = .inr j₀ := by
          rintro (t | j) hxp
          · exfalso; rcases hxp with ⟨w, _, h⟩
            have hv := congrArg Fin.val h; dsimp only [injV] at hv; have := w.isLt; omega
          · dsimp only [X'] at hxp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxp
            rcases hxp with h1 | h2 | h3
            · exfalso; have hv := congrArg Fin.val h1; dsimp only [injV] at hv
              have := (edgeEndA G ((subdivEquiv S).symm j).1).isLt; omega
            · exfalso; have hv := congrArg Fin.val h2; dsimp only [injV] at hv
              have := (edgeEndB G ((subdivEquiv S).symm j).1).isLt; omega
            · have hv := congrArg Fin.val h3; dsimp only at hv
              exact congrArg Sum.inr (Fin.ext (by dsimp only [j₀]; omega))
        have hpq : (⟨p, hp⟩ : {p | x ∈ X' p}) = ⟨q, hq⟩ :=
          Subtype.ext ((huniq p hp).trans (huniq q hq).symm)
        rw [hpq]
  have hwidth : (subdivideEdges G S).graph.toSimpleGraph.IsTreeDecompositionOfWidthLe T' X' k := by
    refine SimpleGraph.isTreeDecompositionOfWidthLe_iff.mpr ⟨hTD', fun p ↦ ⟨Set.toFinite _, ?_⟩⟩
    cases p with
    | inl t =>
      have hinj : Function.Injective injV := fun a b h ↦ by
        have hv := congrArg Fin.val h; exact Fin.ext hv
      dsimp only [X']
      rw [Set.ncard_image_of_injective _ hinj]
      exact (hbags t).2
    | inr j =>
      dsimp only [X']
      have h1 : ({injV (edgeEndA G ((subdivEquiv S).symm j).1),
          injV (edgeEndB G ((subdivEquiv S).symm j).1),
          (⟨G.n + j.1, by omega⟩ : Fin (subdivideEdges G S).n)} : Set _).ncard ≤ 3 := by
        refine (Set.ncard_insert_le _ _).trans ?_
        have h2 := (Set.ncard_insert_le (injV (edgeEndB G ((subdivEquiv S).symm j).1))
          {(⟨G.n + j.1, by omega⟩ : Fin (subdivideEdges G S).n)}).trans
            (by rw [Set.ncard_singleton])
        omega
      omega
  exact SimpleGraph.treewidth_le_iff.mpr (SimpleGraph.HasTreewidthLe.of_finite hwidth)

/-- Subdividing edges preserves biconnectedness (connected + no cut vertices) whenever every
subdivided edge is non-bridge (i.e. removing it leaves its two endpoints reachable in `G`). -/
theorem biconnected_subdivideEdges {G : FinMultigraph} (S : Finset (Fin G.m))
    (hconn : G.graph.toSimpleGraph.Connected)
    (hcut : ∀ v : Fin G.n, ¬ G.graph.toSimpleGraph.IsCutVertex v)
    (hnonbridge : ∀ e ∈ S,
      ∃ w : G.graph.toSimpleGraph.Walk (edgeEndA G e) (edgeEndB G e),
        ∀ f : Fin G.m, f = e →
          (∀ e' : Fin G.m, e' ≠ e → G.graph.ends e' ≠ G.graph.ends e) →
          s(edgeEndA G e, edgeEndB G e) ∉ w.edges) :
    (subdivideEdges G S).graph.toSimpleGraph.Connected ∧
      ∀ v : Fin (subdivideEdges G S).n,
        ¬ (subdivideEdges G S).graph.toSimpleGraph.IsCutVertex v := by
  classical
  have hn : (subdivideEdges G S).n = G.n + S.card := rfl
  have hm : (subdivideEdges G S).m = G.m + S.card := rfl
  let H := (subdivideEdges G S).graph.toSimpleGraph
  let injV : Fin G.n → Fin (subdivideEdges G S).n := fun v ↦ ⟨v.1, by omega⟩
  -- For any edge `e` of `G`, there is a walk of length `1` or `2` in `H` between `injV a` and `injV
  -- b`.
  have hedge_walk : ∀ e : Fin G.m,
      ∃ p : H.Walk (injV (edgeEndA G e)) (injV (edgeEndB G e)),
        ∀ z ∈ p.support, z = injV (edgeEndA G e) ∨ z = injV (edgeEndB G e) ∨
          ∃ he : e ∈ S, z = ⟨G.n + (subdivEquiv S ⟨e, he⟩).1, by omega⟩ := by
    intro e
    by_cases heS : e ∈ S
    · let k : Fin S.card := subdivEquiv S ⟨e, heS⟩
      let w : Fin (subdivideEdges G S).n := ⟨G.n + k.1, by omega⟩
      have ha_adj : H.Adj (injV (edgeEndA G e)) w := by
        rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
        refine ⟨fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [injV, w] at hv
            have := (edgeEndA G e).isLt; omega, ⟨e.1, by omega⟩, ?_⟩
        change subdivideEdgesEnds G S ⟨e.1, by omega⟩ = s(injV (edgeEndA G e), w)
        rw [subdivideEdgesEnds_eq]
        have hflt : e.1 < G.m := e.isLt
        simp only [hflt, ↓reduceDIte]
        have heS' : (⟨e.1, hflt⟩ : Fin G.m) ∈ S := heS
        simp only [heS', ↓reduceDIte]
        exact congrArg₂ (fun p q ↦ s(p, q)) (Fin.ext rfl) (Fin.ext rfl)
      have hb_adj : H.Adj w (injV (edgeEndB G e)) := by
        rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
        refine ⟨fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [injV, w] at hv
            have := (edgeEndB G e).isLt; omega, ⟨G.m + k.1, by omega⟩, ?_⟩
        change subdivideEdgesEnds G S ⟨G.m + k.1, by omega⟩ = s(w, injV (edgeEndB G e))
        rw [subdivideEdgesEnds_eq]
        have hnot : ¬ G.m + k.1 < G.m := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : (⟨G.m + k.1 - G.m, by omega⟩ : Fin S.card) = k :=
          Fin.ext (by dsimp only; omega)
        refine congrArg₂ (fun p q ↦ s(p, q)) (Fin.ext (by dsimp only [w]; omega)) (Fin.ext ?_)
        dsimp only [injV]; rw [hsub, Equiv.symm_apply_apply]
      refine ⟨Walk.cons ha_adj (Walk.cons hb_adj Walk.nil), fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨heS, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    · have hab_adj : H.Adj (injV (edgeEndA G e)) (injV (edgeEndB G e)) := by
        rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
        refine ⟨fun h ↦ by have hv := congrArg Fin.val h; exact edgeEnd_ne G e (Fin.ext hv),
          ⟨e.1, by omega⟩, ?_⟩
        change subdivideEdgesEnds G S ⟨e.1, by omega⟩ =
          s(injV (edgeEndA G e), injV (edgeEndB G e))
        rw [subdivideEdgesEnds_eq]
        have hflt : e.1 < G.m := e.isLt
        simp only [hflt, ↓reduceDIte]
        have heS' : (⟨e.1, hflt⟩ : Fin G.m) ∉ S := heS
        simp only [heS', ↓reduceDIte]
        exact congrArg₂ (fun p q ↦ s(p, q)) (Fin.ext rfl) (Fin.ext rfl)
      refine ⟨Walk.cons hab_adj Walk.nil, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  -- Lift any walk in `G.toSimpleGraph` avoiding `u : Fin G.n` (and optionally a specific edge
  -- `e₀`).
  have hlift_walk : ∀ {a b : Fin G.n} (p : G.graph.toSimpleGraph.Walk a b)
      (avoidV : Option (Fin G.n)) (avoidE : Option (Fin G.m)),
      (∀ u, avoidV = some u → u ∉ p.support) →
      (∀ e₀, avoidE = some e₀ →
        (∀ e' : Fin G.m, e' ≠ e₀ → G.graph.ends e' ≠ G.graph.ends e₀) →
        s(edgeEndA G e₀, edgeEndB G e₀) ∉ p.edges) →
      ∃ q : H.Walk (injV a) (injV b),
        (∀ u, avoidV = some u → injV u ∉ q.support) ∧
        (∀ e₀ (he₀ : e₀ ∈ S), avoidE = some e₀ →
          (⟨G.n + (subdivEquiv S ⟨e₀, he₀⟩).1, by omega⟩ : Fin (subdivideEdges G S).n) ∉
            q.support) := by
    intro a b p avoidV avoidE havV havE
    induction p with
    | @nil x =>
      refine ⟨Walk.nil, fun u hu hmem ↦ ?_, fun e₀ he₀ _ hmem ↦ ?_⟩
      · simp only [Walk.support_nil, List.mem_singleton] at hmem
        exact havV u hu (by simp [show x = u from Fin.ext (congrArg Fin.val hmem).symm])
      · simp only [Walk.support_nil, List.mem_singleton] at hmem
        have hv := congrArg Fin.val hmem; dsimp only [injV] at hv; have := x.isLt; omega
    | @cons x y z hxy rest ih =>
      obtain ⟨q_rest, hqrV, hqrE⟩ := ih
        (fun u hu hmem ↦ havV u hu (List.mem_cons_of_mem x hmem))
        (fun e₀ he₀ hun hmem ↦ havE e₀ he₀ hun (List.mem_cons_of_mem s(x, y) hmem))
      -- Pick an edge `e` of `G` between `x` and `y` avoiding `avoidE` if possible!
      have hex_e : ∃ e : Fin G.m, G.graph.ends e = s(x, y) ∧ ∀ e₀, avoidE = some e₀ → e ≠ e₀ := by
        rcases ((G.graph.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp hxy)) with ⟨_, e, he⟩
        cases hAE : avoidE with
        | none => exact ⟨e, he, fun _ h ↦ by cases h⟩
        | some e₀ =>
          by_cases hee0 : e = e₀
          · subst hee0
            by_cases hall : ∀ e' : Fin G.m, e' ≠ e → G.graph.ends e' ≠ G.graph.ends e
            · exfalso
              have hnot := havE e hAE hall
              apply hnot
              rw [Walk.edges_cons, List.mem_cons]; left
              rw [← (edgeEnd_isLink G e).ends_eq, he]
            · push Not at hall
              rcases hall with ⟨e', he'ne, he'eq⟩
              exact ⟨e', he'eq.trans he, fun _ h ↦ (Option.some.inj h) ▸ he'ne⟩
          · exact ⟨e, he, fun _ h ↦ (Option.some.inj h) ▸ hee0⟩
      obtain ⟨e, he_ends, he_ne⟩ := hex_e
      obtain ⟨p_e, hp_e⟩ := hedge_walk e
      have hpair : (edgeEndA G e = x ∧ edgeEndB G e = y) ∨
          (edgeEndA G e = y ∧ edgeEndB G e = x) :=
        Sym2.eq_iff.mp ((edgeEnd_isLink G e).ends_eq.symm.trans he_ends)
      have hstep : ∃ q_e : H.Walk (injV x) (injV y),
          ∀ w ∈ q_e.support, w = injV x ∨ w = injV y ∨
            ∃ he : e ∈ S, w = ⟨G.n + (subdivEquiv S ⟨e, he⟩).1, by omega⟩ := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨p_e, hp_e⟩
        · refine ⟨p_e.reverse, fun w hw ↦ ?_⟩
          rw [Walk.support_reverse, List.mem_reverse] at hw
          rcases hp_e w hw with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      obtain ⟨q_e, hqe_supp⟩ := hstep
      refine ⟨q_e.append q_rest, fun u hu hmem ↦ ?_, fun e₀ he₀ hAE hmem ↦ ?_⟩
      · rcases (Walk.mem_support_append_iff _ _).mp hmem with hm1 | hm2
        · rcases hqe_supp (injV u) hm1 with h1 | h2 | ⟨_, h3⟩
          · exact havV u hu (by
              rw [Walk.support_cons, List.mem_cons]; left
              have hv1 := congrArg Fin.val h1; exact Fin.ext hv1)
          · exact havV u hu (by
              rw [Walk.support_cons, List.mem_cons]; right
              have hv2 := congrArg Fin.val h2
              rw [show u = y from Fin.ext hv2]
              exact Walk.start_mem_support rest)
          · have hv := congrArg Fin.val h3; dsimp only [injV] at hv; have := u.isLt; omega
        · exact hqrV u hu hm2
      · rcases (Walk.mem_support_append_iff _ _).mp hmem with hm1 | hm2
        · rcases hqe_supp _ hm1 with h1 | h2 | ⟨heS, h3⟩
          · have hv := congrArg Fin.val h1; dsimp only [injV] at hv; have := x.isLt; omega
          · have hv := congrArg Fin.val h2; dsimp only [injV] at hv; have := y.isLt; omega
          · have hv := congrArg Fin.val h3; dsimp only at hv
            have hk : subdivEquiv S ⟨e₀, he₀⟩ = subdivEquiv S ⟨e, heS⟩ := Fin.ext (by omega)
            exact he_ne e₀ hAE (congrArg Subtype.val ((subdivEquiv S).injective hk)).symm
        · exact hqrE e₀ he₀ hAE hm2
  -- Helper: connect any vertex `z` of `H` to some `injV v` avoiding a given vertex `c ≠ z`.
  have hto_orig : ∀ (z c : Fin (subdivideEdges G S).n), z ≠ c →
      ∃ (v : Fin G.n) (q : H.Walk z (injV v)), c ∉ q.support := by
    intro z c hzc
    by_cases hz : z.1 < G.n
    · have hzeq : injV ⟨z.1, hz⟩ = z := Fin.ext rfl
      rw [← hzeq]
      refine ⟨⟨z.1, hz⟩, Walk.nil, fun hmem ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hmem
      exact hzc (hzeq.symm.trans hmem.symm)
    · let k : Fin S.card := ⟨z.1 - G.n, by have := z.isLt; omega⟩
      let e : Fin G.m := ((subdivEquiv S).symm k).1
      have heS : e ∈ S := ((subdivEquiv S).symm k).2
      have hzeq : z = ⟨G.n + k.1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      have ha_adj : H.Adj z (injV (edgeEndA G e)) := by
        rw [hzeq, Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
        refine ⟨fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [injV] at hv
            have := (edgeEndA G e).isLt; omega, ⟨e.1, by omega⟩, ?_⟩
        change subdivideEdgesEnds G S ⟨e.1, by omega⟩ =
          s(⟨G.n + k.1, by omega⟩, injV (edgeEndA G e))
        rw [subdivideEdgesEnds_eq]
        have hflt : e.1 < G.m := e.isLt
        simp only [hflt, ↓reduceDIte]
        have heS' : (⟨e.1, hflt⟩ : Fin G.m) ∈ S := heS
        simp only [heS', ↓reduceDIte]
        rw [Sym2.eq_swap]
        refine congrArg₂ (fun p q ↦ s(p, q)) (Fin.ext ?_) (Fin.ext rfl)
        dsimp only
        have hk : subdivEquiv S ⟨⟨e.1, hflt⟩, heS'⟩ = k := (subdivEquiv S).apply_symm_apply k
        rw [hk]
      have hb_adj : H.Adj z (injV (edgeEndB G e)) := by
        rw [hzeq, Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
        refine ⟨fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [injV] at hv
            have := (edgeEndB G e).isLt; omega, ⟨G.m + k.1, by omega⟩, ?_⟩
        change subdivideEdgesEnds G S ⟨G.m + k.1, by omega⟩ =
          s(⟨G.n + k.1, by omega⟩, injV (edgeEndB G e))
        rw [subdivideEdgesEnds_eq]
        have hnot : ¬ G.m + k.1 < G.m := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : (⟨G.m + k.1 - G.m, by omega⟩ : Fin S.card) = k :=
          Fin.ext (by dsimp only; omega)
        refine congrArg₂ (fun p q ↦ s(p, q)) (Fin.ext (by dsimp only; omega)) (Fin.ext ?_)
        dsimp only [injV]; rw [hsub]
      by_cases hca : c = injV (edgeEndA G e)
      · refine ⟨edgeEndB G e, Walk.cons hb_adj Walk.nil, ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | h)
        · exact hzc rfl
        · have hv := congrArg Fin.val (hca.symm.trans h)
          exact edgeEnd_ne G e (Fin.ext hv)
      · refine ⟨edgeEndA G e, Walk.cons ha_adj Walk.nil, ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | h)
        · exact hzc rfl
        · exact hca h
  have hH_conn : H.Connected := by
    obtain ⟨v₀⟩ := hconn.nonempty
    refine (connected_iff_exists_forall_reachable _).mpr ⟨injV v₀, fun z ↦ ?_⟩
    by_cases hz : z.1 < G.n
    · obtain ⟨p⟩ := hconn v₀ ⟨z.1, hz⟩
      obtain ⟨q, _, _⟩ := hlift_walk p none none (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      have hzeq : injV ⟨z.1, hz⟩ = z := Fin.ext rfl
      exact hzeq ▸ q.reachable
    · obtain ⟨v, q, _⟩ := hto_orig z (injV v₀) (fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [injV] at hv; have := v₀.isLt; omega)
      obtain ⟨p⟩ := hconn v₀ v
      obtain ⟨q', _, _⟩ := hlift_walk p none none (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      exact q'.reachable.trans q.reverse.reachable
  refine ⟨hH_conn, fun c hc ↦ ?_⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
  rcases hc with ⟨x, y, hxc, hyc, _, hsep⟩
  obtain ⟨vx, qx, hqx⟩ := hto_orig x c hxc
  obtain ⟨vy, qy, hqy⟩ := hto_orig y c hyc
  by_cases hc_lt : c.1 < G.n
  · let vc : Fin G.n := ⟨c.1, hc_lt⟩
    have hceq : c = injV vc := Fin.ext rfl
    have hvx_ne : vx ≠ vc := fun h ↦ hqx (by rw [hceq, ← h]; exact Walk.end_mem_support qx)
    have hvy_ne : vy ≠ vc := fun h ↦ hqy (by rw [hceq, ← h]; exact Walk.end_mem_support qy)
    obtain ⟨p, hp⟩ :=
      (hconn vx vy).exists_walk_notMem_support_of_not_isCutVertex (hcut vc) hvx_ne hvy_ne
    obtain ⟨qmid, hqmid, _⟩ := hlift_walk p (some vc) none
      (fun u hu ↦ by cases hu; exact hp) (fun _ h ↦ by cases h)
    have hmem := hsep ((qx.append qmid).append qy.reverse)
    rcases (Walk.mem_support_append_iff _ _).mp hmem with hm12 | hm3
    · rcases (Walk.mem_support_append_iff _ _).mp hm12 with hm1 | hm2
      · exact hqx hm1
      · exact hqmid vc rfl (hceq ▸ hm2)
    · rw [Walk.support_reverse, List.mem_reverse] at hm3
      exact hqy hm3
  · let k₀ : Fin S.card := ⟨c.1 - G.n, by have := c.isLt; omega⟩
    let e₀ : Fin G.m := ((subdivEquiv S).symm k₀).1
    have he₀S : e₀ ∈ S := ((subdivEquiv S).symm k₀).2
    have hceq : c = ⟨G.n + (subdivEquiv S ⟨e₀, he₀S⟩).1, by omega⟩ := by
      apply Fin.ext; dsimp only
      have hk : subdivEquiv S ⟨e₀, he₀S⟩ = k₀ := (subdivEquiv S).apply_symm_apply k₀
      rw [hk]; dsimp only [k₀]; omega
    -- Find a walk in `G` from `vx` to `vy` avoiding edge `s(edgeEndA G e₀, edgeEndB G e₀)`!
    obtain ⟨w_alt, hw_alt⟩ := hnonbridge e₀ he₀S
    -- Take any walk `p₀` from `vx` to `vy` in `G` and replace every traversal of `e₀` by `w_alt`.
    have hex_avoid : ∀ {u v : Fin G.n} (p₀ : G.graph.toSimpleGraph.Walk u v),
        ∃ p : G.graph.toSimpleGraph.Walk u v,
          (∀ e' : Fin G.m, e' ≠ e₀ → G.graph.ends e' ≠ G.graph.ends e₀) →
          s(edgeEndA G e₀, edgeEndB G e₀) ∉ p.edges := by
      intro u v p₀
      induction p₀ with
      | nil => exact ⟨Walk.nil, fun _ h ↦ by simp at h⟩
      | @cons a b d hab rest ih =>
        obtain ⟨p_rest, hpr⟩ := ih
        by_cases hedge : s(a, b) = s(edgeEndA G e₀, edgeEndB G e₀)
        · rcases Sym2.eq_iff.mp hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨w_alt.append p_rest, fun hun hmem ↦ ?_⟩
            rw [Walk.edges_append, List.mem_append] at hmem
            rcases hmem with hm1 | hm2
            · exact hw_alt e₀ rfl hun hm1
            · exact hpr hun hm2
          · refine ⟨w_alt.reverse.append p_rest, fun hun hmem ↦ ?_⟩
            rw [Walk.edges_append, List.mem_append] at hmem
            rcases hmem with hm1 | hm2
            · rw [Walk.edges_reverse, List.mem_reverse] at hm1
              exact hw_alt e₀ rfl hun hm1
            · exact hpr hun hm2
        · refine ⟨Walk.cons hab p_rest, fun hun hmem ↦ ?_⟩
          rw [Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with hm1 | hm2
          · exact hedge hm1.symm
          · exact hpr hun hm2
    obtain ⟨p₀⟩ := hconn vx vy
    obtain ⟨p, hp⟩ := hex_avoid p₀
    obtain ⟨qmid, _, hqmid⟩ := hlift_walk p none (some e₀)
      (fun _ h ↦ by cases h) (fun e₁ h1 hun ↦ by cases h1; exact hp hun)
    have hmem := hsep ((qx.append qmid).append qy.reverse)
    rcases (Walk.mem_support_append_iff _ _).mp hmem with hm12 | hm3
    · rcases (Walk.mem_support_append_iff _ _).mp hm12 with hm1 | hm2
      · exact hqx hm1
      · exact hqmid e₀ he₀S rfl (hceq ▸ hm2)
    · rw [Walk.support_reverse, List.mem_reverse] at hm3
      exact hqy hm3

end SubdivideProperties

end Papers.arxiv_2112_07524
