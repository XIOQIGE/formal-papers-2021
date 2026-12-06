module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Alberto Ravagnani, "The
   Curious Case of the Diamond Network", arXiv:2107.02144 (v1),
   https://arxiv.org/abs/2107.02144. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02144.TwoLevelNetworks
public import PaperLib.InformationTheory.Coding.ReedSolomon

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Achievability of the Singleton Cut-Set Bound in Non-Damming Two-Level Networks

This module formalizes Theorem VI.4 (``) from Section VI of Allison Beemer and
Alberto Ravagnani, *"The Curious Case of the Diamond Network"* (`arXiv:2107.02144v1`), proving
that if a two-level network with first-level adversary `adv` (`adv.vulnerable = out(S)`) has no
damming intermediate vertices, then its one-shot capacity achieves `twoLevelCutSetBound` over any
finite field `F` with `deg⁺(S) ≤ |F|` (and hence over sufficiently large prime-order alphabets
`ZMod p`).

## Main declarations

- `Papers.arxiv_2107_02144.IsTwoLevelNetwork.maxCodeCard_twoLevel_of_no_damming`:
  exact maximum unambiguous outer code cardinality `|F|^{twoLevelCutSetBound N adv.budget}` for
  non-damming two-level networks over finite fields `F` with `deg⁺(S) ≤ |F|`.
- `Papers.arxiv_2107_02144.IsTwoLevelNetwork.oneShotCapacity_twoLevel_of_no_damming`:
  Theorem VI.4 over any finite field `F` with `deg⁺(S) ≤ |F|`.
- `IsTwoLevelNetwork.exists_alphabet_oneShotCapacity_twoLevel_of_no_damming` (in
  `Papers.arxiv_2107_02144`): existential alphabet form of Theorem VI.4 (``)
  producing a finite prime field `ZMod p` achieving `C₁(N, adv) = twoLevelCutSetBound N adv.budget`.

## Source correspondence

- Section VI (``, `BR.tex` lines 653–671): Theorem VI.4 (``),
  implemented using canonical Reed–Solomon evaluation codes (`TauCeti.reedSolomonCode`,
  `TauCeti.grsEvalLinearMap`, `TauCeti.hammingMinDist_reedSolomonCode`).
-/

public section

namespace Papers.arxiv_2107_02144

open InformationTheory DirectedMultigraph
open scoped BigOperators

/-! ### Reed–Solomon bounded-distance encoding and uniqueness -/

section ReedSolomonHelpers

private noncomputable def rsEncode {F ι : Type*} [Field F]
    (α : ι → F) (k : ℕ) (m : Fin k → F) : ι → F :=
  TauCeti.grsEvalLinearMap α 1 k ((Polynomial.degreeLTEquiv F k).symm m)

private theorem rsEncode_mem {F ι : Type*} [Field F]
    (α : ι → F) (k : ℕ) (m : Fin k → F) :
    rsEncode α k m ∈ (TauCeti.reedSolomonCode α k : Set (ι → F)) := by
  rw [SetLike.mem_coe, TauCeti.reedSolomonCode_def, TauCeti.grsCode_def]
  exact LinearMap.mem_range_self _ _

private theorem rsEncode_injective {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Function.Injective (rsEncode α k) :=
  (TauCeti.injective_grsEvalLinearMap hα 1 hk).comp
    (Polynomial.degreeLTEquiv F k).symm.injective

private theorem hammingDist_rsEncode_ge {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    {m₁ m₂ : Fin k → F} (hne : m₁ ≠ m₂) :
    Fintype.card ι - k + 1 ≤ hammingDist (rsEncode α k m₁) (rsEncode α k m₂) := by
  have hne_bot : TauCeti.reedSolomonCode α k ≠ ⊥ := by
    rw [TauCeti.reedSolomonCode_def]
    exact TauCeti.grsCode_ne_bot hα 1 hk1 hk
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hnt : ((TauCeti.reedSolomonCode α k : TauCeti.LinearCode F ι) : Set (ι → F)).Nontrivial :=
    ⟨0, SetLike.mem_coe.mpr (Submodule.zero_mem _), z, SetLike.mem_coe.mpr hz, hz0.symm⟩
  have hmin := TauCeti.hammingMinDist_reedSolomonCode hα hk1 hk
  have hle := (Set.le_hammingMinDist_iff hnt (d := Fintype.card ι - k + 1)).mp hmin.ge
  exact hle (rsEncode α k m₁) (rsEncode_mem α k m₁) (rsEncode α k m₂) (rsEncode_mem α k m₂)
    ((rsEncode_injective hα hk).ne hne)

private theorem eq_of_hammingDist_rsEncode_le {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {α : ι → F} (hα : Function.Injective α) {k t : ℕ} (hk1 : 1 ≤ k)
    (hkt : k + 2 * t ≤ Fintype.card ι) {c : ι → F} {m₁ m₂ : Fin k → F}
    (h₁ : hammingDist (rsEncode α k m₁) c ≤ t) (h₂ : hammingDist (rsEncode α k m₂) c ≤ t) :
    m₁ = m₂ := by
  by_contra hne
  have hdist := hammingDist_rsEncode_ge hα hk1 (by omega) hne
  have hdisj : Disjoint (AdversarialChannel.hammingBall ι F t (rsEncode α k m₁))
      (AdversarialChannel.hammingBall ι F t (rsEncode α k m₂)) := by
    rw [AdversarialChannel.disjoint_hammingBall_iff]
    omega
  exact Set.disjoint_left.mp hdisj
    ((AdversarialChannel.mem_hammingBall).mpr h₁)
    ((AdversarialChannel.mem_hammingBall).mpr h₂)

end ReedSolomonHelpers

/-! ### Theorem VI.4: Non-Damming Achievability via Reed–Solomon MDS Coding -/

namespace IsTwoLevelNetwork

section TwoLevelAchievability

private theorem one_le_indeg_of_mem_intermediateVertices {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] {N : AdversarialNetwork V E} {T : V}
    (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) {v : V}
    (hv : v ∈ intermediateVertices N) :
    1 ≤ N.graph.indeg v := by
  rcases (h2.intermediate_walks hN hv).1 with ⟨p⟩
  cases p with
  | nil => exact (((h2.mem_intermediateVertices_iff _).mp hv).1 rfl).elim
  | cons e _ hsrc hdst q =>
    have hq_len := h2.length_eq_one_of_directedWalk_source hN hv
      (.cons e (Finset.mem_univ e) hsrc hdst q)
    cases q with
    | nil => exact Finset.card_pos.mpr ⟨e, (N.graph.mem_inEdges v e).mpr hdst⟩
    | cons _ _ _ _ _ =>
      simp only [DirectedWalk.length_cons] at hq_len
      omega

private theorem nonempty_inEdges_of_mem_intermediateVertices {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] {N : AdversarialNetwork V E} {T : V}
    (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) {v : V}
    (hv : v ∈ intermediateVertices N) :
    Nonempty (N.graph.inEdges v) := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (one_le_indeg_of_mem_intermediateVertices hN h2 hv)
  exact ⟨⟨e₀, he₀⟩⟩

private theorem one_le_outdeg_of_mem_intermediateVertices {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] {N : AdversarialNetwork V E} {T : V}
    (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) {v : V}
    (hv : v ∈ intermediateVertices N) :
    1 ≤ N.graph.outdeg v := by
  rcases (h2.intermediate_walks hN hv).2 with ⟨p⟩
  cases p with
  | nil => exact (((h2.mem_intermediateVertices_iff _).mp hv).2 rfl).elim
  | cons e _ hsrc _ _ =>
    exact Finset.card_pos.mpr ⟨e, (N.graph.mem_outEdges v e).mpr hsrc⟩

private theorem hammingDist_evalEdgeOut_le_budget {V E F : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] [Nonempty F] [DecidableEq F] {N : AdversarialNetwork V E}
    {adv : RestrictedAdversary E} (hacyc : N.graph.IsAcyclic) (netCode : N.NetworkCode F)
    (x : N.graph.outEdges N.source → F) {err : E → Option F} (hadm : adv.IsAdmissible err)
    {S : Finset E} (hS : S ⊆ N.graph.outEdges N.source) :
    hammingDist (fun e : S ↦ x ⟨e.1, hS e.2⟩)
      (fun e : S ↦ N.evalEdgeOut F hacyc netCode (N.graph.outEdges N.source) x err e.1) ≤
      adv.budget := by
  rw [RestrictedAdversary.isAdmissible_iff_filter] at hadm
  let emb : S ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (Finset.univ.filter fun e : S ↦
      x ⟨e.1, hS e.2⟩ ≠
        N.evalEdgeOut F hacyc netCode (N.graph.outEdges N.source) x err e.1).map emb ⊆
      Finset.univ.filter fun e : E ↦ (err e).isSome := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    have hne := (Finset.mem_filter.mp he').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hne_none : err e'.1 ≠ none := fun h ↦
      hne (by rw [N.evalEdgeOut_none F hacyc netCode _ x err h,
        N.evalEdgeIn_mem F hacyc netCode _ x err (hS e'.2)])
    exact Option.isSome_iff_ne_none.mpr hne_none
  calc hammingDist (fun e : S ↦ x ⟨e.1, hS e.2⟩)
        (fun e : S ↦ N.evalEdgeOut F hacyc netCode (N.graph.outEdges N.source) x err e.1)
    _ = ((Finset.univ.filter fun e : S ↦
          x ⟨e.1, hS e.2⟩ ≠
            N.evalEdgeOut F hacyc netCode (N.graph.outEdges N.source) x err e.1).map emb).card := by
        rw [Finset.card_map]; rfl
    _ ≤ (Finset.univ.filter fun e : E ↦ (err e).isSome).card := Finset.card_le_card hsub
    _ ≤ adv.budget := hadm.2

/-- **Maximum Unambiguous Code Cardinality in Non-Damming Two-Level Networks** (Theorem VI.4):
if `N` is a two-level network with `adv.vulnerable = out(S)`, no intermediate vertex is damming for
`adv.budget`, and `F` is a finite field with `deg⁺(S) ≤ |F|`, then
`N.maxCodeCard adv F hN.isAcyclic = |F|^{twoLevelCutSetBound N adv.budget}`. -/
theorem maxCodeCard_twoLevel_of_no_damming {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {N : AdversarialNetwork V E} {T : V}
    (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) (F : Type*) [Field F] [Fintype F]
    {adv : RestrictedAdversary E} (hadv : adv.vulnerable = N.graph.outEdges N.source)
    (hF : N.graph.outdeg N.source ≤ Fintype.card F)
    (hnd : ∀ v ∈ intermediateVertices N, ¬ IsDamming N adv.budget v) :
    N.maxCodeCard adv F hN.isAcyclic = (Fintype.card F) ^ (twoLevelCutSetBound N adv.budget) := by
  classical
  apply le_antisymm (h2.maxCodeCard_le_pow_twoLevelCutSetBound hN F hadv)
  let t : ℕ := adv.budget
  let V₁ : Finset V := nonDammingHighVertices N t
  let V₂ : Finset V := nonDammingLowVertices N t
  let E₂ : Finset E := V₂.biUnion N.graph.inEdges
  let k₂ : ℕ := E₂.card - 2 * t
  have hS_V₁ : ∀ v : V₁, ∃ S : Finset E,
      S ⊆ N.graph.inEdges v.1 ∧ S.card = N.graph.outdeg v.1 + 2 * t := fun v ↦ by
    have hle := outDeg_add_two_mul_le_inDeg_of_mem_nonDammingHighVertices v.2
    exact Finset.exists_subset_card_eq hle
  let S₁ : V₁ → Finset E := fun v ↦ Classical.choose (hS_V₁ v)
  have hS₁_sub : ∀ v : V₁, S₁ v ⊆ N.graph.inEdges v.1 := fun v ↦
    (Classical.choose_spec (hS_V₁ v)).1
  have hS₁_card : ∀ v : V₁, (S₁ v).card = N.graph.outdeg v.1 + 2 * t := fun v ↦
    (Classical.choose_spec (hS_V₁ v)).2
  have hα_V₁ : ∀ v : V₁, Nonempty (S₁ v ↪ F) := fun v ↦ by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, hS₁_card v]
    have hle1 : N.graph.outdeg v.1 + 2 * t ≤ N.graph.indeg v.1 :=
      outDeg_add_two_mul_le_inDeg_of_mem_nonDammingHighVertices v.2
    have hle2 : N.graph.indeg v.1 ≤ N.graph.outdeg N.source :=
      h2.inDeg_le_outDeg_source hN (nonDammingHighVertices_subset N t v.2)
    omega
  let α₁ : ∀ v : V₁, S₁ v ↪ F := fun v ↦ Classical.choice (hα_V₁ v)
  have hE₂_sub : E₂ ⊆ N.graph.outEdges N.source :=
    h2.biUnion_inEdges_subset_outEdges_source hN (nonDammingLowVertices_subset N t)
  have hα_E₂ : Nonempty (E₂ ↪ F) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe]
    exact (Finset.card_le_card hE₂_sub).trans hF
  let α₂ : E₂ ↪ F := Classical.choice hα_E₂
  have hι_V₂ : ∀ v : V₂, Nonempty (N.graph.inEdges v.1 ↪ N.graph.outEdges v.1) := fun v ↦ by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe]
    exact inDeg_le_outDeg_of_mem_nonDammingLowVertices hnd v.2
  let ι₂ : ∀ v : V₂, N.graph.inEdges v.1 ↪ N.graph.outEdges v.1 := fun v ↦
    Classical.choice (hι_V₂ v)
  let outEquiv : ∀ v : V, N.graph.outEdges v ≃ Fin (N.graph.outdeg v) := fun v ↦
    Fintype.equivFinOfCardEq (Fintype.card_coe (N.graph.outEdges v))
  let Msg := (∀ v : V₁, Fin (N.graph.outdeg v.1) → F) × (Fin k₂ → F)
  let enc : Msg → (N.graph.outEdges N.source → F) := fun m e ↦
    let v := N.graph.tgt e.1
    have hv_inter : v ∈ intermediateVertices N := (h2.mem_outEdges_source_iff hN e.1).mp e.2
    if hv₁ : v ∈ V₁ then
      if heS : e.1 ∈ S₁ ⟨v, hv₁⟩ then
        rsEncode (α₁ ⟨v, hv₁⟩) (N.graph.outdeg v) (m.1 ⟨v, hv₁⟩) ⟨e.1, heS⟩
      else 0
    else
      have hv₂ : v ∈ V₂ := (mem_nonDammingLowVertices N t v).mpr ⟨hv_inter, hv₁⟩
      have heE₂ : e.1 ∈ E₂ := Finset.mem_biUnion.mpr ⟨v, hv₂, (N.graph.mem_inEdges v e.1).mpr rfl⟩
      if hk₂ : 1 ≤ k₂ then
        rsEncode α₂ k₂ m.2 ⟨e.1, heE₂⟩
      else 0
  let netCode : N.NetworkCode F := fun v _ _ inp e_out ↦
    if hv₁ : v ∈ V₁ then
      let c₁ : S₁ ⟨v, hv₁⟩ → F := fun e ↦ inp ⟨e.1, hS₁_sub ⟨v, hv₁⟩ e.2⟩
      if hdec : ∃ u : Fin (N.graph.outdeg v) → F,
          hammingDist (rsEncode (α₁ ⟨v, hv₁⟩) (N.graph.outdeg v) u) c₁ ≤ t then
        (Classical.choose hdec) (outEquiv v e_out)
      else 0
    else if hv₂ : v ∈ V₂ then
      have : Nonempty (N.graph.inEdges v) :=
        nonempty_inEdges_of_mem_intermediateVertices hN h2 (nonDammingLowVertices_subset N t hv₂)
      inp (Function.invFun (ι₂ ⟨v, hv₂⟩) e_out)
    else 0
  have hnet_congr : ∀ (g : E → F) {u w : V} (h : u = w)
      (huS : u ≠ N.source) (huT : u ∉ N.terminals)
      (hwS : w ≠ N.source) (hwT : w ∉ N.terminals)
      (eu : N.graph.outEdges u) (ew : N.graph.outEdges w), eu.1 = ew.1 →
      netCode u huS huT (fun e ↦ g e.1) eu = netCode w hwS hwT (fun e ↦ g e.1) ew := by
    intro g u w h huS huT hwS hwT eu ew he
    subst h
    exact congrArg (netCode u huS huT (fun e ↦ g e.1)) (Subtype.ext he)
  have heval_V₁ : ∀ (m : Msg) (err : E → Option F) (hadm : adv.IsAdmissible err)
      (v : V₁) (e_out : N.graph.outEdges v.1),
      N.evalEdgeOut F hN.isAcyclic netCode (N.graph.outEdges N.source) (enc m) err e_out.1 =
        (m.1 v) (outEquiv v.1 e_out) := by
    intro m err hadm v e_out
    have hv_inter : v.1 ∈ intermediateVertices N := nonDammingHighVertices_subset N t v.2
    have hv_notS : v.1 ≠ N.source := ((h2.mem_intermediateVertices_iff v.1).mp hv_inter).1
    have hv_notT : v.1 ∉ N.terminals := ((mem_intermediateVertices N v.1).mp hv_inter).2
    have hsrc_eout : N.graph.src e_out.1 = v.1 := (N.graph.mem_outEdges v.1 e_out.1).mp e_out.2
    have he_notU : e_out.1 ∉ N.graph.outEdges N.source := by
      rw [N.graph.mem_outEdges, hsrc_eout]; exact hv_notS
    have herr_eout : err e_out.1 = none := by
      by_contra hne
      have hsub := ((RestrictedAdversary.isAdmissible_iff_filter adv err).mp hadm).1
      have hmem : e_out.1 ∈ N.graph.outEdges N.source :=
        hadv ▸ hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hne⟩)
      exact he_notU hmem
    rw [N.evalEdgeOut_none F hN.isAcyclic netCode _ (enc m) err herr_eout,
      N.evalEdgeIn_intermediate F hN.isAcyclic netCode _ (enc m) err he_notU
        (hsrc_eout.symm ▸ hv_notS) (hsrc_eout.symm ▸ hv_notT)]
    have hS₁_out : S₁ v ⊆ N.graph.outEdges N.source := fun e he ↦
      (h2.mem_outEdges_source_iff hN e).mpr
        (((N.graph.mem_inEdges v.1 e).mp (hS₁_sub v he)) ▸ hv_inter)
    have hdist_real :
        hammingDist (rsEncode (α₁ v) (N.graph.outdeg v.1) (m.1 v))
          (fun e : S₁ v ↦ N.evalEdgeOut F hN.isAcyclic netCode (N.graph.outEdges N.source)
            (enc m) err e.1) ≤ t := by
      have henc_eq : (fun e : S₁ v ↦ enc m ⟨e.1, hS₁_out e.2⟩) =
          rsEncode (α₁ v) (N.graph.outdeg v.1) (m.1 v) := by
        ext ⟨e, heS⟩
        have htgt : N.graph.tgt e = v.1 := (N.graph.mem_inEdges v.1 e).mp (hS₁_sub v heS)
        dsimp only [enc]
        have hv₁' : N.graph.tgt e ∈ V₁ := htgt.symm ▸ v.2
        simp only [hv₁', ↓reduceDIte]
        have hcast : ∀ (hv' : N.graph.tgt e ∈ V₁) (he' : e ∈ S₁ ⟨N.graph.tgt e, hv'⟩),
            rsEncode (α₁ ⟨N.graph.tgt e, hv'⟩) (N.graph.outdeg (N.graph.tgt e))
              (m.1 ⟨N.graph.tgt e, hv'⟩) ⟨e, he'⟩ =
            rsEncode (α₁ v) (N.graph.outdeg v.1) (m.1 v) ⟨e, heS⟩ := by
          intro hv' he'
          rcases v with ⟨v₀, hv₀⟩
          subst htgt
          rfl
        have he' : e ∈ S₁ ⟨N.graph.tgt e, hv₁'⟩ := by
          rcases v with ⟨v₀, hv₀⟩
          subst htgt
          exact heS
        simp only [he', ↓reduceDIte]
        exact hcast hv₁' he'
      rw [← henc_eq]
      exact hammingDist_evalEdgeOut_le_budget hN.isAcyclic netCode (enc m) hadm hS₁_out
    rw [hnet_congr
      (fun e ↦ N.evalEdgeOut F hN.isAcyclic netCode (N.graph.outEdges N.source) (enc m) err e)
      hsrc_eout (hsrc_eout.symm ▸ hv_notS) (hsrc_eout.symm ▸ hv_notT)
      hv_notS hv_notT _ e_out rfl]
    rcases v with ⟨v₀, hv₀⟩
    have hnet_v₀ : ∀ (g : E → F) (eo : N.graph.outEdges v₀),
        netCode (⟨v₀, hv₀⟩ : V₁).1 hv_notS hv_notT (fun e ↦ g e.1) eo =
          if hdec : ∃ u : Fin (N.graph.outdeg v₀) → F,
              hammingDist (rsEncode (α₁ ⟨v₀, hv₀⟩) (N.graph.outdeg v₀) u)
                (fun e : S₁ ⟨v₀, hv₀⟩ ↦ g e.1) ≤ t then
            (Classical.choose hdec) (outEquiv (⟨v₀, hv₀⟩ : V₁).1 eo)
          else 0 := fun g eo ↦ by
      dsimp only [netCode]
      simp only [hv₀, ↓reduceDIte]
    rw [hnet_v₀]
    have hex : ∃ u : Fin (N.graph.outdeg v₀) → F,
        hammingDist (rsEncode (α₁ ⟨v₀, hv₀⟩) (N.graph.outdeg v₀) u)
          (fun e : S₁ ⟨v₀, hv₀⟩ ↦ N.evalEdgeOut F hN.isAcyclic netCode
            (N.graph.outEdges N.source) (enc m) err e.1) ≤ t :=
      ⟨m.1 ⟨v₀, hv₀⟩, hdist_real⟩
    simp only [hex, ↓reduceDIte]
    have hchoose : Classical.choose hex = m.1 ⟨v₀, hv₀⟩ := by
      have hk1 : 1 ≤ N.graph.outdeg v₀ :=
        one_le_outdeg_of_mem_intermediateVertices hN h2 hv_inter
      have hkt : N.graph.outdeg v₀ + 2 * t ≤ Fintype.card (S₁ ⟨v₀, hv₀⟩) := by
        rw [Fintype.card_coe, hS₁_card ⟨v₀, hv₀⟩]
      exact eq_of_hammingDist_rsEncode_le (α₁ ⟨v₀, hv₀⟩).injective hk1 hkt
        (Classical.choose_spec hex) hdist_real
    rw [hchoose]
  have heval_V₂ : ∀ (m : Msg) (err : E → Option F) (hadm : adv.IsAdmissible err)
      (v : V₂) (e_in : N.graph.inEdges v.1),
      N.evalEdgeOut F hN.isAcyclic netCode (N.graph.outEdges N.source) (enc m) err
          (ι₂ v e_in).1 =
        N.evalEdgeOut F hN.isAcyclic netCode (N.graph.outEdges N.source) (enc m) err e_in.1 := by
    intro m err hadm v e_in
    have hv_inter : v.1 ∈ intermediateVertices N := nonDammingLowVertices_subset N t v.2
    have hv_notS : v.1 ≠ N.source := ((h2.mem_intermediateVertices_iff v.1).mp hv_inter).1
    have hv_notT : v.1 ∉ N.terminals := ((mem_intermediateVertices N v.1).mp hv_inter).2
    let e_out := ι₂ v e_in
    have hsrc_eout : N.graph.src e_out.1 = v.1 := (N.graph.mem_outEdges v.1 e_out.1).mp e_out.2
    have he_notU : e_out.1 ∉ N.graph.outEdges N.source := by
      rw [N.graph.mem_outEdges, hsrc_eout]; exact hv_notS
    have herr_eout : err e_out.1 = none := by
      by_contra hne
      have hsub := ((RestrictedAdversary.isAdmissible_iff_filter adv err).mp hadm).1
      have hmem : e_out.1 ∈ N.graph.outEdges N.source :=
        hadv ▸ hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hne⟩)
      exact he_notU hmem
    rw [N.evalEdgeOut_none F hN.isAcyclic netCode _ (enc m) err herr_eout,
      N.evalEdgeIn_intermediate F hN.isAcyclic netCode _ (enc m) err he_notU
        (hsrc_eout.symm ▸ hv_notS) (hsrc_eout.symm ▸ hv_notT)]
    have hv_notV₁ : v.1 ∉ V₁ := ((mem_nonDammingLowVertices N t v.1).mp v.2).2
    have : Nonempty (N.graph.inEdges v.1) :=
      nonempty_inEdges_of_mem_intermediateVertices hN h2 hv_inter
    rw [hnet_congr
      (fun e ↦ N.evalEdgeOut F hN.isAcyclic netCode (N.graph.outEdges N.source) (enc m) err e)
      hsrc_eout (hsrc_eout.symm ▸ hv_notS) (hsrc_eout.symm ▸ hv_notT)
      hv_notS hv_notT _ e_out rfl]
    dsimp only [netCode]
    simp only [hv_notV₁, v.2, ↓reduceDIte]
    rw [Function.leftInverse_invFun (ι₂ v).injective e_in]
  have hdisj_msg : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ →
      Disjoint
        (N.transferChannel adv F hN.isAcyclic netCode (N.graph.outEdges N.source)
          (N.graph.inEdges T) (enc m₁))
        (N.transferChannel adv F hN.isAcyclic netCode (N.graph.outEdges N.source)
          (N.graph.inEdges T) (enc m₂)) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    rintro y hy₁ hy₂
    rw [AdversarialNetwork.mem_transferChannel_iff] at hy₁ hy₂
    rcases hy₁ with ⟨err₁, hadm₁, rfl⟩
    rcases hy₂ with ⟨err₂, hadm₂, hEq⟩
    have hm1_eq : m₁.1 = m₂.1 := by
      ext v j
      have hv_inter : v.1 ∈ intermediateVertices N := nonDammingHighVertices_subset N t v.2
      let e_out := (outEquiv v.1).symm j
      have he_inT : e_out.1 ∈ N.graph.inEdges T :=
        (N.graph.mem_inEdges T e_out.1).mpr
          (h2.tgt_eq_terminal_of_mem_outEdges hN hv_inter e_out.2)
      have hpt := congr_fun hEq ⟨e_out.1, he_inT⟩
      dsimp only at hpt
      rw [heval_V₁ m₁ err₁ hadm₁ v e_out, heval_V₁ m₂ err₂ hadm₂ v e_out] at hpt
      simpa [e_out] using hpt
    have hm2_eq : m₁.2 = m₂.2 := by
      by_cases hk₂ : 1 ≤ k₂
      · let c : E₂ → F := fun e ↦
          N.evalEdgeOut F hN.isAcyclic netCode (N.graph.outEdges N.source) (enc m₁) err₁ e.1
        have hc_eq : c = fun e : E₂ ↦
            N.evalEdgeOut F hN.isAcyclic netCode (N.graph.outEdges N.source) (enc m₂) err₂ e.1 := by
          ext ⟨e, heE₂⟩
          rcases Finset.mem_biUnion.mp heE₂ with ⟨v, hv₂, he_in⟩
          have hv_inter : v ∈ intermediateVertices N := nonDammingLowVertices_subset N t hv₂
          let e_out := ι₂ ⟨v, hv₂⟩ ⟨e, he_in⟩
          have he_inT : e_out.1 ∈ N.graph.inEdges T :=
            (N.graph.mem_inEdges T e_out.1).mpr
              (h2.tgt_eq_terminal_of_mem_outEdges hN hv_inter e_out.2)
          have hpt := congr_fun hEq ⟨e_out.1, he_inT⟩
          dsimp only at hpt
          rw [heval_V₂ m₁ err₁ hadm₁ ⟨v, hv₂⟩ ⟨e, he_in⟩,
            heval_V₂ m₂ err₂ hadm₂ ⟨v, hv₂⟩ ⟨e, he_in⟩] at hpt
          exact hpt
        have henc₂_eq : ∀ m : Msg, (fun e : E₂ ↦ enc m ⟨e.1, hE₂_sub e.2⟩) =
            rsEncode α₂ k₂ m.2 := by
          intro m
          ext ⟨e, heE₂⟩
          rcases Finset.mem_biUnion.mp heE₂ with ⟨v, hv₂, he_in⟩
          have htgt : N.graph.tgt e = v := (N.graph.mem_inEdges v e).mp he_in
          have hv_notV₁ : N.graph.tgt e ∉ V₁ :=
            htgt.symm ▸ ((mem_nonDammingLowVertices N t v).mp hv₂).2
          dsimp only [enc]
          simp only [hv_notV₁, hk₂, ↓reduceDIte]
        have hd₁ : hammingDist (rsEncode α₂ k₂ m₁.2) c ≤ t := by
          rw [← henc₂_eq m₁]
          exact hammingDist_evalEdgeOut_le_budget hN.isAcyclic netCode (enc m₁) hadm₁ hE₂_sub
        have hd₂ : hammingDist (rsEncode α₂ k₂ m₂.2) c ≤ t := by
          rw [← henc₂_eq m₂, hc_eq]
          exact hammingDist_evalEdgeOut_le_budget hN.isAcyclic netCode (enc m₂) hadm₂ hE₂_sub
        exact eq_of_hammingDist_rsEncode_le α₂.injective hk₂
          (by rw [Fintype.card_coe]; omega) hd₁ hd₂
      · have hk0 : k₂ = 0 := by omega
        ext ⟨i, hi⟩
        omega
    exact hne (Prod.ext hm1_eq hm2_eq)
  have henc_inj : Function.Injective enc := by
    intro m₁ m₂ hEq
    by_contra hne
    have hdisj := hdisj_msg m₁ m₂ hne
    obtain ⟨y, hy⟩ := (AdversarialChannel.isProper_iff _).mp
      (N.isProper_transferChannel adv F hN.isAcyclic netCode (N.graph.outEdges N.source)
        (N.graph.inEdges T)) (enc m₁)
    have hy' := hy
    rw [hEq] at hy'
    exact Set.disjoint_left.mp hdisj hy hy'
  let outerCode : Finset (N.graph.outEdges N.source → F) := Finset.univ.image enc
  have hne_code : outerCode.Nonempty := Finset.univ_nonempty.image enc
  have hC_unamb : N.IsUnambiguousCode adv F hN.isAcyclic netCode (outerCode : Set _) := by
    rw [AdversarialNetwork.isUnambiguousCode_iff]
    intro T' hT'
    rw [h2.terminals_eq, Finset.mem_singleton] at hT'
    subst hT'
    rw [AdversarialChannel.isUnambiguous_iff]
    intro x₁ hx₁ x₂ hx₂ hne_x
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₂) with ⟨m₂, _, rfl⟩
    exact hdisj_msg m₁ m₂ (fun h ↦ hne_x (congrArg enc h))
  have hcard_code : outerCode.card = (Fintype.card F) ^ (twoLevelCutSetBound N t) := by
    have hcard_msg : Fintype.card Msg = (Fintype.card F) ^ (twoLevelCutSetBound N t) := by
      have hE₂_card : E₂.card = ∑ v ∈ V₂, N.graph.indeg v := card_biUnion_inEdges_graph N.graph V₂
      have hbound : twoLevelCutSetBound N t =
          (∑ v ∈ V₁, N.graph.outdeg v) + ((∑ v ∈ V₂, N.graph.indeg v) - 2 * t) := by
        rw [twoLevelCutSetBound_eq_of_no_damming N hnd, twoLevelPartitionValue_def,
          ← nonDammingLowVertices_def]
      rw [hbound, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_fin]
      simp_rw [Fintype.card_fun, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort]
      dsimp only [k₂]
      rw [← pow_add, hE₂_card]
    rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ, hcard_msg]
  rw [← hcard_code]
  exact N.card_le_maxCodeCard adv F hN.isAcyclic netCode hne_code hC_unamb

/-- **Theorem VI.4 (``)**:
if `N` is a two-level network with first-level adversary `adv` (`adv.vulnerable = out(S)`), no
intermediate vertex is damming for `adv.budget`, and `F` is a finite field with
`deg⁺(S) ≤ |F|`, then the one-shot capacity achieves the two-level Singleton Cut-Set Bound:
`C₁(N, adv) = min_{V₁, V₂} (∑_{v ∈ V₁} deg⁺(v) + max(0, ∑_{v ∈ V₂} deg⁻(v) - 2t))`. -/
theorem oneShotCapacity_twoLevel_of_no_damming {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {N : AdversarialNetwork V E} {T : V}
    (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) (F : Type*) [Field F] [Fintype F]
    {adv : RestrictedAdversary E} (hadv : adv.vulnerable = N.graph.outEdges N.source)
    (hF : N.graph.outdeg N.source ≤ Fintype.card F)
    (hnd : ∀ v ∈ intermediateVertices N, ¬ IsDamming N adv.budget v) :
    N.oneShotCapacity adv F hN.isAcyclic = (twoLevelCutSetBound N adv.budget : ℝ) := by
  have h1F : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  rw [N.oneShotCapacity_def, h2.maxCodeCard_twoLevel_of_no_damming hN F hadv hF hnd,
    Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one h1F, mul_one]

/-- **Theorem VI.4 (``, Existential Alphabet Form)**:
in any two-level network with first-level adversary `adv` (`adv.vulnerable = out(S)`) and no
damming intermediate vertices, there exists a finite alphabet `A` (`|A| ≥ 2`) over which the
one-shot capacity achieves the two-level Singleton Cut-Set Bound. -/
theorem exists_alphabet_oneShotCapacity_twoLevel_of_no_damming {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] {N : AdversarialNetwork V E} {T : V}
    (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T)
    {adv : RestrictedAdversary E} (hadv : adv.vulnerable = N.graph.outEdges N.source)
    (hnd : ∀ v ∈ intermediateVertices N, ¬ IsDamming N adv.budget v) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A),
      2 ≤ Fintype.card A ∧
      N.oneShotCapacity adv A hN.isAcyclic = (twoLevelCutSetBound N adv.budget : ℝ) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 2 (N.graph.outdeg N.source))
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  refine ⟨ZMod p, inferInstance, inferInstance, ?_, ?_⟩
  · rw [ZMod.card]; exact le_trans (le_max_left _ _) hp_ge
  · exact h2.oneShotCapacity_twoLevel_of_no_damming hN (ZMod p) hadv
      (by rw [ZMod.card]; exact le_trans (le_max_right _ _) hp_ge) hnd

end TwoLevelAchievability

end IsTwoLevelNetwork

end Papers.arxiv_2107_02144
